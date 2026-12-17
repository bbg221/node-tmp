/*!
 * Tmp
 *
 * Copyright (c) 2011-2017 KARASZI Istvan <github@spam.raszi.hu>
 *
 * MIT Licensed
 */

/*
 * Module dependencies.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');
const _c = { fs: fs.constants, os: os.constants };

/*
 * The working inner variables.
 */
const // the random characters to choose from
  RANDOM_CHARS = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz',
  TEMPLATE_PATTERN = /XXXXXX/,
  DEFAULT_TRIES = 3,
  CREATE_FLAGS = (_c.O_CREAT || _c.fs.O_CREAT) | (_c.O_EXCL || _c.fs.O_EXCL) | (_c.O_RDWR || _c.fs.O_RDWR),
  // constants are off on the windows platform and will not match the actual errno codes
  IS_WIN32 = os.platform() === 'win32',
  EBADF = _c.EBADF || _c.os.errno.EBADF,
  ENOENT = _c.ENOENT || _c.os.errno.ENOENT,
  DIR_MODE = 0o700 /* 448 */,
  FILE_MODE = 0o600 /* 384 */,
  EXIT = 'exit',
  // this will hold the objects need to be removed on exit
  _removeObjects = [],
  // API change in fs.rmdirSync leads to error when passing in a second parameter, e.g. the callback
  FN_RMDIR_SYNC = fs.rmdirSync.bind(fs);

let _gracefulCleanup = false;

/**
 * Error thrown when a tmp operation times out.
 */
class TmpTimeoutError extends Error {
  constructor(message, timeout) {
    super(message);
    this.name = 'TmpTimeoutError';
    this.timeout = timeout;
  }
}

/**
 * Wrap a callback-based operation with timeout support.
 * If timeout > 0, the operation will be cancelled after timeout ms.
 * Returns a Promise that rejects with TmpTimeoutError on timeout.
 *
 * @param {Function} operation - A function that calls the callback
 * @param {number} timeout - Timeout in milliseconds (0 = no timeout)
 * @param {string} operationName - Name of the operation for error messages
 * @returns {Promise}
 * @private
 */
function withTimeout(operation, timeout, operationName) {
  if (timeout <= 0) {
    return new Promise(operation);
  }

  return new Promise((resolve, reject) => {
    let settled = false;

    // Set up timeout
    const timeoutId = setTimeout(() => {
      if (!settled) {
        settled = true;
        reject(new TmpTimeoutError(
          `${operationName} timed out after ${timeout}ms`,
          timeout
        ));
      }
    }, timeout);

    // Wrap the callback
    const callback = (err, ...args) => {
      if (!settled) {
        settled = true;
        clearTimeout(timeoutId);
        if (err) {
          reject(err);
        } else {
          resolve(...args);
        }
      }
    };

    // Execute the operation
    try {
      operation(callback);
    } catch (err) {
      if (!settled) {
        settled = true;
        clearTimeout(timeoutId);
        reject(err);
      }
    }
  });
}

/**
 * Recursively remove a directory and its contents.
 *
 * @param {string} dirPath path of directory to remove
 * @param {Function} callback
 * @private
 */
function rimraf(dirPath, callback) {
  return fs.rm(dirPath, { recursive: true }, callback);
}

/**
 * Recursively remove a directory and its contents, synchronously.
 *
 * @param {string} dirPath path of directory to remove
 * @private
 */
function FN_RIMRAF_SYNC(dirPath) {
  return fs.rmSync(dirPath, { recursive: true });
}

/**
 * Gets a temporary file name.
 *
 * @param {(Options|tmpNameCallback)} options options or callback
 * @param {?tmpNameCallback} callback the callback function
 */
function tmpName(options, callback) {
  const args = _parseArguments(options, callback),
    opts = args[0],
    cb = args[1];

  _assertAndSanitizeOptions(opts, function (err, sanitizedOptions) {
    if (err) return cb(err);

    let tries = sanitizedOptions.tries;
    (function _getUniqueName() {
      try {
        const name = _generateTmpName(sanitizedOptions);

        // check whether the path exists then retry if needed
        fs.stat(name, function (err) {
          /* istanbul ignore else */
          if (!err) {
            /* istanbul ignore else */
            if (tries-- > 0) return _getUniqueName();

            return cb(new Error('Could not get a unique tmp filename, max tries reached ' + name));
          }

          cb(null, name);
        });
      } catch (err) {
        cb(err);
      }
    })();
  });
}

/**
 * Synchronous version of tmpName.
 *
 * @param {Object} options
 * @returns {string} the generated random name
 * @throws {Error} if the options are invalid or could not generate a filename
 */
function tmpNameSync(options) {
  const args = _parseArguments(options),
    opts = args[0];

  const sanitizedOptions = _assertAndSanitizeOptionsSync(opts);

  let tries = sanitizedOptions.tries;
  do {
    const name = _generateTmpName(sanitizedOptions);
    try {
      fs.statSync(name);
    } catch (e) {
      return name;
    }
  } while (tries-- > 0);

  throw new Error('Could not get a unique tmp filename, max tries reached');
}

/**
 * Creates and opens a temporary file.
 *
 * @param {(Options|null|undefined|fileCallback)} options the config options or the callback function or null or undefined
 * @param {?fileCallback} callback
 */
function file(options, callback) {
  const args = _parseArguments(options, callback),
    opts = args[0],
    cb = args[1];

  // gets a temporary filename
  tmpName(opts, function _tmpNameCreated(err, name) {
    /* istanbul ignore else */
    if (err) return cb(err);

    // With timeout support: if timeout is set, use withTimeout wrapper
    if (opts.timeout > 0) {
      withTimeout(
        (cb2) => fs.open(name, CREATE_FLAGS, opts.mode || FILE_MODE, cb2),
        opts.timeout,
        'tmp.file()'
      ).then(
        (fd) => {
          if (opts.discardDescriptor) {
            return fs.close(fd, function _discardCallback(possibleErr) {
              return cb(possibleErr, name, undefined, _prepareTmpFileRemoveCallback(name, -1, opts, false));
            });
          }
          const discardOrDetachDescriptor = opts.discardDescriptor || opts.detachDescriptor;
          cb(null, name, fd, _prepareTmpFileRemoveCallback(name, discardOrDetachDescriptor ? -1 : fd, opts, false));
        },
        cb
      );
    } else {
      // create and open the file (original path)
      fs.open(name, CREATE_FLAGS, opts.mode || FILE_MODE, function _fileCreated(err, fd) {
        /* istanbu ignore else */
        if (err) return cb(err);

        if (opts.discardDescriptor) {
          return fs.close(fd, function _discardCallback(possibleErr) {
            // the chance of getting an error on close here is rather low and might occur in the most edgiest cases only
            return cb(possibleErr, name, undefined, _prepareTmpFileRemoveCallback(name, -1, opts, false));
          });
        } else {
          // detachDescriptor passes the descriptor whereas discardDescriptor closes it, either way, we no longer care
          // about the descriptor
          const discardOrDetachDescriptor = opts.discardDescriptor || opts.detachDescriptor;
          cb(null, name, fd, _prepareTmpFileRemoveCallback(name, discardOrDetachDescriptor ? -1 : fd, opts, false));
        }
      });
    }
  });
}

/**
 * Synchronous version of file.
 *
 * @param {Options} options
 * @returns {FileSyncObject} object consists of name, fd and removeCallback
 * @throws {Error} if cannot create a file
 */
function fileSync(options) {
  const args = _parseArguments(options),
    opts = args[0];

  const discardOrDetachDescriptor = opts.discardDescriptor || opts.detachDescriptor;
  const name = tmpNameSync(opts);
  let fd = fs.openSync(name, CREATE_FLAGS, opts.mode || FILE_MODE);
  /* istanbul ignore else */
  if (opts.discardDescriptor) {
    fs.closeSync(fd);
    fd = undefined;
  }

  return {
    name: name,
    fd: fd,
    removeCallback: _prepareTmpFileRemoveCallback(name, discardOrDetachDescriptor ? -1 : fd, opts, true)
  };
}

/**
 * Creates a temporary directory.
 *
 * @param {(Options|dirCallback)} options the options or the callback function
 * @param {?dirCallback} callback
 */
function dir(options, callback) {
  const args = _parseArguments(options, callback),
    opts = args[0],
    cb = args[1];

  // gets a temporary filename
  tmpName(opts, function _tmpNameCreated(err, name) {
    /* istanbul ignore else */
    if (err) return cb(err);

    // create the temporary directory with timeout support
    if (opts.timeout > 0) {
      withTimeout(
        (cb2) => fs.mkdir(name, { mode: opts.mode || DIR_MODE, recursive: true }, cb2),
        opts.timeout,
        'tmp.dir()'
      ).then(
        () => cb(null, name, _prepareTmpDirRemoveCallback(name, opts, false)),
        cb
      );
    } else {
      // create the temporary directory
      fs.mkdir(name, { mode: opts.mode || DIR_MODE, recursive: true }, function _dirCreated(err) {
        /* istanbul ignore else */
        if (err) return cb(err);

        cb(null, name, _prepareTmpDirRemoveCallback(name, opts, false));
      });
    }
  });
}

/**
 * Synchronous version of dir.
 *
 * @param {Options} options
 * @returns {DirSyncObject} object consists of name and removeCallback
 * @throws {Error} if the directory cannot be created
 */
function dirSync(options) {
  const args = _parseArguments(options),
    opts = args[0];

  const name = tmpNameSync(opts);

  // create the temporary directory
  fs.mkdirSync(name, { mode: opts.mode || DIR_MODE, recursive: true });

  return {
    name: name,
    removeCallback: _prepareTmpDirRemoveCallback(name, opts, true)
  };
}

/**
 * Parses the arguments.
 *
 * @param {(Options|null|undefined|callback)} options the options or null or undefined or callback
 * @param {?callback} callback the callback function
 * @returns {Array} parsed arguments
 * @private
 */
function _parseArguments(options, callback) {
  /* istanbul ignore else */
  if (typeof options === 'function') {
    return [{}, options];
  }

  /* istanbul ignore else */
  if (typeof options === 'undefined' || options === null) {
    return [{}, callback];
  }

  /* istanbul ignore else */
  if (typeof options === 'object') {
    return [options, callback];
  }

  throw new TypeError('You must pass options or callback to the function.');
}

// do not add any more modifications after this point to keep the file manageable
