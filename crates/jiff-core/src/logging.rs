// Some feature combinations result in some of these macros never being used.
// Which is fine. Just squash the warnings.
#![allow(dead_code, unused_macros)]

macro_rules! log {
    ($level:ident, $($tt:tt)*) => {
        #[cfg(feature = "logging")]
        {
            #[cfg(feature = "std")]
            {
                $crate::logging::deferred::emit(
                    log::Level::$level,
                    module_path!(),
                    file!(),
                    line!(),
                    format_args!($($tt)*),
                );
            }
            #[cfg(not(feature = "std"))]
            {
                log::log!(log::Level::$level, $($tt)*);
            }
        }
    }
}

macro_rules! error {
    ($($tt:tt)*) => { log!(Error, $($tt)*) }
}

macro_rules! warn {
    ($($tt:tt)*) => { log!(Warn, $($tt)*) }
}

macro_rules! info {
    ($($tt:tt)*) => { log!(Info, $($tt)*) }
}

macro_rules! debug {
    ($($tt:tt)*) => { log!(Debug, $($tt)*) }
}

macro_rules! trace {
    ($($tt:tt)*) => { log!(Trace, $($tt)*) }
}

/// Deferred emission of log messages.
///
/// Jiff logs while it holds locks and while it lazily initializes global
/// state. A logger is arbitrary code and may call back into Jiff (for
/// example, to stamp a line with the local time). If we called the logger
/// right there, it would re-enter the very state we're in the middle of
/// changing, and either deadlock or recurse without end.
///
/// So instead, messages are formatted eagerly and pushed on to a thread
/// local buffer. They are only handed to the logger once the outermost
/// `Scope` on this thread ends, at which point this thread holds no Jiff
/// lock. Messages emitted while the logger is running (because the logger
/// called back into Jiff) land in the same buffer and are picked up by the
/// same loop.
///
/// That loop is bounded. A logger could call something in Jiff that logs
/// every single time (for example, a time zone lookup by name at the trace
/// level), in which case every message handed to the logger produces more
/// messages and the loop would never end. So only messages produced by the
/// logger's first round of calls are logged. Anything those in turn produce
/// is dropped. One round is enough for the common case of a logger finding
/// the system time zone for the first time, since after that it's cached.
///
/// This is public (but hidden) only so that `jiff` can share the buffer with
/// this crate. It is not part of this crate's API.
#[cfg(all(feature = "std", feature = "logging"))]
pub mod deferred {
    use std::{
        cell::{Cell, RefCell},
        string::{String, ToString},
        vec::Vec,
    };

    struct Entry {
        level: log::Level,
        module: &'static str,
        file: &'static str,
        line: u32,
        msg: String,
    }

    std::thread_local! {
        /// The number of `Scope` values alive on this thread.
        static DEPTH: Cell<usize> = const { Cell::new(0) };
        /// Messages waiting for the outermost `Scope` to end.
        static BUF: RefCell<Vec<Entry>> = const { RefCell::new(Vec::new()) };
    }

    /// A region in which log messages are buffered instead of being handed
    /// to the logger.
    ///
    /// Callers must create this before acquiring a lock (or starting a lazy
    /// initialization) so that it is dropped after the lock is released.
    #[derive(Debug)]
    pub struct Scope(());

    impl Scope {
        pub fn enter() -> Scope {
            let _ = DEPTH.try_with(|d| d.set(d.get() + 1));
            Scope(())
        }
    }

    impl Drop for Scope {
        fn drop(&mut self) {
            /// Ends the outermost scope, even if the logger panics.
            struct Exit;

            impl Drop for Exit {
                fn drop(&mut self) {
                    let _ = DEPTH.try_with(|d| d.set(0));
                }
            }

            let Ok(depth) = DEPTH.try_with(|d| d.get()) else { return };
            if depth > 1 {
                let _ = DEPTH.try_with(|d| d.set(depth - 1));
                return;
            }
            // We are the outermost scope. We remain "in" it while calling
            // the logger, so that anything Jiff emits from within the logger
            // is buffered and then handled by this loop instead of starting
            // a loop of its own.
            let _exit = Exit;
            // The first round is whatever was buffered inside this scope.
            // The second round is whatever the logger made Jiff emit while
            // handling the first. Anything after that is dropped.
            for round in 0..=2 {
                let Ok(entries) =
                    BUF.try_with(|b| core::mem::take(&mut *b.borrow_mut()))
                else {
                    break;
                };
                if entries.is_empty() || round == 2 {
                    break;
                }
                for e in entries {
                    log::logger().log(
                        &log::Record::builder()
                            .args(format_args!("{}", e.msg))
                            .level(e.level)
                            .target(e.module)
                            .module_path_static(Some(e.module))
                            .file_static(Some(e.file))
                            .line(Some(e.line))
                            .build(),
                    );
                }
            }
        }
    }

    /// Buffers a log message, and hands it to the logger if this isn't
    /// inside of a `Scope`.
    pub fn emit(
        level: log::Level,
        module: &'static str,
        file: &'static str,
        line: u32,
        args: core::fmt::Arguments<'_>,
    ) {
        if level > log::STATIC_MAX_LEVEL || level > log::max_level() {
            return;
        }
        let _scope = Scope::enter();
        let entry = Entry { level, module, file, line, msg: args.to_string() };
        let _ = BUF.try_with(|b| b.borrow_mut().push(entry));
    }
}

/// A copy of std's `dbg!` macro that doesn't do pretty printing.
///
/// This is nice because we usually want more compact output in this crate.
/// Also, because we don't import std's prelude, we have to use `std::dbg!`.
/// This macro definition makes it available as `dbg!`.
#[cfg(feature = "std")]
macro_rules! dbg {
    () => {
        std::eprintln!(
            "[{}:{}:{}]",
            $crate::file!(),
            $crate::line!(),
            $crate::column!(),
        )
    };
    ($val:expr $(,)?) => {
        match $val {
            tmp => {
                std::eprintln!(
                    "[{}:{}:{}] {} = {:?}",
                    std::file!(),
                    std::line!(),
                    std::column!(),
                    std::stringify!($val),
                    &tmp,
                );
                tmp
            }
        }
    };
    ($($val:expr),+ $(,)?) => {
        ($(dbg!($val)),+,)
    };
}
