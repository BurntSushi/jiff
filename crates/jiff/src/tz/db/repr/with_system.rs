use std::sync::OnceLock;

use crate::{
    tz::{db::Kind, system::Cache},
    util::sync::Arc,
};

/// Even an empty database can detect the system time zone, for example when
/// `TZ` contains a POSIX rule. Its shared state is initialized on the first
/// cached lookup or clone so `TimeZoneDatabase::none` can be `const`.
pub(crate) struct Repr(OnceLock<Arc<Shared>>);

impl Repr {
    pub(crate) const fn empty() -> Repr {
        Repr(OnceLock::new())
    }

    pub(crate) fn new(kind: Kind) -> Repr {
        Repr(OnceLock::from(Arc::new(Shared::new(kind))))
    }

    pub(crate) fn kind(&self) -> &Kind {
        static EMPTY: Kind = Kind::Empty;
        self.0.get().map_or(&EMPTY, |shared| &shared.kind)
    }

    pub(crate) fn system_cache(&self) -> &Cache {
        &self.shared().system_cache
    }

    pub(crate) fn reset_system_time_zone_cache(&self) {
        if let Some(shared) = self.0.get() {
            shared.system_cache.reset();
        }
    }

    fn shared(&self) -> &Arc<Shared> {
        self.0.get_or_init(|| Arc::new(Shared::new(Kind::Empty)))
    }
}

impl Clone for Repr {
    fn clone(&self) -> Repr {
        Repr(OnceLock::from(self.shared().clone()))
    }
}

struct Shared {
    kind: Kind,
    system_cache: Cache,
}

impl Shared {
    fn new(kind: Kind) -> Shared {
        Shared { kind, system_cache: Cache::new() }
    }
}
