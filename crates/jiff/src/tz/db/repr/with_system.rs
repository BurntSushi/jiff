use std::sync::OnceLock;

use crate::{tz::db::Kind, util::sync::Arc};

/// Keep the database kind in shared storage. An empty database initializes
/// its storage when cloned so `TimeZoneDatabase::none` can be `const`.
pub(crate) struct Repr(OnceLock<Arc<Kind>>);

impl Repr {
    pub(crate) const fn empty() -> Repr {
        Repr(OnceLock::new())
    }

    pub(crate) fn new(kind: Kind) -> Repr {
        Repr(OnceLock::from(Arc::new(kind)))
    }

    pub(crate) fn kind(&self) -> &Kind {
        static EMPTY: Kind = Kind::Empty;
        self.0.get().map_or(&EMPTY, |kind| &**kind)
    }

    fn shared(&self) -> &Arc<Kind> {
        self.0.get_or_init(|| Arc::new(Kind::Empty))
    }
}

impl Clone for Repr {
    fn clone(&self) -> Repr {
        Repr(OnceLock::from(self.shared().clone()))
    }
}
