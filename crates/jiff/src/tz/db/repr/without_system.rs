use crate::{tz::db::Kind, util::sync::Arc};

/// Only file backed databases need shared state. The other variants can be
/// constructed in a const, including the default database without `std`.
#[derive(Clone)]
pub(crate) enum Repr {
    Empty,
    Bundled,
    Arc(Arc<Kind>),
}

impl Repr {
    pub(crate) const fn empty() -> Repr {
        Repr::Empty
    }

    pub(crate) const fn bundled() -> Repr {
        Repr::Bundled
    }

    pub(crate) fn new(kind: Kind) -> Repr {
        match kind {
            Kind::Empty => Repr::empty(),
            Kind::Bundled => Repr::bundled(),
            _ => Repr::Arc(Arc::new(kind)),
        }
    }

    pub(crate) fn kind(&self) -> &Kind {
        static EMPTY: Kind = Kind::Empty;
        static BUNDLED: Kind = Kind::Bundled;
        match *self {
            Repr::Empty => &EMPTY,
            Repr::Bundled => &BUNDLED,
            Repr::Arc(ref kind) => kind,
        }
    }
}
