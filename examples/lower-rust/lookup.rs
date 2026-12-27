#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    Empty,
    Found(u64),
    Denied(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lookup {
    Ok { value: u64, fresh: bool },
    Missing,
    Failed(u8),
}

pub fn resolve(primary: Entry, fallback: Entry) -> Lookup {
    match (primary, fallback) {
        (Entry::Found(v), _) => Lookup::Ok {
            value: v,
            fresh: true,
        },
        (Entry::Denied(code), _) => Lookup::Failed(code),
        (Entry::Empty, Entry::Found(v)) => Lookup::Ok {
            value: v,
            fresh: false,
        },
        (Entry::Empty, Entry::Denied(code)) => Lookup::Failed(code),
        (Entry::Empty, Entry::Empty) => Lookup::Missing,
    }
}

pub fn unwrap_or(res: Lookup, default: u64) -> u64 {
    match res {
        Lookup::Ok { value, .. } => value,
        Lookup::Missing | Lookup::Failed(_) => default,
    }
}

pub fn is_ok(res: Lookup) -> bool {
    match res {
        Lookup::Ok { .. } => true,
        Lookup::Missing => false,
        Lookup::Failed(_) => false,
    }
}

pub fn error_code(res: Lookup) -> Option<u8> {
    match res {
        Lookup::Failed(code) => Some(code),
        Lookup::Ok { .. } => None,
        Lookup::Missing => None,
    }
}
