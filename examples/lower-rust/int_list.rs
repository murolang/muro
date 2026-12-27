#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntList {
    Nil,
    Cons(u64, Box<IntList>),
}

pub fn len(xs: IntList) -> u64 {
    match xs {
        IntList::Nil => 0,
        IntList::Cons(_h, tail) => 1u64.wrapping_add(len(*tail)),
    }
}

pub fn sum(xs: IntList) -> u64 {
    match xs {
        IntList::Nil => 0,
        IntList::Cons(h, tail) => h.wrapping_add(sum(*tail)),
    }
}

pub fn append(xs: IntList, ys: IntList) -> IntList {
    match xs {
        IntList::Nil => ys,
        IntList::Cons(h, tail) => IntList::Cons(h, Box::new(append(*tail, ys))),
    }
}

pub fn contains(xs: IntList, target: u64) -> bool {
    match xs {
        IntList::Nil => false,
        IntList::Cons(h, tail) => {
            if h == target {
                true
            } else {
                contains(*tail, target)
            }
        }
    }
}
