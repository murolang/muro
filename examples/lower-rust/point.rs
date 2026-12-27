#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point {
    pub x: i64,
    pub y: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span(pub u64, pub u64);

pub const ORIGIN_X: i64 = 0;

pub fn get_x(p: Point) -> i64 {
    p.x
}

pub fn get_y(p: Point) -> i64 {
    p.y
}

pub fn set_x(p: Point, x: i64) -> Point {
    Point { x, y: p.y }
}

pub fn set_y(p: Point, y: i64) -> Point {
    Point { y, ..p }
}

pub fn translate(p: Point, dx: i64, dy: i64) -> Point {
    Point {
        x: p.x.wrapping_add(dx),
        y: p.y.wrapping_add(dy),
    }
}

pub fn swap_coords(p: Point) -> (i64, i64) {
    let Point { x, y } = p;
    (y, x)
}

pub fn span_width(s: Span) -> u64 {
    if s.1 >= s.0 {
        s.1.wrapping_sub(s.0)
    } else {
        0
    }
}

pub fn add_wrap_u64(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

pub fn neg_wrap_i64(x: i64) -> i64 {
    x.wrapping_neg()
}

pub fn add_checked_u64(a: u64, b: u64) -> Option<u64> {
    a.checked_add(b)
}

pub fn safe_div_i64(a: i64, b: i64) -> Option<i64> {
    a.checked_div(b)
}

pub fn tag_code(code: u8) -> u8 {
    match code {
        0 => 10,
        1 => 20,
        _ => code.wrapping_add(1),
    }
}
