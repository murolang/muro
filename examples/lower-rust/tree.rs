#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf(u32),
    Node(Box<Tree>, Box<Tree>),
}

pub fn mirror(t: Tree) -> Tree {
    match t {
        Tree::Leaf(v) => Tree::Leaf(v),
        Tree::Node(left, right) => Tree::Node(Box::new(mirror(*right)), Box::new(mirror(*left))),
    }
}

pub fn count_leaves(t: Tree) -> u32 {
    match t {
        Tree::Leaf(_) => 1,
        Tree::Node(left, right) => count_leaves(*left).wrapping_add(count_leaves(*right)),
    }
}

pub fn sum_leaves(t: Tree) -> u32 {
    match t {
        Tree::Leaf(v) => v,
        Tree::Node(left, right) => sum_leaves(*left).wrapping_add(sum_leaves(*right)),
    }
}
