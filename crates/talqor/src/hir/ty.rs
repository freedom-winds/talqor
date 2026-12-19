//! Talqor structured static type system (shared across HIR / MIR / codegen).

use crate::runtime;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TyKind {
    Int64,
    Float64,
    Bool,
    String,
    None,
    Void,
    /// Dynamic / unparameterized runtime value (e.g. legacy `Dataset.list`, `Tuple`, `Dict` slot).
    Any,
    /// Erased heap object fallback when nominal class identity is dynamically unknown.
    Object,
    /// Statically known nominal `class` or `struct` type.
    Class(String),
    /// Statically known nominal closed tagged-union payload `enum` type.
    Enum(String),
    /// Parameterized homogeneous list `list[T]` (`List(Box::new(TyKind::Any))` for legacy `Dataset.list`).
    List(Box<TyKind>),
    /// Statically nullable wrapper `T?`.
    Nullable(Box<TyKind>),
    Tuple,
    Dict,
    Vector,
    Closure,
    /// Statically typed first-class function / closure `fn(T1, ...) -> R` (Milestone 4B).
    Func {
        params: Vec<TyKind>,
        ret: Box<TyKind>,
    },
    Iterator,
    Exception,
    Task,
    PyObject,
    Tensor,
}

impl TyKind {
    pub fn untyped_list() -> Self {
        TyKind::List(Box::new(TyKind::Any))
    }

    pub fn list_of(elem: TyKind) -> Self {
        TyKind::List(Box::new(elem))
    }

    pub fn nullable(inner: TyKind) -> Self {
        match inner {
            TyKind::Nullable(_) | TyKind::None | TyKind::Any => inner,
            other => TyKind::Nullable(Box::new(other)),
        }
    }

    pub fn is_numeric(&self) -> bool {
        matches!(self, TyKind::Int64 | TyKind::Float64)
    }

    pub fn is_int(&self) -> bool {
        matches!(self, TyKind::Int64)
    }

    pub fn is_float(&self) -> bool {
        matches!(self, TyKind::Float64)
    }

    pub fn is_list(&self) -> bool {
        matches!(self, TyKind::List(_))
    }

    pub fn list_elem(&self) -> Option<&TyKind> {
        match self {
            TyKind::List(elem) => Some(elem.as_ref()),
            _ => Option::None,
        }
    }

    pub fn is_class(&self) -> bool {
        matches!(self, TyKind::Class(_))
    }

    pub fn class_name(&self) -> Option<&str> {
        match self {
            TyKind::Class(name) => Some(name.as_str()),
            _ => Option::None,
        }
    }

    pub fn is_enum(&self) -> bool {
        matches!(self, TyKind::Enum(_))
    }

    pub fn enum_name(&self) -> Option<&str> {
        match self {
            TyKind::Enum(name) => Some(name.as_str()),
            _ => Option::None,
        }
    }

    pub fn is_object_like(&self) -> bool {
        matches!(self, TyKind::Object | TyKind::Class(_) | TyKind::Enum(_))
    }

    pub fn is_nullable(&self) -> bool {
        matches!(self, TyKind::Nullable(_) | TyKind::None)
    }

    pub fn non_null(&self) -> &TyKind {
        match self {
            TyKind::Nullable(inner) => inner.non_null(),
            other => other,
        }
    }

    pub fn is_pointer(&self) -> bool {
        match self {
            TyKind::String
            | TyKind::Object
            | TyKind::Class(_)
            | TyKind::Enum(_)
            | TyKind::List(_)
            | TyKind::Tuple
            | TyKind::Dict
            | TyKind::Vector
            | TyKind::Closure
            | TyKind::Func { .. }
            | TyKind::Iterator
            | TyKind::Exception
            | TyKind::Task
            | TyKind::PyObject
            | TyKind::Tensor => true,
            TyKind::Nullable(inner) => inner.is_pointer(),
            TyKind::Int64
            | TyKind::Float64
            | TyKind::Bool
            | TyKind::None
            | TyKind::Void
            | TyKind::Any => false,
        }
    }

    pub fn tag(&self) -> i64 {
        match self {
            TyKind::Int64 | TyKind::Any => runtime::TAG_INT,
            TyKind::Float64 => runtime::TAG_FLOAT,
            TyKind::Bool => runtime::TAG_BOOL,
            TyKind::String | TyKind::Exception => runtime::TAG_STRING,
            TyKind::None | TyKind::Void => runtime::TAG_NONE,
            TyKind::Object | TyKind::Class(_) | TyKind::Enum(_) => runtime::TAG_OBJECT,
            TyKind::List(_) => runtime::TAG_LIST,
            TyKind::Nullable(inner) => inner.tag(),
            TyKind::Tuple => runtime::TAG_TUPLE,
            TyKind::Dict => runtime::TAG_DICT,
            TyKind::Vector => runtime::TAG_VECTOR,
            TyKind::Closure | TyKind::Func { .. } => runtime::TAG_CLOSURE,
            TyKind::Iterator => runtime::TAG_ITERATOR,
            TyKind::Task => runtime::TAG_TASK,
            TyKind::PyObject => runtime::TAG_PYOBJECT,
            TyKind::Tensor => runtime::TAG_TENSOR,
        }
    }

    /// Returns true if `self` and `other` share an identical physical MIR/codegen runtime ABI
    /// representation (e.g. `list[int]` vs `list[any]`, `Class("Foo")` vs `Object`, or `Foo?` vs `Foo`).
    pub fn same_runtime_rep(&self, other: &Self) -> bool {
        if self == other {
            return true;
        }
        match (self, other) {
            (TyKind::List(_), TyKind::List(_)) => true,
            (
                TyKind::Closure | TyKind::Func { .. },
                TyKind::Closure | TyKind::Func { .. },
            ) => true,
            (
                TyKind::Object | TyKind::Class(_) | TyKind::Enum(_),
                TyKind::Object | TyKind::Class(_) | TyKind::Enum(_),
            ) => true,
            (TyKind::Nullable(inner), rhs) | (rhs, TyKind::Nullable(inner)) => {
                (inner.is_pointer() && inner.same_runtime_rep(rhs)) || *rhs == TyKind::None
            }
            (TyKind::Any, rhs) | (rhs, TyKind::Any) => {
                !rhs.is_float() && *rhs != TyKind::Void
            }
            _ => false,
        }
    }
}

impl fmt::Display for TyKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TyKind::Int64 => write!(f, "int"),
            TyKind::Float64 => write!(f, "float"),
            TyKind::Bool => write!(f, "bool"),
            TyKind::String => write!(f, "str"),
            TyKind::None => write!(f, "none"),
            TyKind::Void => write!(f, "void"),
            TyKind::Any => write!(f, "any"),
            TyKind::Object => write!(f, "object"),
            TyKind::Class(name) | TyKind::Enum(name) => write!(f, "{}", name),
            TyKind::List(elem) => {
                if **elem == TyKind::Any {
                    write!(f, "list")
                } else {
                    write!(f, "list[{}]", elem)
                }
            }
            TyKind::Nullable(inner) => {
                if matches!(inner.as_ref(), TyKind::Func { .. }) {
                    write!(f, "({})?", inner)
                } else {
                    write!(f, "{}?", inner)
                }
            }
            TyKind::Tuple => write!(f, "tuple"),
            TyKind::Dict => write!(f, "dict"),
            TyKind::Vector => write!(f, "vec"),
            TyKind::Closure => write!(f, "closure"),
            TyKind::Func { params, ret } => {
                write!(f, "fn(")?;
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", p)?;
                }
                write!(f, ")")?;
                if **ret != TyKind::Void {
                    write!(f, " -> {}", ret)?;
                }
                Ok(())
            }
            TyKind::Iterator => write!(f, "iterator"),
            TyKind::Exception => write!(f, "exception"),
            TyKind::Task => write!(f, "task"),
            TyKind::PyObject => write!(f, "pyobject"),
            TyKind::Tensor => write!(f, "tensor"),
        }
    }
}
