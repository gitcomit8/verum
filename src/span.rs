use std::fmt;

/// Byte-offset span `[start, end)` in the source text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
	pub start: usize,
	pub end: usize,
}

impl Span {
	/// Creates a new span from byte offsets.
	pub fn new(start: usize, end: usize) -> Self {
		Self { start, end }
	}

	/// Merges two spans into a span covering both.
	pub fn merge(self, other: Self) -> Self {
		Self {
			start: self.start.min(other.start),
			end: self.end.max(other.end),
		}
	}
}

impl fmt::Display for Span {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "{}..{}", self.start, self.end)
	}
}
