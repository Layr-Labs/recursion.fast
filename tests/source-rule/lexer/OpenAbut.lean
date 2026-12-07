/- Fixture (never compiled): Lean ends a name at a `«` that does not follow a `.`, so a name may
abut the next one. The raw scan takes a name run up to a gap, and with no gap after `open` only
the root, so these forms are the lexer's alone. -/
open«Foo» Lean  -- REJECT
open Foo«Lean»  -- REJECT
open «Foo»«Lean»  -- REJECT
open«Foo»«Lean»  -- REJECT
open Foo «Bar»«Qq»  -- REJECT
