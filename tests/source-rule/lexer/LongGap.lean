/- Fixture (never compiled): the raw scan reads a comment between `open` and a name only up to
255 characters, and a gap of at most 64 blank runs and comments, so these forms are the lexer's
alone. -/
open Foo /- xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx -/ Lean  -- REJECT
open Foo -- xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx -- REJECT
  Lean
open Foo /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ /-c-/ Lean  -- REJECT
