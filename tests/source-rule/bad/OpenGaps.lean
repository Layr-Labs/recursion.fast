-- `open` and `namespace` of Lean or Qq however the names are spread, quoted or commented, and
-- identifiers as Lean reads them (`Π` and `λ` are not identifier characters, `ᵢ` is)
open Nat -- REJECT
  Lean
open -- REJECT
  -- a comment
  Lean.Elab
open /- a comment -/ Lean.Meta  -- REJECT
open «in» /- c -/ Lean  -- REJECT
open Nat «hiding» Qq  -- REJECT
open «Lean»  -- REJECT
open xᵢ Lean  -- REJECT
namespace Lean.Elab.Mine  -- REJECT
namespace «Qq»  -- REJECT
open «_root_».Lean  -- REJECT
namespace «_root_».Lean.Mine  -- REJECT
def f := Πrun_meta  -- REJECT
def g := λrun_cmd  -- REJECT
open«Lean»  -- REJECT
namespace«Lean»  -- REJECT
