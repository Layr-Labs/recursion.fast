import RecursionFast.Library.Oracle
import PackedBundle0059

set_option autoImplicit false

namespace RecursionFast.Multiproof

/-- A complete opening, with siblings in order from the leaf to its cap entry. -/
structure Opening where
  position : Nat
  row : ByteArray
  siblings : List Digest

structure Cursor where
  path : Opening
  current : Digest

private def digestBytes (d : Digest) : ByteArray := ⟨d.toArray⟩

private def zeroDigest : Digest := Vector.replicate 32 0

def branchInput (odd : Bool) (current sibling : Digest) : ByteArray :=
  Lvm.FS.pathQuery current sibling odd.toNat

def start (p : Opening) : OProg Cursor :=
  .query p.row fun a => .ret ⟨p, a⟩

def step (level : Nat) (p : Cursor) : OProg Cursor :=
  .query (branchInput (p.path.position.testBit level) p.current (p.path.siblings.getD level zeroDigest))
    fun a => .ret { p with current := a }

/-- Run one program per item, in its original order. -/
def mapO {α β : Type} (f : α → OProg β) : List α → OProg (List β)
  | [] => .ret []
  | x :: xs => (f x).bind fun y => (mapO f xs).bind fun zs => .ret (y :: zs)

def advance : Nat → Nat → Cursor → OProg Cursor
  | 0, _, q => .ret q
  | d+1, h, q => (step h q).bind (advance d (h+1))

def advanceRows : Nat → Nat → List Cursor → OProg (List Cursor)
  | 0, _, qs => .ret qs
  | d+1, h, qs => (mapO (step h) qs).bind (advanceRows d (h+1))

/-- All leaves are queried before any parents. Every round then queries one
parent per opening in the same order as that opening's position. -/
def levelMajor (depth : Nat) (ps : List Opening) : OProg (List Cursor) :=
  (mapO start ps).bind (advanceRows depth 0)

def rowMajor (depth : Nat) (ps : List Opening) : OProg (List Cursor) :=
  mapO (fun p => (start p).bind (advance depth 0)) ps

theorem runLog_bind {α β : Type} (p : OProg α) (f : α → OProg β) (L : Log) :
    (p.bind f).runLog L = (p.runLog L).bind fun a => (f a).runLog L := by
  induction p with
  | ret x => rfl
  | query q k ih =>
    simp only [OProg.bind, OProg.runLog]
    cases hc : L.find? (fun e => decide (e.1 = q)) with
    | none => rfl
    | some a => exact ih a.2

theorem mapO_runLog {α β : Type} (f : α → OProg β) (L : Log) (as : List α) :
    (mapO f as).runLog L = as.mapM (fun a => (f a).runLog L) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [mapO, runLog_bind, ih, List.mapM_cons, OProg.runLog]
    rfl

private theorem option_mapM_bind {α β γ : Type} (f : α → Option β) (g : β → Option γ) (as : List α) :
    (as.mapM f).bind (List.mapM g) = as.mapM (fun a => (f a).bind g) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, List.mapM_cons]
    cases hf : f a with
    | none => rfl
    | some b =>
      cases hx : as.mapM f with
      | none =>
        simp only [hx] at ih
        simp [← ih]
      | some bs =>
        simp only [hx] at ih
        simp [List.mapM_cons, ← ih]

theorem advanceRows_runLog (L : Log) (d h : Nat) (qs : List Cursor) :
    (advanceRows d h qs).runLog L = qs.mapM fun q => (advance d h q).runLog L := by
  induction d generalizing h qs with
  | zero =>
    change (pure qs : Option (List Cursor)) = qs.mapM (pure <| id ·)
    rw [List.mapM_pure, List.map_id]
  | succ d ih =>
    simp only [advanceRows, advance, runLog_bind, mapO_runLog, ih, option_mapM_bind]

/-- A successful level-major replay reads the same answers as the old
row-major program on any log, and reaches the same cap entries. -/
theorem levelMajor_runLog (L : Log) (d : Nat) (ps : List Opening) :
    (levelMajor d ps).runLog L = (rowMajor d ps).runLog L := by
  simp only [levelMajor, rowMajor, runLog_bind, mapO_runLog, advanceRows_runLog, option_mapM_bind]

theorem mapO_run_length {α β : Type} (f : α → OProg β) (H : ByteArray → Digest) (as : List α) :
    ((mapO f as).run H).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [mapO, OProg.run_bind, OProg.run, ih]

theorem mapO_queries_length {α β : Type} (f : α → OProg β) (H : ByteArray → Digest)
    (k : Nat) (h : ∀ x, ((f x).queries H).length = k) (as : List α) :
    ((mapO f as).queries H).length = as.length*k := by
  induction as with
  | nil => simp [mapO, OProg.queries]
  | cons a as ih =>
    simp only [mapO, OProg.queries_bind, List.length_append, h, ih, OProg.queries,
      List.length_nil, Nat.add_zero, List.length_cons, Nat.succ_mul]
    omega

theorem advanceRows_queries_length (H : ByteArray → Digest) (d h : Nat) (qs : List Cursor) :
    ((advanceRows d h qs).queries H).length = qs.length*d := by
  induction d generalizing h qs with
  | zero => simp [advanceRows, OProg.queries]
  | succ d ih =>
    simp only [advanceRows, OProg.queries_bind, List.length_append, ih, mapO_run_length,
      mapO_queries_length (step h) H 1 (fun _ => rfl), Nat.mul_succ]
    omega

theorem levelMajor_queries_length (H : ByteArray → Digest) (d : Nat) (ps : List Opening) :
    ((levelMajor d ps).queries H).length = ps.length*(d+1) := by
  simp only [levelMajor, OProg.queries_bind, List.length_append, advanceRows_queries_length,
    mapO_run_length, mapO_queries_length start H 1 (fun _ => rfl), Nat.mul_succ]
  omega

end RecursionFast.Multiproof
