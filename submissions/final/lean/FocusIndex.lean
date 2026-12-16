import FocusBatch
import Std.Data.HashMap.Lemmas
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
abbrev Key := ℕ × ℕ × ℕ × ℕ
abbrev Index := Std.HashMap Key Entry
def indexKey (e : ByteArray × Digest) : Key :=
  let v := (project e).address
  (v.tree,v.depth,v.index,(asWord (masked (bits v.tree v.depth) e.2)).val)

def insertEntry (e : ByteArray × Digest) (m : Index) : Index :=
  if relevant e.1 then m.insert (indexKey e) (project e) else m

/-- Earlier log entries overwrite later ones. This gives the same tie-breaking
as find? even when several answers share a truncated digest. -/
def buildIndex (L : Log) : Index := L.foldr insertEntry {}

theorem index_lookup (L : Log) (t d j : ℕ) (key : HashBits.Word) :
    (buildIndex L)[(t,d,j,key.val)]? = lookupNode L t d j key := by
  induction L with
  | nil => simp [buildIndex,lookupNode]
  | cons e L ih =>
    have eq : indexKey e = (t,d,j,key.val) ↔
        (project e).address = ⟨t,d,j⟩ ∧ asWord (masked (bits t d) e.2) = key := by
      unfold indexKey
      cases h : (project e).address with
      | mk x y z =>
        simp only [Prod.mk.injEq,Address.mk.injEq,← Fin.ext_iff]
        grind
    rw [show buildIndex (e::L) = insertEntry e (buildIndex L) from rfl]
    unfold lookupNode at *
    rw [List.find?_cons]
    by_cases hr : relevant e.1
    · rw [insertEntry,ite_eq_left hr,Std.HashMap.getElem?_insert]
      by_cases ha : (project e).address = ⟨t,d,j⟩ <;> simp [beq_iff_eq,eq,hr,ha,ih] <;> split <;> simp_all
    · simp [insertEntry,hr,ih]

def indexedKey (m : Index) (t pos : ℕ) (root : Digest) : ℕ → Option HashBits.Word
  | 0 => some (asWord (masked (bits t 0) root))
  | n+1 => do
    let k ← indexedKey m t pos root n
    let e ← m[(t,n,pos >>> (26-t-n),k.val)]?
    return if pos.testBit (26-t-n-1) then e.right else e.left

def indexedRow (m : Index) (t pos : ℕ) (root : Digest) : Option (List UInt8) := do
  let k ← indexedKey m t pos root (26-t)
  let e ← m[(t,26-t,pos,k.val)]?
  return e.body.take 256

theorem indexed_key (L : Log) (t pos : ℕ) (root : Digest) (d : ℕ) :
    indexedKey (buildIndex L) t pos root d = keyAt L t pos root d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [indexedKey,keyAt,ih,index_lookup]

theorem indexed_row (L : Log) (t pos : ℕ) (root : Digest) :
    indexedRow (buildIndex L) t pos root = readRow L t pos root := by
  simp only [indexedRow,readRow,indexed_key,index_lookup]
#print axioms indexed_row
end Lvm6.FocusWire.Frozen
