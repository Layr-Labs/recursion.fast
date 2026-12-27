import Std

/-! Compact nonce layout for the shared sumchecks. Each slot contains a
number of FE2 elements and the bit width of the subsequent nonce.
A zero width denotes a read without a nonce. -/
namespace SharedCodec

def slots : List (Nat × Nat) :=
  [(0,11)] ++ List.replicate 6 (0,6) ++
  List.replicate 15 (3,7) ++ List.replicate 5 (4,8) ++ [(3,0)] ++
  List.replicate 4 (4,8) ++ [(9,8),(0,7),(0,6)] ++
  List.replicate 15 (2,7) ++ List.replicate 6 (3,7) ++ [(1,0)] ++
  List.replicate 3 (3,7) ++ [(4,8)] ++
  List.replicate 15 (2,7) ++ List.replicate 9 (3,7) ++
  [(4,8),(1,7),(31,20)]

def widths := (slots.map Prod.snd).filter (· != 0)
def fields := (slots.map Prod.fst).sum

def pack : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | w :: ws, n :: ns =>
    if n < 2 ^ w then (pack ws ns).map fun rest => n + 2 ^ w * rest
    else none
  | _, _ => none

def unpack : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, n => n % 2 ^ w :: unpack ws (n / 2 ^ w)

theorem unpack_pack {ws ns : List Nat} {n : Nat} (h : pack ws ns = some n) :
    unpack ws n = ns ∧ n < 2 ^ ws.sum := by
  induction ws generalizing ns n with
  | nil =>
    cases ns <;> simp [pack] at h
    subst n
    decide
  | cons w ws ih =>
    cases ns with
    | nil => simp [pack] at h
    | cons a rest =>
      simp only [pack] at h
      split at h
      · rename_i ha
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨inv,lt⟩ := ih hb
        have hp : 0 < 2 ^ w := Nat.two_pow_pos _
        constructor
        · simp only [unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
            Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add, inv]
        · rw [List.sum_cons, Nat.pow_add]
          have h1 := Nat.mul_le_mul_left (2 ^ w) lt
          rw [Nat.mul_succ] at h1
          omega
      · contradiction

theorem pack_unpack {ws : List Nat} {n : Nat} (h : n < 2 ^ ws.sum) :
    pack ws (unpack ws n) = some n := by
  induction ws generalizing n with
  | nil =>
    simp at h
    simp [pack, unpack, show n = 0 by omega]
  | cons w ws ih =>
    have hp : 0 < 2 ^ w := Nat.two_pow_pos _
    rw [List.sum_cons, Nat.pow_add, Nat.mul_comm] at h
    have q := ih ((Nat.div_lt_iff_lt_mul hp).2 h)
    simp only [unpack, pack, ite_eq_left (Nat.mod_lt n hp), q, Option.map_some, Nat.mod_add_div]

def nonceBytes := List.replicate 78 8
def encode (ns : List Nat) := (pack widths ns).map (unpack nonceBytes)
def decode (bs : List Nat) := (pack nonceBytes bs).map (unpack widths)

theorem measures : fields = 248 ∧ widths.length = 86 ∧ widths.sum = 624 ∧
    nonceBytes.sum = widths.sum ∧ 8 + 816 + 16 * fields + (78 - 6) = 4864 := by
  decide +kernel

theorem decode_encode {ns bs : List Nat} (h : encode ns = some bs) : decode bs = some ns := by
  obtain ⟨n,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨inv,lt⟩ := unpack_pack hp
  rw [← measures.2.2.2.1] at lt
  simp [decode, pack_unpack lt, inv]

theorem encode_decode {ns bs : List Nat} (h : decode bs = some ns) : encode ns = some bs := by
  obtain ⟨n,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨inv,lt⟩ := unpack_pack hp
  rw [measures.2.2.2.1] at lt
  simp [encode, pack_unpack lt, inv]

theorem budget (other : Nat) (h : other ≤ 21024) :
    4864 + 13264 + other ≤ 39152 ∧ 4864 + 13264 + other < 39160 := by omega
end SharedCodec
