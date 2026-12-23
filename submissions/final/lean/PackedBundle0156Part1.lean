import PackedBundle0125
import PackedBundle0149
import LvmXChainL
import PackedBundle0095
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

section ScopeLvm6XChain
-- lvm6 X2 (part 2): the Fiat–Shamir chain of FORMAT6 v2.3 replayed by season 1's scan (`chainIR`). New;
-- the table, the seed block and the instance follow season 1's `LvmXSComputes`/`LvmXSNodeSem` (`tabEntS`,
-- `sdL`, `tabW_chTabS`, `chainLS_spec`), with V1's schedule walk in place of season 1's.




/-!
# The chain replay at a shape

* **`msgsAux`**: the chain's messages after the seed, one `(π offset, |buf|)` per draw, walking V1's items
  (`FORMAT6.md` §4: scalars, words, caps and nonces are absorbed; openings are not). **`msgsAux_lens`**: the
  query lengths `32 + |buf|` are V1's `fsLensAux`, so the walk is V1's.
* **`msgs6`**: the seed's message first. The seed is taken in form (a) of finding F-X3 (`a₀ ‖ HDR`, the header
  being `π[0, hdrLen)`): FORMAT6 v2.3's `a₀ ‖ c ‖ HDR` is not one slice of the tape (`c` is tape words 0–3,
  `|π|` word 4, `π` from word 5), so season 1's scan cannot match it.
* **`fsQ6`** (the target of position `p`), **`tab6`**, **`sd6`** (`H[0] := q₀`'s word), **`chain6`**.
* **`tabW6`**, **`chain6_sem`**: under the static facts `ChainOK6` (decided at `P18`, `chainOK6_P18` (in `Lvm6P18Park` since INT11)) the scan's
  answers are the first-match chain's. **`cost_chain6`**: the exact cost.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-! ## The messages -/

/-- **The chain's messages** of a schedule from π offset `o`, the buffer holding `b` bytes (it is `π[o − b, o)`):
one `(offset, length)` per draw. -/
def msgsAux (L : List V.Lev) : List V.Item → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .E k :: r, o, b => msgsAux L r (o + 16 * k) (b + 16 * k)
  | .K k :: r, o, b => msgsAux L r (o + 8 * k) (b + 8 * k)
  | .cap i :: r, o, b => msgsAux L r (o + 32 * 2 ^ (L.getD i default).lv) (b + 32 * 2 ^ (L.getD i default).lv)
  | .G _ :: r, o, b => (o - b, b + 8) :: msgsAux L r (o + 8) 0
  | .D 0 :: r, o, b => msgsAux L r o b
  | .D (k + 1) :: r, o, b => (o - b, b) :: List.replicate k (o, 0) ++ msgsAux L r o 0
  | .B :: r, o, b => (o - b, b) :: msgsAux L r o 0
  | .pos i _ :: r, o, b =>
    (o - b, b + 8) :: List.replicate ((L.getD i default).draws - 1) (o + 8, 0) ++ msgsAux L r (o + 8) 0
  | .open i :: r, o, b =>
    msgsAux L r (o + (L.getD i default).t * ((L.getD i default).lb + 32 * (L.getD i default).path)) b

/-- **The walk is V1's**: the query lengths `32 + |buf|` of the messages are `fsLensAux`. -/
theorem msgsAux_lens (L : List V.Lev) :
    ∀ (s : List V.Item) (o b : ℕ), (msgsAux L s o b).map (fun m => 32 + m.2) = V.fsLensAux L s b
  | [], _, _ => rfl
  | .E k :: r, o, b => by rw [msgsAux, V.fsLensAux, msgsAux_lens L r]
  | .K k :: r, o, b => by rw [msgsAux, V.fsLensAux, msgsAux_lens L r]
  | .cap i :: r, o, b => by rw [msgsAux, V.fsLensAux, msgsAux_lens L r]
  | .G _ :: r, o, b => by
    rw [msgsAux, V.fsLensAux, List.map_cons, msgsAux_lens L r, Nat.add_assoc]
  | .D 0 :: r, o, b => by rw [msgsAux, V.fsLensAux, msgsAux_lens L r]
  | .D (k + 1) :: r, o, b => by
    rw [msgsAux, V.fsLensAux, List.map_append, List.map_cons, List.map_replicate, msgsAux_lens L r]; rfl
  | .B :: r, o, b => by rw [msgsAux, V.fsLensAux, List.map_cons, msgsAux_lens L r]
  | .pos i _ :: r, o, b => by
    rw [msgsAux, V.fsLensAux, List.map_append, List.map_cons, List.map_replicate, msgsAux_lens L r]; rfl
  | .open i :: r, o, b => by rw [msgsAux, V.fsLensAux, msgsAux_lens L r]

/-- **Openings never split a buffer**: at every `open` the buffer is empty, so each message is one slice
`π[o − b, o)` of the proof (what `msgsAux` assumes; the bridge to the scheme's `trun` uses it). -/
def contigAux : List V.Item → ℕ → Bool
  | [], _ => true
  | .E k :: r, b => contigAux r (b + 16 * k)
  | .K k :: r, b => contigAux r (b + 8 * k)
  | .cap _ :: r, b => contigAux r (b + 1)
  | .G _ :: r, _ => contigAux r 0
  | .D 0 :: r, b => contigAux r b
  | .D (_ + 1) :: r, _ => contigAux r 0
  | .B :: r, _ => contigAux r 0
  | .pos _ _ :: r, _ => contigAux r 0
  | .open _ :: r, b => b == 0 && contigAux r b

/-- **The seed's message**, form (a) of F-X3: the header `π[0, hdrLen)`. -/
def seedMsg6 (sh : Shape) : ℕ × ℕ := (0, hdrLen sh)

/-- **The chain's messages** at a shape: the seed, then the schedule's draws. -/
def msgs6 (sh : Shape) : List (ℕ × ℕ) := seedMsg6 sh :: msgsAux sh.levs (sched6 sh) (hdrLen sh) 0

/-- The message of chain position `p ≥ 1`. -/
def msg6 (sh : Shape) (p : ℕ) : ℕ × ℕ := (msgs6 sh).getD (p - 1) (0, 0)

/-- The scan's targets `0 … nCh6 − 1`: `q₀` and one per message. -/
def nCh6 (sh : Shape) : ℕ := (msgs6 sh).length + 1

/-- **The query of chain position `p`**, the previous answer being `a`. -/
def fsQ6 (sh : Shape) (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msg6 sh p).1 ((msg6 sh p).1 + (msg6 sh p).2)

/-- A message is lane-aligned, inside π and its query within `queryCap`. -/
def msgOk6 (sh : Shape) (m : ℕ × ℕ) : Bool :=
  m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ piLenOf sh && 32 + m.2 ≤ queryCap

/-- **The static facts of the chain** at a shape. -/
structure ChainOK6 (sh : Shape) : Prop where
  msgs : (msgs6 sh).all (msgOk6 sh) = true
  nCh : nCh6 sh < 2 ^ 11
  pz : piLenOf sh < 2 ^ 32

/-! ## The table and the seed block -/

/-- One table entry: `tl`, the tape word of the message, two unused words (`q₀`: `tl = 7`). -/
def tabEnt6 (sh : Shape) (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msg6 sh p).2), toWord (5 + (msg6 sh p).1 / 8), 0, 0]

/-- **The table**: entries `0 … nCh6`. -/
def tab6 (sh : Shape) : List Word := (List.range (nCh6 sh + 1)).flatMap (tabEnt6 sh)

/-- `q₀`'s packed word (FORMAT6 §3: `"lvm6/1"`, 0). -/
def q06W : Word := toWord (ofLE V.q06)

/-- **The seed block**: `H[0] := q₀`'s word. -/
def sd6 : XIR := .seq (.blk [.const rAd4 (toWord hB), .const rKd q06W]) (.store rAd4 rKd)

/-- **The chain program** at a shape, with log-count tape position `pL`. -/
def chain6At (sh : Shape) (pL : ℕ) : XIR := chainIR pL (nCh6 sh) (tab6 sh) sd6

/-- **The chain program** at a shape. -/
def chain6 (sh : Shape) : XIR := chain6At sh (posL (piLenOf sh))

theorem q06W_eq : (packBytes (Lvm.FS.toQ V.q06).data.toList).getD 0 0 = q06W := by decide

theorem wf_sd6 : WF sd6 := by
  refine ⟨fun p hp => ?_, show rAd4 ≠ cTmp by decide⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl <;> simp only [Prim.dst, rAd4, rKd] <;> omega

theorem nw_sd6 (r : ℕ) (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) : ¬ Writes sd6 r := by
  rintro (⟨p, hp, he⟩ | he)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h1 he.symm
    · exact h2 he.symm
  · exact h3 he

theorem seedOK_sd6 (I : Array Word) : SeedOK sd6 I (Lvm.FS.toQ V.q06) := by
  refine ⟨wf_sd6, nw_sd6 _ (by decide) (by decide) (by decide), fun s hM hsz => ?_⟩
  rw [show sd6 = .seq (.blk [.const rAd4 (toWord hB), .const rKd q06W]) (.store rAd4 rKd) from rfl,
    semXIR_seq]
  have hs := hM.1
  simp only [regs] at hs
  have hM1 : Inv (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M := inv_sem I wf_sd6.1 hM
  have a1 : rd (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M rAd4 = toWord hB := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [size_set, rAd4]; omega)]
  have k1 : rd (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M rKd = q06W := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rKd]; omega)]
  have f1 : ∀ i, i ≠ rAd4 → i ≠ rKd →
      rd (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M i = rd s.M i :=
    fun i h1 h2 => rd_runPrims_of_not_writes (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · exact Ne.symm h1
      · exact Ne.symm h2) _
  have z1 := size_sem I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s
  generalize semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s = s1 at hM1 a1 k1 f1 z1
  have hB' : hB < s1.M.size := by rw [z1]; simp only [hB_eq, chEnd] at hsz ⊢; omega
  have st : ∀ i, i ≠ cTmp → rd (storeM s1.M rAd4 rKd) i = if i = hB then rd s1.M rKd else rd s1.M i :=
    fun i hi => rd_storeM hM1 a1 (by simp only [hB_eq, regs]; omega) (by simp only [hB_eq]; omega)
      hB' (by decide) (by decide) hi
  have e8 : semXIR I (.store rAd4 rKd) s1 = ⟨storeM s1.M rAd4 rKd, s1.o⟩ := rfl
  rw [e8]
  refine ⟨?_, ?_, fun y hy hy' => ?_⟩
  · rw [st _ (by simp only [hB_eq, cTmp]; omega), if_pos rfl, k1, q06W_eq]
  · rw [st _ (by decide), if_neg (by simp only [hB_eq, rCn5]; omega), f1 _ (by decide) (by decide)]
  · simp only [regs] at hy
    rw [st _ (by simp only [cTmp]; omega), if_neg (by omega),
      f1 _ (by simp only [rAd4]; omega) (by simp only [rKd]; omega)]

/-! ## The table realises the targets -/

theorem tabEnt6_length (sh : Shape) (p : ℕ) : (tabEnt6 sh p).length = 4 := by unfold tabEnt6; split <;> rfl

theorem tab6_length (sh : Shape) : (tab6 sh).length = 4 * (nCh6 sh + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap (tabEnt6 sh)).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [tabEnt6_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tab6_getD (sh : Shape) {p k : ℕ} (hp : p ≤ nCh6 sh) (hk : k < 4) :
    (tab6 sh).getD (4 * p + k) 0 = (tabEnt6 sh p).getD k 0 :=
  getD_flatMap4 (tabEnt6 sh) (tabEnt6_length sh) _ p k (by omega) hk

theorem msg6_ok (sh : Shape) (hok : ChainOK6 sh) {p : ℕ} (hp0 : 0 < p) (hpN : p < nCh6 sh) :
    (msg6 sh p).1 % 8 = 0 ∧ (msg6 sh p).2 % 8 = 0 ∧ (msg6 sh p).1 + (msg6 sh p).2 ≤ piLenOf sh ∧
      32 + (msg6 sh p).2 ≤ queryCap := by
  have hl : p - 1 < (msgs6 sh).length := by simp only [nCh6] at hpN; omega
  have h := List.all_eq_true.mp hok.msgs _ (List.getElem_mem hl)
  rw [msg6, List.getD_eq_getElem _ _ hl]
  simp only [msgOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msg6_cap (sh : Shape) (hok : ChainOK6 sh) (p : ℕ) : 32 + (msg6 sh p).2 ≤ queryCap := by
  rw [msg6]
  by_cases h : p - 1 < (msgs6 sh).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.msgs _ (List.getElem_mem h)
    simp only [msgOk6, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQ6_data (sh : Shape) {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQ6 sh π p d).data.toList =
      d.toList ++ (π.extract (msg6 sh p).1 ((msg6 sh p).1 + (msg6 sh p).2)).data.toList := by
  rw [fsQ6, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

/-- Every query after `q₀` carries its state. -/
theorem stateIn_fsQ6 (sh : Shape) (hok : ChainOK6 sh) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQ6 sh π p d) = some d := by
  have hc := msg6_cap sh hok p
  have hd := fsQ6_data sh (π := π) p hp0 d
  have hz : (fsQ6 sh π p d).size = 32 + (π.extract (msg6 sh p).1 ((msg6 sh p).1 + (msg6 sh p).2)).size := by
    rw [fsQ6, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msg6 sh p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQ6 sh π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

/-- **The table realises the chain's targets** on every proof of at least the shape's size. -/
theorem tabW6_le (sh : Shape) (hok : ChainOK6 sh) (c : Digest) (π : Proof) (L : Log) (hs : piLenOf sh ≤ π.size) :
    TabW (extractorInput c π L).toArray (fsQ6 sh π) (nCh6 sh) (tab6 sh) := by
  have hpz := hok.pz
  refine ⟨tab6_length sh, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tab6_getD sh hpN (by norm_num), tabEnt6, if_neg (by omega)]
    show (toWord (5 + (msg6 sh p).1 / 8)).toNat < 2 ^ 62
    have : (msg6 sh p).1 ≤ piLenOf sh := by
      by_cases hp : p < nCh6 sh
      · have := (msg6_ok sh hok hp0 hp).2.2.1; omega
      · have hp' : p - 1 = (msgs6 sh).length := by simp only [nCh6] at hp hpN; omega
        rw [msg6, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    generalize msg6 sh p = m at this
    rw [toNat_toWord (by omega)]; omega
  · obtain ⟨ho, hl, hol, hq⟩ := msg6_ok sh hok hp0 hpN'
    have e0 := tab6_getD sh hpN (k := 0) (by norm_num)
    have e1 := tab6_getD sh hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEnt6, if_neg (by omega)]
    have hz : (fsQ6 sh π p d).size = 32 + (msg6 sh p).2 := by
      rw [fsQ6, if_neg (by omega), ByteArray.size_append, extract_size π (by omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQ6_data sh p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD
      ((toWord (5 + (msg6 sh p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · generalize msg6 sh p = m at ho hl hol hj ⊢
      obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at hj
      rw [toNat_toWord (by omega), getD_toArray,
        show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
        tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0,
        extract_words π (by omega) (by omega)]

/-- **The table realises the chain's targets** on every proof of the shape's size. -/
theorem tabW6 (sh : Shape) (hok : ChainOK6 sh) (c : Digest) (π : Proof) (L : Log) (hs : π.size = piLenOf sh) :
    TabW (extractorInput c π L).toArray (fsQ6 sh π) (nCh6 sh) (tab6 sh) :=
  tabW6_le sh hok c π L hs.ge

/-- **`fsQ6` on a prefix proof** agrees with `fsQ6` on the full proof at every valid chain position. -/
theorem fsQ6_extract_eq (sh : Shape) (hok : ChainOK6 sh) {π : Proof} (hs : piLenOf sh ≤ π.size)
    {p : ℕ} (hp : p < nCh6 sh) (a : Digest) :
    fsQ6 sh π p a = fsQ6 sh (π.extract 0 (piLenOf sh)) p a := by
  by_cases hp0 : p = 0
  · subst hp0; simp [fsQ6]
  · have hm := (msg6_ok sh hok (Nat.pos_of_ne_zero hp0) hp).2.2.1
    simp only [fsQ6, if_neg hp0]
    refine congrArg (digestBytes a ++ ·) ?_
    apply ByteArray.ext
    apply Array.ext
    · simp only [ByteArray.data_extract, Array.size_extract]
      change min ((msg6 sh p).1 + (msg6 sh p).2) π.size - (msg6 sh p).1 =
        min ((msg6 sh p).1 + (msg6 sh p).2) (min (piLenOf sh) π.size - 0) - (msg6 sh p).1
      omega
    · intro i hi1 hi2
      simp only [ByteArray.data_extract, Array.getElem_extract, Nat.zero_add]

/-! ## The scan at a shape -/

/-- **`chain6At_sem`**: on a proof of size `pz ≥ piLenOf sh` and a log with no state hit, the scan's answers at
`ansB + 4p` are the first-match chain's; the heap outside `[chB, chEnd)` is kept. -/
theorem chain6At_sem (sh : Shape) (hok : ChainOK6 sh) {pz : ℕ} (hle : piLenOf sh ≤ pz)
    (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) (s : St) (hM : Inv s.M)
    (hsz : chEnd ≤ s.M.size) :
    (∀ p < nCh6 sh, ∀ a, fmAns (fsQ6 sh π) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chain6At sh (posL pz)) s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chain6At sh (posL pz)) s).M y = rd s.M y) := by
  have hT : ∀ p d, 0 < p → stateIn (fsQ6 sh π p d) = some d := fun p d hp0 => stateIn_fsQ6 sh hok π hp0 d
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := posL pz) c π L (hs_posL hs) hq ht (N := nCh6 sh)
    hok.nCh (tabW6_le sh hok c π L (hs ▸ hle)) (seedOK_sd6 _) (st₀ := zeroDL)
    (by rw [fsQ6, if_pos rfl]; rfl) s hM hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nCh6 sh) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nCh6 sh) (st₀ := zeroDL) (L := L) (T := fsQ6 sh π) hT hS).1
  have hpl : p < (scanC (fsQ6 sh π) (nCh6 sh) zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQ6 sh π) (nCh6 sh) zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [chain6At, hans p hpl m hm, hg]

/-- **`chain6_sem`**: on a proof of the shape's size and a log with no state hit, the scan's answers at
`ansB + 4p` are the first-match chain's; the heap outside `[chB, chEnd)` is kept. -/
theorem chain6_sem (sh : Shape) (hok : ChainOK6 sh) (c : Digest) (π : Proof) (L : Log)
    (hs : π.size = piLenOf sh) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    (∀ p < nCh6 sh, ∀ a, fmAns (fsQ6 sh π) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chain6 sh) s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chain6 sh) s).M y = rd s.M y) :=
  chain6At_sem sh hok le_rfl c π L hs hq ht hS s hM hsz

theorem cost_sd6 (t : ℕ) : cost sd6 t = 8 := rfl

theorem cost_chain6At (sh : Shape) (pL t : ℕ) :
    cost (chain6At sh pL) t = 34 + 36 * (nCh6 sh + 1) + cost sd6 t + t / 5 * 24 + t * 168 := by
  rw [chain6At, cost_chainIR, tab6_length]; ring

/-- **The chain's exact cost.** -/
theorem cost_chain6 (sh : Shape) (t : ℕ) :
    cost (chain6 sh) t = 34 + 36 * (nCh6 sh + 1) + cost sd6 t + t / 5 * 24 + t * 168 :=
  cost_chain6At sh (posL (piLenOf sh)) t

/-! ## `P18` -/

/-! ## `P17` (PORT17 X1; over L1's schedule memo) -/

/-- **The chain's static facts at `P17`.** -/
theorem chainOK6_P17 : ChainOK6 P17 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold msgs6 msgOk6; rw [piLen_P17, sched6_P17_eq]; decide +kernel
  · unfold nCh6 msgs6; rw [sched6_P17_eq]; decide +kernel
  · rw [piLen_P17]; decide

/-- The chain has 1043 targets at `P17`. -/
theorem nCh6_P17 : nCh6 P17 = 1043 := by
  unfold nCh6 msgs6; rw [sched6_P17_eq]; decide +kernel

theorem contig6_P17 : contigAux (sched6 P17) 0 = true := by rw [sched6_P17_eq]; decide +kernel

end Lvm6.X

end ScopeLvm6XChain

section ScopeLvm6FSGroup
-- lvm6 F1: the v6 group rule (`FORMAT6.md` v2 §4; `MB-decision.md` §6 `e2SampleN`, written once):
-- one nonce, a ground draw with its proof of work, further draws; its doom rule and its escape.





/-!
# Ground groups `G(g), D(k)`

In the verifier language (season 1's `VerifierProgram`, where a sample is a 24-byte challenge `c : E`
whose lanes 0–1 are the `E2` value and whose lane 2 is the proof-of-work lane):

* **`grp6 g k`**: the nonce (one read, absorbed last), the ground draw `c₀` with `require (powOK g c₀)`,
  then `k` further draws `c₁ … c_k` (empty buffer); it returns the `k + 1` values `e2OfE cᵢ`.
* **`grpEsc g k P`**: the joint probability, over the `k + 1` uniform draws, that the ground draw's
  proof of work passes and `P` holds of the values. Only the ground draw carries the work, so a group
  of `k + 1` draws costs one nonce and is priced once (`MB-decision.md` §7 risk 2).
* **`doomGrp6`**: the doom rule of a group, from `Doomed C A` to `Doomed C (A' ys)`: if every candidate
  not alive becomes alive with joint probability `≤ e`, the group's escape is `≤ L₀·e`; lead `0` (the
  nonce is a move), the boundary after the nonce at `L₀·e + T ≤ εmax`. It is `Spec.ofNoMove` on the
  draws (no prover move inside a group) after `doomRead`.
* **`grpEsc_sz`** (via `avgN_eq_sum`, `grpEsc_eq_card`, `card_grp_le`): Schwartz–Zippel with
  grinding: a nonzero polynomial in the `k + 1` values of total
  degree `≤ d` vanishes with joint probability `≤ errG g d = 2^-g · d / 2^128`.
* **`doomSep6`**: a bind draw `B` (v2.2) keeps doom at escape `0`.
* **`grp6_eq`**: `grp6 g k` is `e2Sample g` followed by `k` draws (WP K1's `gPoint` body).
* **`errG_le_εI`**: a group PARAM admits (`8c ≤ 7·2^g`) has `errG g c ≤ εI = 7·2^-131`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V
open scoped ENNReal NNReal

/-! ## The programs -/

section Prog

variable {α : Type}

/-- `n` draws, passed to `f` in order. -/
def drawN : ℕ → (List E → VerifierProgram α) → VerifierProgram α
  | 0, f => f []
  | n + 1, f => .sample fun c ↦ drawN n fun cs ↦ f (c :: cs)

end Prog

/-- **The draws of a group**: the ground draw and its proof of work, then `k` further draws. -/
def draws6 (g k : ℕ) : VerifierProgram (List E2) :=
  .sample fun c ↦ if powOK g c then drawN k (fun cs ↦ .ret (e2OfE c :: cs.map e2OfE)) else .fail

/-- **A ground group** `G(g), D(k)`: the nonce, then the draws. -/
def grp6 (g k : ℕ) : VerifierProgram (List E2) := VerifierProgram.readScalar >>= fun _ ↦ draws6 g k

/-! ## The same group in `e2Sample` form (WP K1's `gPoint` shape) -/

/-- `n` further draws, one at a time (the shape of WP K1's `dDraws`). -/
def drawsE2 : ℕ → VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 => (VerifierProgram.sampleChallenge >>= fun c ↦ pure (e2OfE c)) >>= fun x ↦
      drawsE2 n >>= fun xs ↦ pure (x :: xs)

theorem bind_assoc6 {α β γ : Type} (m : VerifierProgram α) (f : α → VerifierProgram β)
    (h : β → VerifierProgram γ) : (m.bind f).bind h = m.bind fun a ↦ (f a).bind h := by
  induction m with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit ht w k ih => exact congrArg (VerifierProgram.commit ht w) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

theorem drawN_eq {β : Type} (f : List E2 → VerifierProgram β) :
    ∀ k, drawN k (fun cs ↦ f (cs.map e2OfE)) = (drawsE2 k).bind f
  | 0 => rfl
  | k + 1 => by
    show VerifierProgram.sample _ = VerifierProgram.sample _
    congr 1; funext c
    show drawN k (fun cs ↦ f ((c :: cs).map e2OfE)) =
      ((drawsE2 k).bind fun xs ↦ VerifierProgram.ret (e2OfE c :: xs)).bind f
    rw [bind_assoc6]
    exact drawN_eq (fun xs ↦ f (e2OfE c :: xs)) k

/-- **`grp6` is the group in `e2Sample` form**: the nonce, the ground draw with its proof of work
(`e2Sample g`), then `k` further draws. WP K1's `gPoint g k` has this body, so its specification is
`doomGrp6` through this equation. -/
theorem grp6_eq (g k : ℕ) :
    grp6 g k = e2Sample g >>= fun c ↦ drawsE2 k >>= fun cs ↦ pure (c :: cs) := by
  show VerifierProgram.read _ = VerifierProgram.read _
  congr 1; funext x
  show VerifierProgram.sample _ = VerifierProgram.sample _
  congr 1; funext c
  show _ = ((if powOK g c then VerifierProgram.ret () else VerifierProgram.fail).bind
      fun _ ↦ VerifierProgram.ret (e2OfE c)).bind fun c' ↦
        (drawsE2 k).bind fun cs ↦ VerifierProgram.ret (c' :: cs)
  by_cases hp : powOK g c
  · simp only [hp, ↓reduceIte]
    exact drawN_eq (fun cs ↦ VerifierProgram.ret (e2OfE c :: cs)) k
  · simp only [hp, ↓reduceIte]
    rfl

/-! ## No proof of work, no move inside a group -/

namespace VerifierProgram

variable {α : Type}

/-- A program of draws, rejections and returns only. -/
def NoMove : LeanVM.Protocol.Compile.VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .sample k => ∀ c, NoMove (k c)
  | _ => False

theorem NoMove.after {p q : LeanVM.Protocol.Compile.VerifierProgram α} (hp : NoMove p) {l : List Ev}
    (h : p.after l = some q) : NoMove q := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [LeanVM.Protocol.Compile.VerifierProgram.after,
      reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim

theorem NoMove.not_isMove {p : LeanVM.Protocol.Compile.VerifierProgram α} (hp : NoMove p) :
    ¬ p.IsMove := by
  cases p <;> simp_all [NoMove, LeanVM.Protocol.Compile.VerifierProgram.IsMove]

end VerifierProgram

open VerifierProgram in
theorem noMove_drawN {α : Type} {f : List E → LeanVM.Protocol.Compile.VerifierProgram α}
    (hf : ∀ cs, NoMove (f cs)) : ∀ n, NoMove (drawN n f)
  | 0 => hf []
  | n + 1 => fun c ↦ noMove_drawN (fun cs ↦ hf (c :: cs)) n

open VerifierProgram in
theorem noMove_draws6 (g k : ℕ) : NoMove (draws6 g k) := fun c ↦ by
  by_cases h : powOK g c
  · simp only [h, ite_true]; exact noMove_drawN (f := fun cs ↦ .ret (e2OfE c :: cs.map e2OfE))
      (fun _ ↦ trivial) k
  · simp only [h, ite_false]; trivial

theorem noGrind_drawN {α : Type} {f : List E → LeanVM.Protocol.Compile.VerifierProgram α}
    (hf : ∀ cs, (f cs).NoGrind) : ∀ n, (drawN n f).NoGrind
  | 0 => hf []
  | n + 1 => fun c ↦ noGrind_drawN (fun cs ↦ hf (c :: cs)) n

/-- **A group asks no proof of work** in the language's sense (`grind`): its work is the nonce and the
`require` on the ground draw, so the compiler's `grindBits` stay `0`. -/
theorem grp6_noGrind (g k : ℕ) : (grp6 g k).NoGrind :=
  LeanVM.Protocol.Compile.VerifierProgram.NoGrind.bind (fun _ ↦ trivial) fun _ c ↦ by
    by_cases h : powOK g c
    · simp only [h, ite_true]; exact noGrind_drawN (f := fun cs ↦ .ret (e2OfE c :: cs.map e2OfE))
        (fun _ ↦ trivial) k
    · simp only [h, ite_false]; trivial

/-! ## Averages over several draws -/

/-- The average over `n` uniform draws. -/
noncomputable def avgN : ℕ → (List E → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | n + 1, f => avgE fun c ↦ avgN n fun cs ↦ f (c :: cs)

/-- **The escape of a group** for the event `P` on its values: the ground draw's proof of work passes
and `P` holds, jointly over the `k + 1` draws. -/
noncomputable def grpEsc (g k : ℕ) (P : List E2 → Prop) : ℝ≥0∞ :=
  avgE fun c ↦ if powOK g c then avgN k (fun cs ↦ indE (P (e2OfE c :: cs.map e2OfE))) else 0

theorem avgN_mono {n : ℕ} {f f' : List E → ℝ≥0∞} (h : ∀ cs, cs.length = n → f cs ≤ f' cs) :
    avgN n f ≤ avgN n f' := by
  induction n generalizing f f' with
  | zero => exact h [] rfl
  | succ n ih =>
    exact avgE_mono fun c ↦ ih fun cs hcs ↦ h (c :: cs) (by simp [hcs])

theorem avgE_finsetSum {ι : Type} (s : Finset ι) (f : ι → E → ℝ≥0∞) :
    avgE (fun c ↦ ∑ i ∈ s, f i c) = ∑ i ∈ s, avgE (f i) := by
  simp only [avgE]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem avgN_finsetSum {ι : Type} (s : Finset ι) :
    ∀ (n : ℕ) (f : ι → List E → ℝ≥0∞), avgN n (fun cs ↦ ∑ i ∈ s, f i cs) = ∑ i ∈ s, avgN n (f i)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [avgN]
    rw [← avgE_finsetSum]
    congr 1; funext c
    exact avgN_finsetSum s n (fun i cs ↦ f i (c :: cs))

/-! ## The escape of the draws -/

section Esc

variable {α : Type}

theorem retExp_drawN (G : α → List Ev → ℝ≥0∞) (h₀ : List Ev) :
    ∀ (n : ℕ) (f : List E → LeanVM.Protocol.Compile.VerifierProgram α) (l : List Ev),
      LeanVM.Protocol.Compile.VerifierProgram.retExp G h₀ l (drawN n f) =
        avgN n (fun cs ↦ LeanVM.Protocol.Compile.VerifierProgram.retExp G h₀
          (l ++ cs.map Ev.sample) (f cs))
  | 0, f, l => by simp [drawN, avgN]
  | n + 1, f, l => by
    simp only [drawN, avgN, LeanVM.Protocol.Compile.VerifierProgram.retExp, avgE]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [retExp_drawN G h₀ n]
    congr 1; funext cs
    simp [List.append_assoc]

theorem commits_map_sample (cs : List E) : commits (cs.map Ev.sample) = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [commits] using ih

end Esc

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- The escape of the draws from `Doomed C A`: `L₀` times the per-candidate joint escape. -/
theorem escRet_draws6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g k : ℕ} (A : β → Prop)
    (A' : List E2 → β → Prop) (e : ℝ≥0∞) (hesc : ∀ q, ¬ A q → grpEsc g k (fun ys ↦ A' ys q) ≤ e)
    (h₀ : List Ev) (hd : Doomed C A h₀) :
    LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) h₀ [] (draws6 g k) ≤ L₀ * e := by
  have hfin : (C h₀).Finite := Set.toFinite _
  set S := hfin.toFinset
  have hS : (S.card : ℝ≥0∞) ≤ L₀ := by
    have := hcard h₀
    rw [Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  -- pointwise: a return outside the postcondition makes some candidate alive
  have hpt : ∀ (c : E) (cs : List E), cs.length = k →
      (if (e2OfE c :: cs.map e2OfE).length = k + 1 ∧
          Doomed C (A' (e2OfE c :: cs.map e2OfE)) (h₀ ++ ([] ++ [Ev.sample c] ++ cs.map Ev.sample))
        then (0 : ℝ≥0∞) else 1) ≤ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q) := by
    intro c cs hcs
    split_ifs with hp
    · exact zero_le
    · have hl : (e2OfE c :: cs.map e2OfE).length = k + 1 := by simp [hcs]
      have hcm : commits ([] ++ [Ev.sample c] ++ cs.map Ev.sample) = [] := by
        simpa [commits] using commits_map_sample cs
      rw [Doomed.append hst hcm] at hp
      have : ¬ Doomed C (A' (e2OfE c :: cs.map e2OfE)) h₀ := fun h ↦ hp ⟨hl, h⟩
      simp only [Doomed, not_forall, not_not] at this
      obtain ⟨q, hq, ha⟩ := this
      have hqS : q ∈ S := hfin.mem_toFinset.mpr hq
      calc (1 : ℝ≥0∞) = indE (A' (e2OfE c :: cs.map e2OfE) q) := by simp [indE, ha]
        _ ≤ _ := Finset.single_le_sum (f := fun q ↦ indE (A' (e2OfE c :: cs.map e2OfE) q))
            (fun _ _ ↦ zero_le) hqS
  -- the escape as an average over the draws
  have hstep : LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) h₀ [] (draws6 g k) ≤
      avgE fun c ↦ if powOK g c then
        avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0 := by
    simp only [LeanVM.Protocol.Compile.VerifierProgram.escRet, draws6,
      LeanVM.Protocol.Compile.VerifierProgram.retExp, avgE]
    gcongr with c
    split_ifs with hw
    · rw [retExp_drawN]
      refine avgN_mono fun cs hcs ↦ ?_
      simp only [LeanVM.Protocol.Compile.VerifierProgram.retExp]
      convert hpt c cs hcs
    · simp [LeanVM.Protocol.Compile.VerifierProgram.retExp]
  refine hstep.trans ?_
  have hsum : (avgE fun c ↦ if powOK g c then
      avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
      ∑ q ∈ S, grpEsc g k (fun ys ↦ A' ys q) := by
    have hfun : (fun c ↦ if powOK g c then
        avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
        fun c ↦ ∑ q ∈ S, (if powOK g c then
          avgN k (fun cs ↦ indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) := by
      funext c; split_ifs <;> simp [avgN_finsetSum]
    rw [hfun, avgE_finsetSum]
    rfl
  rw [hsum]
  calc ∑ q ∈ S, grpEsc g k (fun ys ↦ A' ys q) ≤ ∑ _q ∈ S, e :=
        Finset.sum_le_sum fun q hq ↦ hesc q (hd q (hfin.mem_toFinset.mp hq))
    _ = S.card * e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * e := by gcongr

/-- The draws' specification (`Spec.ofNoMove`). -/
noncomputable def doomDraws6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g k : ℕ}
    (A : β → Prop) (A' : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → grpEsc g k (fun ys ↦ A' ys q) ≤ e) (hε : εmax < 1)
    (he : (L₀ : ℝ≥0∞) * e + T ≤ εmax) :
    Spec (draws6 g k) (Doomed C A) (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) εmax
      (L₀ * e + T) T :=
  Spec.ofNoMove (fun _ ha ↦ VerifierProgram.NoMove.not_isMove
      (VerifierProgram.NoMove.after (noMove_draws6 g k) ha))
    ((le_self_add.trans he).trans_lt hε)
    (fun h₀ hd ↦ escRet_draws6 hst hcard A A' e hesc h₀ hd)

/-- **The doom rule of a ground group** `G(g), D(k)`: from doom of `A` to doom of `A' ys` at the
group's values `ys`, when each candidate not alive becomes alive with joint probability `≤ e`
(`grpEsc`). Lead `0` (the nonce is a move); the group is `L₀ · e + T ≤ εmax`. -/
noncomputable def doomGrp6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g k : ℕ}
    (A : β → Prop) (A' : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → grpEsc g k (fun ys ↦ A' ys q) ≤ e) (hε : εmax < 1)
    (he : (L₀ : ℝ≥0∞) * e + T ≤ εmax) :
    Spec (grp6 g k) (Doomed C A) (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) εmax 0 T :=
  (doomRead hst A he).bind' fun _ ↦ doomDraws6 hst hcard A A' e hesc hε he

/-- **A bind draw** `B` (`FORMAT6.md` v2.2 §4: one draw, value and PoW lane discarded; season 1's
`e2Sep`) keeps doom with escape `0`: the lead is the follower's. -/
noncomputable def doomSep6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (A : β → Prop) :
    Spec e2Sep (Doomed C A) (fun _ h ↦ Doomed C A h) εmax T T :=
  ((doomSample (εmax := εmax) (T := T) hst hcard A (fun _ ↦ A) 0
      (fun q hq ↦ by simp [indE, hq, avgE])).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by simp) le_rfl).bind' fun _ ↦ Spec.ret (Post := fun _ h ↦ Doomed C A h) ()

end Doom

/-! ## Schwartz–Zippel with grinding -/

section SZ

open LeanVM.Protocol Finset

theorem card_K6 : Fintype.card K = 2 ^ 64 := by
  rw [Fintype.card_congr BF64.equivFin, Fintype.card_fin]

theorem avgN_eq_sum : ∀ (n : ℕ) (f : List E → ℝ≥0∞),
    avgN n f = (∑ v : Fin n → E, f (List.ofFn v)) * ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹
  | 0, f => by simp [avgN]
  | n + 1, f => by
    have ih : ∀ c : E, avgN n (fun cs ↦ f (c :: cs)) =
        (∑ v : Fin n → E, f (c :: List.ofFn v)) * ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹ :=
      fun c ↦ avgN_eq_sum n _
    simp only [avgN, avgE, ih]
    rw [← Finset.sum_mul, ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ E).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_succ', ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring

open Classical in
theorem grpEsc_eq_card (g k : ℕ) (P : List E2 → Prop) :
    grpEsc g k P = ((univ.filter fun w : Fin (k + 1) → E ↦
      powOK g (w 0) ∧ P (List.ofFn fun i ↦ e2OfE (w i))).card : ℝ≥0∞) *
      ((Fintype.card E : ℝ≥0∞) ^ (k + 1))⁻¹ := by
  rw [Finset.card_filter, Nat.cast_sum, ← (Fin.consEquiv fun _ : Fin (k + 1) ↦ E).sum_comp,
    Fintype.sum_prod_type, pow_succ', ENNReal.mul_inv
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) (Or.inl (ENNReal.natCast_ne_top _)),
    grpEsc, avgE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [avgN_eq_sum, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, List.ofFn_succ,
    Fin.cons_succ, List.map_ofFn, Function.comp_def]
  split_ifs with hw
  · simp only [hw, true_and, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hP : P (e2OfE c :: List.ofFn fun i ↦ e2OfE (v i)) <;> simp [indE, hP]
  · simp [hw]

/-- The draws of a group as their `E2` values and their PoW lanes. -/
def splitEquiv (k : ℕ) : (Fin (k + 1) → E) ≃ (Fin (k + 1) → E2) × (Fin (k + 1) → K) :=
  (Equiv.arrowCongr (Equiv.refl _) eSplit).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ ↦ E2) (fun _ ↦ K))

theorem splitEquiv_symm_fst (k : ℕ) (y : Fin (k + 1) → E2) (z : Fin (k + 1) → K) (i : Fin (k + 1)) :
    e2OfE ((splitEquiv k).symm (y, z) i) = y i :=
  congrArg Prod.fst (eSplit.apply_symm_apply (y i, z i))

theorem splitEquiv_symm_snd (k : ℕ) (y : Fin (k + 1) → E2) (z : Fin (k + 1) → K) (i : Fin (k + 1)) :
    ((splitEquiv k).symm (y, z) i).limb 2 = z i :=
  congrArg Prod.snd (eSplit.apply_symm_apply (y i, z i))

open Classical in
theorem card_grp_le {g k d : ℕ} (hg : g ≤ 64) {p : MvPolynomial (Fin (k + 1)) E2} (hp : p ≠ 0)
    (hd : p.totalDegree ≤ d) :
    (univ.filter fun w : Fin (k + 1) → E ↦
      powOK g (w 0) ∧ MvPolynomial.eval (fun i ↦ e2OfE (w i)) p = 0).card ≤
      d * 2 ^ (64 - g + 192 * k) := by
  have hmap : (univ.filter fun w : Fin (k + 1) → E ↦
      powOK g (w 0) ∧ MvPolynomial.eval (fun i ↦ e2OfE (w i)) p = 0).map (splitEquiv k).toEmbedding =
      (univ.filter fun y : Fin (k + 1) → E2 ↦ MvPolynomial.eval y p = 0) ×ˢ
        (univ.filter fun z : Fin (k + 1) → K ↦ kToNat (z 0) < 2 ^ (64 - g)) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, powOK_iff_lane2 hg, splitEquiv_symm_fst, splitEquiv_symm_snd]
    tauto
  have hB : (univ.filter fun z : Fin (k + 1) → K ↦ kToNat (z 0) < 2 ^ (64 - g)).card =
      2 ^ (64 - g) * 2 ^ (64 * k) := by
    have hm : (univ.filter fun z : Fin (k + 1) → K ↦ kToNat (z 0) < 2 ^ (64 - g)).map
        (Fin.consEquiv fun _ ↦ K).symm.toEmbedding =
        (univ.filter fun a : K ↦ kToNat a < 2 ^ (64 - g)) ×ˢ (univ : Finset (Fin k → K)) := by
      ext ⟨a, t⟩
      simp [Finset.mem_map_equiv, Fin.consEquiv]
    rw [← Finset.card_map (Fin.consEquiv fun _ ↦ K).symm.toEmbedding, hm, Finset.card_product, card_kToNat_lt (by omega), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, card_K6, ← pow_mul]
  have hA : ((univ.filter fun y : Fin (k + 1) → E2 ↦ MvPolynomial.eval y p = 0).card : ℚ≥0) ≤
      d * 2 ^ (128 * k) := by
    have h := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset E2)
    rw [Fintype.piFinset_univ, card_univ, card_E2, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have hpos : (0 : ℚ≥0) < 2 ^ 128 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc _ ≤ (p.totalDegree : ℚ≥0) * (2 ^ 128) ^ (k + 1) := h
      _ ≤ d * 2 ^ (128 * k) * 2 ^ 128 := by
        rw [pow_succ, pow_mul, ← mul_assoc]; gcongr
  have hA' : (univ.filter fun y : Fin (k + 1) → E2 ↦ MvPolynomial.eval y p = 0).card ≤
      d * 2 ^ (128 * k) := by exact_mod_cast hA
  rw [← Finset.card_map (splitEquiv k).toEmbedding, hmap, Finset.card_product, hB]
  calc _ ≤ d * 2 ^ (128 * k) * (2 ^ (64 - g) * 2 ^ (64 * k)) := Nat.mul_le_mul_right _ hA'
    _ = d * 2 ^ (64 - g + 192 * k) := by
      rw [mul_assoc, ← pow_add, ← pow_add]; congr 2; omega

/-- **Schwartz–Zippel with grinding over a group** (`MB-decision.md` §6 `szN_escape_grind`): a
nonzero polynomial in the group's `k + 1` values of total degree `≤ d` vanishes, with the ground
draw's proof of work passing, with joint probability `≤ errG g d = 2^-g · d / 2^128`. -/
theorem grpEsc_sz {g k d : ℕ} (hg : g ≤ 64) {p : MvPolynomial (Fin (k + 1)) E2} (hp : p ≠ 0)
    (hd : p.totalDegree ≤ d) :
    grpEsc g k (fun ys ↦ MvPolynomial.eval (fun i : Fin (k + 1) ↦ ys.getD i 0) p = 0) ≤ errG g d := by
  classical
  rw [grpEsc_eq_card]
  have hev : ∀ w : Fin (k + 1) → E,
      MvPolynomial.eval (fun i : Fin (k + 1) ↦ (List.ofFn fun j ↦ e2OfE (w j)).getD i 0) p =
        MvPolynomial.eval (fun i ↦ e2OfE (w i)) p := by
    intro w
    refine congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun i ↦ ?_)
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  simp only [hev]
  have hc := card_grp_le hg hp hd
  have hE : (Fintype.card E : ℝ≥0∞) ^ (k + 1) = 2 ^ g * 2 ^ 128 * 2 ^ (64 - g + 192 * k) := by
    rw [card_E, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [hE, ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_inv (by simp) (by simp)]
  have h2 : ((2 : ℝ≥0∞) ^ (64 - g + 192 * k)) * (2 ^ (64 - g + 192 * k))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (by simp)
  calc _ ≤ ((d * 2 ^ (64 - g + 192 * k) : ℕ) : ℝ≥0∞) *
        ((2 ^ g)⁻¹ * (2 ^ 128)⁻¹ * (2 ^ (64 - g + 192 * k))⁻¹) := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ g * (d * ((2 : ℝ≥0∞) ^ 128)⁻¹) *
        ((2 : ℝ≥0∞) ^ (64 - g + 192 * k) * (2 ^ (64 - g + 192 * k))⁻¹) := by
      push_cast; rw [ENNReal.inv_pow]; ring
    _ = errG g d := by rw [h2, mul_one, errG]

end SZ

/-! ## The ledger's unit -/

/-- **An admitted group is within `εI`**: `32c ≤ 25·2^g` gives `errG g c ≤ 25·2^-133`. -/
theorem errG_le_εI {c g : ℕ} (h : Params.admits c g = true) :
    errG g c ≤ ((25 * (2 : ℝ≥0)⁻¹ ^ 133 : ℝ≥0) : ℝ≥0∞) := by
  have h1 := Params.group_le_εI h
  have e : errG g c = (((c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) : ℝ≥0) : ℝ≥0∞) := by
    rw [errG, ENNReal.inv_pow]
    push_cast
    rw [pow_add]
    ring
  rw [e]
  exact_mod_cast h1

end Lvm6

end ScopeLvm6FSGroup

section ScopeLvmE2VZero
-- New for lvm2 S1 (E2-F, E2F-V): the multilinear zero test at `E2` (`LvmKeccakCandidate`'s `foldT`/`ZeroOn`
-- and `LvmKeccakCallerRing`'s `zeroSpec`), generic in the field where the algebra allows, its coordinates
-- ground challenges (`coordG`) at `errG g 1` each.



/-!
# The zero test at `E2`

* `foldTF δ acc v`: the table `δ` with its first `|acc|` coordinates bound to `acc` (`foldT`);
  `ZeroOnF δ acc n`: its extension on `n` bits is zero part-way (`ZeroOn`); `foldTF_snoc`,
  `zeroOnF_nil`, `zeroOnF_full` (any field `F`);
* `zeroOnF_affine`: a part-way extension that is not zero gives a nonzero affine polynomial vanishing
  at every coordinate that makes the next one zero (any field `F`);
* `zeroOnG_escape`: at `E2`, an accepted ground challenge makes it zero with probability `≤ errG g 1`;
* **`zeroSpecE2`** (the twin of `zeroSpec`): `m + 1 ≤ n` ground coordinates (`e2Samples g (m + 1)`),
  from doom of `ZeroOnF δ [] n ∧ R` to doom of `ZeroOnF δ pt n ∧ R`; lead `0`, each group
  `L₀ · errG g 1 + T ≤ εmax`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial Finset
open scoped ENNReal

section Field

variable {F : Type} [Field F]

/-- The table `δ` with its first `|acc|` coordinates bound to `acc`, at the remaining index `v`. -/
def foldTF (δ : ℕ → F) (acc : List F) (v : ℕ) : F :=
  ∑ w ∈ range (2 ^ acc.length), eqAtF acc w * δ (w + 2 ^ acc.length * v)

/-- The multilinear extension of `δ` on `n` bits, its first coordinates bound to `acc`, is
identically zero. -/
def ZeroOnF (δ : ℕ → F) (acc : List F) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldTF δ acc v = 0

theorem foldTF_nil (δ : ℕ → F) (v : ℕ) : foldTF δ [] v = δ v := by simp [foldTF]

theorem foldTF_snoc (δ : ℕ → F) (acc : List F) (c : F) (v : ℕ) :
    foldTF δ (acc ++ [c]) v = (1 + c) * foldTF δ acc (2 * v) + c * foldTF δ acc (2 * v + 1) := by
  unfold foldTF
  rw [List.length_append, List.length_singleton, pow_succ, sum_range_mulW (2 ^ acc.length) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.mul_sum,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [show w + 2 ^ acc.length * 0 + 2 ^ acc.length * 2 * v = w + 2 ^ acc.length * (2 * v) by ring,
      Nat.mul_zero, Nat.add_zero, eqAtF_append, Nat.div_eq_of_lt hw', eqAtF_succ, eqAtF_nil]
    norm_num
    ring
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    have hd : (w + 2 ^ acc.length * 1) / 2 ^ acc.length = 1 := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw', zero_add]
    rw [show w + 2 ^ acc.length * 1 + 2 ^ acc.length * 2 * v =
      w + 2 ^ acc.length * (2 * v + 1) by ring, eqAtF_append, hd,
      eqAtF_mod acc (w + 2 ^ acc.length * 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw',
      eqAtF_succ, eqAtF_nil]
    norm_num
    ring

theorem zeroOnF_nil (δ : ℕ → F) (n : ℕ) : ZeroOnF δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOnF, foldTF_nil]

theorem zeroOnF_full (δ : ℕ → F) {acc : List F} {n : ℕ} (h : acc.length = n) :
    ZeroOnF δ acc n ↔ ∑ w ∈ range (2 ^ n), eqAtF acc w * δ w = 0 := by
  rw [ZeroOnF, h, Nat.sub_self]
  simp [foldTF, h]

/-- **A nonzero part-way extension**: a nonzero polynomial of degree `≤ 1` vanishes at every
coordinate `c` that makes the next part-way extension zero. -/
theorem zeroOnF_affine (δ : ℕ → F) {n : ℕ} {acc : List F} (hacc : acc.length < n)
    (hne : ¬ ZeroOnF δ acc n) :
    ∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ 1 ∧ ∀ c, ZeroOnF δ (acc ++ [c]) n → p.eval c = 0 := by
  obtain ⟨v, hv, hfv⟩ : ∃ v < 2 ^ (n - acc.length), foldTF δ acc v ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - n F acc hacc v; omega)
  have hv2 : v / 2 < 2 ^ (n - (acc.length + 1)) := by
    rw [hm, pow_succ] at hv; (clear * - v n F acc hv; omega)
  set a0 := foldTF δ acc (2 * (v / 2))
  set a1 := foldTF δ acc (2 * (v / 2) + 1)
  have hpair : ¬ (a0 = 0 ∧ a1 = 0) := by
    rintro ⟨h0, h1⟩
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv0
    · exact hfv (by rw [show v = 2 * (v / 2) by (clear * - v F n acc hv0; omega)]; exact h0)
    · exact hfv (by rw [show v = 2 * (v / 2) + 1 by (clear * - v F n acc hv0; omega)]; exact h1)
  refine ⟨C a0 + C (a0 + a1) * X, ?_, ?_, fun c hc ↦ ?_⟩
  · intro he
    refine hpair ⟨?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    · have h0 : a0 = 0 := by have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
      have := congrArg (AddMonoidAlgebra.coeff · 1) he
      simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false,
        coeff_zero] at this
      rw [h0] at this
      simpa using this
  · exact natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (by norm_num))
      ((natDegree_C_mul_le _ _).trans (by simp))
  · have := hc (v / 2) (by rw [List.length_append, List.length_singleton]; exact hv2)
    rw [foldTF_snoc] at this
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [← this]
    ring

end Field

/-! ## At `E2` -/

/-- **The zero test's escape at `E2`**: an accepted ground challenge makes a nonzero part-way
extension zero with probability `≤ errG g 1`. -/
theorem zeroOnG_escape {g : ℕ} (hg : g ≤ 64) (δ : ℕ → E2) {n : ℕ} {acc : List E2}
    (hacc : acc.length < n) (hne : ¬ ZeroOnF δ acc n) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroOnF δ (acc ++ [e2OfE c]) n)) ≤ errG g 1 := by
  obtain ⟨p, hp0, hp1, hp⟩ := zeroOnF_affine δ hacc hne
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hp0 (q := 0) hp1 (by simp))
  rw [eval_zero]
  exact hp _ hc.2

/-- The zero test's alive predicate: at most `n` coordinates, the part-way extension zero, and `R`. -/
def ZeroAliveF {β : Type} (δ : β → ℕ → E2) (R : β → Prop) (n : ℕ) (acc : List E2) (q : β) : Prop :=
  acc.length ≤ n ∧ ZeroOnF (δ q) acc n ∧ R q

/-- **A zero-test coordinate's escape at `E2`**, carrying `R`. -/
theorem zeroAliveG_escape {g : ℕ} (hg : g ≤ 64) {β : Type} (δ : β → ℕ → E2) (R : β → Prop)
    (n : ℕ) (acc : List E2) (q : β) (hq : ¬ ZeroAliveF δ R n acc q) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroAliveF δ R n (acc ++ [e2OfE c]) q)) ≤ errG g 1 := by
  by_cases hl : acc.length < n
  · by_cases hR : R q
    · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1⟩).trans
        (zeroOnG_escape hg (δ q) hl fun hz ↦ hq ⟨hl.le, hz, hR⟩)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    have := h.2.1
    rw [List.length_append, List.length_singleton] at this
    (clear * - g n acc hl this; omega)

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **`m + 1 ≤ n` zero-test coordinates at `E2`** (the twin of `zeroSpec`), carrying `R`: from doom of
`ZeroOnF δ [] n ∧ R` to doom of `ZeroOnF δ pt n ∧ R` at the `m + 1` ground challenges `pt`. Lead `0`
(every challenge follows its nonce); each group `L₀ · errG g 1 + T ≤ εmax`. -/
noncomputable def zeroSpecE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ}
    (hg : g ≤ 64) (δ : β → ℕ → E2) (R : β → Prop) {n m : ℕ} (hm : m + 1 ≤ n)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Samples g (m + 1)) (Doomed C (fun q ↦ ZeroOnF (δ q) [] n ∧ R q))
      (fun pt hist ↦ pt.length = m + 1 ∧ Doomed C (fun q ↦ ZeroOnF (δ q) pt n ∧ R q) hist)
      εmax 0 T :=
  (coordGSpec hst hcard (ZeroAliveF δ R n) (errG g 1)
      (fun acc q hq ↦ zeroAliveG_escape hg δ R n acc q hq) he m []).mono
    (fun _ hd ↦ Doomed.mono hd fun _ ⟨_, hz, hR⟩ ↦ ⟨hz, hR⟩)
    (fun pt _ ⟨hl, hd⟩ ↦ ⟨hl, Doomed.mono hd fun _ ⟨hz, hR⟩ ↦
      ⟨by rw [List.nil_append, hl]; exact hm, by rwa [List.nil_append], hR⟩⟩)
    le_rfl le_rfl le_rfl

/-- **`zeroSpecE2`** as a statement. -/
theorem zeroE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (δ : β → ℕ → E2) (R : β → Prop) {n m : ℕ} (hm : m + 1 ≤ n)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Nonempty (Spec (e2Samples g (m + 1)) (Doomed C (fun q ↦ ZeroOnF (δ q) [] n ∧ R q))
      (fun pt hist ↦ pt.length = m + 1 ∧ Doomed C (fun q ↦ ZeroOnF (δ q) pt n ∧ R q) hist)
      εmax 0 T) :=
  ⟨zeroSpecE2 hst hcard hg δ R hm he⟩

end Lvm.E2V

end ScopeLvmE2VZero

section ScopeLvm6XChainSpec
-- lvm6 X2 (part 2): the chain scan against the compiled scheme (FORMAT6 v2.5: seed `a₀ ‖ HDR`). New.


/-!
# The scan's chain is the scheme's

* **`fmAns6_zero`**, **`fmAns6_one`**: positions 0 and 1 of the first-match chain are the answers the
  specification extractor (`Lvm.FS.Scheme.Ex`) finds for `q₀` and for the seed `seedQ a₀ x`, `x` the header
  bytes (v2.5: `enc6 x = x`, so the seed is `fsQ6 1 a₀ = a₀ ‖ π[0, hdrLen)`, `fsQ6_one`).
* **`Chain6Spec`** (frozen; `chain6_spec` proves it): on an accepting replay `trun` from the seed's answer, the
  `j`-th challenge of the history is `chalOf` of position `j + 2` of the first-match chain.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X
open LeanVM.Protocol.Compile (Ev)

/-- The challenges of a history, in order. -/
def samples (H : List Ev) : List LeanVM.Parameters.E :=
  H.filterMap fun
    | .sample c => some c
    | _ => none

/-- **`chain6_spec`'s statement**: the challenges of an accepting replay are the first-match chain's. -/
def Chain6Spec (sh : Shape) : Prop :=
  ∀ (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log) (x body : List UInt8)
    (a₁ : Digest) (H : List Ev),
    (V.scheme6V (toV sh) vk dec).hdr π = some (x, body) →
    fmAns (fsQ6 sh π) zeroDL L 1 = some a₁ →
    (V.scheme6V (toV sh) vk dec).trun L ((V.scheme6V (toV sh) vk dec).P x) a₁ [] [] body [] = some (true, H) →
    ∀ j (hj : j < (samples H).length), j + 2 < nCh6 sh →
      ∃ a, fmAns (fsQ6 sh π) zeroDL L (j + 2) = some a ∧ (samples H)[j] = Lvm.FS.chalOf a

/-- Position 0 is `q₀`'s first answer. -/
theorem fmAns6_zero (sh : Shape) (π : Proof) (L : Log) :
    fmAns (fsQ6 sh π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQ6, if_pos]

/-- **The seed query** (v2.5): the previous answer, then the header `π[0, hdrLen)`. -/
theorem fsQ6_one (sh : Shape) (π : Proof) (a : Digest) :
    fsQ6 sh π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (hdrLen sh)) := by
  have hm : msg6 sh 1 = (0, hdrLen sh) := rfl
  rw [fsQ6, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- **Position 1 is the seed's first answer**, the seed query being the scheme's `seedQ a₀ x` on the header
bytes `x`. -/
theorem fmAns6_one (sh : Shape) (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log) :
    fmAns (fsQ6 sh π) zeroDL L 1 = (fmAns (fsQ6 sh π) zeroDL L 0).bind fun a₀ =>
      (L.find? fun e => e.1 = (V.scheme6V (toV sh) vk dec).seedQ a₀ (π.data.toList.take (hdrLen sh))).map
        Prod.snd := by
  show ((fmAns (fsQ6 sh π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQ6 sh π 1 st).map Prod.snd) = _
  congr 1
  funext a₀
  rw [fsQ6_one]
  rfl

end Lvm6.X

end ScopeLvm6XChainSpec
