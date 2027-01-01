import EVBldWords
import EVFillSem
import Lvm6XDescFold

set_option autoImplicit false
set_option maxRecDepth 200000

namespace EVBldTransport
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.FD Lvm6.Whir
open EVFill2 EVFillWire EVBldWords EVFullFill
open LeanVM.Parameters (E2)
open LeanVM.Protocol.Whir
open ShortFrontAligned (denseBase)
open EvChain (localOffset2 layoutWord2)

def rawAt (raw : Proof) (o : Nat) : Word := (packBytes raw.data.toList).getD (o/8) 0

def rawPair (raw : Proof) (o : Nat) : E2 :=
  ⟨wK (rawAt raw o), wK (rawAt raw (o+8))⟩

def rawSingle (raw : Proof) (o : Nat) : E2 := ⟨wK (rawAt raw o), wK 0⟩

def sourceValue (M : Mem) (raw : Proof) : Src → E2
  | .smp p => Lvm6.X.rdE2 M (16793600+4*p)
  | .rd o 16 => rawPair raw o
  | .rd o 8 => rawSingle raw o
  | _ => 0

attribute [local irreducible] EVBldWords.fillTab fillBld fillSources2 semXIR

theorem denseWord {M : Mem} {raw : Proof} (ready : FrontWordsReady M raw)
    (o : Nat) (h : allowedWord o = true) :
    rd M (33488896+localOffset2 o / 8) = rawAt raw o := by
  simp only [allowedWord, decide_eq_true_eq] at h
  obtain ⟨_,lo,hi,small,idx⟩ := h
  have hv := ready (localOffset2 o / 8) lo hi small
  rw [idx] at hv
  exact hv

theorem cellPair {M N : Mem} {a b : Nat}
    (h : rd M a = rd N b) (h' : rd M (a+1) = rd N (b+1)) :
    Lvm6.X.rdE2 M a = Lvm6.X.rdE2 N b := by
  simp only [Lvm6.X.rdE2, rdK, h, h']

theorem preserved (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {W : Wd E2 (2 ^ 17) 4} (hw : HoldsW s.M (wB6 2) 17 4 W) :
    HoldsW (semXIR I fillBld s).M (wB6 2) 17 4 W := by
  intro p u
  refine Eq.trans ?_ (hw p u)
  apply cellPair
  · exact wB2Frame I s inv space _
  · rw [Nat.add_assoc]
    exact wB2Frame I s inv space _

theorem inBlock (start count dst k : Nat) (e : Src)
    (h : (e,k) ∈ ((fillSources2.drop start).take count).zipIdx)
    (c : Bool × Nat × Nat) (hc : c ∈ litCP (dst+2*k) e) :
    c ∈ bldBlock fillSources2 start count dst := by
  exact List.mem_flatMap.mpr ⟨(e,k),h,hc⟩

theorem sourceHit (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {x a : Nat} (he : (true,x,a) ∈ EVBldWords.fillTab) :
    rd (semXIR I fillBld s).M a = rd s.M x :=
  (fillFrame I s inv space).1 _ he

theorem sampleHit (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    (p a : Nat) (h : ∀ c ∈ litCP a (.smp p), c ∈ EVBldWords.fillTab) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M a = Lvm6.X.rdE2 s.M (16793600+4*p) := by
  apply cellPair
  · exact sourceHit I s inv space (h (true,16793600+4*p,a) (by simp [litCP]))
  · exact sourceHit I s inv space (h (true,16793600+4*p+1,a+1) (by simp [litCP]))

theorem longHit (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {raw : Proof} (ready : FrontWordsReady s.M raw)
    (o a : Nat) (lo : allowedWord o = true) (hi : allowedWord (o+8) = true)
    (h : ∀ c ∈ litCP a (.rd o 16), c ∈ EVBldWords.fillTab) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M a = rawPair raw o := by
  have x : rd (semXIR I fillBld s).M a = rawAt raw o :=
    (sourceHit I s inv space (h (true,33488896+localOffset2 o / 8,a) (by simp [litCP]))).trans (denseWord ready _ lo)
  have y : rd (semXIR I fillBld s).M (a+1) = rawAt raw (o+8) :=
    (sourceHit I s inv space (h (true,33488896+localOffset2 (o+8) / 8,a+1) (by simp [litCP]))).trans (denseWord ready _ hi)
  simp only [Lvm6.X.rdE2, rdK, x, y, rawPair]

theorem shortHit (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {raw : Proof} (ready : FrontWordsReady s.M raw) (o k : Nat) (hk : k < 454)
    (hn : narrowIndex k = true) (lo : allowedWord o = true)
    (h : ∀ c ∈ litCP (33602000+2*k) (.rd o 8), c ∈ EVBldWords.fillTab) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M (33602000+2*k) = rawSingle raw o := by
  have x : rd (semXIR I fillBld s).M (33602000+2*k) = rawAt raw o :=
    (sourceHit I s inv space (h (true,33488896+localOffset2 o / 8,33602000+2*k) (by simp [litCP]))).trans (denseWord ready _ lo)
  simp only [Lvm6.X.rdE2, rdK, x, shortZero I s inv space k hk hn, rawSingle]

theorem allSamples (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    (k : Nat) (hk : k < 160) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M (33600000+2*k) = Lvm6.X.rdE2 s.M (16793600+4*(823+k)) := by
  let L := (fillSources2.drop sLocal).take 160
  have len : L.length = 160 := by
    simp only [L, List.length_take, List.length_drop, firstEvents.1, sLocal]
    decide
  have idx : k < L.length := by omega
  have m : (L[k],k) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem idx)
  have a : L[k] = Src.smp (823+k) := of_decide_eq_true (List.all_eq_true.mp l1Samples _ m)
  rw [a] at m
  apply sampleHit I s inv space
  intro c hc
  unfold EVBldWords.fillTab bldExtra
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
    (List.mem_append.mpr (Or.inl (inBlock sLocal 160 _ _ _ m c hc))))))

theorem allAnswers (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {raw : Proof} (ready : FrontWordsReady s.M raw) (k : Nat) (hk : k < 80) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M (33601000+2*k) = rawPair raw (105376+16*k) := by
  let L := (fillSources2.drop vLocal).take 80
  have len : L.length = 80 := by
    simp only [L, List.length_take, List.length_drop, firstEvents.1, vLocal]
    decide
  have idx : k < L.length := by omega
  have m : (L[k],k) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem idx)
  have a : L[k] = Src.rd (105376 + 16*k) 16 := of_decide_eq_true (List.all_eq_true.mp l1Values _ m)
  rw [a] at m
  have ok : L.all legalEvent = true := by
    unfold L
    decide +kernel
  have hm : Src.rd (105376 + 16*k) 16 ∈ L := a ▸ List.getElem_mem idx
  have b := List.all_eq_true.mp ok _ hm
  simp only [legalEvent, Bool.and_eq_true] at b
  apply longHit I s inv space ready _ _ b.1 b.2
  intro c hc
  unfold EVBldWords.fillTab bldExtra
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
    (List.mem_append.mpr (Or.inr (inBlock vLocal 80 _ _ _ m c hc))))))

theorem eventCase (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {raw : Proof} (ready : FrontWordsReady s.M raw) (k : Nat) (hk : k < 454)
    (e : Src) (legal : legalEvent e = true) (narrow : isShort e = narrowIndex k)
    (sub : ∀ c ∈ litCP (33602000+2*k) e, c ∈ EVBldWords.fillTab) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M (33602000+2*k) = sourceValue s.M raw e := by
  cases e with
  | smp p => exact sampleHit I s inv space p _ sub
  | rd o w =>
    by_cases h : w = 16
    · subst w
      simp only [legalEvent, Bool.and_eq_true] at legal
      exact longHit I s inv space ready _ _ legal.1 legal.2 sub
    by_cases h' : w = 8
    · subst w
      exact shortHit I s inv space ready o k hk narrow.symm legal sub
    · unfold legalEvent at legal
      split at legal
      · rename_i o' heq
        exact False.elim (h' (Src.rd.inj heq).2)
      · rename_i o' heq
        exact False.elim (h (Src.rd.inj heq).2)
      all_goals contradiction
  | cap => simp [legalEvent] at legal
  | opn => simp [legalEvent] at legal

theorem allEvents (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    {raw : Proof} (ready : FrontWordsReady s.M raw) (k : Nat) (hk : k < 454)
    (e : Src) (he : fillSources2[365+k]? = some e) :
    Lvm6.X.rdE2 (semXIR I fillBld s).M (33602000+2*k) = sourceValue s.M raw e := by
  let L := (fillSources2.drop lLocal).take 454
  have entry : L[k]? = some e := by
    unfold L
    rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    exact he
  have m : (e,k) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr entry
  have legal := List.all_eq_true.mp widths.2.2 e (List.mem_of_getElem? entry)
  have narrow : isShort e = narrowIndex k := eq_of_beq (List.all_eq_true.mp shortLocations.1 _ m)
  apply eventCase I s inv space ready k hk e legal narrow
  intro c hc
  unfold EVBldWords.fillTab bldExtra
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (inBlock lLocal 454 _ _ _ m c hc))))

end EVBldTransport
