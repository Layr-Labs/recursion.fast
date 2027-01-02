import EVFillWire
import LvmXCopy
import LvmXDecCost

set_option autoImplicit false
set_option maxRecDepth 200000

namespace EVBldWords
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X EVFill2 EVFillWire EvChain

def sLocal : Nat := 114
def vLocal : Nat := 274
def lLocal : Nat := 365
def litCP (a : Nat) : Src → List (Bool × Nat × Nat)
  | .smp p => [(true,16793600+4*p,a),(true,16793600+4*p+1,a+1)]
  | .rd o 16 => [(true,33488896+localOffset2 o / 8,a),(true,33488896+localOffset2 (o+8) / 8,a+1)]
  | .rd o 8 => [(true,33488896+localOffset2 o / 8,a)]
  | _ => []

def bldBlock (src : List Src) (start count dst : Nat) : List (Bool × Nat × Nat) :=
  ((src.drop start).take count).zipIdx.flatMap fun e => litCP (dst+2*e.2) e.1

def bldExtra : List (Bool × Nat × Nat) :=
  bldBlock fillSources2 sLocal 160 33600000 ++
  bldBlock fillSources2 vLocal 80 33601000 ++
  bldBlock fillSources2 lLocal 454 33602000

def allowedWord (o : Nat) : Bool :=
  let j := localOffset2 o / 8
  decide (o % 8 = 0 ∧ 47632 ≤ 8*j ∧ 8*j+8 ≤ 54808 ∧ j < 6851 ∧ layoutWord2 j = o/8)
def legalEvent : Src → Bool
  | .rd o 8 => allowedWord o
  | .rd o 16 => allowedWord o && allowedWord (o+8)
  | .smp i => decide (770 ≤ i ∧ i < 1106)
  | _ => false
def inc (prev : Nat) : List (Bool × Nat × Nat) → Bool
  | [] => true
  | x :: xs => decide (prev < x.2.2) && inc x.2.2 xs
def inArea (x : Bool × Nat × Nat) : Bool :=
  x.1 && decide (16793600 ≤ x.2.1 ∧ x.2.1 < 33554432 ∧
    33554432 ≤ x.2.2 ∧ x.2.2 < 33602908)
def isShort : Src → Bool
  | .rd _ 8 => true
  | _ => false

theorem l1Samples : ((fillSources2.drop sLocal).take 160).zipIdx.all
    (fun z => decide (z.1 = Src.smp (823+z.2))) = true := by decide +kernel

theorem l1Values : ((fillSources2.drop vLocal).take 80).zipIdx.all
    (fun z => decide (z.1 = Src.rd (105376 + 16*z.2) 16)) = true := by decide +kernel

theorem firstEvents : fillSources2.length = 825 ∧ (fillSources2.getD 364 default) = Src.opn ∧
    (fillSources2.getD 365 default) = Src.rd 140520 16 ∧
    (fillSources2.getD 818 default) = Src.rd 143848 8 ∧
    (fillSources2.getD 819 default) = Src.smp 1102 := by decide +kernel

theorem widths : let l := (fillSources2.drop lLocal).take 454
    l.length = 454 ∧ (l.filter isShort).length = 271 ∧ l.all legalEvent = true := by decide +kernel

theorem spans : ((fillSources2.drop sLocal).take 240).all legalEvent = true ∧
    bldExtra.length = 1117 ∧ (copiesEV ++ bldExtra).length = 1171 := by decide +kernel

theorem order : inc 0 (copiesEV ++ bldExtra) = true ∧
    (copiesEV ++ bldExtra).all inArea = true := by decide +kernel

theorem marker : (fillSources2.getD 367 default) = Src.rd 140552 8 ∧
    (fillSources2.getD 369 default) = Src.rd 140560 16 ∧
    (litCP 33602004 (Src.rd 140552 8)) = [(true,33495333,33602004)] := by decide +kernel

theorem region : 33600000+2*160 ≤ 33601000 ∧ 33601000+2*80 ≤ 33602000 ∧
    33602000+2*454 ≤ 67108864 ∧ 67108864 ≤ 301989888 ∧
    301989888+2*2^17*2^4 = 306184192 := by decide +kernel

def fillTab := copiesEV ++ bldExtra

def cleared : XIR := zeroIR 908 33602000
def fillBld : XIR := .seq cleared (cpsIR fillTab)

theorem settings : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e => e.2.2) = true ∧ fillTab.length = 1171 := by
  decide +kernel

theorem exactCount (tab : List (Bool × Nat × Nat)) (t : Nat) :
    sizeIR (cpsIR tab) = 12 * tab.length + 1 ∧ cost (cpsIR tab) t = 11 * tab.length + 1 := by
  induction tab with
  | nil => exact ⟨rfl, rfl⟩
  | cons e tab ih =>
    have he : sizeIR (cp1IR e) = 11 := sizeIR_cp1IR e
    have ht : cost (cp1IR e) t = 10 := cost_cp1IR e t
    simp only [cpsIR, sizeIR, cost, he, ht, List.length_cons]
    omega

theorem fillBudget (t : Nat) : sizeIR fillBld = 14078 ∧ cost fillBld t = 21069 := by
  have high := exactCount fillTab t
  rw [settings.2.2] at high
  have hc : cost cleared t = 14 + 9 * 908 := cost_zeroIR 908 33602000 t (by decide)
  have hs : sizeIR cleared = 24 := by rfl
  simp only [fillBld, sizeIR, cost, hc, hs, high.1, high.2]
  constructor <;> decide

theorem fillWell : WF fillBld ∧ NoLoopT fillBld ∧ hasOut fillBld = false := by
  refine ⟨⟨wf_zeroIR ..,wf_cpsIR _⟩, ⟨noLoopT_zeroIR ..,noLoopT_cpsIR _⟩, ?_⟩
  have hn : hasOut cleared = false := rfl
  simp only [fillBld, hasOut, hn, hasOut_cpsIR, Bool.or_self]

theorem fillOut (t : Nat) : outs fillBld t = 0 := by
  simp only [fillBld, cleared, outs, outs_zeroIR, outs_cpsIR, Nat.zero_add]

attribute [local irreducible] fillTab semXIR cpsIR cleared

theorem fillFrame (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size) :
    let out := semXIR I fillBld s
    (∀ e ∈ fillTab, rd out.M e.2.2 = cpV I s.M e) ∧
    (∀ y, regs ≤ y → y ∉ fillTab.map (fun e => e.2.2) →
      rd out.M y = if 33602000 ≤ y ∧ y < 33602908 then 0 else rd s.M y) ∧
    Inv out.M ∧ out.o = s.o ∧ out.M.size = s.M.size := by
  let z := semXIR I cleared s
  have hzero : (∀ i < 908, rd z.M (33602000+i) = 0) ∧
      (∀ r, regs ≤ r → (r < 33602000 ∨ 33602000+908 ≤ r) → rd z.M r = rd s.M r) ∧
       Inv z.M := by
    unfold z cleared
    exact zeroIR_sem I s inv (by decide) (by decide) (by decide) (by omega)
  have hzsize : z.M.size = s.M.size := size_sem I cleared s
  have hzo : z.o = s.o := sem_o I cleared s (by unfold cleared; rfl)
  have hspace : 67108864 ≤ z.M.size := by rw [hzsize]; exact space
  obtain ⟨hw,hk,hv,ho,hs⟩ := cpsIR_sem I 33554432 67108864 fillTab z hzero.2.2
    hspace settings.1 (nodup_of_sortedLt settings.2.1)
  dsimp only
  rw [fillBld, semXIR_seq]
  refine ⟨?_,?_,hv,ho.trans hzo,hs.trans hzsize⟩
  · intro e he
    have ok := List.all_eq_true.mp settings.1 _ he
    apply (hw e he).trans
    rcases e with ⟨b,x,y⟩
    cases b
    · rfl
    · simp only [cpOK, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ok
      exact hzero.2.1 x ok.2.1 (Or.inl (Nat.lt_trans ok.2.2 (by decide)))
  · intro y hy hn
    apply (hk y hy hn).trans
    split
    · have hy' : 33602000 + (y-33602000) = y := by omega
      have h := hzero.1 (y-33602000) (by omega)
      rw [hy'] at h
      exact h
    · exact hzero.2.1 y hy (by omega)


def narrowIndex (k : Nat) : Bool :=
  decide ((k < 52 ∧ k % 4 = 2) ∨ k = 84 ∨ k = 101 ∨ (198 ≤ k ∧ k < 454))

def upperGap (a : Nat) : Bool :=
  decide (33602000 ≤ a ∧ a < 33602908 ∧ a % 2 = 1) && narrowIndex ((a-33602000)/2)

theorem shortLocations : ((fillSources2.drop lLocal).take 454).zipIdx.all
    (fun x => isShort x.1 == narrowIndex x.2) = true ∧
    ((List.range 454).filter narrowIndex).length = 271 := by decide +kernel

theorem gapMissing : (fillTab.map fun e => e.2.2).all (fun a => !upperGap a) = true := by
  unfold fillTab
  decide +kernel

theorem gapIndex (k : Nat) (hk : k < 454) (h : narrowIndex k = true) :
    upperGap (33602000+2*k+1) = true := by
  have ei : (33602000+2*k+1-33602000)/2 = k := by omega
  have eo : 33602000 ≤ 33602000+2*k+1 ∧ 33602000+2*k+1 < 33602908 ∧
      (33602000+2*k+1) % 2 = 1 := by omega
  simp only [upperGap, ei, h, decide_eq_true eo, Bool.true_and]

theorem shortZero (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    (k : Nat) (hk : k < 454) (h : narrowIndex k = true) :
    rd (semXIR I fillBld s).M (33602000+2*k+1) = 0 := by
  have miss : 33602000+2*k+1 ∉ fillTab.map (fun e => e.2.2) := by
    intro hn
    have no := List.all_eq_true.mp gapMissing _ hn
    rw [gapIndex k hk h] at no
    contradiction
  have lo : regs ≤ 33602000 := by decide
  rw [(fillFrame I s inv space).2.1 _ (by omega) miss, ite_eq_left (by omega)]

theorem rowsPreserved (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    (y : Nat) (hy : 67108864 ≤ y) :
    rd (semXIR I fillBld s).M y = rd s.M y := by
  have miss : y ∉ fillTab.map (fun e => e.2.2) := by
    intro hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
    have ok := List.all_eq_true.mp settings.1 _ he
    simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    omega
  have lo : regs ≤ 67108864 := by decide
  rw [(fillFrame I s inv space).2.1 _ (by omega) miss, ite_eq_right (by omega)]

theorem wB2Frame (I : Array Word) (s : St) (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    (j : Nat) : rd (semXIR I fillBld s).M (wB6 2 + j) = rd s.M (wB6 2 + j) := by
  have h : 67108864 ≤ wB6 2 := by decide
  exact rowsPreserved I s inv space _ (by omega)

end EVBldWords
