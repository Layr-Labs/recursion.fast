import LvmTypedLayout
set_option autoImplicit false
namespace Lvm6.KSP
open Lvm.Typed
structure KSFam where
  c0:ℕ
  w:ℕ
  cap:ℕ
  rows:ℕ
  tb:ℕ
  ts:ℕ
  deriving Repr,Inhabited,DecidableEq
namespace KSFam
variable (f:KSFam)
def cellHi:ℕ:=f.c0 + f.w * 2 ^ f.cap
def holds (n:ℕ):Bool:=decide (f.c0≤n∧n < f.cellHi)
def tgt (r l:ℕ):ℕ:=f.tb + l * f.ts + r
def tgtOf (n:ℕ):ℕ:=f.tgt ((n - f.c0) / f.w) ((n - f.c0) % f.w)
structure Ok:Prop where
  w_pos:0 < f.w
  rows_le:f.rows≤2 ^ f.cap
  aligned : ∀ l < f.w,(f.tb + l * f.ts) % 2 ^ f.cap=0
instance:Decidable f.Ok :=
  decidable_of_iff (0 < f.w∧f.rows≤2 ^ f.cap ∧ ∀ l < f.w,(f.tb + l * f.ts) % 2 ^ f.cap=0)
    ⟨fun ⟨a,b,c⟩ ↦ ⟨a,b,c⟩,fun ⟨a,b,c⟩ ↦ ⟨a,b,c⟩⟩
theorem tgtOf_cell (h:f.Ok) {r l:ℕ} (hl:l < f.w):f.tgtOf (f.c0 + f.w * r + l)=f.tgt r l:=by
  have hw:=h.w_pos
  unfold tgtOf
  rw [show f.c0 + f.w * r + l - f.c0=l + f.w * r by omega,Nat.add_mul_div_left _ _ hw,
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,Nat.zero_add]
theorem holds_cell (h:f.Ok) {r l:ℕ} (hr:r < f.rows) (hl:l < f.w):f.holds (f.c0 + f.w * r + l)=true:=by
  have h1:r < 2 ^ f.cap:=lt_of_lt_of_le hr h.rows_le
  have h2:f.w * r + l < f.w * 2 ^ f.cap:=by
    calc f.w * r + l < f.w * r + f.w:=by omega
      _=f.w * (r + 1):=by ring
      _≤f.w * 2 ^ f.cap:=Nat.mul_le_mul_left _ h1
  unfold holds cellHi
  exact decide_eq_true ⟨Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _),by
    rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 _⟩
end KSFam
structure KSParams where
  fams:List KSFam
  deriving Repr,Inhabited
namespace KSParams
variable (P:KSParams)
structure Ok:Prop where
  fams : ∀ f∈P.fams,f.Ok
  disjoint:P.fams.Pairwise fun f g ↦ f.cellHi≤g.c0∨g.cellHi≤f.c0
instance:Decidable P.Ok :=
  decidable_of_iff ((∀ f∈P.fams,f.Ok)∧P.fams.Pairwise fun f g ↦ f.cellHi≤g.c0∨g.cellHi≤f.c0)
    ⟨fun ⟨a,b⟩ ↦ ⟨a,b⟩,fun ⟨a,b⟩ ↦ ⟨a,b⟩⟩
def cellTgt (n:ℕ):ℕ :=
  match P.fams.find? (·.holds n) with
  | some f => f.tgtOf n
  | none => 0
def regs:List (ℕ × ℕ × ℕ):=P.fams.map fun f ↦ (f.c0,f.cellHi,f.w)
theorem cellTgt_of_mem (h:P.Ok) {f:KSFam} (hf:f∈P.fams) {n:ℕ} (hn:f.holds n=true) :
    P.cellTgt n=f.tgtOf n:=by
  unfold cellTgt
  have hd:=h.disjoint
  generalize P.fams=fs at hf hd
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    rw [List.find?_cons]
    by_cases hg:g.holds n=true
    · rw [hg]
      rcases List.mem_cons.mp hf with rfl | hmem
      · rfl
      · have:=List.rel_of_pairwise_cons hd hmem
        simp only [KSFam.holds,decide_eq_true_eq] at hg hn
        omega
    · rw [Bool.not_eq_true] at hg
      rw [hg]
      rcases List.mem_cons.mp hf with rfl | hmem
      · rw [hn] at hg; exact absurd hg (by decide)
      · exact ih hmem (List.Pairwise.of_cons hd)
end KSParams
structure KSTgt where
  yBase:ℕ
  xBase:ℕ
  yLane:ℕ
  xLane:ℕ
  rowY:ℕ
  rowYl:ℕ
  rowMd:ℕ
  deriving Repr,Inhabited,DecidableEq
structure KSCells where
  xs:ℕ
  ys:ℕ
  ysl:ℕ
  md:ℕ
  xLanes:ℕ
  xRows:ℕ
  xCap:ℕ
  yLanes:ℕ
  yRows:ℕ
  yCap:ℕ
  ylRows:ℕ
  ylCap:ℕ
  deriving Repr,Inhabited,DecidableEq
namespace KSTgt
variable (T:KSTgt) (C:KSCells)
def xFam:KSFam:=⟨C.xs,C.xLanes,C.xCap,C.xRows,T.xBase,T.xLane⟩
def yFam:KSFam:=⟨C.ys,C.yLanes,C.yCap,C.yRows,T.yBase + T.rowY,T.yLane⟩
def ylFam:KSFam:=⟨C.ysl,C.yLanes,C.ylCap,C.ylRows,T.yBase + T.rowYl,T.yLane⟩
def mdFam:KSFam:=⟨C.md,C.yLanes,0,1,T.yBase + T.rowMd,T.yLane⟩
def params:KSParams:=⟨[T.xFam C,T.yFam C,T.ylFam C,T.mdFam C]⟩
theorem xFam_tgt (r l:ℕ):(T.xFam C).tgt r l=T.xBase + l * T.xLane + r:=rfl
theorem yFam_tgt (r l:ℕ):(T.yFam C).tgt r l=T.yBase + l * T.yLane + (T.rowY + r):=by
  simp only [yFam,KSFam.tgt]; omega
theorem ylFam_tgt (r l:ℕ):(T.ylFam C).tgt r l=T.yBase + l * T.yLane + (T.rowYl + r):=by
  simp only [ylFam,KSFam.tgt]; omega
theorem mdFam_tgt (l:ℕ):(T.mdFam C).tgt 0 l=T.yBase + l * T.yLane + T.rowMd:=by
  simp only [mdFam,KSFam.tgt]; omega
end KSTgt
def inLane (d:DReg) (l y:ℕ):Bool :=
  if d.lanes≤1 then decide (d.bases.headD 0≤y∧y < d.bases.headD 0 + d.n)
  else decide (d.laneBases.getD l 0≤y∧y < d.laneBases.getD l 0 + d.n / d.lanes)
def cellOfWord (lay:Lay) (y:ℕ):ℕ :=
  match lay.inp.find? (fun d ↦ d.ty == .K && (List.range (max d.lanes 1)).any fun l ↦ inLane d l y) with
  | some d =>
    if d.lanes≤1 then d.lo + (y - d.bases.headD 0)
    else
      let l:=((List.range d.lanes).find? fun l ↦ inLane d l y).getD 0
      d.lo + d.lanes * (y - d.laneBases.getD l 0) + l
  | none => 0
def ksWOf (P:KSParams) (lay:Lay) (y:ℕ):ℕ:=P.cellTgt (cellOfWord lay y)
def ksTgt (P:KSParams) (lay:Lay) (r:YReg):ℕ:=ksWOf P lay r.base
end Lvm6.KSP
