import Lvm6FormatP17
set_option autoImplicit false
namespace Lvm6
structure Place where
  M:ℕ
  slotLog:ℕ
  lanes:ℕ
  used:ℕ
  recSlot:ℕ
  relay:ℕ
  sB:ℕ
  sigLog:ℕ
  spOff:ℕ
  spSelBits:ℕ
  comOff:ℕ
  comLog:ℕ
  yBase:ℕ
  yLog:ℕ
  xBase:ℕ
  xLog:ℕ
  xGrp:ℕ
  B:ℕ
  K₁:ℕ
  K₂:ℕ
  split:ℕ
  deriving DecidableEq,Repr
namespace Place
variable (pl:Place)
def recOff:ℕ:=pl.recSlot * 2 ^ pl.relay
def sLB:ℕ:=pl.sB + 597
def spSel:ℕ:=pl.spOff / 2 ^ 20
def yIdx:ℕ:=pl.yBase / 2 ^ pl.yLog
def spIdx:ℕ:=pl.spOff / 2 ^ pl.yLog
def xIdx:ℕ:=pl.xBase / 2 ^ pl.xLog
def blocks:List (ℕ × ℕ) :=
  [(0,16 * 2 ^ pl.slotLog),(pl.spOff,200 * 2 ^ pl.yLog),(pl.xBase,17 * 2 ^ pl.xLog),
    (pl.recOff,2 ^ pl.relay),(pl.yBase,25 * 2 ^ pl.yLog),(pl.comOff,2 ^ pl.comLog)]
def Apart (a b:ℕ × ℕ):Prop:=a.1 + a.2≤b.1∨b.1 + b.2≤a.1
instance (a b:ℕ × ℕ):Decidable (Apart a b):=by unfold Apart; infer_instance
structure Ok:Prop where
  recAl:2 ^ pl.relay∣pl.recOff
  spAl:2 ^ 20∣pl.spOff
  comAl:2 ^ pl.comLog∣pl.comOff
  yAl:2 ^ (pl.yLog + 5)∣pl.yBase
  spLaneAl:2 ^ (pl.yLog + 5)∣pl.spOff
  xAl:2 ^ (pl.xLog + pl.xGrp)∣pl.xBase
  apart:pl.blocks.Pairwise Apart
  inUsed : ∀ b∈pl.blocks,b.1 + b.2≤pl.used * 2 ^ pl.slotLog
  usedLe:pl.used * 2 ^ pl.slotLog≤2 ^ pl.M
  lanesLe:pl.lanes≤pl.used
  recSlotW:pl.relay≤pl.slotLog
  relayLe:pl.relay≤pl.M
  mFit:17 * pl.split≤pl.sB
  sigFit:pl.sB + 2 ^ pl.sigLog≤2 ^ pl.relay
  sigLen:2 * 597≤2 ^ pl.sigLog
  sigAl:2 ^ pl.sigLog∣pl.sB
  bLe:pl.B≤pl.split
  k1:pl.K₁=pl.split + 399
  k2:pl.K₂=pl.split + 864
  spSelLt:pl.spSel < 2 ^ pl.spSelBits
  spBits:pl.spSelBits + 20=pl.M
  spLanes:pl.yLog + 8=20
  recSel:pl.recSlot < 2 ^ (pl.M - pl.relay)
  yLt:pl.yLog < pl.M
  yIdxFit:pl.yIdx + 25≤2 ^ (pl.M - pl.yLog)
  spIdxFit:pl.spIdx + 25≤2 ^ (pl.M - pl.yLog)
  xLe:pl.xLog + pl.xGrp≤pl.M
  xGrpFit:17≤2 ^ pl.xGrp
  xSel:pl.xIdx / 2 ^ pl.xGrp < 2 ^ (pl.M - pl.xLog - pl.xGrp)
def okB:Bool :=
  decide (2 ^ pl.relay∣pl.recOff) && decide (2 ^ 20∣pl.spOff) && decide (2 ^ pl.comLog∣pl.comOff) &&
  decide (2 ^ (pl.yLog + 5)∣pl.yBase) && decide (2 ^ (pl.yLog + 5)∣pl.spOff) &&
  decide (2 ^ (pl.xLog + pl.xGrp)∣pl.xBase) &&
  decide (pl.blocks.Pairwise Apart) && decide (∀ b∈pl.blocks,b.1 + b.2≤pl.used * 2 ^ pl.slotLog) &&
  decide (pl.used * 2 ^ pl.slotLog≤2 ^ pl.M) && decide (pl.lanes≤pl.used) &&
  decide (pl.relay≤pl.slotLog) && decide (pl.relay≤pl.M) &&
  decide (17 * pl.split≤pl.sB) && decide (pl.sB + 2 ^ pl.sigLog≤2 ^ pl.relay) &&
  decide (2 * 597≤2 ^ pl.sigLog) && decide (2 ^ pl.sigLog∣pl.sB) &&
  decide (pl.B≤pl.split) && decide (pl.K₁=pl.split + 399) && decide (pl.K₂=pl.split + 864) &&
  decide (pl.spSel < 2 ^ pl.spSelBits) && decide (pl.spSelBits + 20=pl.M) && decide (pl.yLog + 8=20) &&
  decide (pl.recSlot < 2 ^ (pl.M - pl.relay)) && decide (pl.yLog < pl.M) &&
  decide (pl.yIdx + 25≤2 ^ (pl.M - pl.yLog)) && decide (pl.spIdx + 25≤2 ^ (pl.M - pl.yLog)) &&
  decide (pl.xLog + pl.xGrp≤pl.M) && decide (17≤2 ^ pl.xGrp) &&
  decide (pl.xIdx / 2 ^ pl.xGrp < 2 ^ (pl.M - pl.xLog - pl.xGrp))
theorem ok_of_okB (h:pl.okB=true):pl.Ok:=by
  simp only [okB,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,
    h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩,h27⟩,h28⟩,h29⟩:=h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29⟩
end Place
def place17:Place where
  M:=22
  slotLog:=17
  lanes:=27
  used:=32
  recSlot:=45
  relay:=16
  sB:=31 * 2 ^ 11
  sigLog:=11
  spOff:=2 ^ 21
  spSelBits:=2
  comOff:=3 * 2 ^ 20
  comLog:=20
  yBase:=2 ^ 21 + 224 * 2 ^ 12
  yLog:=12
  xBase:=2 ^ 21 + 200 * 2 ^ 12
  xLog:=10
  xGrp:=5
  B:=3021
  K₁:=3471
  K₂:=3936
  split:=3072
theorem place17_okB:place17.okB=true:=by decide +kernel
theorem place17_ok:place17.Ok:=place17.ok_of_okB place17_okB
theorem place17_offsets :
    place17.recOff=2949120∧place17.spOff=2097152∧place17.comOff=3145728 ∧
      place17.yBase=3014656∧place17.xBase=2916352 ∧
      place17.spSel=2∧place17.yIdx=736∧place17.spIdx=512∧place17.xIdx=2848 ∧
      place17.sLB=31 * 2 ^ 11 + 597:=by
  decide
def Place.Fits (pl:Place) (sh:Shape):Prop :=
  pl.M=sh.M∧pl.slotLog=sh.M - (sh.lvl 0).fold∧pl.lanes=sh.lanes∧pl.yLog=sh.κs
instance (pl:Place) (sh:Shape):Decidable (pl.Fits sh):=by unfold Place.Fits; infer_instance
theorem place17_fits:place17.Fits P17:=by decide
end Lvm6
