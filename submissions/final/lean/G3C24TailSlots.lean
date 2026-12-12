import G3C24NodeSplit
import Lvm6NodeTailHS

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.Split24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.T24 Lvm6.Node.Split
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters

set_option hygiene false in
local notation "τW" => decode6 P6T24 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6T24 (decode6 P6T24 ws)

def aRing : ℕ := partLane24 preR

theorem bl_ring (a : ℕ) : QC.layRing6 17 a = QC.bl (layItems P17T24.ringPart a) := rfl

section Ring

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6T24 ws)

include hw hM hpow in
/-- **The ring segment's slot facts** (`htail_of_cc`'s `hpR`, `hnR`, `heR` at `aR = aRing`). -/
theorem ring_slots : QC.PowLayO M (QC.layRing6 17 aRing) ∧ NoRows (segR ws) ∧
    QC.OEvMatch M (QC.layRing6 17 aRing) ((segR ws).map toEv) := by
  obtain ⟨-, -, -, w, hI, hL⟩ := split24 hw hM hpow
  rw [its24, List.flatMap_append] at hI
  obtain ⟨-, e1, n1, p1, -, -, -⟩ := simPart (lvOf P17T24) P17T24.levs streamOk24 hw hM hpow P17T24.ringPart
    (by intro it hit; simp only [Shape.ringPart, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl) hI
  rw [hL] at e1 p1
  exact ⟨by rw [bl_ring]; exact powLayO_bl p1, n1, by rw [bl_ring]; exact oevMatch_bl e1⟩

end Ring

section Blocks

variable (ws : List Word)

/-- What the draws between a position group and its opening do: draws, positions and caps kept. -/
def ExOK (ex : List V.Item) (ne : ℕ) : Prop :=
  ∀ t : AS, segV πW P17T24.levs τW ex t = (List.range ne).map (fun x ↦ V.NV.val πW (.draw (aOf τW (t.2 + x)))) ∧
    (nxt πW P17T24.levs τW ex t).1.ps = t.1.ps ∧ (nxt πW P17T24.levs τW ex t).1.caps = t.1.caps

theorem exOK_nil : ExOK ws [] 0 := fun _ ↦ ⟨rfl, rfl, rfl⟩

theorem exOK_D1 : ExOK ws [.D 1] 1 := fun t ↦
  ⟨(item_D πW P17T24.levs τW 1 t).1, rep_ps_keep πW P17T24.levs τW 1 t,
    rep_caps πW P17T24.levs τW (f := (PA πW P17T24.levs τW).draw V.tt V.keepPs) (fun _ ↦ rfl) 1 t⟩

/-- **A position group, the draws after it, the opening**: the opening value is `FDep` of the values before. -/
theorem rowsF_block {j g : ℕ} {ex : List V.Item} {ne : ℕ} (hex : ExOK ws ex ne) {h c T d : ℕ} (hc : 0 < c)
    (hT : T ≤ d * c) (hT1 : 1 ≤ T)
    (hlev : (P17T24.levs.getD j default).ht = h ∧ (P17T24.levs.getD j default).t = T ∧
      V.Lev.per (P17T24.levs.getD j default) = c ∧ V.Lev.draws (P17T24.levs.getD j default) = d)
    (hpos : ∀ E, posAt j E = List.ofFn fun k : Fin T ↦
      (Whir.posE2 h c d T hc hT (fun k' ↦ (lastS E (d + ne)).getD k' 0) k : ℕ))
    (s : AS) (E : List Ev) (hq : qcount E = j) (hcap : j < s.1.caps.length) :
    RowsF FDep E (segV πW P17T24.levs τW ([.pos j g] ++ ex ++ [.open j]) s) ∧
      qcount ((segV πW P17T24.levs τW ([.pos j g] ++ ex ++ [.open j]) s).map toEv) = 1 ∧
      (nxt πW P17T24.levs τW ([.pos j g] ++ ex ++ [.open j]) s).1.caps = s.1.caps := by
  obtain ⟨hht, hTT, hper, hdd⟩ := hlev
  obtain ⟨v1, n1, p1, c1⟩ := item_pos πW P17T24.levs τW (i := j) (g := g) (by omega) (by omega) s
  obtain ⟨v2, p2, c2⟩ := hex (nxt πW P17T24.levs τW [.pos j g] s)
  obtain ⟨r, v3, c3⟩ := item_open πW P17T24.levs τW (i := j)
    (nxt πW P17T24.levs τW ex (nxt πW P17T24.levs τW [.pos j g] s)) (by rw [c2, c1]; exact hcap)
  rw [hdd] at v1 n1
  rw [hht, hTT] at p1
  have hseg : segV πW P17T24.levs τW ([.pos j g] ++ ex ++ [.open j]) s =
      (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl πW).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τW (s.2 + m))).map V.Val.c) ++
      [.rows j (posAll τW s.2 h T) r] := by
    rw [segV_append, segV_append, nxt_append, v1, v2, v3, p2, p1, n1]
    simp only [List.range_add, List.map_append, List.map_map, List.cons_append, List.append_assoc,
      Function.comp_def, V.NV.val, Nat.add_assoc]
  have hnr : NoRows (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl πW).drop s.1.off).take 8)) ::
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τW (s.2 + m))).map V.Val.c) := by
    intro v hv i ps r'
    simp only [List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> simp
  have hev : (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl πW).drop s.1.off).take 8)) ::
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τW (s.2 + m))).map V.Val.c).map toEv =
      Ev.read (Lvm.FS.eOfBytes (((Lvm.Replay.bl πW).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τW (s.2 + m))).map Ev.sample := by
    simp only [List.map_cons, List.map_map, Function.comp_def, toEv]
  rw [hseg]
  refine ⟨rowsF_append (rowsF_noRows hnr) (rowsF_single ?_), ?_, ?_⟩
  · have hl := lastS_grp E (Lvm.FS.eOfBytes (((Lvm.Replay.bl πW).drop s.1.off).take 8))
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τW (s.2 + m)))
    rw [List.length_map, List.length_range] at hl
    have hq' : qcount (E ++ Ev.read (Lvm.FS.eOfBytes (((Lvm.Replay.bl πW).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τW (s.2 + m))).map Ev.sample) = j := by
      rw [qcount_append, qcount_grp, hq, Nat.add_zero]
    rw [hev, FDep, hq', hpos, hl]
    have hcp : 128 / h = c := by rw [← hht, ← hper]; rfl
    rw [posE2_posAll τW hc hT hcp s.2 (d + ne) (by omega)]
  · rw [List.map_append, qcount_append, qcount_noRows hnr]; simp [qcount, toEv, isQ]
  · rw [nxt_append, nxt_append, c3, c2, c1]

end Blocks

def Amid (j : ℕ) : List V.Item :=
  rep (P17T24.lvl j).fold [.E 4, .G (P17T24.lvl j).gFold, .D 1] ++ [.E (P17T24.lvl j).fold, .cap (j + 1), .B,
    .G (P17T24.lvl (j + 1)).gOod, .D (P17T24.nu (j + 1) - 1), .E 1]

/-- The final level's items before its position group, and its tail rounds. -/
def Afin : List V.Item := rep (P17T24.lvl 4).fold [.E 4, .G (P17T24.lvl 4).gFold, .D 1] ++ [.E P17T24.finalLen]
def Tfin : List V.Item := rep P17T24.tail (rnd 2 P17T24.gr.tail)

theorem lp_mid {j : ℕ} (hj : j < 4) : P17T24.levelPart j =
    Amid j ++ ([.pos j (P17T24.lvl j).gQuery] ++ [.D 1] ++ [.open j]) := by
  rw [Shape.levelPart, ite_eq_left (show j + 1 < P17T24.levels.length from show j + 1 < 5 by omega)]
  simp [Amid]

theorem lp_fin : P17T24.levelPart 4 = Afin ++ (([.pos 4 (P17T24.lvl 4).gQuery] ++ [] ++ [.open 4]) ++ Tfin) := by
  rw [Shape.levelPart, ite_eq_right (show ¬ (4 + 1 < P17T24.levels.length) from show ¬ (4 + 1 < 5) by omega)]
  simp [Afin, Tfin]

theorem openPart_eq : P17T24.openPart =
    P17T24.levelPart 0 ++ (P17T24.levelPart 1 ++ (P17T24.levelPart 2 ++ (P17T24.levelPart 3 ++ P17T24.levelPart 4))) := by
  rw [Shape.openPart, show P17T24.levels.length = 5 from rfl]
  simp [List.range_succ]

theorem lev0 : (P17T24.levs.getD 0 default).ht = 20 ∧ (P17T24.levs.getD 0 default).t = 117 ∧
    V.Lev.per (P17T24.levs.getD 0 default) = 6 ∧ V.Lev.draws (P17T24.levs.getD 0 default) = 20 := by decide
theorem lev1 : (P17T24.levs.getD 1 default).ht = 18 ∧ (P17T24.levs.getD 1 default).t = 56 ∧
    V.Lev.per (P17T24.levs.getD 1 default) = 7 ∧ V.Lev.draws (P17T24.levs.getD 1 default) = 8 := by decide
theorem lev2 : (P17T24.levs.getD 2 default).ht = 18 ∧ (P17T24.levs.getD 2 default).t = 28 ∧
    V.Lev.per (P17T24.levs.getD 2 default) = 7 ∧ V.Lev.draws (P17T24.levs.getD 2 default) = 4 := by decide
theorem lev3 : (P17T24.levs.getD 3 default).ht = 15 ∧ (P17T24.levs.getD 3 default).t = 28 ∧
    V.Lev.per (P17T24.levs.getD 3 default) = 8 ∧ V.Lev.draws (P17T24.levs.getD 3 default) = 4 := by decide
theorem lev4 : (P17T24.levs.getD 4 default).ht = 12 ∧ (P17T24.levs.getD 4 default).t = 29 ∧
    V.Lev.per (P17T24.levs.getD 4 default) = 10 ∧ V.Lev.draws (P17T24.levs.getD 4 default) = 3 := by decide

/-- W1's level positions (`posAt`), unfolded (`qPos`/`fPos` of `midE`/`finE`'s `posE2`). -/
theorem posAt0 (E : List Ev) : posAt 0 E = List.ofFn fun k : Fin 117 ↦
    (Whir.posE2 20 6 20 117 (by norm_num) (by norm_num) (fun k' ↦ (lastS E (20 + 1)).getD k' 0) k : ℕ) := rfl
theorem posAt1 (E : List Ev) : posAt 1 E = List.ofFn fun k : Fin 56 ↦
    (Whir.posE2 18 7 8 56 (by norm_num) (by norm_num) (fun k' ↦ (lastS E (8 + 1)).getD k' 0) k : ℕ) := rfl
theorem posAt2 (E : List Ev) : posAt 2 E = List.ofFn fun k : Fin 28 ↦
    (Whir.posE2 18 7 4 28 (by norm_num) (by norm_num) (fun k' ↦ (lastS E (4 + 1)).getD k' 0) k : ℕ) := rfl
theorem posAt3 (E : List Ev) : posAt 3 E = List.ofFn fun k : Fin 28 ↦
    (Whir.posE2 15 8 4 28 (by norm_num) (by norm_num) (fun k' ↦ (lastS E (4 + 1)).getD k' 0) k : ℕ) := rfl
theorem posAt4 (E : List Ev) : posAt 4 E = List.ofFn fun k : Fin 29 ↦
    (Whir.posE2 12 10 3 29 (by norm_num) (by norm_num) (fun k' ↦ (lastS E (3 + 0)).getD k' 0) k : ℕ) := rfl

section Levels

variable (ws : List Word)

theorem rowsF_mid {j : ℕ} (hj : j < 4) {h c T d : ℕ} (hc : 0 < c) (hT : T ≤ d * c) (hT1 : 1 ≤ T)
    (hlev : (P17T24.levs.getD j default).ht = h ∧ (P17T24.levs.getD j default).t = T ∧
      V.Lev.per (P17T24.levs.getD j default) = c ∧ V.Lev.draws (P17T24.levs.getD j default) = d)
    (hpos : ∀ E, posAt j E = List.ofFn fun k : Fin T ↦
      (Whir.posE2 h c d T hc hT (fun k' ↦ (lastS E (d + 1)).getD k' 0) k : ℕ))
    (s : AS) (E : List Ev) (hq : qcount E = j) (hcap : s.1.caps.length = j + 1) :
    RowsF FDep E (segV πW P17T24.levs τW (P17T24.levelPart j) s) ∧
      qcount ((segV πW P17T24.levs τW (P17T24.levelPart j) s).map toEv) = 1 ∧
      (nxt πW P17T24.levs τW (P17T24.levelPart j) s).1.caps.length = j + 2 := by
  rw [lp_mid hj, segV_append, nxt_append]
  have hpc : ∀ it ∈ Amid j, pcB it = true := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact allPc_rep _ _ (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl) it hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hn := noRows_pc πW P17T24.levs τW _ hpc s
  have hcA := walk_caps πW P17T24.levs τW (Amid j) s
  have hsum : ((Amid j).map capsN).sum = 1 := by
    rw [Amid, List.map_append, List.sum_append, capsSum_rep _ _ (by simp [capsN])]
    simp [capsN]
  have hq' : qcount (E ++ (segV πW P17T24.levs τW (Amid j) s).map toEv) = j := by
    rw [qcount_append, qcount_noRows hn, hq, Nat.add_zero]
  obtain ⟨b1, b2, b3⟩ := rowsF_block ws (g := (P17T24.lvl j).gQuery) (exOK_D1 ws) hc hT hT1 hlev hpos
    (nxt πW P17T24.levs τW (Amid j) s) _ hq' (by rw [hcA, hcap, hsum]; omega)
  refine ⟨rowsF_append (rowsF_noRows hn) b1, ?_, ?_⟩
  · rw [List.map_append, qcount_append, qcount_noRows hn, b2]
  · rw [b3, hcA, hcap, hsum]

theorem rowsF_fin (s : AS) (E : List Ev) (hq : qcount E = 4) (hcap : s.1.caps.length = 5) :
    RowsF FDep E (segV πW P17T24.levs τW (P17T24.levelPart 4) s) := by
  rw [lp_fin, segV_append, segV_append]
  have hpc : ∀ it ∈ Afin, pcB it = true := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact allPc_rep _ _ (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl) it hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; rfl
  have hpt : ∀ it ∈ Tfin, pcB it = true :=
    allPc_rep _ _ (by
      intro x hx; simp only [rnd, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl)
  have hn := noRows_pc πW P17T24.levs τW _ hpc s
  have hcA := walk_caps πW P17T24.levs τW Afin s
  have hsum : (Afin.map capsN).sum = 0 := by
    rw [Afin, List.map_append, List.sum_append, capsSum_rep _ _ (by simp [capsN])]
    simp [capsN]
  have hq' : qcount (E ++ (segV πW P17T24.levs τW Afin s).map toEv) = 4 := by
    rw [qcount_append, qcount_noRows hn, hq, Nat.add_zero]
  obtain ⟨b1, -, -⟩ := rowsF_block ws (g := (P17T24.lvl 4).gQuery) (exOK_nil ws) (by norm_num) (by norm_num)
    (by norm_num) lev4 posAt4 (nxt πW P17T24.levs τW Afin s) _ hq' (by rw [hcA, hcap, hsum]; omega)
  exact rowsF_append (rowsF_noRows hn) (rowsF_append b1 (rowsF_noRows (noRows_pc πW P17T24.levs τW _ hpt _)))

/-- **Item 1 of N4-tail, V1's side**: V1's opening values carry `FDep` of the values before them. -/
theorem rowsF_segO : RowsF FDep [] (segO ws) := by
  have hc0 : (stAt ws preO).1.caps.length = 1 := by
    rw [stAt, walk_caps]
    have hp : ∀ it ∈ treePartT24 P17T24 ++ P17T24.spongePart ++ (P17T24.subT.typed ++ P17T24.subT.bus) ++ P17T24.ringPart,
        plainB it = true := by
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact List.all_eq_true.mp plain24 it hit
      · simp only [Shape.ringPart, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl
    have e : preO = P17T24.commitPart ++ (treePartT24 P17T24 ++ P17T24.spongePart ++ (P17T24.subT.typed ++ P17T24.subT.bus) ++
        P17T24.ringPart) := by
      simp only [preO, preR, preY, preS, preT, List.append_assoc]
    rw [e, List.map_append, List.sum_append, capsSum_plain hp, commitPart_eq]
    rfl
  unfold segO segAt
  rw [openPart_eq]
  rw [segV_append πW P17T24.levs τW (P17T24.levelPart 0), segV_append πW P17T24.levs τW (P17T24.levelPart 1),
    segV_append πW P17T24.levs τW (P17T24.levelPart 2), segV_append πW P17T24.levs τW (P17T24.levelPart 3)]
  obtain ⟨r0, q0, c0⟩ := rowsF_mid ws (j := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lev0
    posAt0 (stAt ws preO) [] rfl hc0
  have e1 : qcount ([] ++ (segV πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO)).map toEv) = 1 := by
    rw [List.nil_append, q0]
  obtain ⟨r1, q1, c1⟩ := rowsF_mid ws (j := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lev1
    posAt1 _ _ e1 c0
  have e2 := qcount_append ([] ++ (segV πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO)).map toEv)
    ((segV πW P17T24.levs τW (P17T24.levelPart 1) (nxt πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO))).map toEv)
  rw [e1, q1] at e2
  obtain ⟨r2, q2, c2⟩ := rowsF_mid ws (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lev2
    posAt2 _ _ e2 c1
  have e3 := qcount_append (([] ++ (segV πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO)).map toEv) ++
    (segV πW P17T24.levs τW (P17T24.levelPart 1) (nxt πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO))).map toEv)
    ((segV πW P17T24.levs τW (P17T24.levelPart 2) (nxt πW P17T24.levs τW (P17T24.levelPart 1)
      (nxt πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO)))).map toEv)
  rw [e2, q2] at e3
  obtain ⟨r3, q3, c3⟩ := rowsF_mid ws (j := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lev3
    posAt3 _ _ e3 c2
  have e4 := qcount_append ((([] ++ (segV πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO)).map toEv) ++
    (segV πW P17T24.levs τW (P17T24.levelPart 1) (nxt πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO))).map toEv) ++
    (segV πW P17T24.levs τW (P17T24.levelPart 2) (nxt πW P17T24.levs τW (P17T24.levelPart 1)
      (nxt πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO)))).map toEv)
    ((segV πW P17T24.levs τW (P17T24.levelPart 3) (nxt πW P17T24.levs τW (P17T24.levelPart 2) (nxt πW P17T24.levs τW
      (P17T24.levelPart 1) (nxt πW P17T24.levs τW (P17T24.levelPart 0) (stAt ws preO))))).map toEv)
  rw [e3, q3] at e4
  have r4 := rowsF_fin ws _ _ e4 c3
  exact rowsF_append r0 (rowsF_append r1 (rowsF_append r2 (rowsF_append r3 r4)))

end Levels

def midP (j : ℕ) : MidP where
  j := j
  g := (P17T24.lvl j).gFold
  ℓ := (P17T24.lvl j).fold
  ko := P17T24.nu (j + 1) - 1
  kq := (lvOf P17T24 j).d - 1
  t := (lvOf P17T24 j).t
  gO := (P17T24.lvl (j + 1)).gOod
  gQ := (P17T24.lvl j).gQuery
  ht := (P17T24.levs.getD (j + 1) default).ht
  wd := (P17T24.levs.getD (j + 1) default).wd
  lvN := (P17T24.lvl (j + 1)).lv
  wdI := QC.wdOf j
  lev := P17T24.lvl j

/-- The final level's index and parameters at `P17T24`. -/
def jF : ℕ := P17T24.levels.length - 1

def finPD : FinP where
  j := jF
  g := (P17T24.lvl jF).gFold
  ℓ := (P17T24.lvl jF).fold
  nf := P17T24.finalLen
  kq := (lvOf P17T24 jF).d - 1
  t := (lvOf P17T24 jF).t
  gq := (P17T24.lvl jF).gQuery
  gT := P17T24.gr.tail
  κ := P17T24.tail
  wdI := QC.wdOf jF
  lev := P17T24.lvl jF

theorem midOk (j : ℕ) (hj : j < jF) : MidOk P17T24.levs (lvOf P17T24) (midP j) := by
  have hj' : j < 4 := hj
  interval_cases j <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem finOk : FinOk P17T24.levs (lvOf P17T24) finPD :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem levelPart_mid (j : ℕ) (hj : j < jF) : P17T24.levelPart j = (midP j).items := by
  rw [lp_mid hj]
  simp [Amid, MidP.items, MidP.pre, MidP.ood, midP]

theorem levelPart_finD : P17T24.levelPart jF = finPD.items := by
  rw [show jF = 4 from rfl, lp_fin]
  simp [Afin, Tfin, FinP.items, FinP.pre, FinP.tl, finPD, jF]
  rfl

/-- The opening's lanes: after the ring part, then each level's end. -/
def aO : ℕ → ℕ
  | 0 => layEnd P17T24.ringPart aRing
  | j + 1 => (midP j).aEnd (aO j)

/-- **The opening's slots at `P17T24`** (CC's `layRounds`/`layTail` per mid level, `layFin`). -/
def layO : List QC.OEv :=
  (midP 0).lay (aO 0) ++ ((midP 1).lay (aO 1) ++ ((midP 2).lay (aO 2) ++ ((midP 3).lay (aO 3) ++
    finPD.lay (aO jF))))

section Slots

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6T24 ws)

include hw hM hpow in
/-- **The opening's slot facts** (`htail_of_cc`'s `hpW`, `heW` at `layW = layO`). -/
theorem open_slots : QC.PowLayO M layO ∧ QC.OEvMatch M layO ((segO ws).map toEv) := by
  have hS := streamOk24
  obtain ⟨-, -, -, w, hI, hL⟩ := split24 hw hM hpow
  rw [its24, List.flatMap_append] at hI
  -- the ring part
  obtain ⟨⟨I0, -, -⟩, l0⟩ := simO_plain hS hw hM hpow (L := P17T24.levs) (M := M) P17T24.ringPart
    (by intro it hit; simp only [Shape.ringPart, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl) hI
  rw [hL] at l0
  have hst : nxt (reassemble6 P6T24 (decode6 P6T24 ws)) P17T24.levs (decode6 P6T24 ws) P17T24.ringPart (stAt ws preR) =
      stAt ws preO := (stAt_append ws preR _).symm
  rw [hst] at I0
  have hop : P17T24.openPart = (midP 0).items ++ ((midP 1).items ++ ((midP 2).items ++
      ((midP 3).items ++ finPD.items))) := by
    rw [openPart_eq, levelPart_mid 0 (by decide), levelPart_mid 1 (by decide), levelPart_mid 2 (by decide),
      levelPart_mid 3 (by decide), show (4 : ℕ) = jF from rfl, levelPart_finD]
  rw [hop] at I0
  simp only [List.flatMap_append] at I0
  have c0 : ((stAt ws preO).1.caps.map (·.2)) = [((P17T24.levs.getD 0 default).ht, (P17T24.levs.getD 0 default).wd)] := by
    rw [stAt, walk_capsSh]
    have hp : ∀ it ∈ treePartT24 P17T24 ++ P17T24.spongePart ++ (P17T24.subT.typed ++ P17T24.subT.bus) ++ P17T24.ringPart,
        plainB it = true := by
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact List.all_eq_true.mp plain24 it hit
      · simp only [Shape.ringPart, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl
    have e : preO = P17T24.commitPart ++ (treePartT24 P17T24 ++ P17T24.spongePart ++ (P17T24.subT.typed ++ P17T24.subT.bus) ++
        P17T24.ringPart) := by
      simp only [preO, preR, preY, preS, preT, List.append_assoc]
    rw [e, List.flatMap_append, capsSh_plain hp, commitPart_eq]
    rfl
  obtain ⟨w1, T0, a1, c1⟩ := simO_mid hS hw hM hpow (midP 0) (midOk 0 (by decide)) I0 (by rw [c0]; rfl)
  obtain ⟨w2, T1, a2, c2⟩ := simO_mid hS hw hM hpow (midP 1) (midOk 1 (by decide)) T0.1
    (by rw [c1, c0]; rfl)
  obtain ⟨w3, T2, a3, c3⟩ := simO_mid hS hw hM hpow (midP 2) (midOk 2 (by decide)) T1.1
    (by rw [c2, c1, c0]; rfl)
  obtain ⟨w4, T3, a4, c4⟩ := simO_mid hS hw hM hpow (midP 3) (midOk 3 (by decide)) T2.1
    (by rw [c3, c2, c1, c0]; rfl)
  obtain ⟨w5, T4⟩ := simO_fin hS hw hM hpow finPD finOk (R := []) (inv_app_nil T3.1)
    (by rw [c4, c3, c2, c1, c0]; rfl)
  have T0' := simO_R (R' := ((midP 1).items ++ ((midP 2).items ++ ((midP 3).items ++ finPD.items))).flatMap
    (itOfs (lvOf P17T24)) ++ []) (by simp only [List.flatMap_append, List.append_nil]) T0
  have T1' := simO_R (R' := ((midP 2).items ++ ((midP 3).items ++ finPD.items)).flatMap
    (itOfs (lvOf P17T24)) ++ []) (by simp only [List.flatMap_append, List.append_nil]) T1
  have T2' := simO_R (R' := ((midP 3).items ++ finPD.items).flatMap (itOfs (lvOf P17T24)) ++ [])
    (by simp only [List.flatMap_append, List.append_nil]) T2
  have T := simO_append T0' (simO_append T1' (simO_append T2' (simO_append (simO_app_nil T3) T4)))
  rw [← l0] at T a1
  rw [show layEnd P17T24.ringPart (partLane24 preR) = aO 0 from rfl] at T a1
  rw [a1, show (midP 0).aEnd (aO 0) = aO 1 from rfl] at T a2
  rw [a2, show (midP 1).aEnd (aO 1) = aO 2 from rfl] at T a3
  rw [a3, show (midP 2).aEnd (aO 2) = aO 3 from rfl] at T a4
  rw [a4, show (midP 3).aEnd (aO 3) = aO jF from rfl] at T
  obtain ⟨-, e, p⟩ := T
  refine ⟨p, ?_⟩
  unfold segO segAt
  rw [hop]
  exact e

end Slots

theorem midIs0 : MidIs (midP 0) Whir.mid0.g 6 Whir.mid0.L.ko Whir.mid0.L.kq Whir.mid0.L.t Whir.mid0.gO
    Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem midIs1 : MidIs (midP 1) Whir.mid1.g 4 Whir.mid1.L.ko Whir.mid1.L.kq Whir.mid1.L.t Whir.mid1.gO
    Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem midIs2 : MidIs (midP 2) Whir.mid2.g 4 Whir.mid2.L.ko Whir.mid2.L.kq Whir.mid2.L.t Whir.mid2.gO
    Whir.mid2.gQ Whir.mid2.ht Whir.mid2.wd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem midIs3 : MidIs (midP 3) Whir.mid3.g 4 Whir.mid3.L.ko Whir.mid3.L.kq Whir.mid3.L.t Whir.mid3.gO
    Whir.mid3.gQ Whir.mid3.ht Whir.mid3.wd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem finIs : FinIs finPD (2 ^ 2 + 4) 2 29 2 Whir.finD.g Whir.finD.gq 2 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- All five level offsets, the ring start and the two commitment fields use one geometry. -/
theorem checkedOffsets24 :
    (inpD24.aRing = aRing ∧ inpD24.z0 = Dep.inpD.z0 ∧ inpD24.y0 = Dep.inpD.y0) ∧
    (aO 0 = inpD24.aL 0 ∧ aO 1 = inpD24.aL 1 ∧ aO 2 = inpD24.aL 2 ∧
      aO 3 = inpD24.aL 3 ∧ aO 4 = inpD24.aL 4) := by
  decide +kernel

/-- **N4-split's opening lanes are CC's** (`inpD.aL`). -/
theorem aO_eq : ∀ j ≤ jF, aO j = inpD24.aL j :=
  fun j hj ↦ by
    change j ≤ 4 at hj
    have hs := checkedOffsets24.2
    interval_cases j
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
    · exact hs.2.2.2.1
    · exact hs.2.2.2.2

set_option maxRecDepth 8000 in
/-- **`layO` is the CC part's level layouts at `inpD`** (`ccG_tail`'s). -/
theorem layO_eq : layO =
    (QC.layRounds 10 6 (inpD24.aL 0) ++ QC.layTail 6 17 19 117 (P17T24.lvl 0) (QC.wdOf 0) Whir.mid0.ht
        Whir.mid0.wd (P17T24.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (inpD24.aL 0 + 27 * 6)) ++
    ((QC.layRounds 10 4 (inpD24.aL 1) ++ QC.layTail 4 13 7 56 (P17T24.lvl 1) (QC.wdOf 1) Whir.mid1.ht
        Whir.mid1.wd (P17T24.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (inpD24.aL 1 + 27 * 4)) ++
    ((QC.layRounds 10 4 (inpD24.aL 2) ++ QC.layTail 4 9 3 28 (P17T24.lvl 2) (QC.wdOf 2) Whir.mid2.ht
        Whir.mid2.wd (P17T24.lvl 3).lv Whir.mid2.gO Whir.mid2.gQ (inpD24.aL 2 + 27 * 4)) ++
    ((QC.layRounds 10 4 (inpD24.aL 3) ++ QC.layTail 4 5 3 28 (P17T24.lvl 3) (QC.wdOf 3) Whir.mid3.ht
        Whir.mid3.wd (P17T24.lvl 4).lv Whir.mid3.gO Whir.mid3.gQ (inpD24.aL 3 + 27 * 4)) ++
    QC.layFin (2 ^ 2 + 4) 2 29 2 (P17T24.lvl 4) 32 10 10 2 4 (inpD24.aL 4)))) := by
  rw [layO, MidP.lay_of _ midIs0, MidP.lay_of _ midIs1, MidP.lay_of _ midIs2, MidP.lay_of _ midIs3,
    FinP.lay_of _ finIs, aO_eq 0 (by decide), aO_eq 1 (by decide), aO_eq 2 (by decide), aO_eq 3 (by decide),
    aO_eq jF le_rfl]
  rfl


#print axioms ring_slots
#print axioms open_slots
#print axioms rowsF_segO
#print axioms layO_eq

end Lvm6.Node.Split24
