import S2Accepted

/-! ## S2Block: 5-round (`f = 32`, `Segment 36`, `Round 5/4/3/2/0`) BEEP seed & fold capture
(`Block2L`, `seed_run2L`, `seed_capture2L`, `folds_run2L`, `capture2L`, `Seeded2L`, `Folded2L`,
`folded_run2L`), plus 2-layer `AuthAt2L`, `Early2L`, `Last2L`, `Execution2L`, `Run2L`, `execution2L`. -/

namespace Packed674.S2.Exec2L
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.CompactB Lvm6.Balanced Adaptive
open LeanVM.Parameters Packed674 Packed674.Wire Packed674.BEEP
open Packed674.Machine Packed674.Machine.Future
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.TrialDraw2L
open Packed674.S2.Recover10 Packed674.S2.Verifier2L Packed674.S2.Replay2L Packed674.S2.Accepted2L
open Lvm6.Balanced.Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

/-! ### 1. 6-sample × 6-draw (`36` queries) seed capture (`seed_run2L`, `seed_capture2L`) -/

def axes5 (s : Sample) : Probe 5 := (s.z.toE2, axes 5 s.weights)

def fullProbes2L (fields : Fin 36 → E2) (i : Fin 6) : Probe 5 :=
  let p := BEEP.packProbes 4 6 fields i
  (p.1, Fin.cons (BEEP.packPadding 4 6 fields i) p.2)

def probeFull2L (d : Draw 6) : Probe 5 :=
  (Wire.fieldOf (d 0), Fin.cons (Wire.fieldOf (d 1)) fun j : Fin 4 =>
    Wire.fieldOf (d ⟨2 + j.val, by omega⟩))

def fullRead2L (cs : List Sample) (p : Probe 5) : Prop :=
  ∃ s ∈ cs, p = axes5 s

theorem full_to_read2L {cs : List Sample} {fields : Fin 36 → E2} {i : Fin 6}
    (h : fullRead2L cs (fullProbes2L fields i)) :
    readIn cs (BEEP.packProbes 4 6 fields i) := by
  obtain ⟨s, hs, eq⟩ := h
  refine ⟨s, hs, Prod.ext ?_ ?_⟩
  · simpa only [fullProbes2L, axes5] using congrArg Prod.fst eq
  · simpa only [fullProbes2L, axes5, axes, Fin.tail_cons] using
      congrArg Fin.tail (congrArg Prod.snd eq)

def flatten2L (u : Fin 6 → Draw 6) : Draw 36 := fun j =>
  u ⟨j.val / 6, by omega⟩ ⟨j.val % 6, by omega⟩

def six2L (ds : Draw 36) (i : Fin 6) : Draw 6 := fun j =>
  ds ⟨i.val * 6 + j.val, by omega⟩

theorem six2L_flatten2L (u : Fin 6 → Draw 6) : six2L (flatten2L u) = u := by
  funext i j
  unfold six2L flatten2L
  congr 2 <;> dsimp <;> omega

theorem pack_flatten2L (u : Fin 6 → Draw 6) (i : Fin 6) :
    BEEP.packProbes 4 6 (Wire.fieldOf ∘ flatten2L u) i =
      (Wire.fieldOf (u i 0), fun j : Fin 4 => Wire.fieldOf (u i ⟨2 + j.val, by omega⟩)) := by
  refine Prod.ext ?_ ?_
  · change Wire.fieldOf (u ⟨(i.val * 6) / 6, _⟩ ⟨(i.val * 6) % 6, _⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  · funext j
    change Wire.fieldOf (u ⟨(i.val * 6 + 2 + j.val) / 6, _⟩ ⟨(i.val * 6 + 2 + j.val) % 6, _⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega

theorem full_flatten2L (u : Fin 6 → Draw 6) (i : Fin 6) :
    fullProbes2L (Wire.fieldOf ∘ flatten2L u) i = probeFull2L (u i) := by
  have one : BEEP.packPadding 4 6 (Wire.fieldOf ∘ flatten2L u) i = Wire.fieldOf (u i 1) := by
    change Wire.fieldOf (u ⟨(i.val * 6 + 1) / 6, _⟩ ⟨(i.val * 6 + 1) % 6, _⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  rw [fullProbes2L, probeFull2L, pack_flatten2L, one]

theorem join_six {L : Log} {q : ByteArray} {e endState : Digest} {n : Nat}
    {ds : Draw 6} {xs : Draw (n + 6)}
    (head : Finish L q e ds)
    (pref : ∀ i : Fin 6, xs ⟨i.val, by omega⟩ = ds i)
    (tail : Finish L (digestBytes e) endState (fun i : Fin n => xs ⟨6 + i.val, by omega⟩)) :
    Finish L q endState xs := by
  simp only [Finish] at head ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, last⟩ := head
  change digestBytes (ds 5) = digestBytes e at last
  rw [← last] at tail
  change (q, xs ⟨0, _⟩) ∈ L ∧ (digestBytes (xs ⟨0, _⟩), xs ⟨1, _⟩) ∈ L ∧
    (digestBytes (xs ⟨1, _⟩), xs ⟨2, _⟩) ∈ L ∧ (digestBytes (xs ⟨2, _⟩), xs ⟨3, _⟩) ∈ L ∧
    (digestBytes (xs ⟨3, _⟩), xs ⟨4, _⟩) ∈ L ∧ (digestBytes (xs ⟨4, _⟩), xs ⟨5, _⟩) ∈ L ∧
    Finish L (digestBytes (xs ⟨5, _⟩)) endState (fun i : Fin n => xs ⟨i.val + 6, by omega⟩)
  have tail_eq : (fun i : Fin n => xs ⟨i.val + 6, by omega⟩) =
      fun i : Fin n => xs ⟨6 + i.val, by omega⟩ := by
    funext i; congr 1; apply Fin.ext; dsimp; omega
  have hp (j : Nat) (hj : j < 6) : xs ⟨j, by omega⟩ = ds ⟨j, hj⟩ := pref ⟨j, hj⟩
  rw [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide),
    hp 4 (by decide), hp 5 (by decide), tail_eq]
  exact ⟨h0, h1, h2, h3, h4, h5, tail⟩

theorem six_finish2L {L : Log} {q : ByteArray} {endState : Digest} (u : Fin 6 → Draw 6) (e₀ e₁ e₂ e₃ e₄ : Digest)
    (h₀ : Finish L q e₀ (u 0))
    (h₁ : Finish L (digestBytes e₀) e₁ (u 1))
    (h₂ : Finish L (digestBytes e₁) e₂ (u 2))
    (h₃ : Finish L (digestBytes e₂) e₃ (u 3))
    (h₄ : Finish L (digestBytes e₃) e₄ (u 4))
    (h₅ : Finish L (digestBytes e₄) endState (u 5)) :
    Finish L q endState (flatten2L u) := by
  refine join_six (n := 30) h₀ (by intro i; fin_cases i <;> rfl) ?_
  refine join_six (n := 24) h₁ (by intro i; fin_cases i <;> rfl) ?_
  refine join_six (n := 18) h₂ (by intro i; fin_cases i <;> rfl) ?_
  refine join_six (n := 12) h₃ (by intro i; fin_cases i <;> rfl) ?_
  refine join_six (n := 6) h₄ (by intro i; fin_cases i <;> rfl) ?_
  convert h₅ using 1
  funext i
  fin_cases i <;> rfl

def sampleOf2L (d : Draw 6) : Sample := ⟨BEEP.val (d 0), List.ofFn (BEEP.val ∘ Fin.tail d), 0⟩

def rawSamples2L (ds : Draw 36) : Array Sample :=
  let f := sampleOf2L ∘ six2L ds
  #[f 0, f 1, f 2, f 3, f 4, f 5]

def seedSamples2L (ds : Draw 36) (buf : ByteArray) : Array Sample :=
  BEEP.targets (List.range' 0 6) (rawSamples2L ds) buf

def seedStep2L (_ : Nat) (ss : Array Sample) : Read (ForInStep (Array Sample)) := do
  let d ← Wire.advance
  let s ← Wire.sample (BEEP.val d) 5
  return .yield (ss.push s)

variable {L : Log} {c t : Cursor}

theorem sample6 {q : ByteArray} {z : FE2} {s : Sample}
    (mem : (q, c.st) ∈ L) (empty : c.pending = .empty) (he : Wire.fieldOf c.st = z.toE2)
    (run : Success L (Wire.sample z 5) c s t) :
    ∃ ds : Draw 6, Finish L q t.st ds ∧ t.pending = .empty ∧
      axes5 s = probeFull2L ds ∧ ds 0 = c.st ∧ s = sampleOf2L ds := by
  obtain ⟨d, h, emp, zs, ws, zero⟩ := BEEP.sample empty run
  refine ⟨consDraw c.st d, finish_cons mem h, emp, ?_, rfl, ?_⟩
  case refine_2 =>
    have e : z = BEEP.val c.st := FE2.toE2_injective he.symm
    rw [sampleOf2L, consDraw, Fin.cons_zero, Fin.tail_cons, ← e, ← ws, ← zs, ← zero]
  rw [axes5, probeFull2L, zs, ws, ← he]
  refine Prod.ext rfl ?_
  change axes 5 (List.ofFn (BEEP.val ∘ d)) = _
  rw [axes]
  apply congrArg₂ Fin.cons
  · rw [List.ofFn_succ, List.headD_cons]; rfl
  funext j
  rw [axis_val]
  have idx : (⟨2 + j.val, by omega⟩ : Fin 6) = j.succ.succ := Fin.ext (by simp; omega)
  rw [idx, consDraw, Fin.cons_succ]

theorem one_seed2L {ss : Array Sample} {out : ForInStep (Array Sample)} {j : Nat}
    (empty : c.pending = .empty) (h : Success L (seedStep2L j ss) c out t) :
    ∃ s ds, out = .yield (ss.push s) ∧ Finish L (digestBytes c.st) t.st ds ∧
      t.pending = .empty ∧ axes5 s = probeFull2L ds ∧ s = sampleOf2L ds := by
  unfold seedStep2L at h
  obtain ⟨d, u, hd, h⟩ := success_bind h
  obtain ⟨s, w, hs, ret⟩ := success_bind h
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  obtain ⟨mem, rfl⟩ := advance_ok hd
  rw [empty, ByteArray.append_empty] at mem
  obtain ⟨ds, fin, emp, axis, _, exactSample⟩ :=
    sample6 (c := { c with st := d, pending := .empty }) (z := BEEP.val d) mem rfl rfl hs
  exact ⟨s, ds, rfl, fin, emp, axis, exactSample⟩

theorem seed_loop2L {q : ByteArray} {s₀ : Sample} {d₀ : Draw 6}
    (start : Finish L q c.st d₀) (empty : c.pending = .empty)
    (head : axes5 s₀ = probeFull2L d₀) (exact₀ : s₀ = sampleOf2L d₀)
    {out : Array Sample} (h : Success L (forIn [:5] #[s₀] seedStep2L) c out t) :
    ∃ ds : Draw 36, Finish L q t.st ds ∧ t.pending = .empty ∧ ds 0 = d₀ 0 ∧
      out = rawSamples2L ds ∧ ∀ i, fullRead2L out.toList (fullProbes2L (Wire.fieldOf ∘ ds) i) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  change Success L (forIn [0, 1, 2, 3, 4] #[s₀] seedStep2L) c out t at h
  rw [List.forIn_cons] at h
  obtain ⟨y₁, u₁, h₁, h⟩ := success_bind h
  obtain ⟨s₁, d₁, rfl, a₁, p₁, z₁, exact₁⟩ := one_seed2L empty h₁
  dsimp only at h; rw [List.forIn_cons] at h
  obtain ⟨y₂, u₂, h₂, h⟩ := success_bind h
  obtain ⟨s₂, d₂, rfl, a₂, p₂, z₂, exact₂⟩ := one_seed2L p₁ h₂
  dsimp only at h; rw [List.forIn_cons] at h
  obtain ⟨y₃, u₃, h₃, h⟩ := success_bind h
  obtain ⟨s₃, d₃, rfl, a₃, p₃, z₃, exact₃⟩ := one_seed2L p₂ h₃
  dsimp only at h; rw [List.forIn_cons] at h
  obtain ⟨y₄, u₄, h₄, h⟩ := success_bind h
  obtain ⟨s₄, d₄, rfl, a₄, p₄, z₄, exact₄⟩ := one_seed2L p₃ h₄
  dsimp only at h; rw [List.forIn_cons] at h
  obtain ⟨y₅, u₅, h₅, h⟩ := success_bind h
  obtain ⟨s₅, d₅, rfl, a₅, p₅, z₅, exact₅⟩ := one_seed2L p₄ h₅
  dsimp only at h; rw [List.forIn_nil] at h
  obtain ⟨eq, eqt⟩ := pure_ok h
  subst out t
  let seq : Fin 6 → Draw 6 := ![d₀, d₁, d₂, d₃, d₄, d₅]
  have fin := six_finish2L seq c.st u₁.st u₂.st u₃.st u₄.st start a₁ a₂ a₃ a₄ a₅
  refine ⟨flatten2L seq, fin, p₅, rfl, ?_, ?_⟩
  · rw [rawSamples2L, six2L_flatten2L, exact₀, exact₁, exact₂, exact₃, exact₄, exact₅]; rfl
  intro i
  rw [full_flatten2L]
  fin_cases i
  · exact ⟨s₀, by simp, head.symm⟩
  · exact ⟨s₁, by simp, z₁.symm⟩
  · exact ⟨s₂, by simp, z₂.symm⟩
  · exact ⟨s₃, by simp, z₃.symm⟩
  · exact ⟨s₄, by simp, z₄.symm⟩
  · exact ⟨s₅, by simp, z₅.symm⟩

private theorem preserved2L (ss : Array Sample) (j : Nat) (y : FE2) :
    (ss.modify j fun s => { s with target := y }).toList.map axes5 = ss.toList.map axes5 := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList,
    Array.getElem_modify]
  split <;> rfl

theorem put_targets2L (js : List Nat) (ss out : Array Sample)
    (h : Success L (forIn js ss BEEP.putTarget) c out t) :
    t.st = c.st ∧ out.toList.map axes5 = ss.toList.map axes5 := by
  induction js generalizing c ss with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl⟩
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v, u, hv, h⟩ := success_bind h
    unfold BEEP.putTarget at hv
    obtain ⟨y, e, hy, ret⟩ := success_bind hv
    obtain ⟨rfl, rfl⟩ := pure_ok ret
    unfold Wire.field at hy
    obtain ⟨bs, a, ha, ret⟩ := success_bind hy
    obtain ⟨rfl, rfl⟩ := pure_ok ret
    obtain ⟨_, _, _, rfl⟩ := take_ok ha
    obtain ⟨same, eq⟩ := ih _ h
    exact ⟨same, eq.trans (preserved2L _ _ _)⟩

theorem seed_capture2L {l : Layer2L} {initial : Digest × Array Sample}
    (h : Success L (trialSeed2L l) c initial t) (ha : Anchored L c.st) :
    ∃ seg : BEEP.Segment 36, seg.Observed L l.seedPrice ∧ seg.query = Wire.seedQuery c ∧
      Machine.Chain L seg.query ∧ Finish L seg.query t.st seg.draw ∧
      initial.2 = seedSamples2L seg.draw t.pending ∧
      ∀ i, fullRead2L initial.2.toList (fullProbes2L seg.fields i) := by
  unfold trialSeed2L at h
  obtain ⟨cap, u, hcap, h⟩ := success_bind h
  obtain ⟨z, v, hz, h⟩ := success_bind h
  obtain ⟨s, w, hs, h⟩ := success_bind h
  obtain ⟨ss, r, loop, h⟩ := success_bind h
  obtain ⟨out, last, fields, ret⟩ := success_bind h
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  obtain ⟨_, rfl, _, rfl⟩ := take_ok hcap
  obtain ⟨_, hm, paid, eq, _, _, empty⟩ := group_ok hz
  have mem : (Wire.seedQuery c, v.st) ∈ L := by simpa only [Wire.seedQuery, Nat.add_assoc] using hm
  obtain ⟨d₀, start, ew, head, first, raw⟩ := sample6 (c := v) (z := z) mem empty eq hs
  obtain ⟨ds, fin, empty', initialFact, raws, read⟩ := seed_loop2L start ew head raw loop
  change Success L (forIn [:6] ss BEEP.putTarget) r out t at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
  obtain ⟨st, targets_eq⟩ := put_targets2L _ _ _ fields
  obtain ⟨buf, hbuf, hexact⟩ := BEEP.targets_exact _ _ _ fields
  rw [empty', ByteArray.empty_append] at hbuf
  have eqq : ds 0 = v.st := initialFact.trans first
  have hpaid : Wire.ticket (ds 0) < Wire.fee l.seedPrice := eqq ▸ paid
  refine ⟨⟨Wire.seedQuery c, ds⟩, ⟨fin.record, hpaid⟩, rfl, ha.extend _, ?_, ?_, ?_⟩
  · simpa [st] using fin
  · rw [hexact, hbuf, raws]; rfl
  · intro i
    obtain ⟨x, hx, hax⟩ := read i
    have hmem : fullProbes2L (Wire.fieldOf ∘ ds) i ∈ out.toList.map axes5 := by
      rw [targets_eq]
      exact List.mem_map.mpr ⟨x, hx, hax.symm⟩
    obtain ⟨x', hx', hax'⟩ := List.mem_map.mp hmem
    exact ⟨x', hx', hax'.symm⟩

theorem seed_run2L {l : Layer2L} {initial : Digest × Array Sample}
    (h : Success L (trialSeed2L l) c initial t) (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k + 136 ∧ t.pending.size = 96 ∧ initial.2.size = 6 := by
  unfold trialSeed2L at h
  obtain ⟨cap, u, hcap, h⟩ := success_bind h
  obtain ⟨z, v, hz, h⟩ := success_bind h
  obtain ⟨s, w, hs, h⟩ := success_bind h
  obtain ⟨ss, r, loop, h⟩ := success_bind h
  obtain ⟨out, last, fields, ret⟩ := success_bind h
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  obtain ⟨_, rfl, _, rfl⟩ := take_ok hcap
  obtain ⟨_, hm, _, _, hp, hk, he⟩ := group_ok hz
  obtain ⟨hw, pw, kw, ew⟩ := sample_run hs ⟨_, a.extend _, hm⟩ he
  have hstart : Anchored L r.st ∧ r.pi = c.pi ∧ r.k = c.k + 40 ∧ r.pending = .empty := by
    refine range_ok loop (fun _ b => Anchored L b.st ∧ b.pi = c.pi ∧ b.k = c.k + 40 ∧ b.pending = .empty)
      ⟨hw, pw.trans hp, kw.trans hk, ew⟩ ?_
    intro _ _ _ b e y hb run
    obtain ⟨d, p, hd, run⟩ := success_bind run
    obtain ⟨z', q, hq, ret'⟩ := success_bind run
    obtain ⟨rfl, rfl⟩ := pure_ok ret'
    obtain ⟨ha', _, empty⟩ := advance_chain hb.1 hd
    obtain ⟨hq', pq, kq, eq'⟩ := sample_run hq ha' empty
    rw [(advance_ok hd).2] at pq kq
    exact ⟨⟨_, rfl⟩, hq', pq.trans hb.2.1, kq.trans hb.2.2.1, eq'⟩
  have hfin : Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k + (40 + 6 * 16) ∧ t.pending.size = 6 * 16 := by
    refine range_ok fields (fun i b => Anchored L b.st ∧ b.pi = c.pi ∧
      b.k = c.k + (40 + i * 16) ∧ b.pending.size = i * 16)
      ⟨hstart.1, hstart.2.1, hstart.2.2.1, by rw [hstart.2.2.2]; rfl⟩ ?_
    intro i _ _ b e y hb run
    obtain ⟨f, p, hf, ret'⟩ := success_bind run
    obtain ⟨rfl, rfl⟩ := pure_ok ret'
    unfold Wire.field at hf
    obtain ⟨bytes, q, hq, ret'⟩ := success_bind hf
    rw [(pure_ok ret').2, (take_ok hq).2.2.2]
    refine ⟨⟨_, rfl⟩, hb.1, hb.2.1, ?_, ?_⟩
    · dsimp; rw [hb.2.2.1]; omega
    · dsimp; rw [ByteArray.size_append, hb.2.2.2, (take_ok hq).2.2.1]; omega
  have hsz : out.size = 6 := by
    change Success L (forIn [:6] ss BEEP.putTarget) r out t at fields
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
    have hmap := congrArg List.length (BEEP.put_targets _ _ _ fields).2
    simp only [List.length_map, Array.length_toList] at hmap
    have hss : ss.size = 6 := by
      have mem : (Wire.seedQuery c, v.st) ∈ L := by simpa only [Wire.seedQuery, Nat.add_assoc] using hm
      obtain ⟨d₀, start, ew', head, _, raw⟩ := sample6 (c := v) (z := z) mem he (by
        obtain ⟨_, _, _, eq, _, _, _⟩ := group_ok hz; exact eq) hs
      obtain ⟨ds, _, _, _, raws, _⟩ := seed_loop2L start ew' head raw loop
      rw [raws]; rfl
    exact hmap.trans hss
  exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2, hsz⟩

/-! ### 2. 5-round fold capture (`Block2L`, `folds_run2L`, `capture2L`) -/

def priceAt2L (l : Layer2L) (j : Nat) : Nat := (l.trialPrices)[j]?.getD 0

theorem price_list2L (l : Layer2L) :
    l.trialPrices.toList =
      [priceAt2L l 0, priceAt2L l 1, priceAt2L l 2, priceAt2L l 3, priceAt2L l 4] := by
  cases l <;> decide

theorem price_eq_cuts2L (k : Fin 2) (i : Fin 5) :
    priceAt2L (Replay2L.tree2L k) i.val =
      JointPrice2L.cuts k i + 2 + (if i.val < 4 then JointPrice2L.seed k else 0) := by
  fin_cases k <;> fin_cases i <;> decide

theorem seedPrice_eq2L (k : Fin 2) : (Replay2L.tree2L k).seedPrice = JointPrice2L.seed k := by
  fin_cases k <;> decide

def roundStep2L (price : Nat) (s : RState) : Read (ForInStep RState) :=
  match Std.Stream.next? s.2.2.2 with
  | none => pure (.done s)
  | some (j, next) => do
    let v ← takeBytes ((10 + j) * 16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    let cs := s.1.push (a, b)
    let t := updateTarget s.2.2.1 a b (Array.ofFn fun i : Fin 4 => readE v (16 * i.val))
    let ss := s.2.1.mapIdx fun i s => s.step a b (readE v (64 + 16 * i))
    if j < 4 then
      let fresh ← advance
      let s' ← Wire.sample (readE ⟨fresh.toArray⟩ 0) (4 - j)
      let y ← Wire.field
      return .yield (cs, ss.push { s' with target := y }, t, next)
    else
      return .yield (cs, ss, t, next)

structure StepResult2L {n : Nat} (e : BEEP.Round n) (L : Log) (price j : Nat) (c t : Cursor)
    (s z : RState) : Prop where
  seen : e.segment.Observed L price
  layout : e.Layout L j c t s.2.1
  next : z.2.2.2 = [j + 1 : 5]
  pair : z.1 = s.1.push e.pairFE
  checks : e.data.cs = s.2.1.toList
  claim : z.2.2.1.toE2 = e.data.next s.2.2.1.toE2 (e.a.toE2, e.b.toE2)

theorem live_round2L {price j m : Nat} {s : RState} {out : ForInStep RState}
    (run : Success L (roundStep2L price s) c out t)
    (ha : Anchored L c.st) (range : s.2.2.2 = [j : 5]) (small : j < 4) (hm : 4 - j = m + 1) :
    ∃ (z : RState) (e : BEEP.Round (m + 2)), out = .yield z ∧ StepResult2L e L price j c t s z ∧
      BEEP.Fresh e z.2.1.toList ∧ t.pending.size = 16 ∧
      z.2.1.toList = e.out ++ [e.fresh t.pending] ∧
      t.pi = c.pi ∧ t.k = c.k + (10 + j) * 16 + 24 := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j, [j + 1 : 5]) := by
    rw [range]; interval_cases j <;> rfl
  unfold roundStep2L at run
  simp only [nxt] at run
  obtain ⟨v, u, hu, run⟩ := success_bind run
  obtain ⟨a, w, hw, run⟩ := success_bind run
  obtain ⟨d, r, hd, run⟩ := success_bind run
  obtain ⟨_, _, len, rfl⟩ := take_ok hu
  obtain ⟨sz, mem, paid, eq, hp, hk, emp⟩ := group_ok hw
  obtain ⟨md, rfl⟩ := advance_ok hd
  rw [emp, ByteArray.append_empty] at md
  rw [ite_eq_left small] at run
  obtain ⟨f, b, hb, run⟩ := success_bind run
  obtain ⟨x, g, hx, run⟩ := success_bind run
  obtain ⟨y, p, hy, ret⟩ := success_bind run
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  obtain ⟨mf, rfl⟩ := advance_ok hb
  rw [ByteArray.append_empty] at mf
  rw [hm] at hx
  obtain ⟨ds, fin, eg, ex, wx, _⟩ := BEEP.sample rfl hx
  have hw_anch : Anchored L w.st := ⟨_, ha.extend _, mem⟩
  have hd_anch : Anchored L d := ⟨_, by simpa only [ByteArray.append_empty] using hw_anch.extend .empty, md⟩
  have hf_anch : Anchored L f := ⟨_, by simpa only [ByteArray.append_empty] using hd_anch.extend .empty, mf⟩
  obtain ⟨_, pg, kg, _⟩ := sample_run hx hf_anch rfl
  unfold Wire.field at hy
  obtain ⟨bytes, q, hq, ret⟩ := success_bind hy
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  obtain ⟨_, _, size, rfl⟩ := take_ok hq
  let nonce := c.pi.extract (c.k + (10 + j) * 16) (c.k + (10 + j) * 16 + 8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : BEEP.Segment (m + 2 + 2) := ⟨query, consDraw w.st (consDraw d (consDraw f ds))⟩
  let e : BEEP.Round (m + 2) := ⟨BEEP.data s.2.1 v, z, a, BEEP.val d, Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query g.st z.draw :=
    finish_cons mem (finish_cons md (finish_cons mf fin))
  refine ⟨_, e, rfl, ⟨⟨endDraw.record, paid⟩, ⟨ha.extend _, endDraw,
    v, nonce, len, ?_, rfl, rfl⟩, rfl, rfl, rfl, update_correct _ _ _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only at sz; unfold nonce; rw [ByteArray.size_extract]; omega
  · refine ⟨[{ x with target := readE bytes 0 }], ?_, ?_⟩
    · dsimp only; rw [Array.toList_push, BEEP.advance_eq]; rfl
    · exact BEEP.fresh_probe f ds _ ex wx
  · dsimp only; rw [ByteArray.size_append, eg, size]; rfl
  · dsimp only
    rw [Array.toList_push, BEEP.advance_eq, eg, ByteArray.empty_append]
    simp only [BEEP.Round.fresh, e, z, consDraw, Fin.tail_cons, Fin.cons_zero]
    cases x; simp only at ex wx; subst_vars; rfl
  · dsimp only at pg hp ⊢; exact pg.trans hp
  · dsimp only at kg hk ⊢; rw [kg, hk]

theorem last_round2L {price : Nat} {s : RState} {out : ForInStep RState}
    (run : Success L (roundStep2L price s) c out t)
    (ha : Anchored L c.st) (range : s.2.2.2 = [4 : 5]) :
    ∃ (z : RState) (e : BEEP.Round 0), out = .yield z ∧ StepResult2L e L price 4 c t s z ∧
      z.2.1.toList = e.out ∧ t.pending = .empty ∧
      t.pi = c.pi ∧ t.k = c.k + (10 + 4) * 16 + 8 := by
  have nxt : Std.Stream.next? s.2.2.2 = some (4, [5 : 5]) := by rw [range]; rfl
  unfold roundStep2L at run
  simp only [nxt] at run
  obtain ⟨v, u, hu, run⟩ := success_bind run
  obtain ⟨a, w, hw, run⟩ := success_bind run
  obtain ⟨d, r, hd, run⟩ := success_bind run
  obtain ⟨_, _, len, rfl⟩ := take_ok hu
  obtain ⟨sz, mem, paid, eq, hp, hk, emp⟩ := group_ok hw
  obtain ⟨md, rfl⟩ := advance_ok hd
  rw [emp, ByteArray.append_empty] at md
  rw [ite_eq_right (by decide : ¬ (4 : Nat) < 4)] at run
  obtain ⟨rfl, rfl⟩ := pure_ok run
  let nonce := c.pi.extract (c.k + (10 + 4) * 16) (c.k + (10 + 4) * 16 + 8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : BEEP.Segment 2 := ⟨query, consDraw w.st (consDraw d Fin.elim0)⟩
  let e : BEEP.Round 0 := ⟨BEEP.data s.2.1 v, z, a, BEEP.val d, Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query d z.draw :=
    finish_cons mem (finish_cons md (show Finish L (digestBytes d) d Fin.elim0 from rfl))
  refine ⟨_, e, rfl, ⟨⟨endDraw.record, paid⟩, ⟨ha.extend _, endDraw,
    v, nonce, len, ?_, rfl, rfl⟩, rfl, rfl, rfl, update_correct _ _ _ _⟩,
    BEEP.advance_eq _ _ _ _, rfl, hp, by dsimp only at hk ⊢; rw [hk]⟩
  dsimp only at sz; unfold nonce; rw [ByteArray.size_extract]; omega

structure Block2L where
  seed : BEEP.Segment 36
  first : BEEP.Round 5
  second : BEEP.Round 4
  third : BEEP.Round 3
  fourth : BEEP.Round 2
  last : BEEP.Round 0
  probes : ∀ i, readAt first.data (BEEP.packProbes 4 6 seed.fields i)
  link₀ : BEEP.Joined (m := 3) first second
  link₁ : BEEP.Joined (m := 2) second third
  link₂ : BEEP.Joined (m := 1) third fourth
  link₃ : BEEP.Joined (m := 0) fourth last

def Block2L.challenges (b : Block2L) : Array (FE2 × FE2) :=
  #[b.first.pairFE, b.second.pairFE, b.third.pairFE, b.fourth.pairFE, b.last.pairFE]

def Block2L.claim (b : Block2L) (t : E2) : E2 :=
  let t₀ := b.first.data.next t (b.first.a.toE2, b.first.b.toE2)
  let t₁ := b.second.data.next t₀ (b.second.a.toE2, b.second.b.toE2)
  let t₂ := b.third.data.next t₁ (b.third.a.toE2, b.third.b.toE2)
  let t₃ := b.fourth.data.next t₂ (b.fourth.a.toE2, b.fourth.b.toE2)
  b.last.data.next t₃ (b.last.a.toE2, b.last.b.toE2)

def Block2L.Observed (b : Block2L) (L : Log) (k : Fin 2) : Prop :=
  b.seed.Observed L (JointPrice2L.seed k) ∧
  b.first.segment.Observed L (priceAt2L (Replay2L.tree2L k) 0) ∧
  b.second.segment.Observed L (priceAt2L (Replay2L.tree2L k) 1) ∧
  b.third.segment.Observed L (priceAt2L (Replay2L.tree2L k) 2) ∧
  b.fourth.segment.Observed L (priceAt2L (Replay2L.tree2L k) 3) ∧
  b.last.segment.Observed L (priceAt2L (Replay2L.tree2L k) 4)

def Block2L.Layout (b : Block2L) (L : Log) (c t : Cursor) (samples : Array Sample) : Prop :=
  ∃ u v w x : Cursor, ∃ s₁ s₂ s₃ s₄ : Array Sample,
    b.first.Layout L 0 c u samples ∧
    b.second.Layout L 1 u v s₁ ∧
    b.third.Layout L 2 v w s₂ ∧
    b.fourth.Layout L 3 w x s₃ ∧
    b.last.Layout L 4 x t s₄ ∧
    u.pending.size = 16 ∧
    v.pending.size = 16 ∧
    w.pending.size = 16 ∧
    x.pending.size = 16 ∧
    t.pending = .empty ∧
    b.second.data.cs = b.first.out ++ [b.first.fresh u.pending] ∧
    b.third.data.cs = b.second.out ++ [b.second.fresh v.pending] ∧
    b.fourth.data.cs = b.third.out ++ [b.third.fresh w.pending] ∧
    b.last.data.cs = b.fourth.out ++ [b.fourth.fresh x.pending]

theorem capture2L {k : Fin 2} {cs : Array (FE2 × FE2)} {ss samples : Array Sample} {y target : FE2}
    (h : Success L (trialFolds2L (Replay2L.tree2L k) samples target) c (cs, ss, y) t)
    (ha : Anchored L c.st)
    (seg : BEEP.Segment 36) (seen : seg.Observed L (Replay2L.tree2L k).seedPrice)
    (read : ∀ i, readIn samples.toList (BEEP.packProbes 4 6 seg.fields i)) :
    ∃ b : Block2L, b.Observed L k ∧ b.Layout L c t samples ∧ b.seed = seg ∧
      b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      ss.size = samples.size + 4 ∧ t.pi = c.pi ∧ t.k = c.k + 1064 ∧ t.pending = .empty ∧
      Anchored L t.st := by
  rw [seedPrice_eq2L k] at seen
  let l := Replay2L.tree2L k
  unfold trialFolds2L at h
  obtain ⟨out, last, loop, ret⟩ := success_bind h
  change Success L (forIn l.trialPrices (#[], samples, target, [:5]) roundStep2L) c out last at loop
  rw [← Array.forIn_toList, price_list2L, List.forIn_cons] at loop
  obtain ⟨x₀, u, h₀, loop⟩ := success_bind loop
  obtain ⟨s₀, e₀, rfl, a₀, f₀, p₀, c₀, pi₀, k₀⟩ := live_round2L h₀ ha (j := 0) (m := 3) rfl (by decide) rfl
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₁, v, h₁, loop⟩ := success_bind loop
  obtain ⟨s₁, e₁, rfl, a₁, f₁, p₁, c₁, pi₁, k₁⟩ :=
    live_round2L h₁ (a₀.layout.finish.anchor a₀.layout.chain) (j := 1) (m := 2) a₀.next (by decide) rfl
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₂, w, h₂, loop⟩ := success_bind loop
  obtain ⟨s₂, e₂, rfl, a₂, f₂, p₂, c₂, pi₂, k₂⟩ :=
    live_round2L h₂ (a₁.layout.finish.anchor a₁.layout.chain) (j := 2) (m := 1) a₁.next (by decide) rfl
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₃, x, h₃, loop⟩ := success_bind loop
  obtain ⟨s₃, e₃, rfl, a₃, f₃, p₃, c₃, pi₃, k₃⟩ :=
    live_round2L h₃ (a₂.layout.finish.anchor a₂.layout.chain) (j := 3) (m := 0) a₂.next (by decide) rfl
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₄, f, h₄, loop⟩ := success_bind loop
  obtain ⟨s₄, e₄, rfl, a₄, end₄, emp₄, pi₄, k₄⟩ :=
    last_round2L h₄ (a₃.layout.finish.anchor a₃.layout.chain) a₃.next
  dsimp only at loop; rw [List.forIn_nil] at loop
  obtain ⟨eqOut, eqLast⟩ := pure_ok loop
  subst out last
  have cfg := (pure_ok ret).1
  have eq_cs : cs = s₄.1 := congrArg Prod.fst cfg
  have eq_ss : ss = s₄.2.1 := congrArg (fun z => z.2.1) cfg
  have eq_y : y = s₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  rw [(pure_ok ret).2, eq_cs, eq_ss, eq_y]
  have probe : ∀ i, readAt e₀.data (BEEP.packProbes 4 6 seg.fields i) := by
    intro i; rw [readAt_iff, a₀.checks]; exact read i
  have j₀ : BEEP.Joined (m := 3) e₀ e₁ := by rw [BEEP.Joined, a₁.checks]; exact f₀
  have j₁ : BEEP.Joined (m := 2) e₁ e₂ := by rw [BEEP.Joined, a₂.checks]; exact f₁
  have j₂ : BEEP.Joined (m := 1) e₂ e₃ := by rw [BEEP.Joined, a₃.checks]; exact f₂
  have j₃ : BEEP.Joined (m := 0) e₃ e₄ := by rw [BEEP.Joined, a₄.checks]; exact f₃
  let b : Block2L := ⟨seg, e₀, e₁, e₂, e₃, e₄, probe, j₀, j₁, j₂, j₃⟩
  have hsz : s₄.2.1.size = samples.size + 4 := by
    have hs4 := congrArg List.length end₄
    have hs3 := congrArg List.length (a₄.checks.trans c₃)
    have hs2 := congrArg List.length (a₃.checks.trans c₂)
    have hs1 := congrArg List.length (a₂.checks.trans c₁)
    have hs0 := congrArg List.length (a₁.checks.trans c₀)
    have ha0 := congrArg List.length a₀.checks
    simp only [Array.length_toList, List.length_append, List.length_singleton,
      BEEP.Round.out, Adaptive.advance, List.length_map, List.length_zipIdx] at hs4 hs3 hs2 hs1 hs0 ha0
    omega
  refine ⟨b, ⟨seen, a₀.seen, a₁.seen, a₂.seen, a₃.seen, a₄.seen⟩,
    ⟨u, v, w, x, _, _, _, _, a₀.layout, a₁.layout, a₂.layout, a₃.layout, a₄.layout,
     p₀, p₁, p₂, p₃, emp₄,
     a₁.checks.trans c₀, a₂.checks.trans c₁, a₃.checks.trans c₂, a₄.checks.trans c₃⟩,
    rfl, a₀.checks, ?_, end₄.symm, ?_, hsz,
    pi₄.trans (pi₃.trans (pi₂.trans (pi₁.trans pi₀))),
    by rw [k₄, k₃, k₂, k₁, k₀], emp₄, a₄.layout.finish.anchor a₄.layout.chain⟩
  · rw [a₄.pair, a₃.pair, a₂.pair, a₁.pair, a₀.pair]; rfl
  · rw [a₄.claim, a₃.claim, a₂.claim, a₁.claim, a₀.claim]; rfl

/-! ### 3. `Seeded2L`, `Folded2L`, `AuthAt2L`, `Early2L`, `Last2L`, `Execution2L`, `execution2L` -/

structure Seeded2L (L : Log) (k : Fin 2) (init : Digest × Array Sample) (c t : Cursor) : Prop where
  source : Success L (trialSeed2L (Replay2L.tree2L k)) c init t ∧ Anchored L c.st

structure Folded2L (L : Log) (k : Fin 2) (s : PartialOpening2L) (c u : Cursor)
    (b : Block2L) (ss : Array Sample) (y : FE2) : Prop where
  run : Success L (trialFolds2L (Replay2L.tree2L k) s.next.2 s.target) c (b.challenges, ss, y) u
  seen : b.Observed L k
  layout : b.Layout L c u s.next.2
  seed : ∃ i j, Success L (trialSeed2L (Replay2L.tree2L k)) i s.next j ∧ Anchored L i.st ∧
    b.seed.query = Wire.seedQuery i ∧ Machine.Chain L b.seed.query ∧ Finish L b.seed.query j.st b.seed.draw
  probes : ∀ i, fullRead2L b.first.data.cs (fullProbes2L b.seed.fields i)
  input : b.first.data.cs = s.next.2.toList
  output : b.last.out = ss.toList
  claim : b.claim s.target.toE2 = y.toE2
  size : ss.size = 10
  pi : u.pi = c.pi
  k : u.k = c.k + 1064
  pending : u.pending = .empty
  anchored : Anchored L u.st

theorem folded_run2L {k : Fin 2} {s : PartialOpening2L} {i j c u : Cursor}
    {cs : Array (FE2 × FE2)} {ss : Array Sample} {y : FE2}
    (seed : Seeded2L L k s.next i j) (anchor : Anchored L c.st)
    (h : Success L (trialFolds2L (Replay2L.tree2L k) s.next.2 s.target) c (cs, ss, y) u) :
    ∃ b, Folded2L L k s c u b ss y ∧ b.challenges = cs ∧ b.seed.query = Wire.seedQuery i ∧
      s.next.2 = seedSamples2L b.seed.draw j.pending := by
  obtain ⟨hi, ai⟩ := seed.source
  obtain ⟨seg, seen, query, chain, finish, exactTargets, read⟩ := seed_capture2L hi ai
  have hsz6 := (seed_run2L hi ai).2.2.2.2
  obtain ⟨b, observed, layout, es, input, ch, out, claim, hss, hpi, hk, hp, hanch⟩ :=
    capture2L h anchor seg seen (fun i => full_to_read2L (read i))
  subst seg cs
  exact ⟨b, ⟨h, observed, layout, ⟨i, j, hi, ai, query, chain, finish⟩,
    by rw [input]; exact read, input, out, claim, by omega, hpi, hk, hp, hanch⟩,
    rfl, query, exactTargets⟩

theorem take_raw2L {c t : Cursor} {n : Nat} {b : ByteArray} (h : Success L (takeBytes n false) c b t) :
    c.k + n ≤ c.pi.size ∧ b = c.pi.extract c.k (c.k + n) ∧ b.size = n ∧
      t = { c with k := c.k + n } := by
  unfold takeBytes at h
  obtain ⟨cur, u0, hget, h⟩ := success_bind h
  have hc0 : cur = c ∧ u0 = c := by
    change some (some c, c) = some (some cur, u0) at hget
    cases hget; exact ⟨rfl, rfl⟩
  rw [hc0.1, hc0.2] at h
  obtain ⟨_, u1, hgrd, h⟩ := success_bind h
  have hsz : c.k + n ≤ c.pi.size ∧ u1 = c := by
    by_cases hp : c.k + n ≤ c.pi.size
    · have h' : Success L (pure () : Read Unit) c () u1 := by simpa only [guard, hp, ↓reduceIte] using hgrd
      exact ⟨hp, (pure_ok h').2⟩
    · have h' : Success L (failure : Read Unit) c () u1 := by simpa only [guard, hp, ↓reduceIte] using hgrd
      change some (none, c) = some (some (), u1) at h'
      cases h'
  rw [hsz.2] at h
  obtain ⟨_, u2, hset, h⟩ := success_bind h
  change some (some (), { c with k := c.k + n, pending := c.pending }) = some (some (), u2) at hset
  cases hset
  obtain ⟨hb, ht⟩ := pure_ok h
  exact ⟨hsz.1, hb, by rw [hb, ByteArray.size_extract]; omega, ht⟩

private theorem morePositions_anchor {l : Layer2L} {n : Nat} {a d : Digest} {ps out : List Nat}
    (ha : Anchored L a) (h : (TrialDraw2L.morePositions l n a ps).runLog L = some (out, d)) :
    Anchored L d := by
  induction n generalizing a ps with
  | zero =>
    simp only [TrialDraw2L.morePositions, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ ha
  | succ n ih =>
    unfold TrialDraw2L.morePositions at h
    obtain ⟨b, hb, hr⟩ := Layer.query_inv h
    have hch : Machine.Chain L (digestBytes a) := by
      simpa only [ByteArray.append_empty] using ha.extend .empty
    exact ih ⟨_, hch, hb⟩ hr

theorem trialDraw_anchor2L {l : Layer2L} {a d : Digest} {nonce : ByteArray} {ps : List Nat}
    (ha : Anchored L a) (h : (trialDraw l a nonce).runLog L = some (some (ps, d))) :
    Anchored L d := by
  unfold trialDraw at h
  split at h
  · obtain ⟨b, hb, hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨⟨out, z⟩, hmore, hret⟩ := bind_inv hr
      simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      exact morePositions_anchor ⟨_, ha.extend nonce, hb⟩ hmore
    · simp [OProg.runLog] at hr
  · simp [OProg.runLog] at h

theorem trialOpenRows_state2L {l : Layer2L} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start : Nat} {ps : List Nat} {live : Packed674.Layer.Live}
    {rows : Array Sample} {v : Nat × Array Sample}
    (h : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some v, t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ t.k = c.k + ps.length * 496 ∧
      t.pending = c.pending ++ c.pi.extract c.k (c.k + ps.length * 496) := by
  induction ps generalizing live rows c with
  | nil =>
    unfold trialOpenRows at h
    obtain ⟨res, _, hret⟩ := bind_inv h
    cases res with
    | none => simp [OProg.runLog] at hret
    | some stop =>
      simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at hret
      obtain ⟨_, rfl⟩ := hret
      refine ⟨rfl, rfl, by simp, ?_⟩
      simp
  | cons p ps ih =>
    unfold trialOpenRows at h
    split at h
    · obtain ⟨x, _, h⟩ := bind_inv h
      change (match readRow2L l cs poly x c with
        | none => OProg.ret (none, c)
        | some (row, c') => OProg.query (l.leafQuery p row) fun d =>
          match Packed674.Layer.insert (l.leaf p) d live with
          | none => OProg.ret (none, c')
          | some xs => trialOpenRows l root cs poly start ps xs (collectRow cs x row rows) c').runLog L =
        some (some v, t) at h
      cases hrr : readRow2L l cs poly x c with
      | none => rw [hrr] at h; simp [OProg.runLog] at h
      | some rc =>
        obtain ⟨row, c'⟩ := rc
        rw [hrr] at h
        obtain ⟨d, _, h⟩ := Layer.query_inv h
        cases hins : Packed674.Layer.insert (l.leaf p) d live with
        | none => rw [hins] at h; simp [OProg.runLog] at h
        | some xs =>
          rw [hins] at h
          have hc' : c.k + 496 ≤ c.pi.size ∧ c'.st = c.st ∧ c'.pi = c.pi ∧
              c'.k = c.k + 496 ∧ c'.pending = c.pending ++ c.pi.extract c.k (c.k + 496) := by
            cases l with
            | first =>
              by_cases hsz : c.k + 496 ≤ c.pi.size
              · simp only [readRow2L, readRowL0, guard, hsz, ↓reduceIte, bind, pure, Option.bind,
                  Option.some.injEq, Prod.mk.injEq] at hrr
                rw [← hrr.2]; exact ⟨hsz, rfl, rfl, rfl, rfl⟩
              · simp only [readRow2L, readRowL0, guard, hsz, ↓reduceIte, failure, Alternative.failure,
                  bind, Option.bind] at hrr
                cases hrr
            | last =>
              by_cases hsz : c.k + 496 ≤ c.pi.size
              · simp only [readRow2L, readRowL1, guard, hsz, ↓reduceIte, bind, pure, Option.bind] at hrr
                cases hres : restore32 x cs poly (c.pi.extract c.k (c.k + 496)) with
                | none => simp [hres] at hrr
                | some out =>
                  simp only [hres, Option.some.injEq, Prod.mk.injEq] at hrr
                  rw [← hrr.2]; exact ⟨hsz, rfl, rfl, rfl, rfl⟩
              · simp only [readRow2L, readRowL1, guard, hsz, ↓reduceIte, failure, Alternative.failure,
                  bind, Option.bind] at hrr
                cases hrr
          obtain ⟨hst, hpi, hk, hpend⟩ := ih h
          refine ⟨hst.trans hc'.2.1, hpi.trans hc'.2.2.1, ?_, ?_⟩
          · rw [hk, hc'.2.2.2.1, List.length_cons]; omega
          · rw [hpend, hc'.2.2.2.2, hc'.2.2.1, hc'.2.2.2.1, ByteArray.append_assoc,
              ByteArray.extract_append_extract, Nat.min_eq_left (by omega),
              Nat.max_eq_right (by omega), List.length_cons]
            congr 2; omega
    · simp [OProg.runLog] at h

structure Request2L where
  cursor : Cursor
  state : Digest
  nonce : ByteArray

structure AuthAt2L (L : Log) (l : Layer2L) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) (req : Request2L) (out : Array Sample) (w : Cursor) : Prop where
  anchor : Anchored L req.cursor.st
  mem : (digestBytes req.cursor.st ++ req.cursor.pending, req.state) ∈ L
  run : ∃ n, Success L (trialRows2L l root cs poly)
    { req.cursor with st := req.state, pending := .empty } (n, out) w
  draw : ∃ ps z, (trialDraw l req.state req.nonce).runLog L = some (some (ps, z)) ∧
    ps.length = l.draws ∧
    Evidence2L l root L cs poly ps
      { req.cursor with k := req.cursor.k + 8, st := z, pending := .empty } #[] out
  finish : Anchored L w.st

theorem auth_of_rows2L {l : Layer2L} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {c u w : Cursor} {d : Digest} {n : Nat} {out : Array Sample}
    (ha : Anchored L c.st) (hadv : Success L advance c d u)
    (hrows : Success L (trialRows2L l root cs poly) u (n, out) w) :
    ∃ req : Request2L, req.cursor = c ∧ req.state = d ∧
      AuthAt2L L l root cs poly req out w := by
  obtain ⟨hmem, rfl⟩ := advance_ok hadv
  obtain ⟨nonce, u1, ps, z, hnonce, hdraw, hlen, hopen⟩ := rows_trace2L hrows
  obtain ⟨_, hnonce_eq, _, rfl⟩ := take_raw2L hnonce
  have hd : Anchored L d := ⟨_, ha.extend _, hmem⟩
  have hz : Anchored L z := trialDraw_anchor2L hd hdraw
  have hst := (trialOpenRows_state2L hopen).1
  have hev := (trialOpenRows_evidence2L hopen).2
  refine ⟨⟨c, d, nonce⟩, rfl, rfl, ha, hmem, ⟨n, hrows⟩, ⟨ps, z, hdraw, hlen, hev⟩, ?_⟩
  simpa only [hst] using hz

structure Early2L where
  block : Block2L
  tail : Array FE2
  highBytes : ByteArray
  highValid : highBlock5 highBytes 0 = true ∧
    tail = Array.ofFn fun i : Fin 5 => readE highBytes (16 * i.val)
  seedCur : Cursor
  request : Request2L
  groupStart : Cursor
  ss : Array Sample
  y : FE2
  r : FE2
  rows : Array Sample

def Early2L.samples (e : Early2L) : List Sample := e.ss.toList ++ e.rows.toList

structure EarlyAt2L (L : Log) (s z : PartialOpening2L) (i j c w : Cursor) (e : Early2L) : Prop where
  seed : Seeded2L L 0 s.next i j
  seedQuery : e.block.seed.query = Wire.seedQuery i
  link : ∃ u, Folded2L L 0 s c u e.block e.ss e.y ∧
    Success L (takeBytes 80) u e.highBytes e.seedCur ∧
    Seeded2L L 1 z.next e.seedCur e.request.cursor
  auth : AuthAt2L L .first s.next.1 e.block.challenges #[] e.request e.rows e.groupStart
  group : Success L (group (10 + Layer2L.first.draws)) e.groupStart e.r w
  next : z = advanceClaim2L s e.block.challenges e.ss e.y e.highBytes z.next e.rows e.r

structure Last2L where
  block : Block2L
  ss : Array Sample
  y : FE2
  tag : ByteArray
  raw0 : ByteArray
  raw1 : ByteArray
  rPoly : Array FE2
  dTag : Digest
  tagCur : Cursor
  postRaw : Cursor
  rows : Array Sample

structure LastAt2L (L : Log) (lambda : FE2) (s : PartialOpening2L) (i j c w : Cursor)
    (eq : Equation) (e : Last2L) : Prop where
  seed : Seeded2L L 1 s.next i j
  seedQuery : e.block.seed.query = Wire.seedQuery i
  fold : Folded2L L 1 s c e.tagCur e.block e.ss e.y
  atTag : e.tagCur.k = tagOffset ∧ e.tagCur.pending.isEmpty = true ∧ e.ss.size = omittedCount
  reads : ∃ u1 u2,
    Success L (takeBytes 32 false) e.tagCur e.tag u1 ∧
    Success L (takeBytes 1024 false) u1 e.raw0 u2 ∧
    Success L (takeBytes 4480 false) u2 e.raw1 e.postRaw
  checked : Recover10.checked e.ss (Array.ofFn fun idx : Fin terminalSize =>
    if idx.val < omittedOffset then readE e.raw0 (16 * idx.val)
    else if idx.val < omittedOffset + omittedCount then 0
    else readE e.raw1 (16 * (idx.val - omittedOffset - omittedCount))) = some e.rPoly
  guarded : highBlock5 (e.raw0 ++ ((List.range omittedCount).foldl
    (fun b idx => b ++ bytesE e.rPoly[omittedOffset + idx]!) ByteArray.empty) ++ e.raw1)
    (Projection2L.numBands * 16) = true
  logged : (Recover10.taggedQuery354 (digestBytes e.tagCur.st ++
    (e.raw0 ++ ((List.range omittedCount).foldl
      (fun b idx => b ++ bytesE e.rPoly[omittedOffset + idx]!) ByteArray.empty) ++ e.raw1))
    e.tag).runLog L = some (some e.dTag)
  rows : ∃ n, Success L (trialRows2L .last s.next.1 e.block.challenges e.rPoly)
    { e.postRaw with st := e.dTag, pending := .empty } (n, e.rows) w
  drawn : ∃ nonce u ps z,
    Success L (takeBytes 8 false) { e.postRaw with st := e.dTag, pending := .empty } nonce u ∧
    (trialDraw .last u.st nonce).runLog L = some (some (ps, z)) ∧
    ps.length = Layer2L.last.draws ∧
    Evidence2L .last s.next.1 L e.block.challenges e.rPoly ps
      { u with st := z, pending := .empty } #[] e.rows
  endCur : w.k = pathStart2L ∧ w.path = w.pi.size
  eqDef : eq = equation2L s lambda e.block.challenges e.y e.rPoly

structure Execution2L where
  answers : ByteArray
  u : Cursor
  lambda : FE2
  v : Cursor
  first : Early2L
  a : PartialOpening2L
  i : Cursor
  last : Last2L
  w : Cursor

def Execution2L.blocks (e : Execution2L) : Fin 2 → Array (FE2 × FE2)
  | 0 => e.first.block.challenges
  | 1 => e.last.block.challenges

structure Run2L (L : Log) (i j c : Cursor) (goal : FE2) (initial : Digest × Array Sample)
    (eq : Equation) (e : Execution2L) : Prop where
  answers : Success L (takeBytes 48) c e.answers e.u
  mix : Success L (group 4) e.u e.lambda e.v
  first : EarlyAt2L L (start2L initial goal e.answers e.lambda) e.a i j e.v e.i e.first
  last : LastAt2L L e.lambda e.a e.first.seedCur e.first.request.cursor e.i e.w eq e.last

theorem execution2L {L : Log} {i j c t : Cursor} {goal : FE2}
    {initial : Digest × Array Sample} {eq : Equation}
    (seed0 : Seeded2L L 0 initial i j) (anchor : Anchored L c.st)
    (trace : OpeningTrace2L L goal initial c eq t) :
    ∃ e : Execution2L, Run2L L i j c goal initial eq e ∧ e.w = t := by
  obtain ⟨answers, u, lambda, v, a, w, hans, hmix, hearly, hlast⟩ := trace
  have hu_anch : Anchored L u.st := by rw [(take_ok hans).2.2.2]; exact anchor
  have hv_anch : Anchored L v.st := by
    obtain ⟨_, hmem, _⟩ := group_ok hmix
    exact ⟨_, hu_anch.extend _, hmem⟩
  -- Early layer (L0)
  obtain ⟨cs0, ss0, y0, u0, high0, v0, next1, w1, d0, wd0, out0, z0, r0,
    hfold0, hhigh0, hnz0, hseed1, hadv0, hrows0, hgrp0, ha_eq⟩ := hearly
  obtain ⟨b0, hf0, rfl, hsq0, _⟩ :=
    folded_run2L (k := 0) (s := start2L initial goal answers lambda) seed0 hv_anch hfold0
  have hv0_anch : Anchored L v0.st := by rw [(take_ok hhigh0).2.2.2]; exact hf0.anchored
  have hseed1_s : Seeded2L L 1 next1 v0 w1 := ⟨hseed1, hv0_anch⟩
  have hw1_anch : Anchored L w1.st := (seed_run2L hseed1 hv0_anch).1
  obtain ⟨req0, hreq0_c, hreq0_s, hauth0⟩ := auth_of_rows2L hw1_anch hadv0 hrows0
  subst hreq0_c
  have hw_anch : Anchored L w.st := by
    obtain ⟨_, hmem, _⟩ := group_ok hgrp0
    exact ⟨_, hauth0.finish.extend _, hmem⟩
  have hanext : a.next = next1 := by rw [← ha_eq]; rfl
  let e0 : Early2L :=
    ⟨b0, Array.ofFn fun idx : Fin 5 => readE high0 (16 * idx.val), high0, ⟨hnz0, rfl⟩,
     v0, req0, z0, ss0, y0, r0, out0.2⟩
  have he0 : EarlyAt2L L (start2L initial goal answers lambda) a i j v w e0 :=
    ⟨seed0, hsq0, ⟨u0, hf0, hhigh0, hanext ▸ hseed1_s⟩, hauth0, hgrp0, ha_eq.symm.trans (by rw [hanext])⟩
  -- Last layer (L1)
  obtain ⟨cs1, ss1, y1, u1, tag, tu1, raw0, tu2, raw1, tv, rPoly, dTag, out1, wt,
    hfold1, huk, hup, hss1, htag, hraw0, hraw1, hchk, hnz1, hlog1, hrows1, hwk, hwp, heq1, htw⟩ := hlast
  obtain ⟨b1, hf1, rfl, hsq1, _⟩ := folded_run2L (k := 1) (s := a) (hanext ▸ hseed1_s) hw_anch hfold1
  obtain ⟨nonce1, nu1, ps1, z1, hnonce1, hdraw1, hlen1, hopen1⟩ := rows_trace2L hrows1
  have hev1 := (trialOpenRows_evidence2L hopen1).2
  have hnu1_emp : nu1.pending = .empty := by rw [(take_raw2L hnonce1).2.2.2]
  rw [hnu1_emp] at hev1
  let e1 : Last2L := ⟨b1, ss1, y1, tag, raw0, raw1, rPoly, dTag, u1, tv, out1.2⟩
  have he1 : LastAt2L L lambda a v0 req0.cursor w wt eq e1 :=
    ⟨hanext ▸ hseed1_s, hsq1, hf1, ⟨huk, hup, hss1⟩, ⟨tu1, tu2, htag, hraw0, hraw1⟩, hchk, hnz1,
     hlog1, ⟨out1.1, hrows1⟩, ⟨nonce1, nu1, ps1, z1, hnonce1, hdraw1, hlen1, hev1⟩,
     ⟨hwk, hwp⟩, heq1.symm⟩
  exact ⟨⟨answers, u, lambda, v, e0, a, w, e1, wt⟩, ⟨hans, hmix, he0, he1⟩, htw.symm⟩

end
end Packed674.S2.Exec2L
