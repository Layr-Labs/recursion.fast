import FocusBinding
namespace Lvm6.FocusWire
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

def relevant (q : ByteArray) : Bool := q.size == 69 || q.size == 261
def history (L : Log) : List Entry :=
  ((L.filter fun e => relevant e.1).map project).reverse
theorem history_len (L : Log) : (history L).length ≤ L.length := by
  simp only [history,List.length_reverse,List.length_map]
  exact List.length_filter_le _ _
theorem in_history {L : Log} {e : ByteArray × Digest} (he : e ∈ L) (hr : relevant e.1) :
    project e ∈ history L :=
  List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨he,hr⟩))

theorem ht_focus {t : ℕ} (ht : t < 3) : height widths t = 26-t := by
  interval_cases t <;> decide +kernel
theorem pos_focus {t d : ℕ} (ht : t < 3) (hd : d ≤ 26-t) : 1 ≤ bits t d := by
  have h : ∀ i : Fin 3, ∀ k : Fin 27, k.val ≤ 26-i.val → 1 ≤ bits i k := by decide +kernel
  exact h ⟨t,ht⟩ ⟨d,by omega⟩ hd

theorem clean_node {L : Log} {t d j pos : ℕ} (ht : t < 3) (hd : d ≤ 26-t)
    (hj : j < 2^d) (hp : j = pos / 2^(26-t-d))
    (top : topBinding widths (history L))
    (clean : pos ∉ affected widths t (history L))
    {e f : ByteArray × Digest} (he : e ∈ L) (hf : f ∈ L)
    (re : relevant e.1) (rf : relevant f.1)
    (ha : (project e).address = ⟨t,d,j⟩) (hb : (project f).address = ⟨t,d,j⟩)
    (eq : masked (bits t d) e.2 = masked (bits t d) f.2) :
    project e = project f := by
  have mem := in_history he re
  have mem' := in_history hf rf
  have hk : keep (bits t d) (project e).answer = keep (bits t d) (project f).answer := by
    change keep _ (asWord e.2) = keep _ (asWord f.2)
    rw [← mask_keep,← mask_keep,eq]
  by_cases hz : d = 0
  · apply top _ (.inl hz) _ mem _ mem' ha hb
    simp only [label, hz, ↓reduceIte]
    simp only [bits,hz,↓reduceIte,keep,Nat.mod_eq_of_lt (project e).answer.isLt,
      Nat.mod_eq_of_lt (project f).answer.isLt] at hk
    exact hk
  have hw : width widths ⟨t,d,j⟩ = bits t d := by simp [width,bits,hz]
  by_cases hi : 224 ≤ bits t d
  · apply top _ (.inr (hw.symm ▸ hi)) _ mem _ mem' ha hb
    simp only [label,hz,↓reduceIte,hw]
    exact hk
  have hv : eligible widths (project e).address := by
    rw [ha,eligible,hw]
    exact ⟨by change 1 ≤ d; omega,by change d ≤ height widths t; rwa [ht_focus ht],
      hj,pos_focus ht hd,by omega⟩
  by_contra ne
  have hit := collision _ _ hv (hb.trans ha.symm) (by rw [ha,hw]; exact hk) ne mem mem'
  rw [ha] at hit
  apply clean
  apply hit
  simp only [descendants,ht_focus ht,Finset.mem_image,Finset.mem_range]
  exact ⟨pos % 2^(26-t-d),Nat.mod_lt _ (by positivity),by rw [hp,mul_comm]; exact Nat.div_add_mod _ _⟩

theorem found_mem {L : Log} {q : ByteArray} {e : ByteArray × Digest}
    (h : (L.find? fun z => z.1 = q) = some e) : (q,e.2) ∈ L := by
  have hq := List.find?_some h
  have he : e.1 = q := of_decide_eq_true hq
  rw [← he]
  exact List.mem_of_find?_eq_some h

theorem climb_binding {L : Log} {t pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    (top : topBinding widths (history L))
    (clean : pos ∉ affected widths t (history L))
    {n k : ℕ} (len : n+k = 26-t) {a b root : Digest} {xs ys : List Digest}
    (ha : ClimbLog L t (26-t) n k pos a xs root)
    (hb : ClimbLog L t (26-t) n k pos b ys root) :
    masked (bits t n) a = masked (bits t n) b := by
  induction n generalizing k a b xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp [ClimbLog] at ha hb ; rw [ha,hb]
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ha
    | cons x xs =>
      cases ys with
      | nil => exact False.elim hb
      | cons y ys =>
        obtain ⟨e,he,ea⟩ := ha
        obtain ⟨f,hf,fb⟩ := hb
        have eq := ih (by omega : n+(k+1)=26-t) ea fb
        have hj : pos >>> (k+1) < 2^n := by
          rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
            show n+(k+1)=26-t by omega]
          exact hp
        have hd : 26-t-1-k=n := by omega
        rw [hd] at he hf
        have px := project_branch ht (by omega : n ≤ 26) hj a x e.2 (pos.testBit k)
        have py := project_branch ht (by omega : n ≤ 26) hj b y f.2 (pos.testBit k)
        have same := clean_node ht (by omega : n ≤ 26-t) hj
          (by rw [Nat.shiftRight_eq_div_pow,show 26-t-n=k+1 by omega]) top clean
          (found_mem he) (found_mem hf)
          (by cases pos.testBit k <;> simp [relevant,branchInputMchg,show ∀ x : Digest, (Lvm.digestBytes x).size = 32 from fun x => x.size_toArray,show ∀ i j k, (header i j k false).size = 5 from fun _ _ _ => rfl])
          (by cases pos.testBit k <;> simp [relevant,branchInputMchg,show ∀ x : Digest, (Lvm.digestBytes x).size = 32 from fun x => x.size_toArray,show ∀ i j k, (header i j k false).size = 5 from fun _ _ _ => rfl]) px.1 py.1 eq
        apply asWord_inj
        exact px.2.symm.trans ((congrArg (fun z : Entry => if pos.testBit k then z.right else z.left)
          same).trans py.2)

theorem prefix_binding {L : Log} {t : ℕ} (ht : t < 3) (top : topBinding widths (history L))
    {a b : Prefix} (hp : a.position < 2^(26-t)) (same : a.position = b.position)
    (clean : a.position ∉ affected widths t (history L)) (root : a.current = b.current)
    (ha : PrefixOk L t (26-t) 256 (26-t) a)
    (hb : PrefixOk L t (26-t) 256 (26-t) b) :
    a.row.data.toList = b.row.data.toList := by
  obtain ⟨la,_,e,he,ea⟩ := ha
  obtain ⟨lb,_,f,hf,fb⟩ := hb
  rw [← same,← root] at fb
  rw [← same] at hf
  have eq := climb_binding ht hp top clean (Nat.add_zero _) ea fb
  have leaf (row : ByteArray) (ans : Digest) :
      (project (leafInputMchg t a.position row,ans)).address = ⟨t,26-t,a.position⟩ := by
    simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append]
    exact parse_header row.data.toList ht (by omega) hp true
  have id := clean_node ht (le_refl _) hp (by simp) top clean (found_mem he) (found_mem hf)
    (by simp [relevant,leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl])
    (by simp [relevant,leafInputMchg,lb,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl])
    (leaf _ _) (leaf _ _) eq
  have body := congrArg Entry.body id
  simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append] at body
  exact List.append_cancel_right body
#print axioms prefix_binding
def conflictingRows (L : Log) (t pos : ℕ) : Prop :=
  pos < 2^(26-t) ∧ ∃ a b : Prefix,
    a.position = pos ∧ b.position = pos ∧ a.current = b.current ∧
    PrefixOk L t (26-t) 256 (26-t) a ∧ PrefixOk L t (26-t) 256 (26-t) b ∧
    a.row.data.toList ≠ b.row.data.toList

def excess (L : Log) : Prop :=
  ∃ t < 3, ∃ xs : Finset ℕ, Focus.deltaA t < xs.card ∧ ∀ x ∈ xs, conflictingRows L t x

theorem no_excess (L : Log) (size : L.length ≤ 2^96)
    (safe : total widths (history L) < 1) : ¬ excess L := by
  have len : (history L).length ≤ 2^96 := (history_len L).trans size
  obtain ⟨risk_ok,top⟩ := sound_parts len safe
  rintro ⟨t,ht,xs,hcard,hxs⟩
  have sub : xs ⊆ affected widths t (history L) := by
    intro x hx
    obtain ⟨hp,a,b,ha,hb,hroot,h1,h2,hne⟩ := hxs x hx
    subst x
    by_contra clean
    exact hne (prefix_binding ht top hp hb.symm clean hroot h1 h2)
  exact not_lt.mpr ((Finset.card_le_card sub).trans (focus_bound _ t ht len risk_ok)) hcard
#print axioms no_excess
noncomputable section
open Classical Finset
def digestWord : Digest ≃ HashBits.Word :=
  Equiv.ofBijective asWord ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨asWord_inj,by rw [fintype_card_digest,Fintype.card_fin]⟩)
def charge (L : Log) : ℝ := total widths (history L)

theorem charge_step (L : Log) (q : ByteArray) (hs : L.length < 2^96) :
    (∑ a : Digest, charge (L ++ [(q,a)])) ≤
      (charge L + (if relevant q then 1024/2^139 else 0))*2^256 := by
  by_cases hr : relevant q
  · let e := project (q,default)
    have extend (a : Digest) : history (L ++ [(q,a)]) =
        {e with answer := digestWord a} :: history L := by
      simp only [history,List.filter_append,List.filter_cons,hr,↓reduceIte,List.filter_nil,
        List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.singleton_append]
      rfl
    have step := total_step (ws:=widths) (l:=history L) e (lt_of_le_of_lt (history_len L) hs)
    simp only [charge,extend,hr,↓reduceIte]
    rw [Equiv.sum_comp digestWord (fun a => total widths ({e with answer := a} :: history L)),mul_comm]
    refine step.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
    split
    · exact le_rfl
    · split <;> norm_num
  · have stay (a : Digest) : history (L ++ [(q,a)]) = history L := by
      simp [history,hr]
    simp only [charge,stay,hr,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
#print axioms charge_step

def rowRisk (bad : Log → Prop) (ask : Log → Option ByteArray) : ℕ → Log → ℝ
  | 0,L => if bad L then 1 else 0
  | m+1,L =>
    if bad L then 1 else
    match ask L with
    | none => 0
    | some q => (∑ a : Digest, rowRisk bad ask m (L ++ [(q,a)])) / 2^256

theorem row_bound (bad : Log → Prop) (ok : ∀ L : Log, L.length ≤ 2^96 → charge L < 1 → ¬bad L)
    (ask : Log → Option ByteArray) (m : ℕ) (L : Log)
    (budget : L.length + m ≤ 2^96) :
    rowRisk bad ask m L ≤ charge L + m*(1024/2^139) := by
  induction m generalizing L with
  | zero =>
    rw [rowRisk,Nat.cast_zero,zero_mul,add_zero]
    split
    · exact le_of_not_gt fun h => ok L budget h (by assumption)
    · obtain ⟨a,b,c⟩ := nonneg_parts (ws:=widths) (l:=history L) ((history_len L).trans budget)
      exact add_nonneg a (add_nonneg b c)
  | succ m ih =>
    rw [rowRisk]
    split
    · exact le_add_of_le_of_nonneg (le_of_not_gt fun h => ok L (by omega) h
        (by assumption)) (by positivity)
    · cases hq : ask L with
      | none =>
        obtain ⟨a,b,c⟩ := nonneg_parts (ws:=widths) (l:=history L)
          ((history_len L).trans (by omega))
        exact add_nonneg (add_nonneg a (add_nonneg b c)) (by positivity)
      | some q =>
        have step := charge_step L q (by omega)
        have next (a : Digest) := ih (L ++ [(q,a)]) (by simp; omega)
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^256)]
        refine (sum_le_sum (fun a _ => next a)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
        push_cast
        refine (add_le_add_left step _).trans ?_
        split
        · exact le_of_eq (by ring)
        · linarith

theorem row_security (ask : Log → Option ByteArray) (m : ℕ) (budget : m ≤ 2^96) :
    rowRisk excess ask m [] ≤ m*(1024/2^139) := by
  have emptyCase : charge [] = 0 := empty_total _
  simpa only [emptyCase,zero_add] using row_bound excess no_excess ask m [] (by simpa)
#print axioms row_security
end
end Lvm6.FocusWire
