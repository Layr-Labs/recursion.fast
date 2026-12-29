import RecursionFast.Contract.Certificate
-- adapted from rf-k/submissions/flock-recursive/lean/FRXSearch.lean@kk/base (namespace FR.X → Lvm.X).
-- Port of FR's search branch (FR BLUEPRINT B-15) for lvm (WP-13a).

namespace Lvm.X
open RecursionFast
abbrev Finder (α:Type):Type:=(α→Option Wit)→Option Wit
def Finder.Sound {α:Type} (F:Finder α):Prop := ∀ k w,F k=some w → ∃ a,k a=some w
def Finder.Covers {α:Type} (F:Finder α) (a:α):Prop := ∀ k,(k a).isSome→(F k).isSome
def fRet {α:Type} (a:α):Finder α:=fun k => k a
def fBind {α β:Type} (F:Finder α) (G:α→Finder β):Finder β:=fun k => F fun a => G a k
def fOr {α:Type} (F G:Finder α):Finder α:=fun k => (F k).or (G k)
def fNat:ℕ→Finder ℕ
  | 0,_ => none
  | n + 1,k => (fNat n k).or (k n)
def fListN {α:Type} (F:Finder α):ℕ→Finder (List α)
  | 0,k => k []
  | n + 1,k => F fun a => fListN F n fun l => k (a :: l)
def fListLe {α:Type} (F:Finder α) (N:ℕ):Finder (List α):=fBind (fNat (N + 1)) (fListN F)
section Rules
variable {α β:Type}
theorem sound_fRet (a:α):(fRet a).Sound:=fun _ _ h => ⟨a,h⟩
theorem covers_fRet (a:α):(fRet a).Covers a:=fun _ h => h
theorem sound_fBind {F:Finder α} {G:α→Finder β} (hF:F.Sound) (hG : ∀ a,(G a).Sound) :
    (fBind F G).Sound:=fun k w h => by
  obtain ⟨a,ha⟩:=hF _ w h
  exact hG a k w ha
theorem covers_fBind {F:Finder α} {G:α→Finder β} {a:α} {b:β} (hF:F.Covers a)
    (hG:(G a).Covers b):(fBind F G).Covers b:=fun k hk => hF (fun a => G a k) (hG k hk)
theorem sound_fOr {F G:Finder α} (hF:F.Sound) (hG:G.Sound):(fOr F G).Sound :=
  fun k w h => by
    unfold fOr at h
    cases hf:F k with
    | none => rw [hf,Option.none_or] at h; exact hG k w h
    | some v => rw [hf,Option.some_or] at h; exact hF k w (hf.trans h)
theorem covers_fOr_left {F G:Finder α} {a:α} (hF:F.Covers a):(fOr F G).Covers a :=
  fun k hk => by
    have:=hF k hk
    unfold fOr; cases hf:F k <;> simp_all
theorem covers_fOr_right {F G:Finder α} {a:α} (hG:G.Covers a):(fOr F G).Covers a :=
  fun k hk => by
    have:=hG k hk
    unfold fOr; cases F k <;> simp_all
theorem sound_fNat : ∀ n,(fNat n).Sound
  | 0 => fun _ _ h => by cases h
  | n + 1 => fun k w h => by
    simp only [fNat] at h
    cases hf:fNat n k with
    | none => rw [hf,Option.none_or] at h; exact ⟨n,h⟩
    | some v => rw [hf,Option.some_or] at h; exact sound_fNat n k w (hf.trans h)
theorem covers_fNat : ∀ {n a:ℕ},a < n→(fNat n).Covers a
  | 0,_,h => absurd h (Nat.not_lt_zero _)
  | n + 1,a,h => fun k hk => by
    simp only [fNat]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · simp [Option.isSome_or,covers_fNat h k hk]
    · simp [Option.isSome_or,hk]
theorem sound_fListN {F:Finder α} (hF:F.Sound) : ∀ n,(fListN F n).Sound
  | 0 => fun k w h => ⟨[],h⟩
  | n + 1 => fun k w h => by
    obtain ⟨a,ha⟩:=hF _ w h
    obtain ⟨l,hl⟩:=sound_fListN hF n _ w ha
    exact ⟨a :: l,hl⟩
theorem covers_fListN {F:Finder α} : ∀ {l:List α},(∀ a∈l,F.Covers a) →
    (fListN F l.length).Covers l
  | [],_ => fun _ h => h
  | a :: _,h => fun k hk =>
    h a (List.mem_cons_self ..) _
      (covers_fListN (fun b hb => h b (List.mem_cons_of_mem _ hb)) (fun l' => k (a :: l')) hk)
theorem sound_fListLe {F:Finder α} (hF:F.Sound) (N:ℕ):(fListLe F N).Sound :=
  sound_fBind (sound_fNat _) (sound_fListN hF)
theorem covers_fListLe {F:Finder α} {N:ℕ} {l:List α} (hl:l.length≤N)
    (h : ∀ a∈l,F.Covers a):(fListLe F N).Covers l :=
  covers_fBind (covers_fNat (by omega)) (covers_fListN h)
end Rules
def fByte:Finder UInt8:=fBind (fNat 256) fun i => fRet i.toUInt8
def fBytesLt (N:ℕ):Finder ByteArray :=
  fBind (fNat N) fun n => fBind (fListN fByte n) fun l => fRet ⟨l.toArray⟩
def fDigest:Finder Digest :=
  fBind (fListN fByte 32) fun l => fRet (Vector.ofFn fun i => l.getD i 0)
def fEntry:Finder (ByteArray × Digest) :=
  fBind (fBytesLt (queryCap + 1)) fun q => fBind fDigest fun a => fRet (q,a)
def qMax:ℕ:=2 ^ 16
def fTrace:Finder Trace:=fListLe fEntry qMax
def fSig:Finder Sig :=
  fBind (fNat (2 ^ sigHeight)) fun i => fBind (fListN fDigest wotsLen) fun o =>
    fBind (fListN fDigest sigHeight) fun p => fRet ⟨i,o,p⟩
def fSigned:Finder Signed :=
  fBind (fBytesLt (2 ^ 64)) fun π => fBind fTrace fun tr => fBind fSig fun σ => fRet ⟨π,tr,σ⟩
def fWit:Finder Wit :=
  fOr (fBind (fListLe fDigest leafCap) fun xs => fRet (.leaf xs))
    (fBind fDigest fun c₁ => fBind fDigest fun c₂ => fBind fSigned fun p₁ =>
      fBind fSigned fun p₂ => fRet (.node c₁ c₂ p₁ p₂))
def SFits (p:Signed):Prop :=
  p.π.size < 2 ^ 64∧p.tr.length≤qMax∧(∀ e∈p.tr,e.1.size≤queryCap) ∧
    p.σ.idx < 2 ^ sigHeight∧p.σ.ots.length=wotsLen∧p.σ.path.length=sigHeight
def WFits:Wit→Prop
  | .leaf xs => xs.length≤leafCap
  | .node _ _ p₁ p₂ => SFits p₁∧SFits p₂
theorem covers_byte (b:UInt8):fByte.Covers b :=
  covers_fBind (covers_fNat b.toNat_lt) (by rw [Nat.toUInt8,UInt8.ofNat_toNat]; exact covers_fRet b)
theorem covers_bytesLt {N:ℕ} {b:ByteArray} (h:b.size < N):(fBytesLt N).Covers b:=by
  have hl:b.data.toList.length=b.size:=by rw [Array.length_toList]; rfl
  refine covers_fBind (covers_fNat h) ?_
  rw [← hl]
  refine covers_fBind (covers_fListN fun a _ => covers_byte a) ?_
  rw [show (⟨b.data.toList.toArray⟩:ByteArray)=b by rw [Array.toArray_toList]]
  exact covers_fRet b
theorem covers_digest (d:Digest):fDigest.Covers d:=by
  refine covers_fBind (a:=d.toList) ?_ ?_
  · have:=covers_fListN (F:=fByte) (l:=d.toList) fun a _ => covers_byte a
    rwa [Vector.length_toList] at this
  · rw [show (Vector.ofFn fun i:Fin 32 => d.toList.getD i 0)=d by
      ext i hi; simp [List.getD_eq_getElem?_getD]]
    exact covers_fRet d
theorem covers_signed {p:Signed} (h:SFits p):fSigned.Covers p:=by
  obtain ⟨π,tr,i,o,q⟩:=p
  obtain ⟨hπ,htr,hq,hi,ho,hp⟩:=h
  refine covers_fBind (covers_bytesLt hπ) (covers_fBind (covers_fListLe htr fun e he => ?_)
    (covers_fBind (covers_fBind (covers_fNat hi) (covers_fBind (ho ▸ covers_fListN fun a _ =>
      covers_digest a) (covers_fBind (hp ▸ covers_fListN fun a _ => covers_digest a)
        (covers_fRet _)))) (covers_fRet _)))
  exact covers_fBind (covers_bytesLt (Nat.lt_succ_of_le (hq e he)))
    (covers_fBind (covers_digest e.2) (covers_fRet _))
theorem covers_wit {w:Wit} (h:WFits w):fWit.Covers w:=by
  cases w with
  | leaf xs =>
    exact covers_fOr_left (covers_fBind (covers_fListLe h fun a _ => covers_digest a) (covers_fRet _))
  | node c₁ c₂ p₁ p₂ =>
    exact covers_fOr_right (covers_fBind (covers_digest c₁) (covers_fBind (covers_digest c₂)
      (covers_fBind (covers_signed h.1) (covers_fBind (covers_signed h.2) (covers_fRet _)))))
theorem sound_byte:fByte.Sound:=sound_fBind (sound_fNat _) fun _ => sound_fRet _
theorem sound_digest:fDigest.Sound:=sound_fBind (sound_fListN sound_byte _) fun _ => sound_fRet _
theorem sound_wit:fWit.Sound:=by
  have hB : ∀ N,(fBytesLt N).Sound:=fun N =>
    sound_fBind (sound_fNat _) fun _ => sound_fBind (sound_fListN sound_byte _) fun _ => sound_fRet _
  have hS:fSigned.Sound:=sound_fBind (hB _) fun _ => sound_fBind (sound_fListLe
    (sound_fBind (hB _) fun _ => sound_fBind sound_digest fun _ => sound_fRet _) _) fun _ =>
      sound_fBind (sound_fBind (sound_fNat _) fun _ => sound_fBind (sound_fListN sound_digest _)
        fun _ => sound_fBind (sound_fListN sound_digest _) fun _ => sound_fRet _) fun _ => sound_fRet _
  exact sound_fOr (sound_fBind (sound_fListLe sound_digest _) fun _ => sound_fRet _)
    (sound_fBind sound_digest fun _ => sound_fBind sound_digest fun _ => sound_fBind hS fun _ =>
      sound_fBind hS fun _ => sound_fRet _)
def relDec (acc:Digest→Signed→Bool) (c:Digest):Wit→Bool
  | .leaf xs => decide (xs.length≤leafCap) && decide (c=leafStmt (dataRoot xs) xs.length)
  | .node c₁ c₂ p₁ p₂ => acc c₁ p₁ && acc c₂ p₂ && decide (c=nodeStmt c₁ c₂)
theorem relDec_iff {acc:Digest→Signed→Bool} {c:Digest} {w:Wit} :
    relDec acc c w=true↔Rel acc c w:=by
  cases w <;> simp [relDec,Rel,and_comm]
def search (A:Digest→Digest→Signed→Bool) (vk c:Digest):Option Wit :=
  fWit fun w => if relDec (A vk) c w then some w else none
variable {A:Digest→Digest→Signed→Bool} {vk c:Digest}
theorem search_sound {w:Wit} (h:search A vk c=some w):Rel (A vk) c w:=by
  obtain ⟨a,ha⟩:=sound_wit _ w h
  by_cases hr:relDec (A vk) c a=true
  · rw [if_pos hr] at ha
    cases ha
    exact relDec_iff.1 hr
  · rw [if_neg hr] at ha; cases ha
theorem search_spec (h : ∃ w,WFits w∧Rel (A vk) c w) :
    ∃ w,search A vk c=some w∧Rel (A vk) c w:=by
  obtain ⟨w,hw,hR⟩:=h
  have:=covers_wit hw (fun w => if relDec (A vk) c w then some w else none)
    (by rw [if_pos (relDec_iff.2 hR)]; rfl)
  obtain ⟨w',hw'⟩:=Option.isSome_iff_exists.1 this
  exact ⟨w',hw',search_sound hw'⟩
theorem search_none (h : ∀ w,¬ Rel (A vk) c w):search A vk c=none:=by
  cases hs:search A vk c with
  | none => rfl
  | some w => exact absurd (search_sound hs) (h w)
theorem sFits_of_acc {S:Submission} (hq:S.qV≤qMax) {vk c:Digest} {p:Signed}
    (h:S.acc vk c p=true):SFits p:=by
  simp only [Submission.acc,SigOk,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hπ,ht⟩,hq'⟩,⟨⟨hi,ho⟩,hp⟩,-⟩,-⟩:=h
  exact ⟨hπ,ht.trans hq,hq',hi,ho,hp⟩
theorem wFits_of_rel {acc:Digest→Signed→Bool} (hA : ∀ c p,acc c p=true→SFits p)
    {w:Wit} (h:Rel acc c w):WFits w:=by
  cases w with
  | leaf xs => exact h.1
  | node c₁ c₂ p₁ p₂ => exact ⟨hA _ _ h.2.1,hA _ _ h.2.2⟩
theorem search_spec_acc (hA : ∀ c p,A vk c p=true→SFits p) (h : ∃ w,Rel (A vk) c w) :
    ∃ w,search A vk c=some w∧Rel (A vk) c w :=
  search_spec (h.elim fun w hw => ⟨w,wFits_of_rel hA hw,hw⟩)
def signed₀ (d:Digest):Signed:=⟨ByteArray.empty,[],⟨0,List.replicate wotsLen d,
  List.replicate sigHeight d⟩⟩
theorem sFits_signed₀ (d:Digest):SFits (signed₀ d):=by
  refine ⟨by simp [signed₀],by simp [signed₀],by simp [signed₀],by simp [signed₀,sigHeight],
    by simp [signed₀],by simp [signed₀]⟩
theorem search_acceptAll (vk d:Digest) :
    ∃ w,search (fun _ _ _ => true) vk (nodeStmt d d)=some w ∧
      Rel (fun _ _ => true) (nodeStmt d d) w :=
  search_spec ⟨.node d d (signed₀ d) (signed₀ d),⟨sFits_signed₀ d,sFits_signed₀ d⟩,
    rfl,rfl,rfl⟩
theorem search_rejectAll_node (vk c c₁ c₂:Digest) (p₁ p₂:Signed) :
    search (fun _ _ _ => false) vk c≠some (.node c₁ c₂ p₁ p₂):=fun h =>
  Bool.false_ne_true (search_sound h).2.1
def toyTest (d:Digest) (m n:ℕ):Option Wit:=if n=m then some (.leaf (List.replicate n d)) else none
theorem toy_found (d:Digest):fNat 3 (toyTest d 1)=some (.leaf (List.replicate 1 d)):=rfl
theorem toy_none (d:Digest):fNat 3 (toyTest d 5)=none:=rfl
end Lvm.X
