import Lvm6QCStmt
import LvmE2QWKitSem
import Lvm6RingMap
import Lvm6FSGroup
import Lvm6QKLayKit
import LvmE2VBaseLemmas

-- Lvm6QCPos.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Finset
def rep (b:Fin 64→Bool):K := ∑ i:Fin 64,if b i then g ^ (i:ℕ) else 0
def bitsK (a:K):Fin 64→Bool:=fun i ↦ a.toBitVec.getLsbD i
theorem rep_bitsK (a:K):rep (bitsK a)=a:=(Ring.K.eq_sum_bits a).symm
theorem bitsK_injective:Function.Injective bitsK:=fun a b h ↦
  BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ congrFun h ⟨i,hi⟩)
theorem bitsK_bijective:Function.Bijective bitsK:=by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨bitsK_injective,?_⟩
  rw [card_K6]
  simp
theorem bitsK_rep (b:Fin 64→Bool):bitsK (rep b)=b:=by
  obtain ⟨a,rfl⟩:=bitsK_bijective.2 b
  rw [rep_bitsK]
theorem bitsK_ofBits (d z:ℕ) (hz:z < 64):bitsK (K.ofBits d) ⟨z,hz⟩=d.testBit z:=by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.getLsbD z=_
  rw [BF64.toBitVec_ofBitVec,BitVec.getLsbD_ofNat]
  simp [hz]
theorem kToNat_ofBits {d:ℕ} (hd:d < 2 ^ 64):kToNat (K.ofBits d)=d:=by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.toNat=d
  rw [BF64.toBitVec_ofBitVec,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hd]
theorem sum_bits_eq_rep {m:ℕ} (hm:m≤64) (T:ℕ→K) (hT : ∀ z < m,T z=0∨T z=1) :
    ∑ z∈range m,g ^ z * T z=rep fun i ↦ decide ((i:ℕ) < m) && decide (T i=1):=by
  unfold rep
  rw [← Finset.sum_range (fun i ↦ if (decide (i < m) && decide (T i=1))=true then g ^ i else 0),
    ← Finset.sum_range_add_sum_Ico _ hm,
    Finset.sum_eq_zero (s:=Ico m 64) fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi
      simp [show ¬ i < m by omega],add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':z < m:=Finset.mem_range.mp hz
  rcases hT z hz' with h | h <;> simp [h,hz']
theorem fk_eq_of_add {a b:FK} (h:a + b=0):a=b :=
  calc a=a + (b + b):=by rw [fk_add_self,add_zero]
    _=(a + b) + b:=by ring
    _=b:=by rw [h,zero_add]
theorem k_one_add_one:(1:K) + 1=0:=by
  rw [← FK.toBF64_one,← FK.toBF64_add,fk_add_self,FK.toBF64_zero]
theorem fk_bool {b:FK} (h:b * b + b=0):FK.toBF64 b=0∨FK.toBF64 b=1:=by
  have h':FK.toBF64 b * (FK.toBF64 b + 1)=0:=by
    rw [mul_add,mul_one,← FK.toBF64_mul,← FK.toBF64_add,h,FK.toBF64_zero]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right
    calc FK.toBF64 b=FK.toBF64 b + (1 + 1):=by rw [k_one_add_one,add_zero]
      _=(FK.toBF64 b + 1) + 1:=by ring
      _=1:=by rw [h1,zero_add]
theorem toBF64_sum (s:Finset ℕ) (f:ℕ→FK) :
    FK.toBF64 (∑ i∈s,f i) = ∑ i∈s,FK.toBF64 (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,FK.toBF64_add,ih]
theorem toBF64_gpow : ∀ z:ℕ,FK.toBF64 (Build.gpow z)=g ^ z
  | 0 => by rw [Build.gpow,pow_zero,FK.toBF64_one,pow_zero]
  | z + 1 => by
    rw [Build.gpow,pow_succ,FK.toBF64_mul,← Build.gpow,toBF64_gpow z,pow_succ]
    rfl
theorem ofK_zero:FE.ofK 0=0:=rfl
variable {c:Ctx} {M:Mem}
theorem hsA_assert0 {a gate:Cell} (hg:gate.val M=1) :
    HsA c M (assert0 a gate) fun _ ↦ a.val M=0:=by
  intro p _ ha
  have:=assert0_spec ha
  rwa [hg,one_mul] at this
def boolG (x gate:Cell):BM Unit:=mulAdd .K x x x >>= fun m ↦ assert0 m gate
theorem hsA_boolG {n:ℕ} {gate:Cell} (hg:gate.val M=1) :
    HsA c M (boolG (kc n) gate) fun _ ↦ M.k n * M.k n + M.k n=0 :=
  hsA_bind (hsA_of_hs (hs_mulAdd .K (kc n) (kc n) (kc n))) fun m hm ↦
    hsA_mono (hsA_assert0 hg) fun _ h ↦ by
      rw [hm] at h
      simp only [Cell.val_K,← Build.ofK_mul,← Build.ofK_add] at h
      exact Build.ofK_inj (h.trans ofK_zero.symm)
def boolsG (B:ℕ) (gate:Cell):ℕ→BM Unit
  | 0 => pure ()
  | n + 1 => boolsG B gate n >>= fun _ ↦ boolG (kc (B + n)) gate
theorem hsA_boolsG {B:ℕ} {gate:Cell} (hg:gate.val M=1) : ∀ n,
    HsA c M (boolsG B gate n) fun _ ↦ ∀ i < n,M.k (B + i) * M.k (B + i) + M.k (B + i)=0
  | 0 => hsA_pure fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | n + 1 => hsA_bind (hsA_boolsG hg n) fun _ h₁ ↦ hsA_mono (hsA_boolG hg) fun _ h₂ i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h₁ i h
      · exact h₂
def sumG (B base:ℕ) (acc:Cell):ℕ→BM Cell
  | 0 => pure acc
  | m + 1 => sumG B base acc m >>= fun a ↦ lin .K (Build.gpow m) 0 a (kc (B + base + m))
theorem hs_sumG (B base:ℕ) (acc:Cell) : ∀ m,
    Hs c M (sumG B base acc m) fun r ↦
      r.val M=acc.val M + FE.ofK (∑ z∈range m,Build.gpow z * M.k (B + base + z))
  | 0 => hs_pure (by rw [Finset.sum_range_zero,ofK_zero,add_zero])
  | m + 1 => hs_bind (hs_sumG B base acc m) fun a ha ↦
      hs_mono (hs_lin .K (Build.gpow m) 0 a (kc (B + base + m))) fun r hr ↦ by
        rw [hr,ha,Cell.val_K,← Build.ofK_mul,ofK_zero,add_zero,Finset.sum_range_succ,Build.ofK_add,
          add_assoc]
def laneG (B base:ℕ) (lane gate:Cell):BM Unit :=
  sumG B base lane 64 >>= fun a ↦ assert0 a gate
theorem hsA_laneG {B base:ℕ} {lane gate:Cell} (hg:gate.val M=1) :
    HsA c M (laneG B base lane gate) fun _ ↦
      kv M lane = ∑ z∈range 64,g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hsA_bind (hsA_of_hs (hs_sumG B base lane 64)) fun a ha ↦ hsA_mono (hsA_assert0 hg) fun _ h ↦ by
    rw [ha] at h
    have h0:(lane.val M).c₀ + ∑ z∈range 64,Build.gpow z * M.k (B + base + z)=0:=congrArg FE.c₀ h
    rw [kv,fk_eq_of_add h0,toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul,toBF64_gpow]
def posCell (B base h:ℕ):BM Cell:=lin .K 1 0 (kc B) (kc B) >>= fun z ↦ sumG B base z h
theorem hs_posCell (B base h:ℕ) :
    Hs c M (posCell B base h) fun r ↦
      kv M r = ∑ z∈range h,g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hs_bind (hs_lin .K 1 0 (kc B) (kc B)) fun z hz ↦ hs_mono (hs_sumG B base z h) fun r hr ↦ by
    have hz0:(z.val M).c₀=0:=by
      rw [hz]
      simp only [Cell.val_K,← Build.ofK_mul,← Build.ofK_add]
      show M.k B + 1 * M.k B + 0=0
      rw [one_mul,add_zero,fk_add_self]
    have:(r.val M).c₀=(z.val M).c₀ + ∑ z∈range h,Build.gpow z * M.k (B + base + z) :=
      congrArg FE.c₀ hr
    rw [kv,this,hz0,zero_add,toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul,toBF64_gpow]
def dsAt {kq:ℕ} (ds:Fin (kq + 1)→C2) (j:ℕ):C2 :=
  if hj:j < kq + 1 then ds ⟨j,hj⟩ else default
def lanesG (B:ℕ) (gate:Cell) (dd:ℕ→C2):ℕ→BM Unit
  | 0 => pure ()
  | n + 1 => lanesG B gate dd n >>= fun _ ↦ laneG B (128 * n) (dd n).re gate >>= fun _ ↦
      laneG B (128 * n + 64) (dd n).im gate
theorem hsA_lanesG {B:ℕ} {gate:Cell} (hg:gate.val M=1) (dd:ℕ→C2) : ∀ n,
    HsA c M (lanesG B gate dd n) fun _ ↦ ∀ j < n,
      kv M (dd j).re = ∑ z∈range 64,g ^ z * FK.toBF64 (M.k (B + 128 * j + z)) ∧
      kv M (dd j).im = ∑ z∈range 64,g ^ z * FK.toBF64 (M.k (B + (128 * j + 64) + z))
  | 0 => hsA_pure fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | n + 1 => hsA_bind (hsA_lanesG hg dd n) fun _ h₁ ↦ hsA_bind (hsA_laneG hg) fun _ h₂ ↦
      hsA_mono (hsA_laneG hg) fun _ h₃ j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h₁ j h
        · exact ⟨h₂,h₃⟩
def posCells (B h c:ℕ):ℕ→BM (List Cell)
  | 0 => pure []
  | t + 1 => posCells B h c t >>= fun ps ↦ posCell B (128 * (t / c) + h * (t % c)) h >>= fun p ↦
      pure (ps ++ [p])
theorem hs_posCells (B h cc:ℕ) : ∀ t,
    Hs c M (posCells B h cc t) fun ps ↦ ps.map (kv M)=(List.range t).map fun k ↦
      ∑ z∈range h,g ^ z * FK.toBF64 (M.k (B + (128 * (k / cc) + h * (k % cc)) + z))
  | 0 => hs_pure rfl
  | t + 1 => hs_bind (hs_posCells B h cc t) fun ps hps ↦ hs_bind (hs_posCell B _ h) fun p hp ↦
      hs_pure (by rw [List.map_append,hps,List.range_succ,List.map_append]; simp [hp])
def posGen (B h c kq t:ℕ) (ds:Fin (kq + 1)→C2) (gate:Cell):BM (List Cell) :=
  boolsG B gate (128 * (kq + 1)) >>= fun _ ↦ lanesG B gate (dsAt ds) (kq + 1) >>= fun _ ↦
    posCells B h c t
theorem lane_bits {T:ℕ→K} {w:K} (hT : ∀ z < 64,T z=0∨T z=1)
    (hw:w = ∑ z∈range 64,g ^ z * T z) (z:ℕ) (hz:z < 64) :
    (kToNat w).testBit z=decide (T z=1):=by
  have hrep:=congrArg bitsK (hw.trans (sum_bits_eq_rep le_rfl T hT))
  rw [bitsK_rep] at hrep
  have:=congrFun hrep ⟨z,hz⟩
  simp only [bitsK] at this
  show w.toBitVec.toNat.testBit z=_
  rw [BitVec.testBit_toNat,this]
  simp [hz]
theorem digit_eq {h off:ℕ} {T:ℕ→K} (hT : ∀ z < 128,T z=0∨T z=1) {re im:K}
    (hre:re = ∑ z∈range 64,g ^ z * T z) (him:im = ∑ z∈range 64,g ^ z * T (64 + z))
    (hh:h≤64) (hoff:off + h≤128) :
    kToNat (∑ z∈range h,g ^ z * T (off + z)) =
      (kToNat re + 2 ^ 64 * kToNat im) / 2 ^ off % 2 ^ h:=by
  set N:=kToNat re + 2 ^ 64 * kToNat im
  set d:=N / 2 ^ off % 2 ^ h
  have hd:d < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hh)
  have hNbit : ∀ n < 128,N.testBit n=decide (T n=1):=by
    intro n hn
    have hre':=lane_bits (fun z hz ↦ hT z (by omega)) hre
    have him':=lane_bits (T:=fun z ↦ T (64 + z)) (fun z hz ↦ hT (64 + z) (by omega)) him
    have hN:N=2 ^ 64 * kToNat im + kToNat re:=by simp only [N]; ring
    rw [hN,Nat.testBit_two_pow_mul_add _ (show LeanVM.Protocol.Verifier.kToNat re < 2 ^ 64 from
      re.toBitVec.isLt)]
    split_ifs with h64
    · exact hre' n h64
    · rw [him' (n - 64) (by omega),show 64 + (n - 64)=n by omega]
  rw [← kToNat_ofBits hd]
  congr 1
  rw [sum_bits_eq_rep hh (fun z ↦ T (off + z)) (fun z hz ↦ hT _ (by omega)),← rep_bitsK (K.ofBits d)]
  congr 1
  funext i
  rw [bitsK_ofBits d i i.isLt]
  simp only [d,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hi:(i:ℕ) < h
  · rw [show (i:ℕ) + off=off + i by omega,hNbit (off + i) (by omega)]
    try simp [hi]
  · simp [hi]
theorem posE2Har (B:ℕ):PosE2Stmt (posGen B):=by
  intro h c kq t hc ht hch hh cc M ds gate hg
  refine hsA_bind (hsA_boolsG hg _) fun _ hb ↦ hsA_bind (hsA_lanesG hg (dsAt ds) _) fun _ hl ↦
    hsA_of_hs (hs_mono (hs_posCells B h c t) fun ps hps ↦ ?_)
  set T:ℕ→K:=fun i ↦ FK.toBF64 (M.k (B + i)) with hTdef
  have hT : ∀ i < 128 * (kq + 1),T i=0∨T i=1:=fun i hi ↦ fk_bool (hb i hi)
  have hlen:ps.length=t:=by simpa using congrArg List.length hps
  unfold posOf
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk:k < t:=by simpa [hlen] using h1
  have hj:k / c < kq + 1:=(Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  have hpk:kv M ps[k] = ∑ z∈range h,g ^ z * T (128 * (k / c) + (h * (k % c) + z)):=by
    have e:=congrArg (fun l ↦ l[k]?) hps
    simp only [List.getElem?_map,List.getElem?_eq_getElem (by omega:k < ps.length),
      List.getElem?_range hk,Option.map_some,Option.some.injEq] at e
    rw [e]
    exact Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega
  have hkc:h * (k % c) + h≤128:=by
    have:=Nat.mod_lt k hc
    calc h * (k % c) + h=h * (k % c + 1):=by ring
      _≤h * c:=Nat.mul_le_mul_left _ this
      _≤128:=by rw [Nat.mul_comm]; exact hch
  obtain ⟨hre,him⟩:=hl (k / c) hj
  have hT' : ∀ z < 128,T (128 * (k / c) + z)=0∨T (128 * (k / c) + z)=1 :=
    fun z hz ↦ hT _ (by nlinarith)
  have hd:=digit_eq (T:=fun z ↦ T (128 * (k / c) + z)) hT'
    (re:=kv M (dsAt ds (k / c)).re) (im:=kv M (dsAt ds (k / c)).im)
    (hre.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega))
    (him.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega)) hh hkc
  simp only [List.getElem_map,List.getElem_ofFn]
  rw [hpk,hd]
  simp only [Whir.posE2,Whir.e2Nat,dsAt,dif_pos hj,← pow_mul]
  rfl
end Lvm6.QC
end

-- Lvm6QCVals.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
def wMul (c y:K):K:=y * (y + c)
def wStep (i:ℕ) (r:List K):List K:=r.map (wMul (r.getD i 0))
def wRow (n:ℕ):ℕ→List K
  | 0 => (List.range n).map basisVec
  | i + 1 => wStep i (wRow n i)
theorem length_wRow (n:ℕ) : ∀ i,(wRow n i).length=n
  | 0 => by simp [wRow]
  | i + 1 => by simp [wRow,wStep,length_wRow n i]
theorem getD_map_lt {α β:Type} (f:α→β) (l:List α) (d:α) (e:β) {j:ℕ}
    (hj:j < l.length):(l.map f).getD j e=f (l.getD j d):=by
  simp [List.getD_eq_getElem?_getD,hj]
theorem vanishingAt_zero_idx (a:K):vanishingAt 0 a=a:=by
  simp [vanishingAt]
theorem wRow_getD (n:ℕ) : ∀ i,i≤n → ∀ j < n,(wRow n i).getD j 0=vanishingAt i (basisVec j)
  | 0,_,j,hj => by
    rw [wRow,getD_map_lt _ _ 0 _ (by simpa using hj),vanishingAt_zero_idx]
    simp [List.getD_eq_getElem?_getD,hj]
  | i + 1,hi,j,hj => by
    rw [wRow,wStep,getD_map_lt _ _ 0 _ (by rw [length_wRow]; exact hj),wMul,wRow_getD n i (by omega) j hj,
      wRow_getD n i (by omega) i (by omega),vanishingAt_succ]
    ring
def cW (i:ℕ):K:=(wRow (i + 1) i).getD i 0
theorem cW_eq (i:ℕ):cW i=vanishingAt i (basisVec i):=wRow_getD (i + 1) i (by omega) i (by omega)
variable {c:Ctx} {M:Mem}
theorem hs2_prod {z:C2} (hz:ev2 M z=0) : ∀ (acc:C2) (xs:List C2),
    Hs c M (g2Prod z acc xs) (fun r ↦ ev2 M r=ev2 M acc * (xs.map (ev2 M)).prod)
  | acc,[] => hs_pure (by simp)
  | acc,x :: xs => hs_bind (hs2_mul acc x z) fun s hs ↦ hs_mono (hs2_prod hz s xs) fun r hr ↦ by
    rw [hr,hs,hz,add_zero,List.map_cons,List.prod_cons,mul_assoc]
theorem ev2_mk (a b:Cell):ev2 M ⟨a,b⟩=(⟨kv M a,kv M b⟩:E2):=rfl
theorem algebraMap_E2 (w:K):algebraMap K E2 w=(⟨w,0⟩:E2):=rfl
theorem kv_re_zero {z:C2} (hz:ev2 M z=0):kv M z.re=0:=congrArg QuadraticAlgebra.re hz
theorem getD_range_map {α:Type} (f:ℕ→α) (d:α) {N k:ℕ} (hk:k < N) :
    ((List.range N).map f).getD k d=f k:=by
  simp [List.getD_eq_getElem?_getD,hk]
def kConst (w:K) (z:C2):BM C2:=g2Const (FE2.ofK (FK.ofBF64 w)) z
theorem hs_kConst (w:K) (z:C2):Hs c M (kConst w z) fun r ↦ ev2 M r=algebraMap K E2 w :=
  hs_mono (hs_g2Const _ z) fun _ hr ↦ by
    rw [ev2,hr,FE2.toE2_ofK,FK.toBF64_ofBF64]
    rfl
def wConsts (z:C2) (n:ℕ):BM (List C2 × List C2) :=
  mapB (fun i ↦ kConst (cW i) z) (List.range n) >>= fun cs ↦
    mapB (fun i ↦ kConst (cW i)⁻¹ z) (List.range n) >>= fun ci ↦ pure (cs,ci)
def ConstsOK (M:Mem) (z:C2) (n:ℕ) (k:List C2 × List C2):Prop :=
  ∀ i < n,ev2 M (k.1.getD i z)=algebraMap K E2 (vanishingAt i (basisVec i)) ∧
    ev2 M (k.2.getD i z)=algebraMap K E2 (vanishingAt i (basisVec i))⁻¹
theorem hs_wConsts {z:C2} (hz:ev2 M z=0) (n:ℕ):Hs c M (wConsts z n) (ConstsOK M z n) :=
  hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)) _ fun i _ ↦ hs_kConst _ z) fun cs hcs ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)⁻¹) _ fun i _ ↦ hs_kConst _ z) fun ci hci ↦
      hs_pure fun i hi ↦ ⟨by rw [ev2_getDz hcs hz,getD_range_map _ _ hi,cW_eq],
        by rw [ev2_getDz hci hz,getD_range_map _ _ hi,cW_eq]⟩
def vStep (z cc w:C2):BM C2:=g2Add w cc >>= fun s ↦ g2Mul w s z
def vChain (z:C2) (cs:List C2):ℕ→ℕ→C2→BM (List C2)
  | 0,_,w => pure [w]
  | m + 1,i,w => vStep z (cs.getD i z) w >>= fun w' ↦ vChain z cs m (i + 1) w' >>= fun ws ↦
      pure (w :: ws)
theorem hs_vStep {z:C2} (hz:ev2 M z=0) (i:ℕ) (a:K) (cc w:C2)
    (hc:ev2 M cc=algebraMap K E2 (vanishingAt i (basisVec i)))
    (hw:ev2 M w=algebraMap K E2 (vanishingAt i a)) :
    Hs c M (vStep z cc w) fun r ↦ ev2 M r=algebraMap K E2 (vanishingAt (i + 1) a) :=
  hs_bind (hs2_add w cc) fun s hs ↦ hs_mono (hs2_mul w s z) fun r hr ↦ by
    rw [hr,hs,hz,hw,hc,vanishingAt_succ]
    simp only [map_add,map_mul,map_pow]
    ring
theorem hs_vChain {z:C2} (hz:ev2 M z=0) (cs:List C2) (N:ℕ)
    (hcs : ∀ i < N,ev2 M (cs.getD i z)=algebraMap K E2 (vanishingAt i (basisVec i))) (a:K) :
    ∀ (m i:ℕ) (w:C2),i + m≤N→ev2 M w=algebraMap K E2 (vanishingAt i a) →
    Hs c M (vChain z cs m i w) fun ws ↦
      ∀ j≤m,ev2 M (ws.getD j z)=algebraMap K E2 (vanishingAt (i + j) a)
  | 0,_,_,_,hw => hs_pure fun j hj ↦ by
      obtain rfl:j=0:=by omega
      simpa using hw
  | m + 1,i,w,hm,hw => hs_bind (hs_vStep hz i a _ w (hcs i (by omega)) hw) fun w' hw' ↦
    hs_bind (hs_vChain hz cs N hcs a m (i + 1) w' (by omega) hw') fun ws hws ↦ hs_pure fun j hj ↦ by
      rcases j with _ | j
      · simpa using hw
      · rw [List.getD_cons_succ,hws j (by omega),show i + 1 + j=i + (j + 1) by omega]
def nStep (z ci w:C2):BM C2:=g2Mul w ci z
theorem hs_nStep {z:C2} (hz:ev2 M z=0) (i:ℕ) (a:K) (ci w:C2)
    (hc:ev2 M ci=algebraMap K E2 (vanishingAt i (basisVec i))⁻¹)
    (hw:ev2 M w=algebraMap K E2 (vanishingAt i a)) :
    Hs c M (nStep z ci w) fun r ↦ ev2 M r=algebraMap K E2 (normVanishingAt i a) :=
  hs_mono (hs2_mul w ci z) fun r hr ↦ by
    rw [hr,hz,hw,hc,normVanishingAt,map_mul,add_zero]
def novG (z one:C2) (nws:List C2) (s:ℕ):BM C2 :=
  g2Prod z one (((List.range 64).filter fun i ↦ s.testBit i).map fun i ↦ nws.getD i z)
theorem prod_range_list {R:Type} [CommMonoid R] (f:ℕ→R) : ∀ n,
    ∏ i∈Finset.range n,f i=((List.range n).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ,List.range_succ,List.map_append,List.prod_append,prod_range_list f n]
    simp
theorem sum_range_list {R:Type} [AddCommMonoid R] (f:ℕ→R) : ∀ n,
    ∑ i∈Finset.range n,f i=((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,sum_range_list f n]
    simp
theorem prod_map_ite_filter {R:Type} [CommMonoid R] (b:ℕ→Bool) (g:ℕ→R) : ∀ l:List ℕ,
    (l.map fun i ↦ if b i then g i else 1).prod=((l.filter b).map g).prod
  | [] => rfl
  | x :: l => by
    by_cases h:b x <;> simp [h,prod_map_ite_filter b g l]
theorem hs_novG {z one:C2} (hz:ev2 M z=0) (hone:ev2 M one=1) (a:K) {n:ℕ}
    (nws:List C2) (hn : ∀ i < n,ev2 M (nws.getD i z)=algebraMap K E2 (normVanishingAt i a))
    (s:ℕ) (hs:s < n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r=algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i∈(List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i=algebraMap K E2 (normVanishingAt i a):=fun i hi ↦ by
      have hb:s.testBit i=true:=(List.mem_filter.mp hi).2
      exact hn i (lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.ge_two_pow_of_testBit hb) hs.le))
    rw [hr,hone,one_mul,List.map_map,List.map_congr_left e,← prod_map_ite_filter,
      ← prod_range_list,novelAt,map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb:s.testBit i <;> simp [hb]
def foldN (x:E2):ℕ→List (Whir.Rnd E2)→(ℕ→E2)→ℕ→E2
  | 0,_,F => F
  | j + 1,rs,F => foldN x j rs.tail fun u ↦
      F (2 * u + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * u)
theorem bitsToNat_cons {n:ℕ} (b:Bool) (u:Fin n→Bool) :
    bitsToNat (Fin.cons b u:Fin (n + 1)→Bool)=2 * bitsToNat u + b.toNat:=by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring
theorem foldRowE_nat (x:E2) {m:ℕ} : ∀ (j:ℕ) (rs:List (Whir.Rnd E2)) (F:ℕ→E2)
    (u:Fin m→Bool),
    Whir.foldRowE x j rs (fun v:Fin (m + j)→Bool ↦ F (bitsToNat v)) u=foldN x j rs F (bitsToNat u)
  | 0,_,_,_ => rfl
  | j + 1,rs,F,u => by
    refine Eq.trans ?_ (foldRowE_nat x j rs.tail (fun n ↦
      F (2 * n + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * n)) u)
    show Whir.foldRowE x j rs.tail _ u=_
    congr 1
    funext v
    simp only [bitsToNat_cons,Bool.toNat_true,Bool.toNat_false,add_zero]
def zR (z:C2):RndC:=⟨z,z,z,z,z,z⟩
def foldG (z x:C2):ℕ→List RndC→List C2→BM C2
  | 0,_,ls => pure (ls.getD 0 z)
  | j + 1,rc,ls => g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α >>= fun cc ↦
      mapB (fun u ↦ g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z)) (List.range (2 ^ j)) >>=
        fun ls' ↦ foldG z x j rc.tail ls'
theorem rnds_head {z:C2} (hz:ev2 M z=0) {rc:List RndC} {rs:List (Whir.Rnd E2)}
    (h:RndsRep M rc rs) :
    ev2 M (rc.headD (zR z)).α=(rs.headD default).α∧ev2 M (rc.headD (zR z)).β=(rs.headD default).β ∧
      RndsRep M rc.tail rs.tail:=by
  unfold RndsRep at h
  cases h with
  | nil => exact ⟨hz,hz,List.Forall₂.nil⟩
  | cons h₁ h₂ =>
    obtain ⟨-,-,-,-,h5,h6⟩:=h₁
    exact ⟨h5,h6,h₂⟩
theorem hs_foldG {z:C2} (hz:ev2 M z=0) (x:C2) : ∀ (j:ℕ) (rc:List RndC)
    (rs:List (Whir.Rnd E2)),RndsRep M rc rs → ∀ (ls:List C2) (F:ℕ→E2),
    (∀ n < 2 ^ j,ev2 M (ls.getD n z)=F n) →
    Hs c M (foldG z x j rc ls) fun r ↦ ev2 M r=foldN (ev2 M x) j rs F 0
  | 0,_,_,_,ls,F,hF => hs_pure (hF 0 (by norm_num))
  | j + 1,rc,rs,hrep,ls,F,hF => by
    obtain ⟨ha,hb,ht⟩:=rnds_head hz hrep
    refine hs_bind (hs2_mul _ x _) fun cc hcc ↦ hs_bind (hs2_mapB _
      (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) _ fun u hu ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
      fun ls' hls' ↦ hs_mono (hs_foldG hz x j rc.tail rs.tail ht ls'
        (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) fun n hn ↦ ?_) fun r hr ↦ ?_
    · have hu':=List.mem_range.mp hu
      rw [hr,hF (2 * u) (by rw [pow_succ]; omega),hF (2 * u + 1) (by rw [pow_succ]; omega)]
    · rw [ev2_getDz hls' hz,getD_range_map _ _ hn]
    · rw [hr]
      exact congrArg (fun G ↦ foldN (ev2 M x) j rs.tail G 0) (funext fun u ↦ by rw [hcc,ha,hb]; ring)
def entC (zk:Cell):Option ℕ→Cell
  | none => zk
  | some a => kc a
def laneC (zz:Bool) (zk:Cell) (r:List (Option ℕ)) (s:ℕ):C2 :=
  if zz then ⟨entC zk (r.getD (Whir.rowIdx s) none),zk⟩
  else ⟨entC zk (r.getD (2 * s) none),entC zk (r.getD (2 * s + 1) none)⟩
def lanesC (zz:Bool) (zk:Cell) (ℓ:ℕ) (r:List (Option ℕ)):List C2 :=
  (List.range (2 ^ ℓ)).map (laneC zz zk r)
theorem kv_entC {zk:Cell} (hzk:kv M zk=0) : ∀ o,kv M (entC zk o)=lw M o
  | none => hzk
  | some _ => rfl
theorem getD_rowsOf (r:List (Option ℕ)) (j:ℕ):(r.map (lw M)).getD j 0=lw M (r.getD j none):=by
  rw [show (0:K)=lw M none from rfl,List.getD_map]
theorem ev2_laneC {zk:Cell} (hzk:kv M zk=0) (zz:Bool) (r:List (Option ℕ)) (s:ℕ) :
    ev2 M (laneC zz zk r s)=Whir.laneVal zz (r.map (lw M)) s:=by
  cases zz
  · simp only [laneC,Whir.laneVal,Bool.false_eq_true,ite_false,ev2_mk,kv_entC hzk,getD_rowsOf]
  · simp only [laneC,Whir.laneVal,ite_true,ev2_mk,kv_entC hzk,getD_rowsOf,hzk,algebraMap_E2]
def valAt (z one:C2) (k:List C2 × List C2) (zz:Bool) (ℓ κ:ℕ) (rc:List RndC) (hi:List C2)
    (pc:Cell) (r:List (Option ℕ)):BM C2 :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc,z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z,novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc,z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv
def valsPre (κ ℓ:ℕ) (gate:Cell):BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (max (κ + 1) ℓ) >>= fun k ↦
    pure (z,one,k)
def valsGen (zz:Bool) (_h ℓ κ:ℕ) (rc:List RndC) (hi:List C2) (ps:List Cell)
    (rows:List (List (Option ℕ))) (gate:Cell):BM (List C2) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAt e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length)
noncomputable def valOf (rs:List (Whir.Rnd E2)) (zz:Bool) (ℓ κ:ℕ) (hi:List E2) (a:K)
    (row:List K):E2 :=
  foldN (algebraMap K E2 a) ℓ rs (Whir.laneVal zz row) 0 +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum
theorem hs_valsPre (κ ℓ:ℕ) (gate:Cell) :
    Hs c M (valsPre κ ℓ gate) fun e ↦ ev2 M e.1=0∧ev2 M e.2.1=1 ∧
      ConstsOK M e.1 (max (κ + 1) ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0,ev2_one' hone,hk⟩
theorem hs_valAt {z one:C2} (hz:ev2 M z=0) (hone:ev2 M one=1) (k:List C2 × List C2)
    (zz:Bool) (ℓ κ:ℕ) (hk:ConstsOK M z (max (κ + 1) ℓ) k)
    {rc:List RndC} {rs:List (Whir.Rnd E2)} (hrep:RndsRep M rc rs) (hi:List C2) (pc:Cell)
    (r:List (Option ℕ)) :
    Hs c M (valAt z one k zz ℓ κ rc hi pc r) fun o ↦
      ev2 M o=valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)):=by
  have hzk:=kv_re_zero hz
  have hx:ev2 M ⟨pc,z.re⟩=algebraMap K E2 (kv M pc):=by rw [ev2_mk,hzk]; rfl
  have hx0:ev2 M ⟨pc,z.re⟩=algebraMap K E2 (vanishingAt 0 (kv M pc)):=by
    rw [hx,vanishingAt_zero_idx]
  have hn1:0 + (max (κ + 1) ℓ - 1)≤max (κ + 1) ℓ:=by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have:=List.mem_range.mp hi
        rw [hws i (by omega),zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ,ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)):=fun i hi ↦ by
    rw [ev2_getDz hnws hz,getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (Whir.laneVal zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_mono (hs2_add fv hv) fun o ho ↦ ?_
  · rw [lanesC,getD_range_map _ _ hs,ev2_laneC hzk]
  · have hL:((List.range ℓ).map fun s ↦ (hi.getD s z,novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2)=(List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (novelAt s (kv M pc)):=by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l:=hi) rfl hz,ev2_getDz hnovs hz,getD_range_map _ _ (List.mem_range.mp hs)]
    rw [ho,hfv,hhv,hz,add_zero,hd,hz,zero_add,hn κ (by omega),hx,hL]
    rfl
theorem ofBits_kToNat (a:K):K.ofBits (kToNat a)=a:=by
  apply BF64.toBitVec_injective
  apply BitVec.eq_of_toNat_eq
  exact kToNat_ofBits a.toBitVec.isLt
theorem domE_apply (h:ℕ) (hh:h≤64) (p:Fin (2 ^ h)) :
    Whir.domE h hh p=algebraMap K E2 (K.ofBits p):=rfl
theorem bitsToNat_lane0:bitsToNat Whir.lane0=0:=by simp [bitsToNat]
theorem eval_highF (κ ℓ:ℕ) (hi:List E2) (a:K) :
    (Whir.highF κ ℓ hi).eval (algebraMap K E2 a)=algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum:=by
  rw [Whir.highF,Whir.vanNF,Polynomial.eval_mul,Polynomial.eval_map,Polynomial.eval₂_at_apply,
    eval_normVanishing,Polynomial.eval_finsetSum,sum_range_list]
  congr 1
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,Polynomial.eval₂_at_apply,
    eval_novel]
theorem valsE_eq (zz:Bool) (h ℓ κ:ℕ) (hh:h≤64) {t:ℕ} (rs:List (Whir.Rnd E2))
    (hi:List E2) (ps:Fin t→Fin (2 ^ h)) (rows:List (List K)) (k:Fin t) :
    Whir.valsE zz h ℓ κ hh rs hi ps rows k =
      valOf rs zz ℓ κ hi (K.ofBits (ps k)) (Whir.rowAt rows k):=by
  rw [Whir.valsE,valOf,CharTwo.sub_eq_add,domE_apply,
    foldRowE_nat _ ℓ rs (Whir.laneVal zz (Whir.rowAt rows k)),bitsToNat_lane0,eval_highF]
theorem valsEHar:ValsEStmt valsGen:=by
  intro zz h ℓ κ hh t c M rc rs hrep hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz,hone,hk⟩:=he
  refine hs_mono (hs2_mapB _ (fun k ↦ valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
    ((rows.getD k []).map (lw M))) _ fun k _ ↦ hs_valAt hz hone e.2.2 zz ℓ κ hk hrep hi _ _)
    fun cs hcs p hp ↦ ?_
  have hlen:ps.length=t:=by simpa [posOf] using congrArg List.length hp
  rw [hcs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk:k < t:=by simpa [hlen] using h1
  have hpk:kToNat (kv M ps[k])=(p ⟨k,hk⟩:ℕ):=by
    have e:=congrArg (fun l ↦ l[k]?) hp
    simp only [posOf,List.getElem?_map,List.getElem?_eq_getElem (by omega:k < ps.length),
      List.getElem?_ofFn,Option.map_some] at e
    simp only [hk,↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [valsE_eq,← hpk,ofBits_kToNat,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega:k < ps.length),Option.getD_some]
  congr 1
  show _=(rows.map (·.map (lw M))).getD k []
  rw [show ([]:List K)=(([]:List (Option ℕ)).map (lw M)) from rfl,List.getD_map]
end Lvm6.QC
end
