import ProjectedMiddleRecovery
import PackedMiddle
namespace ProjectedMiddleRecovery.Machine
open RecursionFast Lvm.X Finset Quad.Tasks.Inner.Physical
open Lvm6.ProjectedCode Lvm6.Hybrid.Decoder.Walk.Accum
open Control.Trials
open ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
abbrev J:=Fin (2^21)
abbrev Place:=Quad.Recovery.Site 7
abbrev R:=Rows K (2^21) 4096
abbrev W:=Fin 32→Fin 4096→K
abbrev Y:=Fin 32→J→K
abbrev Support:=Finset J
def slots (S:Support) (hS:12096≤S.card):Fin 7 × Fin 1728 ↪ J :=
  finProdFinEquiv.toEmbedding.trans
    ((Fin.castLEEmb hS).trans (S.orderEmbOfFin rfl).toEmbedding)
def select (S:Support) (hS:12096≤S.card) (i:Place):J :=
  if h:i.2 < 1728 then slots S hS (i.1,⟨i.2,h⟩) else 0
theorem retained (S:Support) (hS:12096≤S.card) (i:Place) (hi:i.2 < 1728) :
    select S hS i∈S:=by
  rw [select,dite_eq_left hi]
  exact S.orderEmbOfFin_mem rfl (Fin.castLE hS (finProdFinEquiv (i.1,⟨i.2,hi⟩)))
theorem distinct (S:Support) (hS:12096≤S.card) {i j:Place}
    (hi:i.2 < 1728) (hj:j.2 < 1728) (h:select S hS i=select S hS j):i=j:=by
  rw [select,dite_eq_left hi,select,dite_eq_left hj] at h
  have e:=(slots S hS).injective h
  have a:=congrArg Prod.fst e
  have b:=congrArg (fun x => x.2.val) e
  exact Prod.ext a b
def table (r:R) (S:Support) (hS:12096≤S.card) (i:Place) :=
  coeff r (select S hS i)
def obs (y:Y) (S:Support) (hS:12096≤S.card) (l:Fin 32) (i:Place) :=
  y l (select S hS i)
theorem dot_eq {k:ℕ} (a x:Fin k→K) :
    Quad.Eliminate.dot a x=Eliminate.dot a x:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [Quad.Eliminate.dot,Eliminate.dot,ih]
theorem value (r:R) (S:Support) (hS:12096≤S.card) (x:Fin 4096→K) (i:Place) :
    Quad.Recovery.code (table r S hS) x i=r (select S hS i) x:=by
  rw [Quad.Recovery.code,dot_eq,table,eval_coeff]
def errors (S G:Support) (hS:12096≤S.card):Finset Place :=
  ((univ:Finset (Fin 7)) ×ˢ range 1728).filter (fun i => select S hS i∉G)
theorem laws (r:R) (hr:Scalar r 12905 3367 5171)
    (S G:Support) (hS:12096≤S.card) (hd:(S \ G).card≤4)
    (x:W) (y:Y) (hg : ∀ j∈G,∀ l,y l j=r j (x l)) :
    Laws (table r S hS) (obs y S hS) x (errors S G hS) 1728 5171 4:=by
  have bounded (i:Place) (hi:i∈errors S G hS):i.2 < 1728 :=
    mem_range.mp (mem_product.mp (mem_filter.mp hi).1).2
  intro l
  constructor
  · intro a b T ht hs hab
    by_contra ha
    have hc:=hr.zeros _ (sub_ne_zero.mpr ha)
    apply (not_le_of_gt hs)
    refine le_trans (card_le_card_of_injOn (select S hS) ?_ ?_) hc
    · intro i hi
      have h:=hab i hi
      rw [value,value] at h
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,h,sub_self]⟩
    · exact fun i hi j hj => distinct S hS (ht i hi) (ht j hj)
  · intro i hi ht
    have hm:select S hS i∈G:=by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr ht⟩,hn⟩)
    rw [value,obs]
    exact hg _ hm l
  · refine le_trans (card_le_card_of_injOn (select S hS) ?_ ?_) hd
    · intro i hi
      exact mem_sdiff.mpr ⟨retained S hS i (bounded i hi),(mem_filter.mp hi).2⟩
    · exact fun i hi j hj => distinct S hS (bounded i hi) (bounded j hj)
theorem solve (r:R) (hr:Scalar r 12905 3367 5171)
    (S G:Support) (hS:12096≤S.card) (hd:(S \ G).card≤4)
    (x:W) (y:Y) (hg : ∀ j∈G,∀ l,y l j=r j (x l))
    (I:Array Word) (s:St) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hin:Input 7 1728 4096 (table r S hS) (obs y S hS) s.M) :
    let M:=(semXIR I solveMiddle s).M
    Inv M∧Frame s.M M∧Output x M :=
  solve_middle I (laws r hr S G hS hd x y hg) hi hs hin
theorem cost:Lvm6.Hybrid.Decoder.Fixed solveMiddle 2918782905365 0 43832:=Middle.certified
end
end ProjectedMiddleRecovery.Machine
