import LogLoop
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {x:Digest} {π:Proof} {L:Log} {s:St} {p:XIR} {i:Nat}
theorem stride_sem (h:RdDom (pos π) x π L) (hs:Inv s.M) (hi:i < L.length)
    (ha:rd s.M rP=toWord (posE4 (pos π) L i)) :
    rd (semXIR (crTape x π L) advance s).M rP=toWord (posE4 (pos π) L (i+1)):=by
  have hm:=hs.1
  have hw:=h.hq _ (List.getElem_mem hi)
  have hp:posE4 (pos π) L i < 2^64:=by have:=h.posE_lt hi;omega
  have hv:posE4 (pos π) L (i+1)=posE4 (pos π) L i + 5 +
      (ceil8 ((crTape x π L).getD (posE4 (pos π) L i) 0)).toNat:=by
    rw [cr_tp_len h hi,toNat_ceil8 hw]
    simp only [posE4,entryOff_succ L hi,qWords]
    omega
  rw [hv]
  simp only [advance,ceil8Ps,semXIR,runPrims,List.cons_append,List.nil_append,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,rP,rQL,rT1,rT2,rKc,regs] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,ha,toNat_toWord hp,XOp.eval]
  change toWord _ + ceil8 _ + 5=toWord _
  rw [show (5:Word)=toWord 5 by rfl]
  generalize ceil8 _=c
  have hc:c=toWord c.toNat:=by simp [toWord]
  exact (congrArg (fun v => toWord (posE4 (pos π) L i) + v + toWord 5) hc).trans
    (by rw [toWord_add,toWord_add];congr 1;omega)
def Closed (P:ℕ→Mem→Prop) := ∀ i M N,(∀ k,240≤k→ rd N k=rd M k)→P i M→P i N
def Act (x:Digest) (π:Proof) (L:Log) (p:XIR) (P:ℕ→Mem→Prop) :=
  ∀ i,i < L.length → ∀ s:St,Inv s.M→2^34≤s.M.size →
    rd s.M rP=toWord (posE4 (pos π) L i)→P i s.M →
    let u:=semXIR (crTape x π L) p s
    Inv u.M∧rd u.M rP=toWord (posE4 (pos π) L i)∧P (i+1) u.M
attribute [local irreducible] semXIR rd runPrims entryT start
theorem iterate {P:ℕ→Mem→Prop} (h:Compiled.Admissible x π L)
    (hp:Ptr (pos π) s) (hlen:rd s.M limitReg=toWord L.length)
    (hroom:2^34≤s.M.size) (h₀:P 0 s.M) (hcl:Closed P) (step:Act x π L p P) :
    let u:=semXIR (crTape x π L) (visit p) s
    Inv u.M∧P L.length u.M:=by
  let I:=crTape x π L
  let u:=semXIR I start s
  have ha:=start_sem hp h.1 I
  have hu:=inv_sem I wf_start hp.1
  have ht:RdDom (pos π) x π L:=⟨rfl,h.2.1,h.2.2⟩
  have hb:=ht.small
  have hn:(rd (entryT rCW rN u.M) rCW).toNat=L.length:=by
    rw [rd_entryT ((by decide:rCW < regs).trans_le hu.1),ha.1,hlen,
      show I.getD (pos π) 0=toWord L.length from cr_tp_posL ht,
      toNat_toWord (by omega),min_self]
  have ini:P 0 (enter u).M:=by
    refine hcl 0 s.M _ ?_ h₀
    intro k hk
    refine (entryT_frame (n:=rN) u.M (by unfold rCW;omega:rCW≠k)).trans ?_
    by_cases hk':k < regs
    · exact high_start I hp.1 hk hk'
    exact hframe I start s lo_start k (le_of_not_gt hk')
  have hz:rd (enter u).M rP=toWord (posE4 (pos π) L 0) :=
    (entryT_frame (n:=rN) u.M (by decide:rCW≠rP)).trans ha.2
  have main (n j:ℕ) (hlen:j+n=L.length) (r:St) (hr:Inv r.M)
      (hs:2^34≤r.M.size) (hj:rd r.M rP=toWord (posE4 (pos π) L j)) (hC:P j r.M) :
      let t:=iterL (semXIR I (.seq p advance)) rCW n r
      Inv t.M∧P L.length t.M:=by
    induction n generalizing j r with
    | zero =>
      have:j=L.length:=by omega
      exact ⟨hr,this ▸ hC⟩
    | succ n ih =>
      have hi:j < L.length:=by omega
      let v:=semXIR I p r
      let w:=semXIR I advance v
      let t:=decS rCW w
      obtain ⟨hv,hp',hc⟩:=step j hi r hr hs hj hC
      have hw:Inv w.M:=inv_sem I wf_advance hv
      have hd:Inv t.M:=Lvm.X.inv_decS hw (by decide)
      have hs':2^34≤t.M.size:=by
        unfold t w v
        rw [size_decS,size_sem,size_sem]
        exact hs
      have hi':rd t.M rP=toWord (posE4 (pos π) L (j+1)) :=
        (rd_decS (by decide:rCW≠rP) _).trans (stride_sem ht hv hi hp')
      have ht':P (j+1) t.M:=by
        refine hcl _ v.M _ ?_ hc
        intro k hk
        refine (rd_decS (by unfold rCW;omega:rCW≠k) w).trans ?_
        by_cases hk':k < regs
        · exact high_advance I hv hk hk'
        exact hframe I advance v lo_advance k (le_of_not_gt hk')
      rw [iterL,Lvm.X.semXIR_seq]
      exact ih (j+1) (by omega) t hd hs' hi' ht'
  dsimp only
  rw [visit_count hn]
  exact main L.length 0 (by omega) (enter u) (inv_enter hu)
    (by unfold enter u;dsimp only;rw [size_entryT,size_sem];exact hroom) hz ini
end ProjectedRow.LogTree.Depth
