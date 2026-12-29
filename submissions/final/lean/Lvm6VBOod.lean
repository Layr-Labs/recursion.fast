import Lvm6WhirIface
set_option autoImplicit false
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile
def oodZB (h:List Ev):List E2:=((h.drop (firstCommit h + 3)).take 22).map evVal
def oodZB1 (h:List Ev):List E2:=((h.drop (firstCommit h + 25)).take 22).map evVal
def oodYB (h:List Ev):E2:=(h[firstCommit h + 47]?.map evVal).getD 0
def oodYB1 (h:List Ev):E2:=(h[firstCommit h + 48]?.map evVal).getD 0
def claim0B (h:List Ev):StackClaim6:=(fun pt ↦ eqPt (oodZB h) pt,oodYB h)
def claim1B (h:List Ev):StackClaim6:=(fun pt ↦ eqPt (oodZB1 h) pt,oodYB1 h)
def HasOodB (h:List Ev):Prop:=commits h≠[]∧firstCommit h + 49≤h.length
theorem HasOodB.append {h:List Ev} (hp:HasOodB h) (l:List Ev):HasOodB (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1,by
    rw [firstCommit_append l hp.1,List.length_append]; have:=hp.2; omega⟩
theorem claim0B_append {h:List Ev} (hp:HasOodB h) (l:List Ev):claim0B (h ++ l)=claim0B h:=by
  have hf:=firstCommit_append l hp.1
  have hl:=hp.2
  unfold claim0B oodZB oodYB
  rw [hf,List.getElem?_append_left (by omega),List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
theorem claim1B_append {h:List Ev} (hp:HasOodB h) (l:List Ev):claim1B (h ++ l)=claim1B h:=by
  have hf:=firstCommit_append l hp.1
  have hl:=hp.2
  unfold claim1B oodZB1 oodYB1
  rw [hf,List.getElem?_append_left (by omega),List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
theorem firstCommit_pre : ∀ {p:List Ev} (l:List Ev),commits p=[] →
    firstCommit (p ++ l)=p.length + firstCommit l
  | [],l,_ => by simp
  | Ev.commit _ _ _ :: _,_,hc => by simp [commits] at hc
  | Ev.read _ :: es,l,hc => by
    simp only [List.cons_append,firstCommit,List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.sample _ :: es,l,hc => by
    simp only [List.cons_append,firstCommit,List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.grind _ :: es,l,hc => by
    simp only [List.cons_append,firstCommit,List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.query _ :: es,l,hc => by
    simp only [List.cons_append,firstCommit,List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
end Lvm6.Whir
