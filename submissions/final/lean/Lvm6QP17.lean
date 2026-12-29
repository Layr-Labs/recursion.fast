import Lvm6QP18
set_option autoImplicit false
namespace Lvm6.Q
def lv17:ℕ→Lv
  | 0 => ⟨20,7,368,110,1⟩
  | 1 => ⟨19,6,256,45,1⟩
  | 2 => ⟨18,5,256,28,1⟩
  | 3 => ⟨17,5,256,21,1⟩
  | _ => ⟨16,5,256,18,0⟩
def s61P17:List It:=[.cap 0,.B,.G 18,.D 23,.E 1]
def s62P17:List It:=[.K 4,.G 5,.D 16,.E 8,.G 1,.E 21] ++ core 15 11
def lvlMid17 (i ℓ ν gq:ℕ):List It :=
  rep ℓ [.E 4,.G 10,.D 1] ++
    [.E ℓ,.cap (i + 1),.B,.G 18,.D (ν - 1),.E 1,.G gq,.D ((lv17 i).d - 1),.D 1,.open i]
def lvlEnd17:List It:=rep 4 [.E 4,.G 10,.D 1] ++ [.E 8,.G 18,.D 2,.open 4] ++ rep 2 (R 2 2)
def s66P17:List It :=
  lvlMid17 0 6 18 19 ++ lvlMid17 1 4 14 17 ++ lvlMid17 2 4 10 18 ++ lvlMid17 3 4 6 17 ++ lvlEnd17
def sched17 (mid:List It):List It:=s61P17 ++ s62P17 ++ s63 ++ mid ++ s65 ++ s66P17
theorem body17:bodyBytes (walk lv17 w06 (sched17 [])).1=221472:=by decide +kernel
theorem plan17_ok (v:ℕ) :
    walkOK lv17 (sched17 [])=true∧refsOK (plan6 lv17 (hdrLen v) (sched17 []))=true ∧
      (plan6 lv17 (hdrLen v) (sched17 [])).length=2 + 3626 + 298:=by
  have hr:refsFrom 2 (walk lv17 w06 (sched17 [])).1=true:=by decide +kernel
  have hl:(walk lv17 w06 (sched17 [])).1.length=3626 + 298:=by decide +kernel
  refine ⟨by decide +kernel,?_,?_⟩
  · simp only [refsOK,plan6,refsFrom,refsOK1,hr,hdrLen]; simp
  · simp only [plan6,List.length_cons,hl]
end Lvm6.Q
