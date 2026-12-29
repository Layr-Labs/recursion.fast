import Lvm6QPlan
set_option autoImplicit false
namespace Lvm6.Q
def R (n g:ℕ):List It:=[.E n,.G g]
def rep (k:ℕ) (l:List It):List It:=(List.replicate k l).flatten
def layer (e:ℕ):List It:=[.E 47,.G 6] ++ rep e (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3,.G 2]
def core (e r:ℕ):List It :=
  [.G 3,.D 5,.E 1] ++ rep 12 (layer e) ++ rep 6 (R 2 2) ++ [.E 1] ++ rep r (R 2 2) ++ [.E 64]
def s63:List It:=core 10 10
def s65:List It:=[.B,.G 17,.D 32]
def bodyBytes (P:List PE6):ℕ :=
  (P.map fun e => match e.k with
    | .fs _ _ => e.len - 32
    | .leaf => e.len
    | .node .. => 32
    | _ => 0).sum
def hdrLen (v:ℕ):ℕ:=136 + 16 * v
end Lvm6.Q
