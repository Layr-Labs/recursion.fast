import EVChain
import SmallCapsFill2Memo
import ShortFrontMachine
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000
namespace EVFillWire
open Lvm Lvm.X Lvm6 Lvm6.X EVFill2 EvChain ShortFrontAligned
def relocated (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e else (true,denseBase+localOffset2 (8*(e.2.1-5))/8,e.2.2)
def wired := (reqs2L.flatMap fun r => cpOf (fillSources2.getD (r.1-startEV) default) r.2).map relocated
def copiesEV : List (Bool × Nat × Nat) := [
  (true, 16796680, 33554432), (true, 16796681, 33554433),
    (true, 16796684, 33554434), (true, 16796685, 33554435),
    (true, 16796688, 33554436), (true, 16796689, 33554437),
    (true, 16796692, 33554438), (true, 16796693, 33554439),
    (true, 16796696, 33554440), (true, 16796697, 33554441),
    (true, 16796700, 33554442), (true, 16796701, 33554443),
    (true, 16796704, 33554444), (true, 16796705, 33554445),
    (true, 16796708, 33554446), (true, 16796709, 33554447),
    (true, 16796712, 33554448), (true, 16796713, 33554449),
    (true, 16796716, 33554450), (true, 16796717, 33554451),
    (true, 16796852, 33554464), (true, 16796853, 33554465),
    (true, 16796856, 33554466), (true, 16796857, 33554467),
    (true, 16796860, 33554468), (true, 16796861, 33554469),
    (true, 16796864, 33554470), (true, 16796865, 33554471),
    (true, 16796868, 33554472), (true, 16796869, 33554473),
    (true, 16796872, 33554474), (true, 16796873, 33554475),
    (true, 16796876, 33554476), (true, 16796877, 33554477),
    (true, 16796880, 33554478), (true, 16796881, 33554479),
    (true, 33495069, 33554688), (true, 33495070, 33554689),
    (true, 33495071, 33554690), (true, 33495072, 33554691),
    (true, 33495073, 33554692), (true, 33495074, 33554693),
    (true, 33495075, 33554694), (true, 33495076, 33554695),
    (true, 33495077, 33554696), (true, 33495078, 33554697),
    (true, 33495151, 33554704), (true, 33495152, 33554705),
    (true, 33495153, 33554706), (true, 33495154, 33554707),
    (true, 33495155, 33554708), (true, 33495156, 33554709),
    (true, 33495157, 33554710), (true, 33495158, 33554711)]
def layeredFillEV := cpsIR copiesEV
theorem relocated_ok : wired = copiesEV ∧ copiesEV.length = 54 ∧
    (copiesEV.map (fun x => x.2.2)).Nodup ∧ colBD 2 = 429400192 ∧ strD 2 = 131072 := by
  decide +kernel
end EVFillWire
