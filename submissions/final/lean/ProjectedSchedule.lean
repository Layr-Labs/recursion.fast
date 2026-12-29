import RecursionFast.Contract
namespace ProjectedRS
open RecursionFast
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
def R:Nat:=2^64
def Q:Nat:=2^128
def cap (num den:Nat):=min (R-1) (2046 * R * den / (2048 * num))
def simple (d:Nat):=cap d 1
def late (n a d r delta t:Nat):=cap (Q * (a + r*d - 1 + delta)^t) (n^t)
def choose2 (m:Nat):=m * (m-1) / 2
def probeNumerator (l h:Nat) :=
  (Q+1)*choose2 l * choose2 h + (Q * (Q-1) * (Q-2) / 6) * l^3
def probes (m l h h':Nat) (paired:Bool) :=
  let a:=m^4 * probeNumerator l h
  let b:=Q^3 * choose2 h
  if paired then
    cap (a * choose2 h' + (m-1)^5 * probeNumerator l h' * choose2 h) (b * choose2 h')
  else cap a b
def compression (n l d:Nat) :=
  let positions:=84186
  let a:=2^32
  let bases:=l * (1+n+(if d=2 then choose2 n else 0))
  let vectors:=positions + choose2 positions * a + if d=2 then
    (positions * (positions-1) * (positions-2) / 6)*a^2 +
    (positions * (positions-1) * (positions-2) * (positions-3) / 24)*a^3
    else 0
  bases * vectors * 20^3
def firstDual (n l h h' d:Nat) :=
  let a:=20^4 * probeNumerator l h
  let b:=Q^3 * choose2 h
  cap (a * choose2 h' + 19^5 * probeNumerator l h' * choose2 h +
        compression n l d * Q * choose2 h * choose2 h') (b * choose2 h')
def foldCap (n a d j:Nat):=(n - a - j*d + 1 + d) / (d+1)
def schedule111680622:Bool :=
  (late 2097152 133971 2 5 4332 27 == 4115733456140) &&
  (firstDual 2097152 2500 (foldCap 2097152 133971 2 0) (foldCap 2097152 133971 2 1) 2 == 574794846519903) &&
  (simple ((foldCap 2097152 133971 2 0) + 2) == 28161433864510) &&
  (simple (4 * 2500) == 1842872967520006) &&
  (simple ((foldCap 2097152 133971 2 1) + 2) == 28161433864510) &&
  (simple (5 * 2500) == 1474298374016005) &&
  (probes 18 2500 (foldCap 2097152 133971 2 2) (foldCap 2097152 133971 2 3) true == 993687293713868) &&
  (simple ((foldCap 2097152 133971 2 2) + 2) == 28161476898815) &&
  (simple (4 * 2500) == 1842872967520006) &&
  (simple ((foldCap 2097152 133971 2 3) + 2) == 28161519933251) &&
  (simple (5 * 2500) == 1474298374016005) &&
  (probes 16 2500 (foldCap 2097152 133971 2 4) (foldCap 2097152 133971 2 5) false == 23120221837252920) &&
  (simple ((foldCap 2097152 133971 2 4) + 2) == 28161519933251) &&
  (simple (4 * 2500) == 1842872967520006) &&
  (simple (27 * 3367) == 202716229143429) &&
  (late 2097152 12905 4 4 1412 15 == 16349429251964) &&
  (probes 15 3367 (foldCap 2097152 12905 4 0) (foldCap 2097152 12905 4 1) true == 427695953500552) &&
  (simple ((foldCap 2097152 12905 4 0) + 2) == 44209286929653) &&
  (simple (4 * 3367) == 1368334546718151) &&
  (simple ((foldCap 2097152 12905 4 1) + 2) == 44209392985023) &&
  (simple (5 * 3367) == 1094667637374521) &&
  (probes 13 3367 (foldCap 2097152 12905 4 2) (foldCap 2097152 12905 4 3) true == 907290179402939) &&
  (simple ((foldCap 2097152 12905 4 2) + 2) == 44209499040902) &&
  (simple (4 * 3367) == 1368334546718151) &&
  (simple ((foldCap 2097152 12905 4 3) + 2) == 44209499040902) &&
  (simple (5 * 3367) == 1094667637374521) &&
  (simple (15 * 6159) == 199477509067490) &&
  (late 1048576 1052 5 4 106 11 == 15195462019254) &&
  (probes 11 6159 (foldCap 1048576 1052 5 0) (foldCap 1048576 1052 5 1) true == 62917003246845) &&
  (simple ((foldCap 1048576 1052 5 0) + 2) == 105554325420700) &&
  (simple (4 * 6159) == 748040659003087) &&
  (simple ((foldCap 1048576 1052 5 1) + 2) == 105554930008191) &&
  (simple (5 * 6159) == 598432527202470) &&
  (probes 9 6159 (foldCap 1048576 1052 5 2) (foldCap 1048576 1052 5 3) true == 183394089499382) &&
  (simple ((foldCap 1048576 1052 5 2) + 2) == 105555534602607) &&
  (simple (4 * 6159) == 748040659003087) &&
  (simple ((foldCap 1048576 1052 5 3) + 2) == 105556139203950) &&
  (simple (5 * 6159) == 598432527202470) &&
  (simple 2500 == 7371491870080027)
theorem checked111680622:schedule111680622=true:=by decide +kernel
end ProjectedRS
