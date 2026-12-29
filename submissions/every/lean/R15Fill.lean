-- Four-level specialization of Lvm6XFillG and #140 G3R24Fill.
import R15Bounds
import Lvm6XFill17
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
namespace Lvm6.X
open RecursionFast Lvm Lvm.X Lvm6.Whir
open Lvm6.X.ScheduleChain
open Lvm6.Node.R14 (P17T24)
def firstOpenEvent24 : ℕ := 6888
def openSources24 : List Src := [
  .rd 86560 16, .rd 86576 16, .rd 86592 16, .rd 86608 16, .rd 86624 8, .smp 1221, .smp 1222,
  .rd 86632 16, .rd 86648 16, .rd 86664 16, .rd 86680 16, .rd 86696 8, .smp 1223, .smp 1224,
  .rd 86704 16, .rd 86720 16, .rd 86736 16, .rd 86752 16, .rd 86768 8, .smp 1225, .smp 1226,
  .rd 86776 16, .rd 86792 16, .rd 86808 16, .rd 86824 16, .rd 86840 8, .smp 1227, .smp 1228,
  .rd 86848 16, .rd 86864 16, .rd 86880 16, .rd 86896 16, .rd 86912 8, .smp 1229, .smp 1230,
  .rd 86920 16, .rd 86936 16, .rd 86952 16, .rd 86968 16, .rd 86984 8, .smp 1231, .smp 1232,
  .rd 86992 16, .rd 87008 16, .rd 87024 16, .rd 87040 16, .rd 87056 8, .smp 1233, .smp 1234,
  .rd 87064 16, .rd 87080 16, .rd 87096 16, .rd 87112 16, .rd 87128 16, .rd 87144 16, .rd 87160 16,
  .cap, .smp 1235, .rd 89224 8, .smp 1236, .smp 1237, .smp 1238, .smp 1239, .smp 1240, .smp 1241,
  .smp 1242, .smp 1243, .smp 1244, .smp 1245, .smp 1246, .smp 1247, .smp 1248, .smp 1249, .smp 1250,
  .smp 1251, .smp 1252, .rd 89232 16, .rd 89248 8, .smp 1253, .smp 1254, .smp 1255, .smp 1256,
  .smp 1257, .smp 1258, .smp 1259, .smp 1260, .smp 1261, .smp 1262, .smp 1263, .smp 1264, .smp 1265,
  .smp 1266, .smp 1267, .smp 1268, .smp 1269, .smp 1270, .smp 1271, .smp 1272, .smp 1273, .smp 1274,
  .smp 1275, .smp 1276, .smp 1277, .smp 1278, .smp 1279, .smp 1280, .smp 1281, .smp 1282, .smp 1283,
  .smp 1284, .smp 1285, .smp 1286, .smp 1287, .opn,
  .rd 223464 16, .rd 223480 16, .rd 223496 16, .rd 223512 16, .rd 223528 8, .smp 1288, .smp 1289,
  .rd 223536 16, .rd 223552 16, .rd 223568 16, .rd 223584 16, .rd 223600 8, .smp 1290, .smp 1291,
  .rd 223608 16, .rd 223624 16, .rd 223640 16, .rd 223656 16, .rd 223672 8, .smp 1292, .smp 1293,
  .rd 223680 16, .rd 223696 16, .rd 223712 16, .rd 223728 16, .rd 223744 8, .smp 1294, .smp 1295,
  .rd 223752 16, .rd 223768 16, .rd 223784 16, .rd 223800 16, .rd 223816 8, .smp 1296, .smp 1297,
  .rd 223824 16, .rd 223840 16, .rd 223856 16, .rd 223872 16, .rd 223888 16, .cap, .smp 1298,
  .rd 225952 8, .smp 1299, .smp 1300, .smp 1301, .smp 1302, .smp 1303, .smp 1304, .smp 1305,
  .smp 1306, .smp 1307, .smp 1308, .smp 1309, .smp 1310, .rd 225960 16, .rd 225976 8, .smp 1311,
  .smp 1312, .smp 1313, .smp 1314, .smp 1315, .smp 1316, .smp 1317, .smp 1318, .smp 1319, .smp 1320,
  .smp 1321, .opn,
  .rd 289984 16, .rd 290000 16, .rd 290016 16, .rd 290032 16, .rd 290048 8, .smp 1322, .smp 1323,
  .rd 290056 16, .rd 290072 16, .rd 290088 16, .rd 290104 16, .rd 290120 8, .smp 1324, .smp 1325,
  .rd 290128 16, .rd 290144 16, .rd 290160 16, .rd 290176 16, .rd 290192 8, .smp 1326, .smp 1327,
  .rd 290200 16, .rd 290216 16, .rd 290232 16, .rd 290248 16, .rd 290264 8, .smp 1328, .smp 1329,
  .rd 290272 16, .rd 290288 16, .rd 290304 16, .rd 290320 16, .rd 290336 8, .smp 1330, .smp 1331,
  .rd 290344 16, .rd 290360 16, .rd 290376 16, .rd 290392 16, .rd 290408 16, .rd 290424 16, .rd 290440 16,
  .rd 290456 16, .rd 290472 16, .rd 290488 16, .rd 290504 16, .rd 290520 16, .rd 290536 16, .rd 290552 16,
  .rd 290568 16, .rd 290584 16, .rd 290600 16, .rd 290616 16, .rd 290632 16, .rd 290648 16, .rd 290664 16,
  .rd 290680 16, .rd 290696 16, .rd 290712 16, .rd 290728 16, .rd 290744 16, .rd 290760 16, .rd 290776 16,
  .rd 290792 16, .rd 290808 16, .rd 290824 16, .rd 290840 16, .rd 290856 16, .rd 290872 16, .rd 290888 16,
  .rd 290904 16, .rd 290920 16, .rd 290936 16, .rd 290952 16, .rd 290968 16, .rd 290984 16, .rd 291000 16,
  .rd 291016 16, .rd 291032 16, .rd 291048 16, .rd 291064 16, .rd 291080 16, .rd 291096 16, .rd 291112 16,
  .rd 291128 16, .rd 291144 16, .rd 291160 16, .rd 291176 16, .rd 291192 16, .rd 291208 16, .rd 291224 16,
  .rd 291240 16, .rd 291256 16, .rd 291272 16, .rd 291288 16, .rd 291304 16, .rd 291320 16, .rd 291336 16,
  .rd 291352 16, .rd 291368 16, .rd 291384 16, .rd 291400 16, .rd 291416 16, .rd 291432 16, .rd 291448 16,
  .rd 291464 16, .rd 291480 16, .rd 291496 16, .rd 291512 16, .rd 291528 16, .rd 291544 16, .rd 291560 16,
  .rd 291576 16, .rd 291592 16, .rd 291608 16, .rd 291624 16, .rd 291640 16, .rd 291656 16, .rd 291672 16,
  .rd 291688 16, .rd 291704 16, .rd 291720 16, .rd 291736 16, .rd 291752 16, .rd 291768 16, .rd 291784 16,
  .rd 291800 16, .rd 291816 16, .rd 291832 16, .rd 291848 16, .rd 291864 16, .rd 291880 16, .rd 291896 16,
  .rd 291912 16, .rd 291928 16, .rd 291944 16, .rd 291960 16, .rd 291976 16, .rd 291992 16, .rd 292008 16,
  .rd 292024 16, .rd 292040 16, .rd 292056 16, .rd 292072 16, .rd 292088 16, .rd 292104 16, .rd 292120 16,
  .rd 292136 16, .rd 292152 16, .rd 292168 16, .rd 292184 16, .rd 292200 16, .rd 292216 16, .rd 292232 16,
  .rd 292248 16, .rd 292264 16, .rd 292280 16, .rd 292296 16, .rd 292312 16, .rd 292328 16, .rd 292344 16,
  .rd 292360 16, .rd 292376 16, .rd 292392 16, .rd 292408 16, .rd 292424 16, .rd 292440 16, .rd 292456 16,
  .rd 292472 8, .smp 1332, .smp 1333, .smp 1334, .smp 1335, .smp 1336, .opn,
  .rd 324128 16, .rd 324144 16, .rd 324160 8, .smp 1337,
  .rd 324168 16, .rd 324184 16, .rd 324200 8, .smp 1338,
  .rd 324208 16, .rd 324224 16, .rd 324240 8, .smp 1339,
  .rd 324248 16, .rd 324264 16, .rd 324280 8, .smp 1340,
  .rd 324288 16, .rd 324304 16, .rd 324320 8, .smp 1341,
  .rd 324328 16, .rd 324344 16, .rd 324360 8, .smp 1342,
  .rd 324368 16, .rd 324384 16, .rd 324400 8, .smp 1343]

def rndH : ℕ → ℕ | 0 => 7 | _ => 5
def fg24 : FillGeo := ⟨rndH, (fun i ↦ match i with
  | 0 => (tailOps 7 15 64 16 33 0).length
  | _ => (tailOps 5 13 64 11 9 1).length), 133, firstOpenEvent24⟩

def reqs24 : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (fg24.rnd i)).flatMap fun k ↦
    [(fg24.N + fg24.base i + 7*k + 5, F17.ch i k), (fg24.N + fg24.base i + 7*k + 6, F17.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (fg24.rnd i)).map fun k ↦
    (fg24.N + fg24.base i + 7*fg24.rnd i + k, F17.hi i + 2*k)) ++
  ((List.range fg24.nFin).map fun k ↦ (fg24.N + fg24.base 2 + 7*fg24.rnd 2 + k, F17.s + 2*k))

theorem openingSourceTable24 :
    ops24.length - H19.opsD.length = firstOpenEvent24 ∧
    srcs24.drop firstOpenEvent24 = openSources24 ∧
    ops24.drop firstOpenEvent24 = H19.opsD ∧ H19.opsD.length ≤ ops24.length := by
  decide +kernel

def fillTab24 := reqs24.flatMap fun r ↦ cpOf (openSources24.getD (r.1 - firstOpenEvent24) default) r.2
theorem reqs24_ge : reqs24.all (fun r ↦ decide (firstOpenEvent24 ≤ r.1)) = true := by decide +kernel

theorem fillTab24_eq :
    fillTab24 = reqs24.flatMap fun r ↦ cpOf (srcs24.getD r.1 default) r.2 := by
  unfold fillTab24
  rw [flatMap_getD_drop srcs24 default firstOpenEvent24 cpOf reqs24 reqs24_ge, openingSourceTable24.2.1]
def fillIR24 := cpsIR fillTab24

theorem fill24_checked :
    ops24.drop firstOpenEvent24 = H19.opsD ∧
    srcs24.length = ops24.length ∧ H19.opsD.length ≤ ops24.length ∧
    reqs24.all (fun r ↦ srcOKAt P17T24.piLen 1344 (srcs24.getD r.1 default)) = true ∧
    fillTab24.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab24.map fun e ↦ e.2.2) = true ∧ fillTab24.length = 358 := by
  refine ⟨openingSourceTable24.2.2.1, length_srcsOp _ _ _ _ _ _ _ _, openingSourceTable24.2.2.2, ?_, ?_⟩
  · rw [all_getD_drop srcs24 default firstOpenEvent24 (srcOKAt P17T24.piLen 1344) reqs24 reqs24_ge,
      openingSourceTable24.2.1]
    decide +kernel
  · decide +kernel

theorem fillIR24_sem (I : Array Word) (s : St) (hM : Inv s.M) (hs : 67108864 ≤ s.M.size) :
    (∀ e ∈ fillTab24, rd (semXIR I fillIR24 s).M e.2.2 = cpV I s.M e) ∧
    (∀ y, regs ≤ y → y ∉ fillTab24.map (fun e ↦ e.2.2) →
      rd (semXIR I fillIR24 s).M y = rd s.M y) ∧
    Inv (semXIR I fillIR24 s).M ∧ (semXIR I fillIR24 s).o = s.o ∧
    (semXIR I fillIR24 s).M.size = s.M.size :=
  cpsIR_sem I 33554432 67108864 fillTab24 s hM hs fill24_checked.2.2.2.2.1
    (nodup_of_sortedLt fill24_checked.2.2.2.2.2.1)

theorem fillIR24_bound : PartOk fillIR24 7522 ∧ sizeIR fillIR24 ≤ 7522 := by
  have h : 21 * fillTab24.length + 4 ≤ 7522 := by rw [fill24_checked.2.2.2.2.2.2]
  unfold fillIR24
  generalize fillTab24 = tab at h ⊢
  exact ⟨⟨wf_cpsIR tab, noLoopT_cpsIR tab, fun t ↦ outs_cpsIR t tab, fun t ↦ (cost_cpsIR t tab).trans h⟩,
    (sizeIR_cpsIR tab).trans h⟩
#print axioms openingSourceTable24
#print axioms fillTab24_eq
#print axioms fill24_checked
#print axioms fillIR24_sem
#print axioms fillIR24_bound
end Lvm6.X
