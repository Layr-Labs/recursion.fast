import G3R24TraceReplay
import Lvm6XFill17

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X
open Lvm6.X.ScheduleChain
open Lvm6.V.T24 (P17T24)

def firstOpenEvent24 : Nat := 6888
def openSources24 : List Src := [
  .rd 86560 16, .rd 86576 16, .rd 86592 16, .rd 86608 16, .rd 86624 8, .smp 1221, .smp 1222, .rd 86632 16,
  .rd 86648 16, .rd 86664 16, .rd 86680 16, .rd 86696 8, .smp 1223, .smp 1224, .rd 86704 16, .rd 86720 16,
  .rd 86736 16, .rd 86752 16, .rd 86768 8, .smp 1225, .smp 1226, .rd 86776 16, .rd 86792 16, .rd 86808 16,
  .rd 86824 16, .rd 86840 8, .smp 1227, .smp 1228, .rd 86848 16, .rd 86864 16, .rd 86880 16, .rd 86896 16,
  .rd 86912 8, .smp 1229, .smp 1230, .rd 86920 16, .rd 86936 16, .rd 86952 16, .rd 86968 16, .rd 86984 8,
  .smp 1231, .smp 1232, .rd 86992 16, .rd 87008 16, .rd 87024 16, .rd 87040 16, .rd 87056 16, .rd 87072 16,
  .cap, .smp 1233, .rd 89136 8, .smp 1234, .smp 1235, .smp 1236, .smp 1237, .smp 1238,
  .smp 1239, .smp 1240, .smp 1241, .smp 1242, .smp 1243, .smp 1244, .smp 1245, .smp 1246,
  .smp 1247, .smp 1248, .smp 1249, .smp 1250, .smp 1251, .rd 89144 16, .rd 89160 8, .smp 1252,
  .smp 1253, .smp 1254, .smp 1255, .smp 1256, .smp 1257, .smp 1258, .smp 1259, .smp 1260,
  .smp 1261, .smp 1262, .smp 1263, .smp 1264, .smp 1265, .smp 1266, .smp 1267, .smp 1268,
  .smp 1269, .smp 1270, .smp 1271, .smp 1272, .opn, .rd 154688 16, .rd 154704 16, .rd 154720 16,
  .rd 154736 16, .rd 154752 8, .smp 1273, .smp 1274, .rd 154760 16, .rd 154776 16, .rd 154792 16, .rd 154808 16,
  .rd 154824 8, .smp 1275, .smp 1276, .rd 154832 16, .rd 154848 16, .rd 154864 16, .rd 154880 16, .rd 154896 8,
  .smp 1277, .smp 1278, .rd 154904 16, .rd 154920 16, .rd 154936 16, .rd 154952 16, .rd 154968 8, .smp 1279,
  .smp 1280, .rd 154976 16, .rd 154992 16, .rd 155008 16, .rd 155024 16, .cap, .smp 1281, .rd 157088 8,
  .smp 1282, .smp 1283, .smp 1284, .smp 1285, .smp 1286, .smp 1287, .smp 1288, .smp 1289,
  .smp 1290, .smp 1291, .smp 1292, .smp 1293, .smp 1294, .smp 1295, .rd 157096 16, .rd 157112 8,
  .smp 1296, .smp 1297, .smp 1298, .smp 1299, .smp 1300, .smp 1301, .smp 1302, .smp 1303,
  .smp 1304, .opn, .rd 192960 16, .rd 192976 16, .rd 192992 16, .rd 193008 16, .rd 193024 8, .smp 1305,
  .smp 1306, .rd 193032 16, .rd 193048 16, .rd 193064 16, .rd 193080 16, .rd 193096 8, .smp 1307, .smp 1308,
  .rd 193104 16, .rd 193120 16, .rd 193136 16, .rd 193152 16, .rd 193168 8, .smp 1309, .smp 1310, .rd 193176 16,
  .rd 193192 16, .rd 193208 16, .rd 193224 16, .rd 193240 8, .smp 1311, .smp 1312, .rd 193248 16, .rd 193264 16,
  .rd 193280 16, .rd 193296 16, .cap, .smp 1313, .rd 195360 8, .smp 1314, .smp 1315, .smp 1316,
  .smp 1317, .smp 1318, .smp 1319, .smp 1320, .smp 1321, .smp 1322, .smp 1323, .rd 195368 16,
  .rd 195384 8, .smp 1324, .smp 1325, .smp 1326, .smp 1327, .smp 1328, .opn, .rd 213312 16,
  .rd 213328 16, .rd 213344 16, .rd 213360 16, .rd 213376 8, .smp 1329, .smp 1330, .rd 213384 16, .rd 213400 16,
  .rd 213416 16, .rd 213432 16, .rd 213448 8, .smp 1331, .smp 1332, .rd 213456 16, .rd 213472 16, .rd 213488 16,
  .rd 213504 16, .rd 213520 8, .smp 1333, .smp 1334, .rd 213528 16, .rd 213544 16, .rd 213560 16, .rd 213576 16,
  .rd 213592 8, .smp 1335, .smp 1336, .rd 213600 16, .rd 213616 16, .rd 213632 16, .rd 213648 16, .cap,
  .smp 1337, .rd 215712 8, .smp 1338, .smp 1339, .smp 1340, .smp 1341, .smp 1342, .smp 1343,
  .rd 215720 16, .rd 215736 8, .smp 1344, .smp 1345, .smp 1346, .smp 1347, .smp 1348, .opn,
  .rd 230976 16, .rd 230992 16, .rd 231008 16, .rd 231024 16, .rd 231040 8, .smp 1349, .smp 1350, .rd 231048 16,
  .rd 231064 16, .rd 231080 16, .rd 231096 16, .rd 231112 8, .smp 1351, .smp 1352, .rd 231120 16, .rd 231136 16,
  .rd 231152 16, .rd 231168 16, .rd 231184 8, .smp 1353, .smp 1354, .rd 231192 16, .rd 231208 16, .rd 231224 16,
  .rd 231240 16, .rd 231256 8, .smp 1355, .smp 1356, .rd 231264 16, .rd 231280 16, .rd 231296 16, .rd 231312 16,
  .rd 231328 16, .rd 231344 16, .rd 231360 16, .rd 231376 16, .rd 231392 8, .smp 1357, .smp 1358, .smp 1359,
  .opn, .rd 244392 16, .rd 244408 16, .rd 244424 8, .smp 1360, .rd 244432 16, .rd 244448 16, .rd 244464 8,
  .smp 1361
]

def fg24 : FillGeo := ⟨rndD, fun i ↦ (tails17 i).length, 8, firstOpenEvent24⟩

def reqs24 : List (ℕ × ℕ) := reqsOf fg24 F17.ch F17.hi F17.s

def fillTab24 : List (Bool × ℕ × ℕ) :=
  fillTabOf srcs24 fg24 F17.ch F17.hi F17.s

def fillIR24 : XIR := cpsIR fillTab24

theorem openingSourceTable24 :
    ops24.length - ops17.length = firstOpenEvent24 ∧
      srcs24.drop firstOpenEvent24 = openSources24 ∧
      ops24.drop firstOpenEvent24 = ops17 ∧
      0 < ops17.length ∧ ops17.length ≤ ops24.length := by
  decide +kernel

theorem reqs24_ge : reqs24.all (fun r ↦ decide (firstOpenEvent24 ≤ r.1)) = true := by
  decide +kernel

theorem fillTab24_eq :
    fillTab24 = reqs24.flatMap (fun r ↦ cpOf (openSources24.getD (r.1 - firstOpenEvent24) default) r.2) := by
  unfold fillTab24 reqs24
  rw [fillTabOf_drop srcs24 fg24 F17.ch F17.hi F17.s firstOpenEvent24 reqs24_ge, openingSourceTable24.2.1]

theorem fill24_ok :
    fillTab24.all (cpOK 33554432 67108864) = true ∧
    (fillTab24.map fun e ↦ e.2.2).Nodup ∧
    reqs24.all (fun r ↦ srcOKAt P17T24.piLen nch24 (srcs24.getD r.1 default)) = true ∧
    srcs24.length = ops24.length ∧ 0 < ops17.length ∧ ops17.length ≤ ops24.length ∧ fillTab24.length = 140 := by
  have hL : srcs24.length = ops24.length := length_srcsOp _ _ _ _ _ _ _ _
  have hR : reqs24.all (fun r ↦ srcOKAt P17T24.piLen nch24 (srcs24.getD r.1 default)) = true := by
    rw [all_getD_drop srcs24 default firstOpenEvent24 (srcOKAt P17T24.piLen nch24) reqs24 reqs24_ge,
      openingSourceTable24.2.1, checkedReplay24.2.2.1]
    decide +kernel
  have ht := openingSourceTable24.2.2.2
  rw [fillTab24_eq]
  let tab := reqs24.flatMap (fun r ↦ cpOf (openSources24.getD (r.1 - firstOpenEvent24) default) r.2)
  have bounds : tab.all (cpOK 33554432 67108864) = true ∧
      sortedLt (tab.map fun e ↦ e.2.2) = true ∧ tab.length = 140 := by
    unfold tab
    decide +kernel
  exact ⟨bounds.1, nodup_of_sortedLt bounds.2.1, hR, hL, ht.1, ht.2, bounds.2.2⟩

theorem nch24_exact : nch24 = 1362 := by
  exact checkedReplay24.2.2.1

theorem wf_fillIR24 : WF fillIR24 := wf_cpsIR fillTab24

theorem fillIR24_sem (I : Array Word) (s : St) (hM : Inv s.M) (hs : 67108864 ≤ s.M.size) :
    (∀ e ∈ fillTab24, rd (semXIR I fillIR24 s).M e.2.2 = cpV I s.M e) ∧
    (∀ y, regs ≤ y → y ∉ fillTab24.map (fun e ↦ e.2.2) →
      rd (semXIR I fillIR24 s).M y = rd s.M y) ∧
    Inv (semXIR I fillIR24 s).M ∧ (semXIR I fillIR24 s).o = s.o ∧
    (semXIR I fillIR24 s).M.size = s.M.size :=
  cpsIR_sem I 33554432 67108864 fillTab24 s hM hs fill24_ok.1 fill24_ok.2.1

#print axioms openingSourceTable24
#print axioms fill24_ok
#print axioms wf_fillIR24
#print axioms fillIR24_sem

end Lvm6.X
