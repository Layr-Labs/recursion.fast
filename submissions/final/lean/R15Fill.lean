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
  .cap, .smp 1235, .rd 89224 8, .smp 1236, .smp 1237, .smp 1238, .smp 1239,
  .smp 1240, .smp 1241, .smp 1242, .smp 1243, .smp 1244, .smp 1245, .smp 1246,
  .smp 1247, .smp 1248, .smp 1249, .smp 1250, .smp 1251, .smp 1252, .rd 89232 16,
  .rd 89248 8, .smp 1253, .smp 1254, .smp 1255, .smp 1256, .smp 1257, .smp 1258,
  .smp 1259, .smp 1260, .smp 1261, .smp 1262, .smp 1263, .smp 1264, .smp 1265,
  .smp 1266, .smp 1267, .smp 1268, .smp 1269, .smp 1270, .smp 1271, .smp 1272,
  .opn, .rd 158568 16, .rd 158584 16, .rd 158600 16, .rd 158616 16, .rd 158632 8, .smp 1273,
  .smp 1274, .rd 158640 16, .rd 158656 16, .rd 158672 16, .rd 158688 16, .rd 158704 8, .smp 1275,
  .smp 1276, .rd 158712 16, .rd 158728 16, .rd 158744 16, .rd 158760 16, .rd 158776 8, .smp 1277,
  .smp 1278, .rd 158784 16, .rd 158800 16, .rd 158816 16, .rd 158832 16, .rd 158848 8, .smp 1279,
  .smp 1280, .rd 158856 16, .rd 158872 16, .rd 158888 16, .rd 158904 16, .cap, .smp 1281,
  .rd 160968 8, .smp 1282, .smp 1283, .smp 1284, .smp 1285, .smp 1286, .smp 1287,
  .smp 1288, .smp 1289, .smp 1290, .smp 1291, .smp 1292, .smp 1293, .smp 1294,
  .rd 160976 16, .rd 160992 8, .smp 1295, .smp 1296, .smp 1297, .smp 1298, .smp 1299,
  .smp 1300, .smp 1301, .smp 1302, .smp 1303, .smp 1304, .smp 1305, .opn,
  .rd 205928 16, .rd 205944 16, .rd 205960 16, .rd 205976 16, .rd 205992 8, .smp 1306, .smp 1307,
  .rd 206000 16, .rd 206016 16, .rd 206032 16, .rd 206048 16, .rd 206064 8, .smp 1308, .smp 1309,
  .rd 206072 16, .rd 206088 16, .rd 206104 16, .rd 206120 16, .rd 206136 8, .smp 1310, .smp 1311,
  .rd 206144 16, .rd 206160 16, .rd 206176 16, .rd 206192 16, .rd 206208 8, .smp 1312, .smp 1313,
  .rd 206216 16, .rd 206232 16, .rd 206248 16, .rd 206264 16, .cap, .smp 1314, .rd 207304 8,
  .smp 1315, .smp 1316, .smp 1317, .smp 1318, .smp 1319, .smp 1320, .smp 1321,
  .smp 1322, .smp 1323, .rd 207312 16, .rd 207328 8, .smp 1324, .smp 1325, .smp 1326,
  .smp 1327, .smp 1328, .smp 1329, .opn, .rd 229096 16, .rd 229112 16, .rd 229128 16,
  .rd 229144 16, .rd 229160 8, .smp 1330, .smp 1331, .rd 229168 16, .rd 229184 16, .rd 229200 16,
  .rd 229216 16, .rd 229232 8, .smp 1332, .smp 1333, .rd 229240 16, .rd 229256 16, .rd 229272 16,
  .rd 229288 16, .rd 229304 8, .smp 1334, .smp 1335, .rd 229312 16, .rd 229328 16, .rd 229344 16,
  .rd 229360 16, .rd 229376 8, .smp 1336, .smp 1337, .rd 229384 16, .rd 229400 16, .rd 229416 16,
  .rd 229432 16, .rd 229448 16, .rd 229464 16, .rd 229480 16, .rd 229496 16, .rd 229512 16, .rd 229528 16,
  .rd 229544 16, .rd 229560 16, .rd 229576 16, .rd 229592 16, .rd 229608 16, .rd 229624 16, .rd 229640 16,
  .rd 229656 16, .rd 229672 16, .rd 229688 16, .rd 229704 16, .rd 229720 16, .rd 229736 16, .rd 229752 16,
  .rd 229768 16, .rd 229784 16, .rd 229800 16, .rd 229816 16, .rd 229832 16, .rd 229848 16, .rd 229864 16,
  .rd 229880 16, .rd 229896 16, .rd 229912 16, .rd 229928 16, .rd 229944 16, .rd 229960 8, .smp 1338,
  .smp 1339, .smp 1340, .smp 1341, .opn, .rd 245840 16, .rd 245856 16, .rd 245872 8,
  .smp 1342, .rd 245880 16, .rd 245896 16, .rd 245912 8, .smp 1343, .rd 245920 16, .rd 245936 16,
  .rd 245952 8, .smp 1344, .rd 245960 16, .rd 245976 16, .rd 245992 8, .smp 1345, .rd 246000 16,
  .rd 246016 16, .rd 246032 8, .smp 1346]

def rndH : ℕ → ℕ | 0 => 7 | _ => 4
def fg24 : FillGeo := ⟨rndH, (fun i ↦ match i with
  | 0 => (tailOps 7 16 32 16 18 0).length
  | 1 => (tailOps 4 15 32 12 9 1).length
  | _ => (tailOps 4 13 32 8 4 2).length), 36, firstOpenEvent24⟩

def reqs24 : List (ℕ × ℕ) :=
  ((List.range 4).flatMap fun i ↦ (List.range (fg24.rnd i)).flatMap fun k ↦
    [(fg24.N + fg24.base i + 7*k + 5, F17.ch i k), (fg24.N + fg24.base i + 7*k + 6, F17.ch i k + 2)]) ++
  ((List.range 3).flatMap fun i ↦ (List.range (fg24.rnd i)).map fun k ↦
    (fg24.N + fg24.base i + 7*fg24.rnd i + k, F17.hi i + 2*k)) ++
  ((List.range fg24.nFin).map fun k ↦ (fg24.N + fg24.base 3 + 7*fg24.rnd 3 + k, F17.s + 2*k))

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
    reqs24.all (fun r ↦ srcOKAt P17T24.piLen 1347 (srcs24.getD r.1 default)) = true ∧
    fillTab24.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab24.map fun e ↦ e.2.2) = true ∧ fillTab24.length = 178 := by
  refine ⟨openingSourceTable24.2.2.1, length_srcsOp _ _ _ _ _ _ _ _, openingSourceTable24.2.2.2, ?_, ?_⟩
  · rw [all_getD_drop srcs24 default firstOpenEvent24 (srcOKAt P17T24.piLen 1347) reqs24 reqs24_ge,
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

theorem fillIR24_bound : PartOk fillIR24 3742 ∧ sizeIR fillIR24 ≤ 3742 := by
  have h : 21 * fillTab24.length + 4 ≤ 3742 := by rw [fill24_checked.2.2.2.2.2.2]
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
