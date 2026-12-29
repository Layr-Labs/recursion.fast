import LvmParams
set_option autoImplicit false
namespace Lvm
inductive Com where
  | main
  | crec
  deriving DecidableEq,Repr,Inhabited
structure Ref where
  com:Com
  lv:Nat
  deriving DecidableEq,Repr,Inhabited
inductive Item where
  | read (m:Nat)
  | cap (c:Nat) (r:Ref)
  | sample
  | positions (r:Ref)
  | opening (r:Ref)
  | readW (m w:Nat)
  deriving DecidableEq,Repr,Inhabited
def Item.isW:Item→Bool
  | .readW _ _ => true
  | _ => false
def noWB (its:List Item):Bool:=its.all fun it => !it.isW
inductive Phase where
  | commit | bus | tables | tape | wire | ks | ksLink | openRec | openMain
  deriving DecidableEq,Repr,Inhabited
def Params.levels (p:Params):Com→List Level
  | .main => p.mainLevels
  | .crec => p.recLevels
def Params.level (p:Params) (r:Ref):Level:=(p.levels r.com).getD r.lv default
def rd (m:Nat):List Item:=if m=0 then [] else [.read m]
def smp (n:Nat):List Item:=List.replicate n .sample
def sumcheckI (rounds d:Nat):List Item:=(List.replicate rounds (rd d ++ [.sample])).flatten
def keccakLayerI (point:Nat):List Item :=
  List.flatten [rd productBits,smp 1,sumcheckI point 2,sumcheckI localBits 3,rd 3,smp 1]
/-- `verify_keccak` after the caller's 25 lanes (`Sched.keccak`; leanVM `keccak.rs`). -/
def keccakI (logSteps:Nat):List Item :=
  List.flatten [smp (segmentBits + laneBits),rd 1,
    (List.replicate gkrDepth (keccakLayerI (logSteps - packBits + segmentBits))).flatten,
    sumcheckI slotLog 2,rd 1,sumcheckI packBits 2,sumcheckI slotLog 2,rd kBits]
/-- **The tape's GKR** (lvm2 BLUEPRINT2 §1.2 T2, §2.2; FRZ-0): leanVM's `verify_keccak` with
`Shape { logSteps, 24 }`, one segment: the five lane samples (no segment sample, no committed-output
read), then 24 layers of `logSteps − 4` pack rounds, and no openings. -/
def tapeLayersI (logSteps:Nat):List Item :=
  smp laneBits ++ (List.replicate tapeDepth (keccakLayerI (logSteps - packBits))).flatten
/-- The layers of the grand-product GKR (`Sched.gp_gkr`; leanVM `gkrLayers`): one level when the
remaining depth is odd, two otherwise; per step a combiner, `point` equality-mode rounds of
`2^step` scalars, the three children's `3 · 2^step` scalars and `step` challenges. -/
def gpLayersI:(fuel layer point:Nat)→List Item
  | 0,_,_ => []
  | fuel + 1,layer,point =>
    if layer=0 then [] else
      let step:=if layer % 2=1 then 1 else 2
      List.flatten [smp 1,(List.replicate point (rd (2 ^ step) ++ smp 1)).flatten,
        rd (3 * 2 ^ step),smp step] ++ gpLayersI fuel (layer - step) (point + step)
def gpI (depth:Nat):List Item:=rd 2 ++ gpLayersI depth depth 0
def tailI:Nat→List Item
  | 0 => []
  | 1 => [.sample]
  | n + 2 => .sample :: .read 2 :: tailI (n + 1)
def grindI (g:Nat):List Item:=if g=0 then [] else [.sample,.read 1,.sample]
/-- One WHIR level (`Sched.whir`, the loop body; leanVM `whirLevels` without OOD; the proof of work
as `grindI g`): fold rounds, the next cap or the final polynomial, the proof of work, positions,
`λ`, openings, the intro round, and on the final level the tail. -/
def levelI (com:Com) (finalLog g:Nat) (L:Level) (next:Option Level):List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com,L.level + 1⟩]),
    grindI g,
    [.positions ⟨com,L.level⟩],smp 1,[.opening ⟨com,L.level⟩],rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]
def whirLevelsI (com:Com) (finalLog g:Nat):List Level→List Item
  | [] => []
  | [L] => levelI com finalLog g L none
  | L :: N :: rest => levelI com finalLog g L (some N) ++ whirLevelsI com finalLog g (N :: rest)
def levelIJ (com:Com) (finalLog g:Nat) (L:Level) (next:Option Level):List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com,L.level + 1⟩] ++ smp L.kappa ++ rd 1 ++ rd 2),
    grindI g,
    [.positions ⟨com,L.level⟩],smp 1,[.opening ⟨com,L.level⟩],rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]
def whirLevelsIJ (com:Com) (finalLog g:Nat):List Level→List Item
  | [] => []
  | [L] => levelIJ com finalLog g L none
  | L :: N :: rest => levelIJ com finalLog g L (some N) ++ whirLevelsIJ com finalLog g (N :: rest)
def whirIJ (com:Com) (levels:List Level) (finalLog g:Nat):List Item :=
  rd 2 ++ whirLevelsIJ com finalLog g levels
def whirI (com:Com) (levels:List Level) (finalLog g:Nat):List Item :=
  rd 2 ++ whirLevelsI com finalLog g levels
def e2Bytes:Nat:=16
def nonceBytes:Nat:=8
def rdE2 (m:Nat):List Item:=if m=0 then [] else [.readW m e2Bytes]
def gsmp:List Item:=[.readW 1 nonceBytes,.sample]
def gsmpN (n:Nat):List Item:=(List.replicate n gsmp).flatten
def sepI:List Item:=[.sample]
def sumcheckE2I (rounds d:Nat):List Item:=(List.replicate rounds (rdE2 d ++ gsmp)).flatten
def keccakLayerE2I (point:Nat):List Item :=
  List.flatten [rdE2 productBits,sepI,gsmp,sumcheckE2I point 2,sumcheckE2I localBits 3,rdE2 3,gsmp]
def tapeLayersE2I (logSteps:Nat):List Item :=
  gsmpN laneBits ++ (List.replicate tapeDepth (keccakLayerE2I (logSteps - packBits))).flatten
def keccakE2I (logSteps:Nat):List Item :=
  List.flatten [gsmpN (segmentBits + laneBits),rdE2 1,
    (List.replicate gkrDepth (keccakLayerE2I (logSteps - packBits + segmentBits))).flatten,
    sumcheckE2I slotLog 2,rdE2 1,sumcheckE2I packBits 2,sumcheckE2I slotLog 2,rdE2 kBits]
def rowSwitchStages:Nat:=7
def phasesS2GF (p:Params):List (Phase × List Item) :=
  [(.commit,[.cap (p.level ⟨.main,0⟩).cap ⟨.main,0⟩] ++ smp p.nuMain ++ rd 1),
   (.bus,List.flatten [smp 20,smp 1,sumcheckI 20 2,rd 6,smp 1,sumcheckI 21 2,rd 8,rd 4,
     sumcheckI 19 2,rd 1,smp 3,rd (p.accV + 1),smp 1,rd 1,smp (busBits + 1),gpI p.busDepth,
     rd p.leafdecReads]),
   (.tables,List.flatten [smp 1,sumcheckI p.tableRounds 3,rd p.tableEvals]),
   (.tape,List.flatten [sepI,gsmpN p.logN,rdE2 lanes,tapeLayersE2I p.logN]),
   (.wire,List.flatten [sumcheckE2I p.logN 2,rdE2 1,sumcheckE2I 2 2,rdE2 kBits,smp rowSwitchStages]),
   (.ks,List.flatten [gsmpN p.ksLog,rdE2 lanes,keccakE2I p.ksLog,smp rowSwitchStages]),
   (.ksLink,List.flatten [gsmpN (p.ksLog + laneBits),sumcheckE2I p.ksLog 2,rdE2 4]),
   (.openMain,smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]
def busT (p:Params):List Item :=
  List.flatten [sepI,gsmpN 20,gsmp,sumcheckE2I 20 2,rdE2 9,gsmp,sumcheckE2I 21 2,rdE2 12,rdE2 4,
    sumcheckE2I 19 2,rdE2 1,gsmpN 4,rdE2 (p.accV + 1),gsmp,rdE2 1,
    smp (busBits + 1),gpI p.busDepth,rd p.leafdecReads]
def phasesS2GT (p:Params):List (Phase × List Item):=(phasesS2GF p).set 1 (.bus,busT p)
def tapeU (p:Params):List Item :=
  List.flatten [sepI,gsmpN p.logN,rdE2 (2 * lanes),gsmp,tapeLayersE2I (p.logN + 1)]
def slotRedI (rounds:Nat):List Item:=List.flatten [sumcheckE2I rounds 2,rdE2 kBits,smp rowSwitchStages]
def wireU (p:Params):List Item :=
  List.flatten [sumcheckE2I p.logN 2,rdE2 3,slotRedI 2,slotRedI laneBits,slotRedI laneBits]
def phasesS2GU (p:Params):List (Phase × List Item) :=
  (phasesS2GT p).take 3 ++ [(.tape,tapeU p),(.wire,wireU p)] ++ (phasesS2GT p).drop 7
def phasesS2GL (p:Params):List (Phase × List Item) :=
  (phasesS2GT p).take 2 ++ [(.tape,tapeU p),(.wire,wireU p)] ++ (phasesS2GT p).drop 7
def phases (p:Params):List (Phase × List Item) :=
  if p.stage=1 then phasesS2GF p else if p.stage=2 then phasesS2GT p else
  if p.stage=3 then (if p.mbLin then phasesS2GL p else phasesS2GU p) else
  [(.commit,[.cap (p.level ⟨.main,0⟩).cap ⟨.main,0⟩]),
   (.bus,List.flatten [smp 20,sumcheckI 20 2,rd 3,smp 1,sumcheckI 21 2,rd 4,rd 4,sumcheckI 19 2,rd 1,
     smp 2,rd (accVars + 1),smp 1,rd 1,smp (busBits + 1),gpI p.busDepth,rd p.leafdecReads]),
   (.tables,List.flatten [smp 1,sumcheckI p.tableRounds 3,rd p.tableEvals]),
   (.tape,List.flatten [smp p.logN,rd lanes,tapeLayersI p.logN]),
   (.wire,List.flatten [sumcheckI p.logN 2,rd 1,sumcheckI 2 2,rd kBits,smp ringStages]),
   (.ks,List.flatten [smp p.ksLog,rd lanes,keccakI p.ksLog,smp ringStages]),
   (.ksLink,List.flatten [smp (p.ksLog + laneBits),sumcheckI p.ksLog 2,rd 4]),
   (.openMain,smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]
def schedule (p:Params):List Item:=(phases p).flatMap (·.2)
def Level.nPosQ (L:Level):Nat:=(L.t + positionsPerAnswer - 1) / positionsPerAnswer
def seedLen:Nat:=32 + headerBytes - 8
structure Tally where
  pend:Nat:=0
  entries:Nat:=0
  nFS:Nat:=0
  nPos:Nat:=0
  nLeaf:Nat:=0
  nNode:Nat:=0
  nScalars:Nat:=0
  trace:Nat:=0
  maxQ:Nat:=0
  fsLens:List Nat:=[]
  bScalars:Nat:=0
  bCaps:Nat:=0
  bRows:Nat:=0
  bSibs:Nat:=0
  sign:Nat:=0
  words:Nat:=0
  pendOk:Bool:=true
  deriving Repr,Inhabited
def insertSorted (x:Nat):List Nat→List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x=y then y :: ys else y :: insertSorted x ys
def Tally.entry (s:Tally) (n len:Nat):Tally :=
  { s with entries:=s.entries + n,trace:=s.trace + n * (40 + len),maxQ:=max s.maxQ len,
           sign:=s.sign + n * (4 + len),words:=s.words + n * (5 + (len + 7) / 8) }
def Tally.fs (s:Tally):Tally :=
  let len:=32 + s.pend
  { s.entry 1 len with nFS:=s.nFS + 1,pend:=0,fsLens:=insertSorted len s.fsLens }
def Tally.step (p:Params) (s:Tally):Item→Tally
  | .readW m w => { s with pend:=s.pend + w * m,nScalars:=s.nScalars + m,bScalars:=s.bScalars + w * m }
  | .read m => { s with pend:=s.pend + eBytes * m,nScalars:=s.nScalars + m,
                        bScalars:=s.bScalars + eBytes * m }
  | .cap c _ => { s with pend:=s.pend + nodeBytes * 2 ^ c,bCaps:=s.bCaps + nodeBytes * 2 ^ c }
  | .sample => s.fs
  | .positions r =>
    let n:=(p.level r).nPosQ
    let s:=s.fs
    let s:={ s.entry (n - 1) 32 with nFS:=s.nFS + (n - 1),nPos:=s.nPos + n }
    if n≥2 then { s with fsLens:=insertSorted 32 s.fsLens } else s
  | .opening r =>
    let L:=p.level r
    let s:=(s.entry L.t L.row).entry (L.t * L.path) 64
    { s with nLeaf:=s.nLeaf + L.t,nNode:=s.nNode + L.t * L.path,
             bRows:=s.bRows + L.t * L.row,bSibs:=s.bSibs + L.t * L.path * nodeBytes,
             pendOk:=s.pendOk && s.pend == 0 }
def Tally.init:Tally:=((({}:Tally).entry 1 7).entry 1 seedLen)
def Tally.initP (p:Params):Tally:=((({}:Tally).entry 1 7).entry 1 (seedLenP p))
def Tally.run (p:Params) (s:Tally) (items:List Item):Tally:=items.foldl (Tally.step p) s
def tally (p:Params):Tally:=Tally.run p (Tally.initP p) (schedule p)
def qS (p:Params):Nat:=(tally p).entries
def piSize (p:Params):Nat :=
  let t:=tally p
  headerBytesP p + t.bScalars + t.bCaps + t.bRows + t.bSibs
def hashedLen (p:Params):Nat:=1 + (tally p).trace
def streamLanes (p:Params):Nat:=hashedLen p / 8
def streamCap (p:Params):Nat:=recStreamCols * 2 ^ p.recRowsLog
def spongeBlocks (p:Params):Nat:=hashedLen p / 136 + 1
def fileSize (p:Params):Nat:=8 + piSize p + 8 + (tally p).trace + 8 + 4768
def eOutWords (p:Params):Nat :=
  9 + ((1 + (piSize p + 7) / 8) + (1 + (tally p).words) + 597) + ((1 + (1 + 48 + 7) / 8) + 1 + 597)
def lengthRule (p:Params):Bool :=
  let t:=tally p
  let rows:=(p.mainLevels ++ p.recLevels).map Level.row
  let forbidden:=64 :: rows
  t.pendOk && t.fsLens.all (fun l => l % 8 == 0 && !forbidden.contains l && l != seedLenP p) &&
    (64 :: rows).all (fun l => l % 8 == 0 && l != seedLenP p) && seedLenP p % 8 == 0 &&
    seedLenP p != 7 && hashedLen p % 8 == 0
def phaseFirst (p:Params):List (Phase × Nat × Nat) :=
  ((phases p).foldl (fun (acc:Tally × List (Phase × Nat × Nat)) ph =>
    let s':=Tally.run p acc.1 ph.2
    (s',if s'.entries > acc.1.entries then acc.2 ++ [(ph.1,acc.1.entries,1 + acc.1.trace)]
      else acc.2)) (Tally.initP p,[])).2
inductive QClass where
  | q0 | seed | fs | leaf | node
  deriving DecidableEq,Repr,Inhabited
def itemQueries (p:Params) (pend:Nat):Item→List (QClass × Nat)
  | .read _ | .cap _ _ | .readW _ _ => []
  | .sample => [(.fs,32 + pend)]
  | .positions r => (.fs,32 + pend) :: List.replicate ((p.level r).nPosQ - 1) (.fs,32)
  | .opening r =>
    let L:=p.level r
    (List.replicate L.t ((.leaf,L.row) :: List.replicate L.path (.node,64))).flatten
def pendAfter (pend:Nat):Item→Nat
  | .read m => pend + eBytes * m
  | .readW m w => pend + w * m
  | .cap c _ => pend + nodeBytes * 2 ^ c
  | _ => 0
def queryList (p:Params):List (QClass × Nat) :=
  [(.q0,7),(.seed,seedLenP p)] ++
    ((schedule p).foldl (fun (acc:Nat × Array (QClass × Nat)) it =>
      (pendAfter acc.1 it,acc.2 ++ (itemQueries p acc.1 it).toArray)) (0,#[])).2.toList
private def mxN (a b:Nat):Nat:=Nat.add a (Nat.sub b a)
private theorem mxN_eq (a b:Nat):mxN a b=max a b:=by
  unfold mxN; show a + (b - a)=max a b; omega
private def maxQF (p:Params):Nat→Nat→List Item→Nat
  | _,mq,[] => mq
  | pend,mq,.read m :: r => maxQF p (pend + eBytes * m) mq r
  | pend,mq,.readW m w :: r => maxQF p (pend + w * m) mq r
  | pend,mq,.cap c _ :: r => maxQF p (pend + nodeBytes * 2 ^ c) mq r
  | pend,mq,.sample :: r => maxQF p 0 (mxN mq (32 + pend)) r
  | pend,mq,.positions _ :: r => maxQF p 0 (mxN (mxN mq (32 + pend)) 32) r
  | pend,mq,.opening ref :: r => maxQF p pend (mxN (mxN mq (p.level ref).row) 64) r
private theorem run_maxQ (p:Params) : ∀ (items:List Item) (s:Tally),
    (Tally.run p s items).maxQ=maxQF p s.pend s.maxQ items
  | [],_ => rfl
  | it :: its,s => by
    rw [Tally.run,List.foldl_cons,← Tally.run,run_maxQ p its]
    cases it with
    | read m => rfl
    | readW m w => rfl
    | cap c r => rfl
    | sample => rw [maxQF,mxN_eq]; rfl
    | positions r =>
      rw [maxQF,mxN_eq,mxN_eq]
      simp only [Tally.step]
      split <;> rfl
    | opening r => rw [maxQF,mxN_eq,mxN_eq]; rfl
private theorem tally_maxQ (p:Params):(tally p).maxQ=maxQF p (Tally.initP p).pend (Tally.initP p).maxQ (schedule p) :=
  run_maxQ p _ _
private def insF (x:Nat):List Nat→List Nat
  | [] => [x]
  | y :: ys => bif Nat.blt x y then x :: y :: ys else bif Nat.beq x y then y :: ys else y :: insF x ys
private theorem insF_eq (x:Nat) : ∀ l,insF x l=insertSorted x l
  | [] => rfl
  | y :: ys => by
    rw [insF,insertSorted,insF_eq x ys]
    by_cases h1:x < y
    · rw [if_pos h1,show Nat.blt x y=true from Nat.blt_eq.mpr h1,Bool.cond_true]
    · rw [if_neg h1,show Nat.blt x y=false from Bool.eq_false_iff.mpr (fun h => h1 (Nat.blt_eq.mp h)),
        Bool.cond_false]
      by_cases h2:x=y
      · rw [if_pos h2,show Nat.beq x y=true from Nat.beq_eq.mpr h2,Bool.cond_true]
      · rw [if_neg h2,show Nat.beq x y=false from Bool.eq_false_iff.mpr (fun h => h2 (Nat.beq_eq.mp h)),
          Bool.cond_false]
private def fsLensF (p:Params):Nat→List Nat→List Item→List Nat
  | _,ls,[] => ls
  | pend,ls,.read m :: r => fsLensF p (pend + eBytes * m) ls r
  | pend,ls,.readW m w :: r => fsLensF p (pend + w * m) ls r
  | pend,ls,.cap c _ :: r => fsLensF p (pend + nodeBytes * 2 ^ c) ls r
  | pend,ls,.sample :: r => fsLensF p 0 (insF (32 + pend) ls) r
  | pend,ls,.positions ref :: r =>
    fsLensF p 0 (bif Nat.ble 2 (p.level ref).nPosQ then insF 32 (insF (32 + pend) ls) else insF (32 + pend) ls) r
  | pend,ls,.opening _ :: r => fsLensF p pend ls r
private theorem run_fsLens (p:Params) : ∀ (items:List Item) (s:Tally),
    (Tally.run p s items).fsLens=fsLensF p s.pend s.fsLens items
  | [],_ => rfl
  | it :: its,s => by
    rw [Tally.run,List.foldl_cons,← Tally.run,run_fsLens p its]
    cases it with
    | read m => rfl
    | readW m w => rfl
    | cap c r => rfl
    | sample => rw [fsLensF,insF_eq]; rfl
    | positions r =>
      rw [fsLensF,insF_eq,insF_eq]
      simp only [Tally.step]
      by_cases h:2≤(p.level r).nPosQ
      · rw [if_pos h,show Nat.ble 2 (p.level r).nPosQ=true from Nat.ble_eq.mpr h,Bool.cond_true]; rfl
      · rw [if_neg h,show Nat.ble 2 (p.level r).nPosQ=false from
          Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e)),Bool.cond_false]; rfl
    | opening r => rw [fsLensF]; rfl
private theorem tally_fsLens (p:Params) :
    (tally p).fsLens=fsLensF p (Tally.initP p).pend (Tally.initP p).fsLens (schedule p) :=
  run_fsLens p _ _
set_option maxRecDepth 100000 in
private theorem checks_P20:(qS P20=3895∧(tally P20).nFS=1337∧(tally P20).nLeaf=250 ∧
    (tally P20).nNode=2306∧(tally P20).nPos=33∧(tally P20).nScalars=5879) ∧
    (piSize P20=332336∧(tally P20).bScalars=141096 ∧
    (tally P20).bCaps=16384∧(tally P20).bRows=95080∧(tally P20).bSibs=73792 ∧
    hashedLen P20=604744∧streamLanes P20=75593∧streamCap P20=278528 ∧
    spongeBlocks P20=4447) ∧
    (fileSize P20=941871∧(tally P20).sign=464523 ∧
    eOutWords P20=118349∧(tally P20).maxQ=15224∧seedLen=6008) ∧
    (lengthRule P20=true∧(tally P20).fsLens =
    [32,56,80,104,128,272,320,632,1088,1160,1184,1568,4176,8224,12368,15224]) ∧
    (phaseFirst P20 =
    [(.bus,2,6096),(.tables,139,33056),(.tape,146,34016),(.wire,867,167960),
     (.ks,895,172592),(.ksLink,1212,228032),(.openMain,1243,230888)]) ∧
    (100 * streamLanes P20≤95 * streamCap P20∧100 * qS P20≤95 * 16384 ∧
    100 * (tally P20).maxQ≤95 * 2 ^ 20∧100 * spongeBlocks P20≤95 * 2 ^ P20.recRowsLog):=by
  rw [tally_maxQ,lengthRule,tally_fsLens]
  decide +kernel
private theorem checks_P8:(qS P8=1836∧(tally P8).nFS=1036∧(tally P8).nLeaf=61 ∧
    (tally P8).nNode=737∧(tally P8).nPos=10∧(tally P8).nScalars=5071 ∧
    piSize P8=177288∧hashedLen P8=307496∧streamLanes P8=38437 ∧
    streamCap P8=278528∧(tally P8).maxQ=12368∧fileSize P8=489575 ∧
    (tally P8).sign=241399∧eOutWords P8=61812) ∧
    (lengthRule P8=true∧(tally P8).fsLens =
    [32,56,80,104,128,176,272,320,544,592,632,1088,1160,1184,1568,9104,12368]):=by
  rw [tally_maxQ,lengthRule,tally_fsLens]
  decide +kernel
theorem qS_P20:qS P20=3895∧(tally P20).nFS=1337∧(tally P20).nLeaf=250 ∧
    (tally P20).nNode=2306∧(tally P20).nPos=33∧(tally P20).nScalars=5879 :=
  checks_P20.1
theorem sizes_P20:piSize P20=332336∧(tally P20).bScalars=141096 ∧
    (tally P20).bCaps=16384∧(tally P20).bRows=95080∧(tally P20).bSibs=73792 ∧
    hashedLen P20=604744∧streamLanes P20=75593∧streamCap P20=278528 ∧
    spongeBlocks P20=4447 :=
  checks_P20.2.1
theorem files_P20:fileSize P20=941871∧(tally P20).sign=464523 ∧
    eOutWords P20=118349∧(tally P20).maxQ=15224∧seedLen=6008 :=
  checks_P20.2.2.1
theorem lengthRule_P20:lengthRule P20=true∧(tally P20).fsLens =
    [32,56,80,104,128,272,320,632,1088,1160,1184,1568,4176,8224,12368,15224] :=
  checks_P20.2.2.2.1
theorem phaseFirst_P20:phaseFirst P20 =
    [(.bus,2,6096),(.tables,139,33056),(.tape,146,34016),(.wire,867,167960),
     (.ks,895,172592),(.ksLink,1212,228032),(.openMain,1243,230888)] :=
  checks_P20.2.2.2.2.1
theorem sizes_P8:qS P8=1836∧(tally P8).nFS=1036∧(tally P8).nLeaf=61 ∧
    (tally P8).nNode=737∧(tally P8).nPos=10∧(tally P8).nScalars=5071 ∧
    piSize P8=177288∧hashedLen P8=307496∧streamLanes P8=38437 ∧
    streamCap P8=278528∧(tally P8).maxQ=12368∧fileSize P8=489575 ∧
    (tally P8).sign=241399∧eOutWords P8=61812 :=
  checks_P8.1
theorem lengthRule_P8:lengthRule P8=true∧(tally P8).fsLens =
    [32,56,80,104,128,176,272,320,544,592,632,1088,1160,1184,1568,9104,12368] :=
  checks_P8.2
theorem caps_P20:100 * streamLanes P20≤95 * streamCap P20∧100 * qS P20≤95 * 16384 ∧
    100 * (tally P20).maxQ≤95 * 2 ^ 20∧100 * spongeBlocks P20≤95 * 2 ^ P20.recRowsLog :=
  checks_P20.2.2.2.2.2
end Lvm
