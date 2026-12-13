import Shared26
import WideVerifier
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 800000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6 Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR cost_projectedReadMIR)
open Lvm6.XB (occB reqsB)
open Lvm6.CompactB Wide.Priced

def wBBwide (i : ℕ) := if i = 0 then 134217728 else Lvm6.XGB.wB6 i + shift
def bXBwide := 1711276032 + shift
def msgsBwide : List (ℕ × ℕ) := seedMsg6 P17Bwide :: msgsAux (levsB P17Bwide) (sched6B P17Bwide) (hdrLen P17Bwide) 0

def msgBwide (p : ℕ) : ℕ × ℕ := msgsBwide.getD (p - 1) (0, 0)

def nChBwide : ℕ := msgsBwide.length + 1

def tPBwide (i : ℕ) : ℕ := ((levsB P17Bwide).getD i default).t

def srcsBwide : List Src :=
  srcsOp (V.capOfL (levsB P17Bwide)) (V.occL (levsB P17Bwide)) tPBwide [] (V.widths (sched6B P17Bwide)) 824 1
    (opsOf (levsB P17Bwide) (sched6B P17Bwide))

def fillTabBwide : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsBwide.getD r.1 default) r.2

def mapRawOffwide (off : Nat) : Nat :=
  match regionswide.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off

def tabEntBCwide (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgBwide p).2), toWord (5 + mapRawOffwide (msgBwide p).1 / 8), 0, 0]

def tabBCwide : List Word := (List.range (nChBwide + 1)).flatMap tabEntBCwide

def chainBCwide (pL : Nat) : XIR := denseChain pL nChBwide tabBCwide sd6

def readPBCwide (pL i : Nat) : XIR :=
  projectedReadMIR bXBwide pL (denseBase + capFrontWord i) (wBBwide i) (2 ^ ht i) (ht i - Lvm6.XB.lvB i) 0
    (occB i)

def readsIRBCwide (pL : Nat) : XIR :=
  .seq (readPBCwide pL 0) (.seq (readPBCwide pL 1) (readPBCwide pL 2))

def bodyIRBCwide (pL : Nat) : XIR :=
  .seq resetDenseB (.seq (chainBCwide pL) (readsIRBCwide pL))

def frontAllBCwide : XIR :=
  .seq (selBC (idxIR4 bXBwide) sizesBCwide)
    (.seq recoverPrefixB
      (selBC bodyIRBCwide sizesBCwide))

def mapFillEntwide (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true, denseBase + mapRawOffwide (8 * (e.2.1 - 5)) / 8, e.2.2)

def fillTabBCwide : List (Bool × Nat × Nat) := fillTabBwide.map mapFillEntwide

def fillIRBCwide : XIR := cpsIR fillTabBCwide


def descent : XIR := .seq fillIRBCwide (.seq (levelAt 2) (.seq (levelAt 1) (.seq (levelAt 0)
  (Lvm6.XB.finIRB (fun m => cols 0 + 2^26*(2*m)) 46))))
def dec : XIR := decBOfC frontAllBCwide descent
def fullIR := extIRU3C Lvm6.Cert.DD (.blk []) dec
def extractor : XProg := toProg (2^35) mpwX fullIR
end Wide.Front
