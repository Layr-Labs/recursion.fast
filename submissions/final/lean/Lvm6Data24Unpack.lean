/-
  CryptoOps RECURSION (2026-12-12): the compact source form of the T24 class table.

  The entry's Lean sources are capped at 32 MiB (`season.toml`, `lean_bytes`). The T24 class table as hex
  text (12.9 MB) and the parent's class table, which the parent modules this entry reuses still import,
  do not fit together. `Lvm6Data24Phi` therefore stores the T24 table as base64 of byte-level LZ tokens,
  and `unpackHex` restores the exact hex text (sha256 7ac2841a14c79d796716c41213848f94c316323260211dbc6a5788a32ca04a2d)
  that `tiOfHex` reads. The certificate does not depend on these bytes: it holds for every decoded instance.
  The start-up guard checks the decoded table, as before.

  Token stream: repeated `(lit, lit literal bytes, len, dist if len > 0)`; numbers are base 128, low group
  first, the high bit marking a continuation. A match copies `len` bytes from `dist` back.
-/
import Lvm6LayP

namespace Lvm6.Data24

/-- A base64 character's value (RFC 4648 alphabet). -/
def b64Val (c : UInt8) : ℕ :=
  if 65 ≤ c && c ≤ 90 then c.toNat - 65
  else if 97 ≤ c && c ≤ 122 then c.toNat - 71
  else if 48 ≤ c && c ≤ 57 then c.toNat + 4
  else if c == 43 then 62 else 63

/-- Base64 decoding, four characters at a time (`=` pads the last group). -/
def b64Go (u : ByteArray) : ℕ → ℕ → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, k, out =>
    if k + 4 ≤ u.size then
      let c := u.get! (k + 2)
      let d := u.get! (k + 3)
      let n := b64Val (u.get! k) * 262144 + b64Val (u.get! (k + 1)) * 4096 + b64Val c * 64 + b64Val d
      let o1 := out.push (n / 65536).toUInt8
      let o2 := if c == 61 then o1 else o1.push (n / 256 % 256).toUInt8
      let o3 := if d == 61 then o2 else o2.push (n % 256).toUInt8
      b64Go u fuel (k + 4) o3
    else out

/-- A base-128 number (low group first) at `k`, its groups scaled from `m`: its value and the position after it. -/
def varGo (u : ByteArray) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, acc, _ => (acc, k)
  | fuel + 1, k, acc, m =>
    let b := (u.get! k).toNat
    if b < 128 then (acc + b * m, k + 1) else varGo u fuel (k + 1) (acc + (b - 128) * m) (m * 128)

/-- Append `n` literal bytes from position `k`. -/
def litGo (u : ByteArray) : ℕ → ℕ → ByteArray → ByteArray
  | 0, _, out => out
  | n + 1, k, out => litGo u n (k + 1) (out.push (u.get! k))

/-- Append `n` bytes copied from `d` back (an overlapping match repeats its period). -/
def backGo (d : ℕ) : ℕ → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out =>
    let b := out.get! (out.size - d)
    backGo d n (out.push b)

/-- The token loop, from position `k`. -/
def lzGo (u : ByteArray) : ℕ → ℕ → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, k, out =>
    if k < u.size then
      let lk := varGo u 10 k 0 1
      let o1 := litGo u lk.1 lk.2 out
      let mk := varGo u 10 (lk.2 + lk.1) 0 1
      if mk.1 = 0 then lzGo u fuel mk.2 o1
      else
        let dk := varGo u 10 mk.2 0 1
        lzGo u fuel dk.2 (backGo dk.1 mk.1 o1)
    else out

/-- The hex text of a compact form (lowercase, as the exporter wrote it). -/
def unpackHex (z : String) : String :=
  let u := b64Go z.toUTF8 (z.utf8ByteSize / 4 + 1) 0 ByteArray.empty
  Lvm6.LayData.toHexStr (lzGo u (u.size + 1) 0 ByteArray.empty)

end Lvm6.Data24
