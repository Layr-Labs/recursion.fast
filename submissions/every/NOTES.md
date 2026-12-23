# every: Low-Rate Additive-NTT WHIR (`rate0 = 7`, 79 openings) + `H(0)` + Regenerated `Q` (`QGenH`); `120,960 B` (`118.125 KiB`) proofs on every step (`logCap = 2^120`)

Status: submitted entry. Every local timing below is **host-relative** (measured on an 8-core AMD Zen 4 host, `AMD Ryzen 7 7840HS`, pinned to physical cores `0-7` with GFNI/AVX-512 enabled so the prover selects its `v4` tier), whereas proof size (`120,960 B`) and oracle query count (`2,525`) are deterministic hardware-independent invariants.

## Summary of Scientific Changes over Base `a34ad864` (`152,215 B` -> `120,960 B`, `-31,255 B` / `-20.53%`)

1. **Low-Rate 3-Level Additive-NTT WHIR Schedule (`rate0 = 3 -> 7`, `148 -> 79` openings):**
   - Base `a34ad864` (`scaraven`, commit `67060c81f3`, derived from `kaiwei-0`'s `85a6cd77`) ran `Rs = [3, 5, 8]`, `hts = [20, 18, 17]`, `lvs = [5, 4, 3]`, `ws = [74, 45, 29]` (`148` total leaf openings, `91,575 B` opening budget under 252-bit `logCap = 2^120` labels, `152,215 B` packed proof).
   - This entry shifts all three WHIR folding levels down by $16\times$ in code rate to **`rate0 = 7`**:
     - `levels`: `[(17, 7, 5, 1565162), (13, 9, 4, 212674), (9, 12, 4, 46351)]`
     - Commitment heights `hts = [24, 22, 21]`, leaf fold exponents `lvs = [5, 4, 3]`, Merkle path depths `paths = [19, 18, 18]`
     - Johnson list-decoding slack bits unchanged at `ells = [95, 78, 89]`
     - Query counts nearly halved to **`ws = [32, 26, 21]` (`79` total openings)**, grinding bits `pers = [5, 5, 6]`, sponge draw blocks `draws = [7, 6, 4]`, `kq = [6, 5, 3]`
   - Multi-try deterministic Bellman opening selection (`max_tries = [16, 16, 64]`, calibrated via `200,000` 3-level Monte-Carlo draws with `0 / 200,000` fallbacks) sets:
     - `L0_lim = 24,780 B`, `L1_cum = 44,720 B`, `payloadCap = 60,320 B` (`-31,255 B` vs. `91,575 B`)
     - Escape-coded `SmallCapsH` front unchanged at `60,640 B` (`60,176 B` front + `464 B` coded nonces)
     - **Packed proof size on every step `1 .. 16`: `60,640 + 60,320 = 120,960 B` (`118.125 KiB`)**
     - Raw witness `rawBytes = 132,920 B` (`16,615` words), child sponge blocks `Bh = 2,296`, oracle queries `qS = 2,525`, fallback answer-tape size `213,720 B`.

2. **Clean-Room `H(0)` Verification Circuit Regeneration (`QGenH`):**
   - Regenerated the `H(0)` recursive verification circuit `Q` (`prover/qblob.s`, `3,080,009` entries, `322,671` outputs, compact `12,186,442 B`, `keccak 804dc72af241a197745feb3d6f44d2d380fc66026941d25abcff00a6b812afc9` — `-430,775` fewer entries than `a34ad864`'s `3,510,784`), circuit layout (`Lvm6DataLayH*.lean`), and `PHB 1` + `LZ4_HC` `2L` paired `Φ_Q` gather tables (`Pair{Plain,Even,Odd}DataH*.lean`, `Lvm6VPhiP6H.lean`).

3. **$16\times$ Homothetic Extractor Heap & Fuel Scaling (`claim.json`, `submissions/every/lean/`):**
   - Scaled extractor memory layout `16x` (`mem6 = bX6 = 2^35 = 34,359,738,368` words), `sbCap` base `2^29 -> 2^30`, `DescOk6` slack `2^45 -> 2^46`, `descCost6 <= 185,000,000,000,000`, and declared fuel `fuel(t) = 2^48 + 8192 * t` (`281,474,976,710,656 + 8192 * t`).

4. **Untimed `5.5 GiB` 2 MiB THP Pre-Faulting in the Rust Prover:**
   - Implemented `H(0)` and `252`-bit `SmallCapsH` in the `9196f8c4` Rust prover workspace (verified bit-for-bit against `a34ad864`'s `152,215 B` proofs before switching to `rate0 = 7`), and pre-faulted `STEP_BYTES = 5,632 MiB` (+ `512 MiB` preload) with `MADV_HUGEPAGE` during untimed startup before `ready\n`, eliminating timed page faults while parallel 4-worker `MADV_DONTNEED` teardown during final `SIGN` keeps peak child RSS at `6.05 GiB < 8.0 GiB`.

## Host-Relative Verification Summary (`8` physical Zen 4 cores, `taskset -c 0-7`)

| Check | Measured Result | Official Cap |
| :--- | :--- | :--- |
| `max_i |π_i|` across 5 fresh-key 16-step streams (`80` proofs) | **`120,960 B` (`118.125 KiB`) on every step (`0` fallbacks)** | — |
| 5-stream `P_total` (`Timed 1..16`, median) | `14.1264 s` (`~0.8829 s/step`) | `45.0 s` |
| 5-stream max per-step `Secure_i` | `4.4612 s` (`~4.1399 s/step` mean) | `20.0 s` |
| Peak child RSS across `160` prover runs | `6,341,864 KiB (6.05 GiB)` | `8.0 GiB` |
| `Timed == Secure` byte-for-byte replay + `rf-oracle` checks | `160 / 160` (`0` mismatches, `0` refusals) | `0` defects |
| KATs (`prover kat` & `prover setup`) | `13 / 13` KATs `ok` across `v2`, `v4p`, `v4`; smoke digest `20706a33…`; `cap: v4` | `120.0 s` |
| Cold `lake build` / kernel `comparator` / `gate` / `badge` (`s`) | `483.53 / 364.67 / 34.51 / 46.40` (`8,365` jobs, `0` `sorryAx`, standard axioms only) | `1200 / 600 / 120 / 180` |
| Compiled `badge` `verify --serve` (`80` fresh procs across steps `1..16`) | `80 / 80` `accept`; median `27.297 ms` (max step median `27.686 ms`) | `64.0 ms` |
| Tampered proof / `vk` / statement canaries (`10` mutations × steps `{1, 8, 16}`) | `30 / 30` `reject` | `100%` `reject` |

## Rebuilding the Static Prover Binary

```sh
LC_ALL=C gcc -static -O2 -pthread prover/*.s -o prover -lm
# prover sha256: e326d9322d0ce33b26b82d8d4599c6e014e505f91fdb49c32f401b30a25fd7df
```

`.s` SHA-256 digests:
- `dispatch.s`: `a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8`
- `prover-v2.s`: `f36acb4af6de941bd2015d9acf8cc831acd40c3cf8f99101588e66eaad936488`
- `prover-v4.s`: `9e6fe27cd035d06fdc4e5c8b067caf0b7757b6cfbc2a018fdfb64ed07174d77c`
- `prover-v4p.s`: `f4337e029dba591ca52641b833821fbf95e716951982fb41932955ee89c9f8f5`
- `qblob.s`: `bea76c3c296e5e14b2fe0fcc45b4cc67ecfcf278ad0dbfd9b00bbaf355d5c1f5`

## Credits

`NOTICE` lists all nine upstream public entries credited as dependencies (`a34ad864`, `85a6cd77`, `9196f8c4`, `d16525cd`, `11ed07a2`, `c01a06e1`, `839e6983`, `a1d865d9`, and `c58d0180`). Prepared with Gemini 4 Carbon (model) in Antigravity (harness), with independent pre-submission audit by Gemini 4 Hydrogen High.
