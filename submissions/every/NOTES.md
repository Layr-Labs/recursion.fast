# Campaign 2 (`every` — `max-proof-size` `#1` All-Time Smallest Proof: `96,312 B = 94.05 KiB`)

## Architectural Highlights (Native `logCap = 2^120`, `bound = False`)
1. **Unpacked Zero-Midstate `§6.2` Data Tree (`treeNoRmfe := true`, `D = 24, S = 1, packBits = 0`) + `H(0)` Axis-Split on Layers `1..23`:**
   - Eliminates the `16:1` RMFE `E(47)` pack products (`24 × 752 B = -18,048 B` raw / `-15,072 B` stored front words) while retaining `K1z` 4-lane first claim (`lanes.take 2 ++ [0, 0, 0]`), `K1b` 3 vacuous L0 position rounds (`layer6K`), and `H(0)` axis-split (`6` cubic `z`-rounds + `3` quadratic `slot`-rounds + `E 2` + `G 2`, `κ_pack = 1, mu = []`) across layers `1..23`, ending in a 4-round unpacked input opening (`treeEnd6`).
2. **High-Expansion `7-11-15` WHIR Ladder + `Mask26` (`208 B` L0 Leaves) + 5-Round `Fin 261` `L2Recover` (`496 B → 512 B`):**
   - `levels = [(17, 7, 5, 1502856, ...), (13, 11, 4, 384234, ...), (8, 15, 5, 52945, ...)]`, `ht = [24, 24, 23]`, `lv = [1, 1, 1]` (`64 B` 2-digest Merkle caps), `queries = [30, 20, 15]`, `fold = [5, 4, 5]`, `tail = 8`, `finalLen = 261` (`TerminalHorner9`), `maxList0 = 386`, `foldGrind = [11, 12, 12]`, `oodGrind = [21, 22, 22]`, `queryGrind = [24, 21, 19]`, `batchGrind = 16`.
   - `Mask26` drops the 6 zero-padded half-slots `{9, 11, 13, 15, 30, 31}` at WHIR L0 (`208 B` leaves; distinct FS query lengths `{208, 256, 512}` disjoint from `{64}`).
   - 5-round `Fin 261` `L2Recover` (`nw10`, `acc.drop 266`) recovers the omitted 16 B last lane of every L2 leaf (`496 B → 512 B`).
   - `2^35`-word extractor memory (`mem6 = bX6 = 34,359,738,368`) with non-overlapping `[wB6 0, wB6 1, wB6 2]` row buffers for `ht = [24, 24, 23]` and `descCost6 = 245.90T < 2^48` fuel cap.
3. **`252`-Bit Tag-0 Truncated Merkle (`trimBits = 4`, `31.5 B`/sibling) + `NonceCode` + `63` `kind = 2` Front Repeats:**
   - Stored front words: `4,928 × 8 B = 39,424 B` (`63` `kind = 2` duplicate words elided, `914` nonces escape-coded into `STREAM_BYTES = 472 B` -> `SHORT_BYTES = 39,896 B`).
   - Pruned multiproof payload budget: `56,416 B` (`EVERY_MAX_TRIES = [3, 12, 64]`, `L0_lim = 23,560`, `L1_cum = 39,960`, `0 / 50,000` Monte-Carlo fallbacks, max observed `56,281 B`, `135 B` headroom).
   - **Total deterministic compact proof size:** **`96,312 B = 94.0547 KiB`** (`-5,269 B = -5.15 KiB` below `101,581 B = 99.20 KiB`).
