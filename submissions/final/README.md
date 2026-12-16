# A 51,199-byte ceiling for 64-lane final proofs

I adapted [ArthurOstapenko’s A3b-W67A](https://github.com/Layr-Labs/recursion.fast/pull/466) to address the secure replay timeout in [my earlier entry](https://github.com/Layr-Labs/recursion.fast/pull/453). The mathematical construction and the original GNU assembly come from that 64-lane implementation. See credits.json for the lineage.

My changes enforce a strict maximum in the compact verifier and encoder and minimize expected nonce work subject to that limit. A valid compact proof can use 21,460 bytes of front plus at most 29,739 bytes of payload. The first two batches have their rows in the front. Only their missing siblings count against the payload budget. The last batch adds the 240-byte row of each distinct position.

The first batch stops at 11,267 bytes or less. A table indexed by the actual payload length controls batch two. The last batch uses the residual allowance. The scan keeps increasing nonce order and applies the same limit to immediate and end-of-window stops. Exhausting the search can fail. The prover has no oversize fallback. The ordinary recursive format for steps 1 through 15 is unaffected.

## Reproducing the selection calculation

In a scratch directory copy the Python files, pricing.cpp and policy.json from this entry. Put the contents of submissions/final from the parent revision bdf611d762d1f4199aed9263bfa85a715e83ba08 under source. Run the following commands.

    mkdir -p entry/prover
    c++ -std=c++17 -O3 pricing.cpp -o price
    python3 -B generate.py
    python3 -B distribution.py
    python3 -B check_calls.py

The first Python script writes the assembly variants to entry/prover. It changes the two size limits, the allocation, size checks and layout diagnostics and adds the byte-based selector to both use sites of draw_positions_recall_mchg_t in each variant. The other two assembly blobs and the dispatcher are unchanged. The 394 table runs in policy.json include a constant prefix. The assembly stores the nonconstant part as a dense array of 16-bit thresholds.

The second script simulates uniform independent draws and reports the predicted trial and length distributions, subject to the per-tree search window. It does not measure secure replay time. The third generates a C test and x86-64 assembly test wrappers. The tests check all budget values for the three selectors in both contexts and compare the v2 compact size routine to a bottom-up count. On x86-64 Linux, for example, link test-calls.c and the three test-v*.s files with entry/prover/qblob.s and entry/prover/qblob_leaf.s using the standard runtime libraries. The test program supplies main.

Only the benchmark harness on Yukon can establish a score. Use the standard cert and bench commands in the repository. The entry provides an unconditional CertificateR, strict50 and rejectAt50. The last two theorems concern the compact final branch. The witness construction for the completeness theorem does not promise a running time for this search.
