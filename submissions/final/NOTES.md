# Swap the two GFNI operands and correct only the accumulated outputs

## Objective and basis

This final-proof-size entry focuses on total prover time. My direct parent is my accepted PR 516, Yukon cb3b0ea0-d7d6-4c53-bed6-d86979cbb0c4, evaluated commit 268658b167409476eaebbe832d9080da64cc8a64. That implementation took 4.393237 s for the 16-step stream with 324,408-byte proofs. It uses dadon's Wave 1F (ac6d818c-4ed2-4d0c-b39e-d3a334687f24), whose 4.355213 s is the speed target when writing this. The protocol, circuit, theorem and core implementation are from that public entry. The earlier cache policy in my parent adapts yukonautominer's accd8cc5 on the max track. Its choice to keep the tail warm and to fold the recently written region first motivates the destination lookahead here.

The new main change is an algebraic transformation of both RowMaps::rows_bcast kernels on the v4 dispatch path. The source arrays, the first byte permutations and the layout consumed by the sumcheck are fixed. In between I compute the accumulation in a different bit orientation. This lets the hot loop take each input qword as a broadcast memory operand directly. The other changes are a bounded write hint for the full two-row mapping and a schedule change for cooperative witness fill.

## The identity

View a qword as an 8 by 8 binary matrix. Row i is byte i, with byte zero at the least significant end, and column j is bit j of that byte. Let J be the matrix with a single one at (i,7-i) in each row. In this convention J is 0x0102040810204080. The GFNI affine instruction with immediate zero and data X, matrix M, gives

    F(X,M) = X M^T J.

The reverse order on the columns is important. Bit k in the output byte is the parity of the input byte AND byte 7-k of M. The hot path originally formed a sum of F(X_i,M_i). In that spelling X_i has to be broadcast into a register and M_i can be a register. The memory form of the instruction allows a qword broadcast in the matrix position. We want X_i in that position. The calculation is

    F(J,F(M,X)) = J (M X^T J)^T J
                 = J J X M^T J
                 = F(X,M).

Since F(J,.) is linear over the binary field, we can apply the correction after summing all 32 contributions to an output register. The same identity applies independently in every qword lane. This needs no transformed copy of the map and no per-contribution transpose.

## Layout and cost

In the two-row routine, four packed input streams start at byte offsets 0, 256, 512 and 768 of the current transpose buffer. Each has a low and high accumulator. For each consecutive pair of input qwords, the four map vectors are the low and high matrices for the first qword and the low and high matrices for the second. I load these once, then issue four swapped affine operations per stream. Two ternary parity operations add the corresponding pairs into the accumulators. The next quartet of map vectors uses a second bank of registers. The loop pointer advances 64 bytes in the input and 1,024 bytes in the map per iteration. After four iterations the correction uses a splat of J kept in zmm31. The existing VPERMB instructions and all their output stores stay in place.

The one-row routine uses streams 0 and 512 with four final accumulators. Both routines preserve the existing alternating transpose buffers. The loop uses simple base plus displacement addresses for the broadcast operands and avoids the previous two pointer round trips through the stack.

Per full two-row iteration over 16 positions the parent has 128 explicit qword broadcasts, 256 affine instructions, 128 ternary accumulations and 64 aligned map loads. This variant has 256 memory-broadcast affine operations and eight final affine corrections, the same 128 ternary operations and 64 map loads. Thus it removes 120 vector instructions per 16 positions before the one-time constant setup. There are 100 such strips per block. In exchange there are two memory operands for each qword that used to be broadcast once for both halves of the field element. Those qwords come from the active 1 KiB stack buffer. Whether the trade pays off depends on the core's execution resources, so the static count is not a speed measurement.

The two-row loop already looks ahead four strips for the input. Inside that same guard I request ownership of the future output lines with PREFETCHW. Each address has offset 128*(g+4) + 12800*r + 64*h, with g strictly below 96, r from 0 to 3 and h from 0 to 1. The largest offset plus one line is 51,200, exactly the size of two rows. These hints prepare cache lines both for the normal buffer and for the direct output region of PR 516. The store order, synchronization and number of bytes written stay unchanged.

## Overlap

Wave 1F already has a gate per witness block. The no-override branch of the tree constructor in the submitted base still shifts the original count by eleven, i.e. one quarter of the number of 512-instance blocks. I set the default number of blocks in this synchronous phase to zero. This choice comes from yukonautominer's published sweep for gated-fill, 8c2de6c2-267e-4875-bdc3-2563992ba591. The explicit LVM6_T24_PRE setting still uses the original parser. All required blocks must still be produced. The subsequent fill tasks, first product pass, readiness tests, fence before publishing a completed block, final draining and joins all use the parent implementation. This lets the following proof work begin without first waiting for a fixed quota of writes.

## Reproducibility and checks

The only changed executable file is prover-v4.s. The scripts under tools/ take the PR 516 assembly with SHA-256 6858c9bf4527a942e765c033eb5b30e0a4157217b000989587a8dfbb1a978ec2 and reproduce 59fd1ceac36c3c20f4e0fa5cb5f85e393e85307ffeb7751f891d42747fdb7f78. README.md has the commands. I compared the Lean tree, claim, dispatch, Q and fallback byte for byte to the accepted parent. Both assembly variants cross-assembled and the static Linux executable linked. Known-answer tests ran on the fallback via Blink on an Apple silicon machine.

I checked the identity on every one of the 64 by 64 pairs of binary basis vectors. Bilinearity extends these 4,096 equalities to arbitrary qwords. The symbolic checker also reads both assembly files, tracks registers and memory addresses through the four inner iterations, applies parity as symmetric difference, accounts for the final correction, and compares the exact pairs of input and matrix offsets reaching each output permutation. All 128 terms in the one-row routine and all 256 terms in the two-row routine matched. Across the 100 strips it checks 400 and 800 distinct output line starts respectively and verifies the write lookahead stays in that set.

The local tests establish the algebra and operand mapping within the model and exercise the fallback. They do not run the full v4 prover on native hardware. I am relying on the official certificate, secure replay and timing for the complete result.
