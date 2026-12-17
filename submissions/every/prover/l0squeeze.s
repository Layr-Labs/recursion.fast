# rf_l0_squeeze: drop the five structurally zero words of every level-0 row from the compact payload
# (port of soispoke's cf596198 routine to the 141,664-byte Strike-2B frame of 9ad50d0e).
#
# In this frame the compact payload starts with one 256-byte record per distinct level-0 position, in
# opening order: leaf words 0..31. Leaf word 0 is the unused last lane, and leaf words 16, 18, 20 and 22
# hold words 4..7 of the leaf-item half of the tree-input block (a leaf item hashes a 32-byte block, four
# words), so all five are zero in every honest row. This routine removes them in place (256 -> 216 bytes
# per record), moves the rest of the payload down, clears the freed bytes and returns the new length. The
# verifier (`spreadL0` in lean/MultiproofCodec.lean, selected by `zeros = 40` at level 0) puts the zero
# words back before it hashes the leaf.
#
# The number of records is the number of distinct level-0 positions, counted from the prover's own
# position list exactly as the verifier counts them (first occurrences, in order). Nothing is changed
# unless the list has the shape's 56 openings and every record lies inside the payload and has its five
# words zero; otherwise the routine returns 2^64 - 1, which the caller's limit test sends to the
# answer-tape format (a valid, larger proof).
#
# Stack arguments (the caller pushes them in this order: positions, pointer, length):
#    8(%rsp)   payload length in bytes (replaced by the result)
#   16(%rsp)   payload pointer
#   24(%rsp)   pointer to the per-level position vectors; level 0 is {capacity, pointer, length} of u64
# Every register and the flags are preserved; only general-purpose registers are used.
	.text
	.globl	rf_l0_squeeze
	.type	rf_l0_squeeze,@function
	.p2align	4
rf_l0_squeeze:
	.cfi_startproc
	pushfq
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%rcx
	.cfi_adjust_cfa_offset 8
	pushq	%rdx
	.cfi_adjust_cfa_offset 8
	pushq	%rsi
	.cfi_adjust_cfa_offset 8
	pushq	%rdi
	.cfi_adjust_cfa_offset 8
	pushq	%r8
	.cfi_adjust_cfa_offset 8
	pushq	%r9
	.cfi_adjust_cfa_offset 8
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%r11
	.cfi_adjust_cfa_offset 8
	cld
	# ten pushes: return address at 80, length at 88, pointer at 96, position vectors at 104
	movq	96(%rsp), %r8
	movq	88(%rsp), %r9
	movq	104(%rsp), %rax
	movq	8(%rax), %r10
	movq	16(%rax), %r11
	cmpq	$56, %r11
	jne	.Lrf_l0_fail
	# pass 1: count the records (%rdx) and check each one; %rsi walks the records, %rcx the positions
	xorl	%edx, %edx
	xorl	%ecx, %ecx
	movq	%r8, %rsi
.Lrf_l0_check:
	movq	(%r10,%rcx,8), %rax
	xorl	%edi, %edi
.Lrf_l0_seen1:
	cmpq	%rcx, %rdi
	jae	.Lrf_l0_first1
	cmpq	(%r10,%rdi,8), %rax
	je	.Lrf_l0_next1
	incq	%rdi
	jmp	.Lrf_l0_seen1
.Lrf_l0_first1:
	leaq	1(%rdx), %rax
	imulq	$256, %rax, %rax
	cmpq	%r9, %rax
	ja	.Lrf_l0_fail
	movq	(%rsi), %rax
	orq	128(%rsi), %rax
	orq	144(%rsi), %rax
	orq	160(%rsi), %rax
	orq	176(%rsi), %rax
	jnz	.Lrf_l0_fail
	addq	$256, %rsi
	incq	%rdx
.Lrf_l0_next1:
	incq	%rcx
	cmpq	%r11, %rcx
	jb	.Lrf_l0_check
	# pass 2: squeeze %rdx records
	movq	%r8, %rsi
	movq	%r8, %rdi
	movq	%rdx, %rax
.Lrf_l0_row:
	addq	$8, %rsi
	movl	$15, %ecx
	rep movsq
	addq	$8, %rsi
	movsq
	addq	$8, %rsi
	movsq
	addq	$8, %rsi
	movsq
	addq	$8, %rsi
	movl	$9, %ecx
	rep movsq
	decq	%rax
	jnz	.Lrf_l0_row
	# the rest of the payload, then zeros over the freed bytes
	leaq	(%r8,%r9), %rax
	subq	%rsi, %rax
	movq	%rax, %rcx
	shrq	$3, %rcx
	rep movsq
	movq	%rax, %rcx
	andq	$7, %rcx
	rep movsb
	leaq	(%r8,%r9), %rcx
	subq	%rdi, %rcx
	xorl	%eax, %eax
	rep stosb
	imulq	$40, %rdx, %rdx
	subq	%rdx, %r9
	movq	%r9, 88(%rsp)
	jmp	.Lrf_l0_done
.Lrf_l0_fail:
	movq	$-1, 88(%rsp)
.Lrf_l0_done:
	popq	%r11
	.cfi_adjust_cfa_offset -8
	popq	%r10
	.cfi_adjust_cfa_offset -8
	popq	%r9
	.cfi_adjust_cfa_offset -8
	popq	%r8
	.cfi_adjust_cfa_offset -8
	popq	%rdi
	.cfi_adjust_cfa_offset -8
	popq	%rsi
	.cfi_adjust_cfa_offset -8
	popq	%rdx
	.cfi_adjust_cfa_offset -8
	popq	%rcx
	.cfi_adjust_cfa_offset -8
	popq	%rax
	.cfi_adjust_cfa_offset -8
	popfq
	.cfi_adjust_cfa_offset -8
	retq
	.cfi_endproc
	.size	rf_l0_squeeze, .-rf_l0_squeeze
	.section	.note.GNU-stack,"",@progbits
