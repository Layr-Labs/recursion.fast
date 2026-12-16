# rf_l0_squeeze: drop the structurally zero words of every level-0 row from the compact payload
# (port of soispoke's cf596198 routine). Records: 248 bytes per distinct level-0 position, in opening
# order; stored words [15, 17, 19, 21] are zero in every honest row (unused lane / words 4..7 of the leaf-item half of
# the tree-input block). They are removed in place (248 -> 216 bytes per record), the rest of the
# payload moves down, the freed bytes are cleared and the new length is returned. The Lean reader
# (`spreadL0` in lean/MultiproofCodec.lean) puts the zero words back before it hashes the leaf.
# Records are counted from the prover's own level-0 position list (first occurrences, as the verifier
# counts them). Nothing is changed unless the list has the shape's 76 openings and every record lies in
# the payload and has its zero words zero; otherwise the routine returns 2^64 - 1, which the caller's
# limit test sends to the answer-tape format (a valid, larger proof).
# Stack arguments (pushed: positions, pointer, length): 8(%rsp) length (replaced by the result),
# 16(%rsp) payload pointer, 24(%rsp) per-level position vectors ({cap, ptr, len} of u64 at level 0).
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
	movq	96(%rsp), %r8
	movq	88(%rsp), %r9
	movq	104(%rsp), %rax
	movq	8(%rax), %r10
	movq	16(%rax), %r11
	cmpq	$76, %r11
	jne	.Lrf_l0_fail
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
	imulq	$248, %rax, %rax
	cmpq	%r9, %rax
	ja	.Lrf_l0_fail
	movq	120(%rsi), %rax
	orq	136(%rsi), %rax
	orq	152(%rsi), %rax
	orq	168(%rsi), %rax
	jnz	.Lrf_l0_fail
	addq	$248, %rsi
	incq	%rdx
.Lrf_l0_next1:
	incq	%rcx
	cmpq	%r11, %rcx
	jb	.Lrf_l0_check
	movq	%r8, %rsi
	movq	%r8, %rdi
	movq	%rdx, %rax
	testq	%rax, %rax
	jz	.Lrf_l0_rest
.Lrf_l0_row:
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
.Lrf_l0_rest:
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
	imulq	$32, %rdx, %rdx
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
