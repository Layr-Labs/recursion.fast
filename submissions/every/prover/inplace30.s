	.file	"inplace62.c"
	.text
	.p2align 4
	.type	expand_restored, @function
expand_restored:
.LFB2:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	leaq	30(%rdx), %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rdx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rsi, %rbx
	addq	$24, %rsi
	leaq	1072(%rbx), %rax
	subq	$96968, %rsp
	.cfi_def_cfa_offset 97024
	movq	%rcx, 8(%rsp)
	movzbl	-23(%rsi), %ecx
	leaq	16(%rsp), %r12
	leaq	(%r12,%rdx), %r15
	leaq	14(%r12,%rdx), %r14
	movq	%rdi, (%rsp)
	subq	$1072, %rdx
	cmpb	$2, %cl
	je	.L7
	movabsq	$72057827802639443, %rdi
	leaq	40(%rsp), %r9
	movq	%rcx, 24(%rsp)
	movl	$130, %ecx
	movq	%rdi, 16(%rsp)
	movq	%r9, %rdi
	rep movsq
	movq	%rax, %rsi
	leaq	1088(%rsp), %rdi
	movq	$131072, 32(%rsp)
	movq	$0, 1080(%rsp)
	call	memcpy@PLT
	movdqu	2(%rbx), %xmm2
	movq	%r13, %rdx
	movq	%r12, %rsi
	movdqu	16(%rbx), %xmm0
	movdqu	1056(%rbx), %xmm1
	movups	%xmm2, (%r15)
	movq	(%rsp), %rdi
	movq	8(%rsp), %rax
	shufpd	$2, %xmm1, %xmm0
	movups	%xmm0, (%r14)
	call	*%rax
.L1:
	addq	$96968, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L7:
	.cfi_restore_state
	movdqa	.LC0(%rip), %xmm0
	leaq	40(%rsp), %r9
	addq	%r12, %r13
	movl	$130, %ecx
	movq	$131072, 32(%rsp)
	movq	%r9, %rdi
	rep movsq
	movq	%rax, %rsi
	leaq	1088(%rsp), %rdi
	movaps	%xmm0, 16(%rsp)
	movq	$0, 1080(%rsp)
	call	memcpy@PLT
	pxor	%xmm0, %xmm0
	movq	(%rsp), %rdi
	movq	%r12, %rsi
	movups	%xmm0, 72(%rsp)
	movdqu	2(%rbx), %xmm3
	movdqu	1056(%rbx), %xmm4
	leaq	62(%rbp), %rdx
	movups	%xmm0, 88(%rsp)
	movdqu	56(%rbx), %xmm5
	movdqu	16(%rbx), %xmm0
	movdqu	72(%rbx), %xmm6
	movups	%xmm3, (%r15)
	movq	8(%rsp), %rax
	shufpd	$2, %xmm4, %xmm0
	movups	%xmm0, (%r14)
	movups	%xmm5, 0(%r13)
	movups	%xmm6, 16(%r13)
	call	*%rax
	jmp	.L1
	.cfi_endproc
.LFE2:
	.size	expand_restored, .-expand_restored
	.p2align 4
	.globl	rf_inplace30_pack
	.hidden	rf_inplace30_pack
	.type	rf_inplace30_pack, @function
rf_inplace30_pack:
.LFB0:
	.cfi_startproc
	movq	16(%rdi), %rdx
	movq	%rdi, %rax
	leaq	-76454(%rdx), %rcx
	cmpq	$20474, %rcx
	ja	.L8
	cmpq	%rdx, (%rdi)
	jb	.L8
	movabsq	$72057827802639443, %rsi
	movq	8(%rdi), %rcx
	cmpq	%rsi, (%rcx)
	jne	.L8
	movq	8(%rcx), %rsi
	cmpq	$1, %rsi
	ja	.L8
	cmpq	$131072, 16(%rcx)
	jne	.L8
	cmpq	$0, 1064(%rcx)
	jne	.L8
	testq	%rsi, %rsi
	jne	.L10
	leaq	56(%rcx), %r9
	leaq	88(%rcx), %r8
	xorl	%edi, %edi
	movq	%r9, %rsi
.L11:
	orq	(%rsi), %rdi
	addq	$8, %rsi
	cmpq	%r8, %rsi
	jne	.L11
	testq	%rdi, %rdi
	jne	.L8
	movb	$2, 1(%rcx)
	movdqu	-62(%rcx,%rdx), %xmm1
	leaq	-62(%rdx), %rsi
	movups	%xmm1, 2(%rcx)
	movq	-48(%rcx,%rdx), %rdi
	movq	%rdi, 16(%rcx)
	movq	-40(%rcx,%rdx), %rdi
	leaq	-32(%rcx,%rdx), %rdx
	movq	%rdi, 1064(%rcx)
	movdqu	(%rdx), %xmm2
	movups	%xmm2, 56(%rcx)
	movdqu	16(%rdx), %xmm3
	movups	%xmm3, 16(%r9)
	movq	%rsi, 16(%rax)
	ret
	.p2align 4,,10
	.p2align 3
.L10:
	movb	$1, 1(%rcx)
	movdqu	-30(%rcx,%rdx), %xmm0
	leaq	-30(%rdx), %rsi
	movups	%xmm0, 2(%rcx)
	movq	-16(%rcx,%rdx), %rdi
	movq	%rdi, 16(%rcx)
	movq	-8(%rcx,%rdx), %rdx
	movq	%rdx, 1064(%rcx)
	movq	%rsi, 16(%rax)
.L8:
	ret
	.cfi_endproc
.LFE0:
	.size	rf_inplace30_pack, .-rf_inplace30_pack
	.p2align 4
	.globl	rf_inplace30_head
	.hidden	rf_inplace30_head
	.type	rf_inplace30_head, @function
rf_inplace30_head:
.LFB1:
	.cfi_startproc
	cmpb	$83, (%rsi)
	jne	.L14
	leaq	-76392(%rdx), %rax
	cmpq	$20506, %rax
	ja	.L14
	movzbl	1(%rsi), %eax
	cmpb	$2, %al
	jne	.L19
	xorl	%ecx, %ecx
	cmpq	$96866, %rdx
	ja	.L19
.L15:
	movabsq	$72057827802639443, %rax
	movq	%rcx, 8(%rdi)
	movq	%rax, (%rdi)
	movq	$131072, 16(%rdi)
	ret
	.p2align 4,,10
	.p2align 3
.L14:
	movdqu	(%rsi), %xmm0
	movups	%xmm0, (%rdi)
	movq	16(%rsi), %rax
	movq	%rax, 16(%rdi)
	ret
	.p2align 4,,10
	.p2align 3
.L19:
	cmpb	$1, %al
	ja	.L14
	cmpq	$76423, %rdx
	jbe	.L14
	movzbl	%al, %ecx
	jmp	.L15
	.cfi_endproc
.LFE1:
	.size	rf_inplace30_head, .-rf_inplace30_head
	.p2align 4
	.globl	rf_inplace30_expand
	.hidden	rf_inplace30_expand
	.type	rf_inplace30_expand, @function
rf_inplace30_expand:
.LFB3:
	.cfi_startproc
	cmpb	$83, (%rsi)
	jne	.L30
	cmpq	$76391, %rdx
	ja	.L58
.L30:
	jmp	*%rcx
	.p2align 4,,10
	.p2align 3
.L58:
	movzbl	1(%rsi), %eax
	cmpb	$2, %al
	jne	.L31
	cmpq	$96866, %rdx
	jbe	.L32
.L31:
	leaq	-76424(%rdx), %r8
	cmpq	$20474, %r8
	ja	.L35
	cmpb	$1, %al
	jbe	.L32
.L35:
	cmpb	$2, %al
	ja	.L30
	cmpq	$96928, %rdx
	ja	.L30
	movq	$-1, (%rdi)
	ret
	.p2align 4,,10
	.p2align 3
.L32:
	jmp	expand_restored
	.cfi_endproc
.LFE3:
	.size	rf_inplace30_expand, .-rf_inplace30_expand
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC0:
	.quad	72057827802639443
	.quad	0
	.ident	"GCC: (Debian 12.2.0-14+deb12u1) 12.2.0"
	.section	.note.GNU-stack,"",@progbits
