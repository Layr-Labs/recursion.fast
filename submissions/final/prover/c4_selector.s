	.file	"lib.c6f551dc431569fb-cgu.0"
	.section	.text._ZN3lib16eval_ticket_bits17h8a01654d2730dca4E,"ax",@progbits
	.p2align	4
	.type	_ZN3lib16eval_ticket_bits17h8a01654d2730dca4E,@function
_ZN3lib16eval_ticket_bits17h8a01654d2730dca4E:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$128, %rsp
	.cfi_def_cfa_offset 176
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %r12
	movq	%rdi, %rbx
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 48(%rsp)
	movaps	%xmm0, 32(%rsp)
	movq	$0, 80(%rsp)
	leaq	32(%rsp), %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	movq	%r12, %rcx
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	32(%rsp), %r13
	movq	40(%rsp), %r14
	movq	48(%rsp), %r15
	movups	56(%rsp), %xmm0
	movaps	%xmm0, 96(%rsp)
	movups	72(%rsp), %xmm0
	movaps	%xmm0, 112(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, (%rsp)
	movq	$0, 16(%rsp)
	movq	%rsp, %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	16(%rsp), %rax
	testq	%rax, %rax
	je	.LBB0_1
	movq	8(%rsp), %rcx
	shlq	$3, %rax
	cmpq	$2, %r12
	movl	$2, %edx
	cmovbq	%r12, %rdx
	testq	%rdx, %rdx
	je	.LBB0_9
	xorl	%r12d, %r12d
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rsi
	cmpq	$1, %rdx
	jne	.LBB0_17
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rdi
	xorl	%r8d, %r8d
	jmp	.LBB0_5
	.p2align	4
.LBB0_8:
	addq	%r9, %r12
	addq	$8, %r8
	cmpq	%r8, %rax
	je	.LBB0_14
.LBB0_5:
	movq	(%rcx,%r8), %r10
	movl	$256, %r9d
	cmpq	$2, %r10
	jb	.LBB0_8
	bsrq	%r10, %r9
	movq	(%rsi,%rdx,8), %r11
	subq	%r9, %r11
	movl	$0, %r10d
	cmovaeq	%r11, %r10
	movl	$248, %r9d
	cmpq	$12, %r10
	ja	.LBB0_8
	movzbl	(%r10,%rdi), %r9d
	addq	$225, %r9
	jmp	.LBB0_8
.LBB0_1:
	xorl	%r12d, %r12d
.LBB0_14:
	cmpq	$0, (%rsp)
	je	.LBB0_16
	movq	8(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB0_16:
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	movq	%r13, 32(%rbx)
	movq	%r14, 40(%rbx)
	movq	%r15, 48(%rbx)
	movq	%r12, 56(%rbx)
	addq	$128, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.LBB0_9:
	.cfi_def_cfa_offset 176
	xorl	%esi, %esi
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rdi
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %r8
	movq	%rdx, %r12
	jmp	.LBB0_10
	.p2align	4
.LBB0_13:
	addq	%r9, %r12
	addq	$8, %rsi
	cmpq	%rsi, %rax
	je	.LBB0_14
.LBB0_10:
	movq	(%rcx,%rsi), %r10
	movl	$256, %r9d
	cmpq	$2, %r10
	jb	.LBB0_13
	bsrq	%r10, %r9
	movq	(%rdi,%rdx,8), %r11
	subq	%r9, %r11
	movl	$0, %r10d
	cmovaeq	%r11, %r10
	movl	$248, %r9d
	cmpq	$15, %r10
	ja	.LBB0_13
	movzbl	(%r10,%r8), %r9d
	addq	$225, %r9
	jmp	.LBB0_13
.LBB0_17:
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rdi
	xorl	%r8d, %r8d
	jmp	.LBB0_18
	.p2align	4
.LBB0_21:
	addq	%r9, %r12
	addq	$8, %r8
	cmpq	%r8, %rax
	je	.LBB0_14
.LBB0_18:
	movq	(%rcx,%r8), %r10
	movl	$256, %r9d
	cmpq	$2, %r10
	jb	.LBB0_21
	bsrq	%r10, %r9
	movq	(%rsi,%rdx,8), %r11
	subq	%r9, %r11
	movl	$0, %r10d
	cmovaeq	%r11, %r10
	movl	$248, %r9d
	cmpq	$9, %r10
	ja	.LBB0_21
	movzbl	(%r10,%rdi), %r9d
	addq	$225, %r9
	jmp	.LBB0_21
.Lfunc_end0:
	.size	_ZN3lib16eval_ticket_bits17h8a01654d2730dca4E, .Lfunc_end0-_ZN3lib16eval_ticket_bits17h8a01654d2730dca4E
	.cfi_endproc

	.section	.text._ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E,"ax",@progbits
	.p2align	4
	.type	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E,@function
_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$104, %rsp
	.cfi_def_cfa_offset 160
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	movq	64(%rdi), %rdi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool4take_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movl	%eax, 4(%rsp)
	testl	%eax, %eax
	js	.LBB1_3
	movq	88(%rbx), %r15
	imulq	$44, %r15, %r14
	movq	%r15, %r12
	shlq	$5, %r12
	leaq	(%r14,%r12), %rdi
	addq	$32, %rdi
	callq	*malloc@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB1_2
	movq	%rax, %r8
	movl	$1, (%rax)
	movl	%r15d, 4(%rax)
	movq	%r14, 8(%rax)
	testq	%r15, %r15
	je	.LBB1_9
	cmpq	$1, %r15
	jne	.LBB1_17
	xorl	%eax, %eax
	jmp	.LBB1_8
.LBB1_2:
	movq	64(%rbx), %rdi
	movl	4(%rsp), %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB1_3:
	movq	$1, 112(%rbx)
	jmp	.LBB1_43
.LBB1_17:
	movq	%r15, %rcx
	andq	$-2, %rcx
	leaq	64(%r8), %rdx
	xorl	%eax, %eax
	.p2align	4
.LBB1_18:
	movl	$40, -48(%rdx)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	%xmm0, -44(%rdx)
	movups	%xmm1, -28(%rdx)
	movl	$40, -4(%rdx)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	%xmm0, (%rdx)
	movups	%xmm1, 16(%rdx)
	addq	$2, %rax
	addq	$88, %rdx
	cmpq	%rax, %rcx
	jne	.LBB1_18
	testb	$1, %r15b
	je	.LBB1_9
.LBB1_8:
	imulq	$44, %rax, %rax
	movl	$40, 16(%r8,%rax)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	%xmm0, 20(%r8,%rax)
	movups	%xmm1, 36(%r8,%rax)
.LBB1_9:
	movq	112(%rbx), %rax
	testq	%rax, %rax
	jne	.LBB1_42
	leaq	16(%r14), %r9
	leaq	16(%r12), %r13
	leaq	(%r8,%r9), %r10
	movl	%r15d, %r11d
	andl	$3, %r11d
	movq	%r15, %rax
	andq	$-4, %rax
	movq	%rax, 88(%rsp)
	leaq	184(%r8), %rax
	movq	%rax, 80(%rsp)
	imulq	$44, %r11, %rdi
	leaq	(%r14,%r8), %rsi
	addq	$48, %rsi
	movq	%r8, %rax
	addq	$52, %rax
	movq	%rax, 96(%rsp)
.LBB1_11:
	movl	$1, %eax
	lock		xaddq	%rax, 96(%rbx)
	mulq	%r15
	jo	.LBB1_42
	movq	72(%rbx), %rcx
	movq	%rcx, %rbp
	addq	%rax, %rbp
	jb	.LBB1_42
	movq	104(%rbx), %rdx
	cmpq	%rdx, %rbp
	jae	.LBB1_42
	movq	%rsi, 16(%rsp)
	testq	%r15, %r15
	movq	%rdi, 40(%rsp)
	je	.LBB1_22
	cmpq	$4, %r15
	jae	.LBB1_32
	xorl	%edx, %edx
	jmp	.LBB1_20
.LBB1_32:
	movq	80(%rsp), %rsi
	xorl	%edx, %edx
	movq	88(%rsp), %r14
	.p2align	4
.LBB1_33:
	leaq	(%rdx,%rbp), %rdi
	movq	%rdi, -132(%rsi)
	leaq	(%rdx,%rbp), %rdi
	incq	%rdi
	movq	%rdi, -88(%rsi)
	leaq	2(%rbp,%rdx), %rdi
	movq	%rdi, -44(%rsi)
	leaq	(%rdx,%rbp), %rdi
	addq	$3, %rdi
	movq	%rdi, (%rsi)
	addq	$4, %rdx
	addq	$176, %rsi
	cmpq	%rdx, %r14
	jne	.LBB1_33
	testq	%r11, %r11
	movq	40(%rsp), %rdi
	je	.LBB1_22
.LBB1_20:
	imulq	$44, %rdx, %rsi
	addq	96(%rsp), %rsi
	addq	%rdx, %rcx
	addq	%rax, %rcx
	xorl	%eax, %eax
	.p2align	4
.LBB1_21:
	movq	%rcx, (%rsi,%rax)
	addq	$44, %rax
	incq	%rcx
	cmpq	%rax, %rdi
	jne	.LBB1_21
.LBB1_22:
	movq	%r11, 56(%rsp)
	movq	%r12, 72(%rsp)
	movq	%r15, 24(%rsp)
	movq	%r8, 48(%rsp)
	movq	%r8, %r12
	movq	%r9, %r14
	movq	%r10, 8(%rsp)
	movq	%r10, %r15
	movq	%r13, 32(%rsp)
	movq	%r9, 64(%rsp)
	testq	%r9, %r9
	je	.LBB1_29
	.p2align	4
.LBB1_23:
	movl	4(%rsp), %edi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	*write@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB1_27
	jns	.LBB1_26
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB1_23
	jmp	.LBB1_26
.LBB1_27:
	addq	%rax, %r12
	subq	%rax, %r14
	jne	.LBB1_23
	movq	8(%rsp), %r15
	movq	32(%rsp), %r13
	jmp	.LBB1_29
.LBB1_34:
	addq	%rax, %r15
	subq	%rax, %r13
	je	.LBB1_35
	.p2align	4
.LBB1_29:
	movl	4(%rsp), %edi
	movq	%r15, %rsi
	movq	%r13, %rdx
	callq	*read@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB1_34
	jns	.LBB1_26
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB1_29
	jmp	.LBB1_26
.LBB1_35:
	movq	8(%rsp), %rax
	cmpb	$0, (%rax)
	jne	.LBB1_26
	movq	8(%rsp), %rax
	movl	4(%rax), %eax
	cmpq	%rax, 24(%rsp)
	jne	.LBB1_26
	movq	72(%rsp), %rax
	movq	8(%rsp), %rcx
	cmpq	%rax, 8(%rcx)
	jne	.LBB1_26
	movq	104(%rbx), %rax
	movq	16(%rsp), %rsi
	movq	%rsi, %rcx
	movq	24(%rsp), %r15
	movq	%r15, %rdx
	testq	%r15, %r15
	movq	48(%rsp), %r8
	movq	64(%rsp), %r9
	movq	32(%rsp), %r13
	movq	56(%rsp), %r11
	movq	40(%rsp), %rdi
	je	.LBB1_41
.LBB1_40:
	cmpq	%rax, %rbp
	jae	.LBB1_41
	movq	(%rcx), %rsi
	cmpq	80(%rbx), %rsi
	jb	.LBB1_45
	incq	%rbp
	addq	$32, %rcx
	decq	%rdx
	movq	16(%rsp), %rsi
	jne	.LBB1_40
	jmp	.LBB1_41
.LBB1_45:
	xorl	%eax, %eax
	movl	$1, %edx
	lock		cmpxchgq	%rdx, 120(%rbx)
	je	.LBB1_47
.LBB1_50:
	pause
	xorl	%eax, %eax
	lock		cmpxchgq	%rdx, 120(%rbx)
	jne	.LBB1_50
.LBB1_47:
	movq	104(%rbx), %rax
	cmpq	%rax, %rbp
	jae	.LBB1_49
	addq	$-16, %rcx
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	leaq	32(%rbx), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rbp, 104(%rbx)
.LBB1_49:
	movq	$0, 120(%rbx)
	movq	24(%rsp), %r15
	movq	48(%rsp), %r8
	movq	64(%rsp), %r9
	movq	32(%rsp), %r13
	movq	56(%rsp), %r11
	movq	40(%rsp), %rdi
	movq	16(%rsp), %rsi
.LBB1_41:
	movq	112(%rbx), %rax
	testq	%rax, %rax
	movq	72(%rsp), %r12
	movq	8(%rsp), %r10
	je	.LBB1_11
	jmp	.LBB1_42
.LBB1_26:
	movq	$1, 112(%rbx)
	movq	48(%rsp), %r8
.LBB1_42:
	movq	%r8, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	64(%rbx), %rdi
	movl	4(%rsp), %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB1_43:
	xorl	%eax, %eax
	addq	$104, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end1:
	.size	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E, .Lfunc_end1-_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E
	.cfi_endproc

	.section	.text._ZN3lib19window_worker_entry17h85ebbd7571d98112E,"ax",@progbits
	.p2align	4
	.type	_ZN3lib19window_worker_entry17h85ebbd7571d98112E,@function
_ZN3lib19window_worker_entry17h85ebbd7571d98112E:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	movq	2592(%rdi), %rdi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool4take_lvm_unifiedaccelerated@GOTPCREL(%rip)
	testl	%eax, %eax
	js	.LBB2_46
	movl	%eax, %ebp
	movl	$1245216, %edi
	callq	*malloc@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB2_45
	movabsq	$70368744177665, %rcx
	movq	%rcx, (%rax)
	movq	$720896, 8(%rax)
	leaq	2560(%rbx), %rcx
	movl	$64, %edx
	.p2align	4
.LBB2_3:
	movl	$40, -48(%rax,%rdx)
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	movups	%xmm0, -44(%rax,%rdx)
	movups	%xmm1, -28(%rax,%rdx)
	movl	$40, -4(%rax,%rdx)
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	movups	%xmm0, (%rax,%rdx)
	movups	%xmm1, 16(%rax,%rdx)
	addq	$88, %rdx
	cmpq	$720960, %rdx
	jne	.LBB2_3
	movq	2632(%rbx), %rcx
	testq	%rcx, %rcx
	jne	.LBB2_48
	leaq	720912(%rax), %r9
	movq	%rax, %rcx
	addq	$52, %rcx
	movq	write@GOTPCREL(%rip), %r12
.LBB2_6:
	movl	$1, %r13d
	lock		xaddq	%r13, 2624(%rbx)
	cmpq	2608(%rbx), %r13
	jae	.LBB2_48
	movq	%r9, 16(%rsp)
	shlq	$14, %r13
	addq	2600(%rbx), %r13
	movq	%rcx, 24(%rsp)
	xorl	%edx, %edx
	.p2align	4
.LBB2_8:
	leaq	(%rdx,%r13), %rsi
	movq	%rsi, (%rcx)
	leaq	(%rdx,%r13), %rsi
	incq	%rsi
	movq	%rsi, 44(%rcx)
	leaq	2(%r13,%rdx), %rsi
	movq	%rsi, 88(%rcx)
	leaq	(%rdx,%r13), %rsi
	addq	$3, %rsi
	movq	%rsi, 132(%rcx)
	addq	$4, %rdx
	addq	$176, %rcx
	cmpq	$16384, %rdx
	jne	.LBB2_8
	movl	$720912, %r14d
	movq	%rax, 8(%rsp)
	movq	%rax, %r15
	.p2align	4
.LBB2_10:
	movl	%ebp, %edi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*%r12
	testq	%rax, %rax
	jg	.LBB2_13
	jns	.LBB2_47
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB2_10
	jmp	.LBB2_47
.LBB2_13:
	addq	%rax, %r15
	subq	%rax, %r14
	jne	.LBB2_10
	movl	$524304, %r14d
	movq	16(%rsp), %r15
.LBB2_15:
	movl	%ebp, %edi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*read@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB2_18
	jns	.LBB2_47
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB2_15
	jmp	.LBB2_47
.LBB2_18:
	addq	%rax, %r15
	subq	%rax, %r14
	jne	.LBB2_15
	movq	16(%rsp), %rax
	cmpb	$0, (%rax)
	jne	.LBB2_47
	movq	8(%rsp), %rax
	cmpl	$16384, 720916(%rax)
	jne	.LBB2_47
	movq	8(%rsp), %rax
	cmpq	$524288, 720920(%rax)
	jne	.LBB2_47
	xorl	%ecx, %ecx
	movq	16(%rsp), %r9
	leaq	2440(%rbx), %r10
	leaq	-40(%rbx), %r11
	movl	$1, %r14d
	jmp	.LBB2_27
.LBB2_42:
	xorl	%edx, %edx
.LBB2_43:
	leaq	(%rdx,%rdx,4), %rdx
	movq	%rax, (%rbx,%rdx,8)
	movaps	32(%rsp), %xmm0
	movaps	48(%rsp), %xmm1
	movups	%xmm0, 8(%rbx,%rdx,8)
	movups	%xmm1, 24(%rbx,%rdx,8)
.LBB2_25:
	movq	$0, 2640(%rbx)
.LBB2_26:
	incq	%rcx
	cmpq	$16384, %rcx
	je	.LBB2_44
.LBB2_27:
	movq	%rcx, %rdx
	shlq	$5, %rdx
	movq	32(%r9,%rdx), %rax
	cmpq	2616(%rbx), %rax
	jae	.LBB2_26
	xorl	%eax, %eax
	lock		cmpxchgq	%r14, 2640(%rbx)
	je	.LBB2_30
.LBB2_29:
	pause
	xorl	%eax, %eax
	lock		cmpxchgq	%r14, 2640(%rbx)
	jne	.LBB2_29
.LBB2_30:
	addq	%r9, %rdx
	addq	$16, %rdx
	leaq	(%rcx,%r13), %rax
	movups	(%rdx), %xmm0
	movups	16(%rdx), %xmm1
	movaps	%xmm1, 48(%rsp)
	movaps	%xmm0, 32(%rsp)
	movq	2648(%rbx), %rdx
	cmpq	$63, %rdx
	ja	.LBB2_36
	testq	%rdx, %rdx
	je	.LBB2_23
	leaq	(%rdx,%rdx,4), %rsi
	leaq	(%r11,%rsi,8), %rdi
	movq	%rdx, %rsi
.LBB2_33:
	cmpq	%rax, (%rdi)
	jbe	.LBB2_24
	decq	%rsi
	movq	32(%rdi), %r8
	movq	%r8, 72(%rdi)
	movups	(%rdi), %xmm0
	movups	16(%rdi), %xmm1
	movups	%xmm1, 56(%rdi)
	movups	%xmm0, 40(%rdi)
	addq	$-40, %rdi
	testq	%rsi, %rsi
	jne	.LBB2_33
.LBB2_23:
	xorl	%esi, %esi
.LBB2_24:
	leaq	(%rsi,%rsi,4), %rsi
	movq	%rax, (%rbx,%rsi,8)
	movaps	32(%rsp), %xmm0
	movaps	48(%rsp), %xmm1
	movups	%xmm0, 8(%rbx,%rsi,8)
	movups	%xmm1, 24(%rbx,%rsi,8)
	incq	%rdx
	movq	%rdx, 2648(%rbx)
	jmp	.LBB2_25
.LBB2_36:
	cmpq	2520(%rbx), %rax
	jae	.LBB2_25
	movl	$62, %edx
	movq	%r10, %rsi
	cmpq	%rax, 40(%rsi)
	jbe	.LBB2_41
.LBB2_38:
	leaq	40(%rsi), %rdi
	movq	32(%rdi), %r8
	movq	%r8, 112(%rsi)
	movups	(%rdi), %xmm0
	movups	16(%rdi), %xmm1
	movups	%xmm1, 96(%rsi)
	movups	%xmm0, 80(%rsi)
	testq	%rdx, %rdx
	je	.LBB2_42
	cmpq	%rax, (%rsi)
	jbe	.LBB2_43
	movq	32(%rsi), %rdi
	movq	%rdi, 72(%rsi)
	movups	(%rsi), %xmm0
	movups	16(%rsi), %xmm1
	movups	%xmm1, 56(%rsi)
	movups	%xmm0, 40(%rsi)
	addq	$-80, %rsi
	addq	$-2, %rdx
	cmpq	%rax, 40(%rsi)
	ja	.LBB2_38
.LBB2_41:
	incq	%rdx
	jmp	.LBB2_43
.LBB2_44:
	movq	2632(%rbx), %rax
	testq	%rax, %rax
	movq	8(%rsp), %rax
	movq	24(%rsp), %rcx
	je	.LBB2_6
	jmp	.LBB2_48
.LBB2_45:
	movq	2592(%rbx), %rdi
	movl	%ebp, %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB2_46:
	movq	$1, 2632(%rbx)
	jmp	.LBB2_49
.LBB2_47:
	movq	$1, 2632(%rbx)
	movq	8(%rsp), %rax
.LBB2_48:
	movq	%rax, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	2592(%rbx), %rdi
	movl	%ebp, %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB2_49:
	xorl	%eax, %eax
	addq	$72, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end2:
	.size	_ZN3lib19window_worker_entry17h85ebbd7571d98112E, .Lfunc_end2-_ZN3lib19window_worker_entry17h85ebbd7571d98112E
	.cfi_endproc

	.section	.text.c4_build_parent_vec69,"ax",@progbits
	.globl	c4_build_parent_vec69
	.p2align	4
	.type	c4_build_parent_vec69,@function
c4_build_parent_vec69:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%r8, %r12
	movq	%rcx, %r13
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %rbx
	movl	$69, %edi
	callq	*malloc@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB3_1
	movups	(%r13), %xmm0
	movups	16(%r13), %xmm1
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movups	(%r12), %xmm0
	movups	16(%r12), %xmm1
	movups	%xmm0, 32(%rax)
	movups	%xmm1, 48(%rax)
	testq	%r14, %r14
	js	.LBB3_3
	je	.LBB3_33
	leaq	(%r14,%r14), %rcx
.LBB3_6:
	cmpq	$2, %r15
	movl	$2, %edx
	cmovbq	%r15, %rdx
	bsrq	%rcx, %rdi
	movl	%edx, %ecx
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rsi
	movq	(%rsi,%rcx,8), %r8
	xorl	%ecx, %ecx
	subq	%rdi, %r8
	cmovaeq	%r8, %rcx
	movq	$-256, %rdi
	testq	%rdx, %rdx
	je	.LBB3_10
	cmpq	$1, %rdx
	jne	.LBB3_8
	cmpq	$12, %rcx
	ja	.LBB3_16
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rdi
	jmp	.LBB3_14
.LBB3_1:
	movl	$1, %eax
	xorl	%ecx, %ecx
	jmp	.LBB3_32
.LBB3_33:
	cmpq	$2, %r15
	movl	$2, %edx
	cmovbq	%r15, %rdx
	movl	%edx, %ecx
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.4(%rip), %rsi
	movq	(%rsi,%rcx,8), %rcx
	xorl	%esi, %esi
	jmp	.LBB3_31
.LBB3_10:
	cmpq	$16, %rcx
	jae	.LBB3_16
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rdi
	jmp	.LBB3_14
.LBB3_8:
	cmpq	$10, %rcx
	jae	.LBB3_16
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rdi
.LBB3_14:
	movzbl	(%rdi,%rcx), %edi
	leaq	225(%rdi), %r9
	xorl	%ecx, %ecx
	cmpq	$5, %rdi
	setb	%cl
	leal	(%rcx,%rcx,2), %ecx
	addl	$3, %ecx
	movq	%rdi, %r8
	shlq	%cl, %r8
	cmpq	$23, %rdi
	cmovbq	%r9, %r8
	cmpq	$255, %r8
	ja	.LBB3_17
	movl	%r8d, %ecx
	negb	%cl
	movq	$-1, %r9
	shlq	%cl, %r9
	xorl	%edi, %edi
	cmpq	$193, %r8
	cmovaeq	%r9, %rdi
.LBB3_16:
	andq	%rdi, 24(%rax)
	andq	%rdi, 56(%rax)
.LBB3_17:
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.4(%rip), %rcx
	movq	(%rcx,%rdx,8), %rcx
	cmpq	$2, %r14
	jae	.LBB3_19
	xorl	%esi, %esi
	jmp	.LBB3_31
.LBB3_19:
	bsrq	%r14, %rdi
	movq	(%rsi,%rdx,8), %r8
	xorl	%esi, %esi
	subq	%rdi, %r8
	cmovaeq	%r8, %rsi
	testq	%rdx, %rdx
	je	.LBB3_24
	cmpq	$1, %rdx
	jne	.LBB3_21
	cmpq	$12, %rsi
	ja	.LBB3_28
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rdi
	jmp	.LBB3_30
.LBB3_24:
	cmpq	$16, %rsi
	jae	.LBB3_26
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rdi
	jmp	.LBB3_30
.LBB3_21:
	cmpq	$10, %rsi
	jae	.LBB3_22
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rdi
.LBB3_30:
	movzbl	(%rdi,%rsi), %esi
	leal	-31(%rsi), %edi
	leal	(,%rsi,8), %r8d
	cmpb	$23, %sil
	movzbl	%dil, %edi
	movzbl	%r8b, %esi
	cmovbl	%edi, %esi
	jmp	.LBB3_31
.LBB3_28:
	movb	$-8, %sil
	movl	$1, %edx
	jmp	.LBB3_31
.LBB3_26:
	movb	$-8, %sil
	xorl	%edx, %edx
	jmp	.LBB3_31
.LBB3_22:
	movb	$-8, %sil
	movl	$2, %edx
.LBB3_31:
	cmpq	%rcx, %r14
	setae	%cl
	shlb	$5, %cl
	orb	$-128, %cl
	subb	%sil, %cl
	movb	%cl, 64(%rax)
	shll	$29, %edx
	addl	%edx, %r14d
	movl	%r14d, 65(%rax)
	movl	$69, %ecx
.LBB3_32:
	movq	%rcx, (%rbx)
	movq	%rax, 8(%rbx)
	movq	%rcx, 16(%rbx)
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.LBB3_3:
	.cfi_def_cfa_offset 48
	movq	$-1, %rcx
	jmp	.LBB3_6
.Lfunc_end3:
	.size	c4_build_parent_vec69, .Lfunc_end3-c4_build_parent_vec69
	.cfi_endproc

	.section	.text.c4_layer_width,"ax",@progbits
	.globl	c4_layer_width
	.p2align	4
	.type	c4_layer_width,@function
c4_layer_width:
	.cfi_startproc
	movl	$32, %eax
	cmpq	$2, %rsi
	jb	.LBB4_10
	cmpq	$2, %rdi
	movl	$2, %eax
	cmovbq	%rdi, %rax
	bsrq	%rsi, %rdx
	movl	%eax, %ecx
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rsi
	movq	(%rsi,%rcx,8), %rsi
	xorl	%ecx, %ecx
	subq	%rdx, %rsi
	cmovaeq	%rsi, %rcx
	testq	%rax, %rax
	je	.LBB4_5
	cmpq	$1, %rax
	jne	.LBB4_3
	movl	$31, %eax
	cmpq	$12, %rcx
	ja	.LBB4_10
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rax
	jmp	.LBB4_9
.LBB4_5:
	movl	$31, %eax
	cmpq	$16, %rcx
	jae	.LBB4_10
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rax
	jmp	.LBB4_9
.LBB4_3:
	movl	$31, %eax
	cmpq	$10, %rcx
	jae	.LBB4_10
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rax
.LBB4_9:
	movzbl	(%rax,%rcx), %eax
.LBB4_10:
	retq
.Lfunc_end4:
	.size	c4_layer_width, .Lfunc_end4-c4_layer_width
	.cfi_endproc

	.section	.text.c4_merkle_bits,"ax",@progbits
	.globl	c4_merkle_bits
	.p2align	4
	.type	c4_merkle_bits,@function
c4_merkle_bits:
	.cfi_startproc
	movl	$256, %eax
	cmpq	$2, %rsi
	jb	.LBB5_10
	cmpq	$2, %rdi
	movl	$2, %eax
	cmovbq	%rdi, %rax
	bsrq	%rsi, %rdx
	movl	%eax, %ecx
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rsi
	movq	(%rsi,%rcx,8), %rsi
	xorl	%ecx, %ecx
	subq	%rdx, %rsi
	cmovaeq	%rsi, %rcx
	testq	%rax, %rax
	je	.LBB5_5
	cmpq	$1, %rax
	jne	.LBB5_3
	movl	$248, %eax
	cmpq	$12, %rcx
	ja	.LBB5_10
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rax
	jmp	.LBB5_9
.LBB5_5:
	movl	$248, %eax
	cmpq	$16, %rcx
	jae	.LBB5_10
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rax
	jmp	.LBB5_9
.LBB5_3:
	movl	$248, %eax
	cmpq	$10, %rcx
	jae	.LBB5_10
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rax
.LBB5_9:
	movzbl	(%rax,%rcx), %ecx
	leaq	225(%rcx), %rdx
	leal	(,%rcx,8), %eax
	cmpl	$23, %ecx
	cmovbq	%rdx, %rax
.LBB5_10:
	retq
.Lfunc_end5:
	.size	c4_merkle_bits, .Lfunc_end5-c4_merkle_bits
	.cfi_endproc

	.section	.text.c4_merkle_tag,"ax",@progbits
	.globl	c4_merkle_tag
	.p2align	4
	.type	c4_merkle_tag,@function
c4_merkle_tag:
	.cfi_startproc
	cmpq	$2, %rdi
	movl	$2, %edx
	cmovbq	%rdi, %rdx
	movl	%edx, %eax
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.4(%rip), %rcx
	movq	(%rcx,%rax,8), %rax
	cmpq	$2, %rsi
	jae	.LBB6_3
	xorl	%edx, %edx
	jmp	.LBB6_2
.LBB6_3:
	bsrq	%rsi, %rdi
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rcx
	movq	(%rcx,%rdx,8), %r8
	xorl	%ecx, %ecx
	subq	%rdi, %r8
	cmovaeq	%r8, %rcx
	testq	%rdx, %rdx
	je	.LBB6_7
	cmpq	$1, %rdx
	jne	.LBB6_5
	movb	$-8, %dl
	cmpq	$12, %rcx
	ja	.LBB6_2
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rdx
	jmp	.LBB6_11
.LBB6_7:
	movb	$-8, %dl
	cmpq	$16, %rcx
	jae	.LBB6_2
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rdx
	jmp	.LBB6_11
.LBB6_5:
	movb	$-8, %dl
	cmpq	$10, %rcx
	jae	.LBB6_2
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rdx
.LBB6_11:
	movzbl	(%rdx,%rcx), %ecx
	leal	-31(%rcx), %edx
	leal	(,%rcx,8), %edi
	cmpb	$23, %cl
	movzbl	%dl, %ecx
	movzbl	%dil, %edx
	cmovbl	%ecx, %edx
.LBB6_2:
	cmpq	%rax, %rsi
	setae	%al
	shlb	$5, %al
	orb	$-128, %al
	subb	%dl, %al
	retq
.Lfunc_end6:
	.size	c4_merkle_tag, .Lfunc_end6-c4_merkle_tag
	.cfi_endproc

	.section	.text.c4_pack_layer_siblings_into_vec,"ax",@progbits
	.globl	c4_pack_layer_siblings_into_vec
	.p2align	4
	.type	c4_pack_layer_siblings_into_vec,@function
c4_pack_layer_siblings_into_vec:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 24(%rsp)
	movq	%r8, 32(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rdx, 40(%rsp)
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32768(%rip), %rax
	testq	%rsi, %rsi
	je	.LBB7_1
	cmpq	$0, 32(%rsp)
	jne	.LBB7_4
	jmp	.LBB7_5
.LBB7_1:
	addq	$7, %rax
	shrq	$3, %rax
	je	.LBB7_2
	cmpq	$32768, %rax
	movl	$32768, %ecx
	cmovbq	%rax, %rcx
	movq	%rdi, %r14
	leaq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E(%rip), %rdi
	movq	%rsi, %rbx
	xorl	%esi, %esi
	movq	%rcx, %rdx
	callq	*memset@GOTPCREL(%rip)
	movq	%r14, %rdi
	movq	%rbx, %rsi
.LBB7_2:
	movq	$0, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32768(%rip)
	xorl	%eax, %eax
	cmpq	$0, 32(%rsp)
	je	.LBB7_5
.LBB7_4:
	cmpq	$0, 24(%rsp)
	je	.LBB7_5
	movq	%rdi, 8(%rsp)
	leaq	7(%rax), %rcx
	shrq	$3, %rcx
	movq	%rcx, 16(%rsp)
	cmpq	$2, %rsi
	movl	$2, %r8d
	cmovbq	%rsi, %r8
	xorl	%r12d, %r12d
	leaq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E(%rip), %r14
	jmp	.LBB7_10
	.p2align	4
.LBB7_25:
	movq	%rax, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32768(%rip)
	cmpq	24(%rsp), %r12
	je	.LBB7_7
.LBB7_10:
	movq	32(%rsp), %rcx
	movq	(%rcx,%r12,8), %r13
	cmpq	48(%rsp), %r13
	jae	.LBB7_7
	movl	$256, %r11d
	cmpq	$2, %r13
	jb	.LBB7_18
	bsrq	%r13, %rcx
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %rdx
	movq	(%rdx,%r8,8), %rsi
	subq	%rcx, %rsi
	movl	$0, %ecx
	cmovaeq	%rsi, %rcx
	movl	$248, %r11d
	testq	%r8, %r8
	je	.LBB7_15
	cmpq	$1, %r8
	jne	.LBB7_14
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rsi
	cmpq	$12, %rcx
	ja	.LBB7_18
.LBB7_17:
	movzbl	(%rsi,%rcx), %ecx
	leaq	225(%rcx), %rsi
	leal	(,%rcx,8), %r11d
	cmpl	$23, %ecx
	cmovbq	%rsi, %r11
.LBB7_18:
	incq	%r12
	shlq	$5, %r13
	addq	40(%rsp), %r13
	xorl	%ebx, %ebx
	.p2align	4
.LBB7_19:
	movzbl	(%r13,%rbx), %ebp
	movl	$8, %r15d
	.p2align	4
.LBB7_20:
	movq	%rax, %r10
	shrq	$3, %r10
	movl	%eax, %esi
	andl	$7, %esi
	movl	$8, %edi
	subq	%rsi, %rdi
	cmpq	%rdi, %r15
	cmovbq	%r15, %rdi
	movl	$-1, %edx
	movl	%edi, %ecx
	shll	%cl, %edx
	notb	%dl
	movl	%ebp, %r9d
	andb	%dl, %r9b
	movl	%esi, %ecx
	shlb	%cl, %r9b
	orb	%r9b, (%r10,%r14)
	addq	%rdi, %rax
	movl	%edi, %ecx
	shrq	%cl, %rbp
	subq	%rdi, %r15
	jne	.LBB7_20
	movq	%rax, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32768(%rip)
	incq	%rbx
	cmpq	$24, %rbx
	jne	.LBB7_19
	movq	%r11, %rdi
	addq	$-192, %rdi
	je	.LBB7_25
	movq	24(%r13), %rbx
	negb	%r11b
	movl	%r11d, %ecx
	shrq	%cl, %rbx
	.p2align	4
.LBB7_24:
	movq	%rax, %r15
	shrq	$3, %r15
	movl	%eax, %r10d
	andl	$7, %r10d
	movl	$8, %esi
	subq	%r10, %rsi
	cmpq	%rsi, %rdi
	cmovbq	%rdi, %rsi
	movl	$-1, %ebp
	movl	%esi, %ecx
	shll	%cl, %ebp
	notb	%bpl
	movl	%ebx, %r13d
	andb	%bpl, %r13b
	movl	%r10d, %ecx
	shlb	%cl, %r13b
	orb	%r13b, (%r15,%r14)
	addq	%rsi, %rax
	movl	%esi, %ecx
	shrq	%cl, %rbx
	subq	%rsi, %rdi
	jne	.LBB7_24
	jmp	.LBB7_25
.LBB7_15:
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rsi
	cmpq	$16, %rcx
	jb	.LBB7_17
	jmp	.LBB7_18
.LBB7_14:
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rsi
	cmpq	$10, %rcx
	jb	.LBB7_17
	jmp	.LBB7_18
.LBB7_5:
	movq	16(%rdi), %rax
	jmp	.LBB7_36
.LBB7_7:
	addq	$7, %rax
	shrq	$3, %rax
	xorl	%r15d, %r15d
	movq	8(%rsp), %r12
	movq	16(%r12), %r13
	subq	16(%rsp), %rax
	cmovaeq	%rax, %r15
	jbe	.LBB7_8
	leaq	(%r15,%r13), %rbx
	movq	(%r12), %rax
	cmpq	%rbx, %rax
	jae	.LBB7_27
	testq	%rax, %rax
	js	.LBB7_30
	leaq	(%rax,%rax), %r12
	cmpq	%rbx, %r12
	cmovbeq	%rbx, %r12
	testq	%rax, %rax
	je	.LBB7_33
.LBB7_31:
	movq	8(%rsp), %rax
	movq	8(%rax), %rdi
	movq	%r12, %rsi
	callq	*realloc@GOTPCREL(%rip)
	movq	%rax, %rdi
	testq	%rax, %rax
	je	.LBB7_35
.LBB7_37:
	movq	8(%rsp), %rax
	movq	%rdi, 8(%rax)
	movq	%r12, (%rax)
	movq	%rax, %r12
	jmp	.LBB7_28
.LBB7_8:
	movq	%r13, %rax
	jmp	.LBB7_36
.LBB7_27:
	movq	8(%r12), %rdi
.LBB7_28:
	addq	16(%rsp), %r14
	addq	%r13, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbx, %rax
	movq	%rbx, 16(%r12)
.LBB7_36:
	addq	$56, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB7_33:
	.cfi_def_cfa_offset 112
	movq	%r12, %rdi
	callq	*malloc@GOTPCREL(%rip)
	movq	%rax, %rdi
	testq	%rax, %rax
	jne	.LBB7_37
.LBB7_35:
	movq	8(%rsp), %rax
	movq	16(%rax), %rax
	jmp	.LBB7_36
.LBB7_30:
	movq	$-1, %r12
	jmp	.LBB7_31
.Lfunc_end7:
	.size	c4_pack_layer_siblings_into_vec, .Lfunc_end7-c4_pack_layer_siblings_into_vec
	.cfi_endproc

	.section	.text.c4_poly_pack,"ax",@progbits
	.globl	c4_poly_pack
	.p2align	4
	.type	c4_poly_pack,@function
c4_poly_pack:
	.cfi_startproc
	xorl	%eax, %eax
	testq	%rdx, %rdx
	je	.LBB8_18
	testq	%rdi, %rdi
	je	.LBB8_18
	cmpq	$20728, %rsi
	jb	.LBB8_18
	cmpq	$334, %rcx
	jb	.LBB8_18
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$168, %rsp
	.cfi_def_cfa_offset 224
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movl	$1, %ebx
	subq	%rcx, %rbx
	leaq	72(%rdx), %r14
	xorl	%r15d, %r15d
	leaq	_ZN3lib13POLY_SEGMENTS17hcf133e4cec835b3cE(%rip), %r13
	xorl	%ebp, %ebp
.LBB8_5:
	movzwl	(%r15,%r13), %r8d
	addq	$2, %r15
	imulq	$56, %rbp, %rcx
	incq	%rbp
	leaq	(%rdx,%rcx), %rax
	movdqu	24(%rdx,%rcx), %xmm0
	movdqu	40(%rdx,%rcx), %xmm1
	movdqa	%xmm1, 112(%rsp)
	movdqa	%xmm0, 96(%rsp)
	addq	$32, %r8
	xorl	%ecx, %ecx
	xorl	%r9d, %r9d
	jmp	.LBB8_7
	.p2align	4
.LBB8_6:
	decq	%r9
	addq	$56, %rcx
	cmpq	%r9, %rbx
	je	.LBB8_16
.LBB8_7:
	cmpq	%r8, (%r14,%rcx)
	jne	.LBB8_6
	movq	-8(%r14,%rcx), %r10
	movdqu	(%r10), %xmm0
	movdqu	16(%r10), %xmm1
	pcmpeqb	112(%rsp), %xmm1
	pcmpeqb	96(%rsp), %xmm0
	pand	%xmm1, %xmm0
	pmovmskb	%xmm0, %r10d
	cmpl	$65535, %r10d
	jne	.LBB8_6
	cmpq	%r9, %rbx
	je	.LBB8_16
	testq	%r9, %r9
	je	.LBB8_12
	movq	32(%r14,%rcx), %r8
	movq	%r8, 80(%rsp)
	movups	-16(%r14,%rcx), %xmm0
	movups	(%r14,%rcx), %xmm1
	movups	16(%r14,%rcx), %xmm2
	movaps	%xmm2, 64(%rsp)
	movaps	%xmm1, 48(%rsp)
	movaps	%xmm0, 32(%rsp)
	imulq	$56, %rbp, %r12
	leaq	(%rdx,%r12), %r8
	addq	$112, %rax
	movq	%rdi, 24(%rsp)
	movq	%rax, %rdi
	movq	%rsi, 16(%rsp)
	movq	%r8, %rsi
	movq	%rdx, 8(%rsp)
	movq	%rcx, %rdx
	callq	*memmove@GOTPCREL(%rip)
	movq	8(%rsp), %rdx
	movq	16(%rsp), %rsi
	movq	24(%rsp), %rdi
	movdqa	32(%rsp), %xmm0
	movdqa	48(%rsp), %xmm1
	movaps	64(%rsp), %xmm2
	movdqu	%xmm0, (%rdx,%r12)
	movdqu	%xmm1, 16(%rdx,%r12)
	movups	%xmm2, 32(%rdx,%r12)
	movq	80(%rsp), %rax
	movq	%rax, 48(%rdx,%r12)
.LBB8_12:
	incq	%rbx
	addq	$56, %r14
	cmpq	$666, %r15
	jne	.LBB8_5
	cmpq	$2144, 18664(%rdx)
	jne	.LBB8_16
	movq	%rsi, %r15
	movq	%rdi, %r14
	leaq	17472(%rdi), %rbx
	movl	$1056, %esi
	movq	%rdx, %r12
	addq	18656(%rdx), %rsi
	movl	$144, %edx
	movq	%rbx, %rdi
	callq	*bcmp@GOTPCREL(%rip)
	testl	%eax, %eax
	je	.LBB8_20
.LBB8_16:
	xorl	%eax, %eax
.LBB8_17:
	addq	$168, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
.LBB8_18:
	retq
.LBB8_20:
	.cfi_def_cfa_offset 224
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movups	18672(%r12), %xmm0
	movups	18688(%r12), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	leaq	-112(%r15), %rax
	movups	-16(%r14,%r15), %xmm0
	movups	%xmm0, 17600(%r14)
	movups	-32(%r14,%r15), %xmm0
	movups	%xmm0, 17584(%r14)
	movups	-48(%r14,%r15), %xmm0
	movups	%xmm0, 17568(%r14)
	movdqu	-112(%r14,%r15), %xmm0
	movdqu	-96(%r14,%r15), %xmm1
	movups	-80(%r14,%r15), %xmm2
	movups	-64(%r14,%r15), %xmm3
	movups	%xmm3, 17552(%r14)
	movups	%xmm2, 17536(%r14)
	movdqu	%xmm1, 17520(%r14)
	movdqu	%xmm0, 17504(%r14)
	jmp	.LBB8_17
.Lfunc_end8:
	.size	c4_poly_pack, .Lfunc_end8-c4_poly_pack
	.cfi_endproc

	.section	.text.c4_select_ticket,"ax",@progbits
	.globl	c4_select_ticket
	.p2align	4
	.type	c4_select_ticket,@function
c4_select_ticket:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$3480, %rsp
	.cfi_def_cfa_offset 3536
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, 208(%rsp)
	testq	%rsi, %rsi
	jne	.LBB9_2
	movq	$0, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
	movq	$0, _ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0(%rip)
.LBB9_2:
	cmpq	$2, %r14
	movl	$2, %ebp
	cmovbq	%r14, %rbp
	movq	24(%rcx), %r12
	movl	%ebp, %eax
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.5(%rip), %rdx
	movl	(%rdx,%rax,4), %r13d
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 96(%rsp)
	movaps	%xmm0, 112(%rsp)
	movaps	%xmm0, 704(%rsp)
	movaps	%xmm0, 720(%rsp)
	movaps	%xmm0, 736(%rsp)
	leaq	704(%rsp), %rdi
	movq	%rbx, %rsi
	movq	%rcx, 184(%rsp)
	movq	%rcx, %rdx
	movq	%r8, 16(%rsp)
	movq	%r8, %rcx
	xorl	%r8d, %r8d
	movq	%r9, 24(%rsp)
	callq	*c4_next_pow_nonce_from_t@GOTPCREL(%rip)
	movq	%rbx, %rdx
	movq	736(%rsp), %rax
	incq	%rax
	movq	$-1, %rbx
	cmoveq	%rbx, %rax
	movq	%rax, %r15
	lock		xaddq	%r15, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
	movq	%rax, 8(%rsp)
	addq	%rax, %r15
	cmovbq	%rbx, %r15
	movaps	704(%rsp), %xmm0
	movaps	720(%rsp), %xmm1
	movaps	%xmm1, 272(%rsp)
	movaps	%xmm0, 256(%rsp)
	leaq	816(%rsp), %rdi
	leaq	256(%rsp), %r8
	movq	%rbp, %rsi
	movq	%rdx, 32(%rsp)
	movq	%r12, 232(%rsp)
	movq	%r12, %rcx
	callq	_ZN3lib16eval_ticket_bits17h8a01654d2730dca4E
	movups	816(%rsp), %xmm0
	movups	832(%rsp), %xmm1
	movaps	%xmm0, 672(%rsp)
	movaps	%xmm1, 688(%rsp)
	movq	848(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	856(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	864(%rsp), %rdx
	movq	872(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	736(%rsp), %rdi
	movq	_ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0(%rip), %rsi
	cmpq	$68681729, %r15
	jb	.LBB9_4
	leaq	7(%rsi), %r8
	movq	8(%rsp), %r12
	jmp	.LBB9_114
.LBB9_4:
	movq	%r15, %r8
	movq	%rdx, 80(%rsp)
	movq	%rdi, 40(%rsp)
	incq	%rdi
	cmoveq	%rbx, %rdi
	movq	%rdi, 192(%rsp)
	cmpq	$1, %r14
	leaq	_ZN3lib6B1_MIN17h34e84ef5e2a63c06E(%rip), %rax
	leaq	_ZN3lib6B2_MIN17h4929056884159279E(%rip), %rcx
	cmoveq	%rax, %rcx
	movq	%r14, 224(%rsp)
	testq	%r14, %r14
	leaq	_ZN3lib6B0_MIN17hea47954ccd09e473E(%rip), %rax
	cmovneq	%rcx, %rax
	movq	%rax, 216(%rsp)
	andl	$63, %r13d
	movq	%rsi, 160(%rsp)
	leaq	7(%rsi), %rax
	movq	%rax, 72(%rsp)
	leaq	816(%rsp), %r15
	movq	%r13, %rsi
	movq	%r13, 64(%rsp)
	movq	8(%rsp), %r12
	movq	24(%rsp), %r13
	movq	16(%rsp), %rdx
	jmp	.LBB9_6
	.p2align	4
.LBB9_5:
	movq	8(%rsp), %r12
	movq	24(%rsp), %r13
	movq	16(%rsp), %rdx
	movq	64(%rsp), %rsi
	movq	56(%rsp), %rcx
	movq	176(%rsp), %r8
	cmpq	$68157440, %rcx
	ja	.LBB9_113
.LBB9_6:
	movq	192(%rsp), %r14
	movl	$69206016, %eax
	subl	%r8d, %eax
	shrl	$19, %eax
	movq	216(%rsp), %rcx
	movl	(%rcx,%rax,4), %eax
	cmpq	%rax, 48(%rsp)
	jb	.LBB9_113
	movq	%r14, %rcx
	addq	$524288, %rcx
	movq	$-1, %rax
	cmovbq	%rax, %rcx
	movq	%rcx, 192(%rsp)
	movq	%rcx, %rax
	movl	%esi, %ecx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB9_113
	movq	%r12, 8(%rsp)
	movq	%r8, 56(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	leaq	536(%rsp), %rax
	movups	%xmm1, 24(%rax)
	movups	%xmm0, 8(%rax)
	movq	$0, 256(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -256(%rax)
	movups	%xmm0, -272(%rax)
	movq	$0, 296(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -216(%rax)
	movups	%xmm0, -232(%rax)
	movq	$0, 336(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -176(%rax)
	movups	%xmm0, -192(%rax)
	movq	$0, 376(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -136(%rax)
	movups	%xmm0, -152(%rax)
	movq	$0, 416(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -96(%rax)
	movups	%xmm0, -112(%rax)
	movq	$0, 456(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -56(%rax)
	movups	%xmm0, -72(%rax)
	movq	$0, 496(%rsp)
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, -16(%rax)
	movups	%xmm0, -32(%rax)
	movq	$0, 536(%rsp)
	movq	184(%rsp), %rax
	movq	184(%rax), %rax
	movq	$-1, 128(%rsp)
	xorps	%xmm0, %xmm0
	leaq	136(%rsp), %rcx
	movups	%xmm0, (%rcx)
	movq	%r13, (%rsp)
	movl	$32, %ecx
	movl	$524288, %r9d
	leaq	128(%rsp), %rdi
	movq	32(%rsp), %rbx
	movq	%rbx, %rsi
	movq	%r14, %r8
	callq	*%rax
	movq	128(%rsp), %rax
	cmpq	$-1, %rax
	je	.LBB9_46
	movq	136(%rsp), %rdi
	movq	144(%rsp), %rcx
	testq	%rcx, %rcx
	je	.LBB9_51
	leaq	8(%rdi), %rdx
	xorl	%r13d, %r13d
	leaq	536(%rsp), %r15
	leaq	496(%rsp), %r12
	jmp	.LBB9_14
	.p2align	4
.LBB9_39:
	movq	%rsi, (%r8)
	movups	(%rdx), %xmm0
	movups	16(%rdx), %xmm1
	movups	%xmm0, 8(%r8)
	movups	%xmm1, 24(%r8)
.LBB9_13:
	addq	$40, %rdx
	decq	%rcx
	je	.LBB9_52
.LBB9_14:
	movq	-8(%rdx), %rsi
	cmpq	$7, %r13
	ja	.LBB9_30
	testq	%r13, %r13
	je	.LBB9_11
	leaq	-1(%r13), %rbx
	leaq	(%rbx,%rbx,4), %r10
	movq	%r13, %r9
	cmpq	%rsi, 256(%rsp,%r10,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r10,8), %r9
	addq	$256, %r9
	leaq	(%r13,%r13,4), %r8
	movq	32(%r9), %r11
	movq	%r11, 288(%rsp,%r8,8)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 272(%rsp,%r8,8)
	movups	%xmm0, 256(%rsp,%r8,8)
	testq	%rbx, %rbx
	je	.LBB9_11
	leaq	-2(%r13), %r14
	leaq	(%r14,%r14,4), %r11
	movq	%rbx, %r9
	cmpq	%rsi, 256(%rsp,%r11,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r11,8), %r9
	addq	$256, %r9
	movq	32(%r9), %rbx
	movq	%rbx, 288(%rsp,%r10,8)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 272(%rsp,%r10,8)
	movups	%xmm0, 256(%rsp,%r10,8)
	testq	%r14, %r14
	je	.LBB9_11
	leaq	-3(%r13), %rbx
	leaq	(%rbx,%rbx,4), %r10
	movq	%r14, %r9
	cmpq	%rsi, 256(%rsp,%r10,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r10,8), %r9
	addq	$256, %r9
	movq	32(%r9), %r14
	movq	%r14, 288(%rsp,%r11,8)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 272(%rsp,%r11,8)
	movups	%xmm0, 256(%rsp,%r11,8)
	testq	%rbx, %rbx
	je	.LBB9_11
	leaq	-4(%r13), %r14
	leaq	(%r14,%r14,4), %r11
	movq	%rbx, %r9
	cmpq	%rsi, 256(%rsp,%r11,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r11,8), %r9
	addq	$256, %r9
	movq	32(%r9), %rbx
	movq	%rbx, 288(%rsp,%r10,8)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 272(%rsp,%r10,8)
	movups	%xmm0, 256(%rsp,%r10,8)
	testq	%r14, %r14
	je	.LBB9_11
	leaq	-5(%r13), %rbx
	leaq	(%rbx,%rbx,4), %r10
	movq	%r14, %r9
	cmpq	%rsi, 256(%rsp,%r10,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r10,8), %r9
	addq	$256, %r9
	movq	32(%r9), %r14
	movq	%r14, 288(%rsp,%r11,8)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 272(%rsp,%r11,8)
	movups	%xmm0, 256(%rsp,%r11,8)
	testq	%rbx, %rbx
	je	.LBB9_11
	leaq	-6(%r13), %r14
	leaq	(%r14,%r14,4), %r11
	movq	%rbx, %r9
	cmpq	%rsi, 256(%rsp,%r11,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r11,8), %r9
	addq	$256, %r9
	movq	32(%r9), %rbx
	movq	%rbx, 288(%rsp,%r10,8)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 272(%rsp,%r10,8)
	movups	%xmm0, 256(%rsp,%r10,8)
	testq	%r14, %r14
	je	.LBB9_11
	movq	%r14, %r9
	cmpq	%rsi, -24(%rsp,%r8,8)
	jbe	.LBB9_12
	leaq	(%rsp,%r8,8), %r8
	addq	$-24, %r8
	movq	32(%r8), %r9
	movq	%r9, 288(%rsp,%r11,8)
	movups	(%r8), %xmm0
	movups	16(%r8), %xmm1
	movups	%xmm1, 272(%rsp,%r11,8)
	movups	%xmm0, 256(%rsp,%r11,8)
	.p2align	4
.LBB9_11:
	xorl	%r9d, %r9d
.LBB9_12:
	leaq	(%r9,%r9,4), %r8
	movq	%rsi, 256(%rsp,%r8,8)
	movups	(%rdx), %xmm0
	movups	16(%rdx), %xmm1
	movups	%xmm0, 264(%rsp,%r8,8)
	movups	%xmm1, 280(%rsp,%r8,8)
	incq	%r13
	jmp	.LBB9_13
	.p2align	4
.LBB9_30:
	cmpq	536(%rsp), %rsi
	jae	.LBB9_13
	movq	%r15, %r8
	cmpq	%rsi, 496(%rsp)
	jbe	.LBB9_39
	movq	32(%r12), %r8
	movq	%r8, 32(%r15)
	movups	(%r12), %xmm0
	movups	16(%r12), %xmm1
	movups	%xmm1, 16(%r15)
	movups	%xmm0, (%r15)
	movq	%r12, %r8
	cmpq	%rsi, 456(%rsp)
	jbe	.LBB9_39
	leaq	456(%rsp), %r9
	movq	32(%r9), %r8
	movq	%r8, 32(%r12)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 16(%r12)
	movups	%xmm0, (%r12)
	movq	%r9, %r8
	cmpq	%rsi, 416(%rsp)
	jbe	.LBB9_39
	leaq	416(%rsp), %r10
	movq	32(%r10), %r8
	movq	%r8, 32(%r9)
	movups	(%r10), %xmm0
	movups	16(%r10), %xmm1
	movups	%xmm1, 16(%r9)
	movups	%xmm0, (%r9)
	movq	%r10, %r8
	cmpq	%rsi, 376(%rsp)
	jbe	.LBB9_39
	leaq	376(%rsp), %r9
	movq	32(%r9), %r8
	movq	%r8, 32(%r10)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 16(%r10)
	movups	%xmm0, (%r10)
	movq	%r9, %r8
	cmpq	%rsi, 336(%rsp)
	jbe	.LBB9_39
	leaq	336(%rsp), %r10
	movq	32(%r10), %r8
	movq	%r8, 32(%r9)
	movups	(%r10), %xmm0
	movups	16(%r10), %xmm1
	movups	%xmm1, 16(%r9)
	movups	%xmm0, (%r9)
	movq	%r10, %r8
	cmpq	%rsi, 296(%rsp)
	jbe	.LBB9_39
	leaq	296(%rsp), %r9
	movq	32(%r9), %r8
	movq	%r8, 32(%r10)
	movups	(%r9), %xmm0
	movups	16(%r9), %xmm1
	movups	%xmm1, 16(%r10)
	movups	%xmm0, (%r10)
	movq	%r9, %r8
	cmpq	%rsi, 256(%rsp)
	jbe	.LBB9_39
	movq	288(%rsp), %r8
	movq	%r8, 32(%r9)
	movups	256(%rsp), %xmm0
	movups	272(%rsp), %xmm1
	movups	%xmm1, 16(%r9)
	movups	%xmm0, (%r9)
	leaq	256(%rsp), %r8
	jmp	.LBB9_39
	.p2align	4
.LBB9_46:
	testq	%rbx, %rbx
	movq	56(%rsp), %rcx
	movq	8(%rsp), %r12
	je	.LBB9_108
	movq	184(%rsp), %rax
	movq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %rdx
	cmpq	%rdx, 104(%rax)
	jne	.LBB9_108
	movq	32(%rsp), %rax
	movq	(%rax), %rbx
	testq	%rbx, %rbx
	je	.LBB9_108
	addq	$16, %rbx
	movl	$2560, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%rbx, 3408(%rsp)
	movq	16(%rsp), %rax
	movups	(%rax), %xmm0
	movups	16(%rax), %xmm1
	leaq	3376(%rsp), %rax
	movups	%xmm0, (%rax)
	movups	%xmm1, 16(%rax)
	movq	%r14, 3416(%rsp)
	movq	$32, 3424(%rsp)
	movq	24(%rsp), %rcx
	movq	%rcx, 3432(%rsp)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 80(%rax)
	movups	%xmm0, 64(%rax)
	movaps	%xmm0, 656(%rsp)
	movaps	%xmm0, 640(%rsp)
	movaps	%xmm0, 624(%rsp)
	movaps	%xmm0, 608(%rsp)
	movaps	%xmm0, 592(%rsp)
	movaps	%xmm0, 576(%rsp)
	leaq	576(%rsp), %rdi
	xorl	%esi, %esi
	leaq	_ZN3lib19window_worker_entry17h85ebbd7571d98112E(%rip), %r14
	movq	%r14, %rdx
	movq	%r15, %rcx
	movq	pthread_create@GOTPCREL(%rip), %r12
	callq	*%r12
	testl	%eax, %eax
	je	.LBB9_92
	movq	$1, 3448(%rsp)
	jmp	.LBB9_106
	.p2align	4
.LBB9_51:
	xorl	%r13d, %r13d
.LBB9_52:
	testq	%rax, %rax
	leaq	816(%rsp), %r15
	je	.LBB9_55
	testq	%rdi, %rdi
	movq	8(%rsp), %r12
	je	.LBB9_56
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB9_56
.LBB9_55:
	movq	8(%rsp), %r12
.LBB9_56:
	addq	$524288, %r12
	movq	$-1, %rax
	cmovbq	%rax, %r12
	movq	56(%rsp), %rcx
	leaq	524288(%rcx), %r8
	movq	%r8, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
	testq	%r13, %r13
	je	.LBB9_109
	movq	%r8, 176(%rsp)
	movq	%r12, 8(%rsp)
	xorl	%ebx, %ebx
	movq	32(%rsp), %rsi
	jmp	.LBB9_61
	.p2align	4
.LBB9_58:
	movaps	752(%rsp), %xmm0
	movaps	768(%rsp), %xmm1
	movaps	%xmm1, 688(%rsp)
	movaps	%xmm0, 672(%rsp)
	movq	200(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	%r14, 88(%rsp)
	movq	240(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	%r15, 48(%rsp)
	movq	32(%rsp), %rsi
.LBB9_59:
	leaq	816(%rsp), %r15
.LBB9_60:
	movq	%r12, 40(%rsp)
	incq	%rbx
	cmpq	%r13, %rbx
	je	.LBB9_5
.LBB9_61:
	leaq	(%rbx,%rbx,4), %rax
	movq	256(%rsp,%rax,8), %r12
	movups	280(%rsp,%rax,8), %xmm0
	movaps	%xmm0, 800(%rsp)
	movups	264(%rsp,%rax,8), %xmm0
	movaps	%xmm0, 784(%rsp)
	movq	%r12, %rax
	movq	64(%rsp), %rcx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB9_5
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 848(%rsp)
	movaps	%xmm0, 832(%rsp)
	movaps	%xmm0, 816(%rsp)
	movq	$0, 864(%rsp)
	movq	%r15, %rdi
	movq	232(%rsp), %rdx
	movq	%rbp, %rcx
	leaq	784(%rsp), %r8
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	816(%rsp), %rax
	movq	%rax, 200(%rsp)
	movq	824(%rsp), %r14
	movq	832(%rsp), %rcx
	leaq	3376(%rsp), %rax
	movups	-2536(%rax), %xmm0
	movups	-2520(%rax), %xmm1
	movaps	%xmm0, 576(%rsp)
	movaps	%xmm1, 592(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 128(%rsp)
	movq	$0, 144(%rsp)
	leaq	128(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%r14, %rdx
	movq	%rcx, 240(%rsp)
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	144(%rsp), %rax
	testq	%rax, %rax
	je	.LBB9_73
	movq	136(%rsp), %rcx
	shlq	$3, %rax
	testq	%rbp, %rbp
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %r9
	je	.LBB9_86
	xorl	%edx, %edx
	xorl	%r15d, %r15d
	cmpq	$1, %rbp
	je	.LBB9_66
	jmp	.LBB9_70
	.p2align	4
.LBB9_65:
	addq	%rsi, %r15
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB9_74
.LBB9_66:
	movq	(%rcx,%rdx), %rdi
	movl	$256, %esi
	cmpq	$2, %rdi
	jb	.LBB9_65
	bsrq	%rdi, %rsi
	movq	(%r9,%rbp,8), %r8
	subq	%rsi, %r8
	movl	$0, %edi
	cmovaeq	%r8, %rdi
	movl	$248, %esi
	cmpq	$12, %rdi
	ja	.LBB9_65
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rsi
	movzbl	(%rdi,%rsi), %esi
	addq	$225, %rsi
	jmp	.LBB9_65
	.p2align	4
.LBB9_69:
	addq	%rsi, %r15
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB9_74
.LBB9_70:
	movq	(%rcx,%rdx), %rdi
	movl	$256, %esi
	cmpq	$2, %rdi
	jb	.LBB9_69
	bsrq	%rdi, %rsi
	movq	(%r9,%rbp,8), %r8
	subq	%rsi, %r8
	movl	$0, %edi
	cmovaeq	%r8, %rdi
	movl	$248, %esi
	cmpq	$9, %rdi
	ja	.LBB9_69
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rsi
	movzbl	(%rdi,%rsi), %esi
	addq	$225, %rsi
	jmp	.LBB9_69
	.p2align	4
.LBB9_73:
	xorl	%r15d, %r15d
.LBB9_74:
	cmpq	$0, 128(%rsp)
	je	.LBB9_76
	movq	136(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB9_76:
	movaps	576(%rsp), %xmm0
	movaps	592(%rsp), %xmm1
	movaps	%xmm1, 768(%rsp)
	movaps	%xmm0, 752(%rsp)
	cmpq	$2, 224(%rsp)
	jb	.LBB9_79
	movq	72(%rsp), %rdx
	leaq	(%rdx,%r15), %rax
	shrq	$3, %rax
	movq	48(%rsp), %rcx
	addq	%rdx, %rcx
	shrq	$3, %rcx
	cmpq	%rcx, %rax
	jb	.LBB9_80
	jne	.LBB9_83
.LBB9_79:
	cmpq	48(%rsp), %r15
	jae	.LBB9_83
.LBB9_80:
	cmpq	$0, 168(%rsp)
	je	.LBB9_58
	cmpq	$0, 88(%rsp)
	je	.LBB9_58
	movq	88(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB9_58
	.p2align	4
.LBB9_83:
	cmpq	$0, 200(%rsp)
	je	.LBB9_91
	testq	%r14, %r14
	movq	32(%rsp), %rsi
	movq	40(%rsp), %r12
	leaq	816(%rsp), %r15
	je	.LBB9_60
	movq	%r14, %rdi
	movq	%rsi, %r14
	callq	*free@GOTPCREL(%rip)
	movq	%r14, %rsi
	jmp	.LBB9_60
	.p2align	4
.LBB9_86:
	xorl	%edx, %edx
	movq	%rbp, %r15
	jmp	.LBB9_88
	.p2align	4
.LBB9_87:
	addq	%rsi, %r15
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB9_74
.LBB9_88:
	movq	(%rcx,%rdx), %rdi
	movl	$256, %esi
	cmpq	$2, %rdi
	jb	.LBB9_87
	bsrq	%rdi, %rsi
	movq	(%r9,%rbp,8), %r8
	subq	%rsi, %r8
	movl	$0, %edi
	cmovaeq	%r8, %rdi
	movl	$248, %esi
	cmpq	$15, %rdi
	ja	.LBB9_87
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rsi
	movzbl	(%rdi,%rsi), %esi
	addq	$225, %rsi
	jmp	.LBB9_87
.LBB9_91:
	movq	32(%rsp), %rsi
	movq	40(%rsp), %r12
	jmp	.LBB9_59
.LBB9_92:
	leaq	584(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$1, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	592(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$2, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	600(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$3, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	608(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$4, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	616(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$5, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	624(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$6, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	632(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$7, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	640(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$8, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	648(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$9, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	656(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$10, %ebx
	testl	%eax, %eax
	jne	.LBB9_103
	leaq	664(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%r12
	movl	$11, %ebx
	testl	%eax, %eax
	je	.LBB9_112
.LBB9_103:
	movq	$1, 3448(%rsp)
.LBB9_104:
	xorl	%r14d, %r14d
	movq	pthread_join@GOTPCREL(%rip), %r12
	.p2align	4
.LBB9_105:
	movq	$0, 248(%rsp)
	movq	576(%rsp,%r14,8), %rdi
	leaq	248(%rsp), %rsi
	callq	*%r12
	incq	%r14
	cmpq	%r14, %rbx
	jne	.LBB9_105
.LBB9_106:
	movq	3448(%rsp), %rax
	testq	%rax, %rax
	je	.LBB9_110
	movq	56(%rsp), %rcx
	movq	8(%rsp), %r12
	.p2align	4
.LBB9_108:
	addq	$524288, %r12
	movq	$-1, %rax
	cmovbq	%rax, %r12
	leaq	524288(%rcx), %r8
	movq	%r8, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
.LBB9_109:
	movq	24(%rsp), %r13
	movq	16(%rsp), %rdx
	movq	64(%rsp), %rsi
	cmpq	$68157440, %rcx
	jbe	.LBB9_6
	jmp	.LBB9_113
.LBB9_110:
	movq	3464(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r13d
	cmovbq	%rax, %r13
	testq	%rax, %rax
	movq	8(%rsp), %r12
	je	.LBB9_56
	leaq	(,%r13,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	256(%rsp), %rdi
	movq	%r15, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	jmp	.LBB9_56
.LBB9_112:
	movl	$12, %ebx
	jmp	.LBB9_104
.LBB9_113:
	movq	80(%rsp), %rdx
	movq	160(%rsp), %rsi
	movq	40(%rsp), %rdi
	movq	72(%rsp), %r8
.LBB9_114:
	addq	48(%rsp), %rsi
	movq	$-1, %rax
	cmovaeq	%rsi, %rax
	movq	%rax, _ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0(%rip)
	shrq	$3, %r8
	addq	$7, %rax
	shrq	$3, %rax
	xorl	%ecx, %ecx
	subq	%r8, %rax
	cmovaeq	%rax, %rcx
	movaps	672(%rsp), %xmm0
	movaps	688(%rsp), %xmm1
	movq	208(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rdi, 32(%rax)
	movq	%r12, 40(%rax)
	movq	%rcx, 48(%rax)
	movq	168(%rsp), %rcx
	movq	%rcx, 56(%rax)
	movq	88(%rsp), %rcx
	movq	%rcx, 64(%rax)
	movq	%rdx, 72(%rax)
	addq	$3480, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end9:
	.size	c4_select_ticket, .Lfunc_end9-c4_select_ticket
	.cfi_endproc

	.section	.text.c4_service_pow_parallel,"ax",@progbits
	.globl	c4_service_pow_parallel
	.p2align	4
	.type	c4_service_pow_parallel,@function
c4_service_pow_parallel:
	.cfi_startproc
	xorl	%eax, %eax
	testq	%r8, %r8
	je	.LBB10_10
	testq	%r9, %r9
	je	.LBB10_10
	movq	104(%r9), %r9
	cmpq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %r9
	jne	.LBB10_10
	movq	(%r8), %r8
	testq	%r8, %r8
	je	.LBB10_10
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$248, %rsp
	.cfi_def_cfa_offset 304
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %r14
	addq	$16, %r8
	movups	(%rsi), %xmm0
	movups	16(%rsi), %xmm1
	movaps	%xmm1, 32(%rsp)
	movaps	%xmm0, 16(%rsp)
	movabsq	$8796093022208, %rax
	cmpq	%rax, %rcx
	movl	$4096, %eax
	movl	$16384, %esi
	cmovaq	%rax, %rsi
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 48(%rsp)
	movaps	%xmm0, 64(%rsp)
	movq	%r8, 80(%rsp)
	movq	%rdx, %r15
	movq	%rdx, 88(%rsp)
	movq	%rcx, 96(%rsp)
	movq	%rsi, 104(%rsp)
	movq	$0, 112(%rsp)
	movq	$-1, 120(%rsp)
	movaps	%xmm0, 128(%rsp)
	movaps	%xmm0, 224(%rsp)
	movaps	%xmm0, 208(%rsp)
	movaps	%xmm0, 192(%rsp)
	movaps	%xmm0, 176(%rsp)
	movaps	%xmm0, 160(%rsp)
	movaps	%xmm0, 144(%rsp)
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	144(%rsp), %rdi
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	testl	%eax, %eax
	je	.LBB10_14
	movq	$1, 128(%rsp)
	jmp	.LBB10_6
.LBB10_14:
	leaq	152(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$1, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	160(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$2, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	168(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$3, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	176(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$4, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	184(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$5, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	192(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$6, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	200(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$7, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	208(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$8, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	216(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$9, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	224(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$10, %r12d
	testl	%eax, %eax
	jne	.LBB10_11
	leaq	232(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$11, %r12d
	testl	%eax, %eax
	je	.LBB10_25
.LBB10_11:
	movq	$1, 128(%rsp)
.LBB10_12:
	xorl	%r13d, %r13d
	leaq	8(%rsp), %rbx
	movq	pthread_join@GOTPCREL(%rip), %rbp
	.p2align	4
.LBB10_13:
	movq	$0, 8(%rsp)
	movq	144(%rsp,%r13,8), %rdi
	movq	%rbx, %rsi
	callq	*%rbp
	incq	%r13
	cmpq	%r13, %r12
	jne	.LBB10_13
.LBB10_6:
	movq	120(%rsp), %rcx
	movq	128(%rsp), %rdx
	xorl	%eax, %eax
	cmpq	$-1, %rcx
	je	.LBB10_9
	testq	%rdx, %rdx
	jne	.LBB10_9
	leaq	48(%rsp), %rax
	xorl	%edx, %edx
	movq	%rcx, %rsi
	subq	%r15, %rsi
	cmovaeq	%rsi, %rdx
	incq	%rdx
	movups	(%rax), %xmm0
	movups	16(%rax), %xmm1
	movups	%xmm1, 16(%r14)
	movups	%xmm0, (%r14)
	movq	%rcx, 32(%r14)
	movq	%rdx, 40(%r14)
	movl	$1, %eax
.LBB10_9:
	addq	$248, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
.LBB10_10:
	retq
.LBB10_25:
	.cfi_def_cfa_offset 304
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movl	$12, %r12d
	jmp	.LBB10_12
.Lfunc_end10:
	.size	c4_service_pow_parallel, .Lfunc_end10-c4_service_pow_parallel
	.cfi_endproc

	.section	.text.c4_sib_copy_packed,"ax",@progbits
	.globl	c4_sib_copy_packed
	.p2align	4
	.type	c4_sib_copy_packed,@function
c4_sib_copy_packed:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %r14
	movq	%rdi, %rbx
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.6(%rip), %rdi
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.7(%rip), %rsi
	callq	*fopen@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB11_2
	leaq	-20728(%rbx), %rdi
	movl	$1, %esi
	movl	$20728, %edx
	movq	%rax, %rcx
	movq	%rax, %r15
	callq	*fwrite@GOTPCREL(%rip)
	movq	%r15, %rdi
	callq	*fclose@GOTPCREL(%rip)
.LBB11_2:
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32768(%rip), %rdx
	addq	$7, %rdx
	shrq	$3, %rdx
	cmpq	%rdx, %r14
	cmovbq	%r14, %rdx
	testq	%rbx, %rbx
	je	.LBB11_4
	testq	%rdx, %rdx
	je	.LBB11_4
	leaq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E(%rip), %rsi
	movq	%rbx, %rdi
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	jmpq	*memcpy@GOTPCREL(%rip)
.LBB11_4:
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end11:
	.size	c4_sib_copy_packed, .Lfunc_end11-c4_sib_copy_packed
	.cfi_endproc

	.section	.text.c4_sib_unpack_init,"ax",@progbits
	.globl	c4_sib_unpack_init
	.p2align	4
	.type	c4_sib_unpack_init,@function
c4_sib_unpack_init:
	.cfi_startproc
	movq	%rdi, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32776(%rip)
	movq	%rsi, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32784(%rip)
	movq	$0, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32792(%rip)
	retq
.Lfunc_end12:
	.size	c4_sib_unpack_init, .Lfunc_end12-c4_sib_unpack_init
	.cfi_endproc

	.section	.text.c4_sib_unpack_next,"ax",@progbits
	.globl	c4_sib_unpack_next
	.p2align	4
	.type	c4_sib_unpack_next,@function
c4_sib_unpack_next:
	.cfi_startproc
	xorl	%eax, %eax
	cmpq	$0, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32776(%rip)
	je	.LBB13_22
	movl	$256, %r8d
	cmpq	$2, %rsi
	jb	.LBB13_11
	cmpq	$2, %rdi
	movl	$2, %r8d
	cmovbq	%rdi, %r8
	bsrq	%rsi, %rdi
	movl	%r8d, %esi
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.0(%rip), %r9
	movq	(%r9,%rsi,8), %r9
	xorl	%esi, %esi
	subq	%rdi, %r9
	cmovaeq	%r9, %rsi
	testq	%r8, %r8
	je	.LBB13_6
	cmpq	$1, %r8
	jne	.LBB13_4
	movl	$248, %r8d
	cmpq	$12, %rsi
	ja	.LBB13_11
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.2(%rip), %rdi
	jmp	.LBB13_10
.LBB13_6:
	movl	$248, %r8d
	cmpq	$16, %rsi
	jae	.LBB13_11
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.1(%rip), %rdi
	jmp	.LBB13_10
.LBB13_4:
	movl	$248, %r8d
	cmpq	$10, %rsi
	jae	.LBB13_11
	leaq	.Lanon.68ca31a60b8cd626befa707ff8f41335.3(%rip), %rdi
.LBB13_10:
	movzbl	(%rdi,%rsi), %esi
	leaq	225(%rsi), %rdi
	leal	(,%rsi,8), %r8d
	cmpl	$23, %esi
	cmovbq	%rdi, %r8
.LBB13_11:
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32792(%rip), %rdi
	addq	%r8, %rdi
	movq	$-1, %rsi
	cmovaeq	%rdi, %rsi
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32784(%rip), %rdi
	movq	%rdi, %r9
	shrq	$61, %r9
	jne	.LBB13_13
	shlq	$3, %rdi
	cmpq	%rdi, %rsi
	jbe	.LBB13_13
.LBB13_22:
	retq
.LBB13_13:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r9
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32776(%rip), %r11
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32792(%rip), %r10
	xorl	%ebx, %ebx
	.p2align	4
.LBB13_14:
	movl	$8, %r15d
	xorl	%r14d, %r14d
	xorl	%eax, %eax
	.p2align	4
.LBB13_15:
	movq	%r10, %r12
	shrq	$3, %r12
	movl	%r10d, %esi
	andl	$7, %esi
	movl	$8, %edi
	subq	%rsi, %rdi
	cmpq	%rdi, %r15
	cmovbq	%r15, %rdi
	movl	$-1, %ebp
	movl	%edi, %ecx
	shll	%cl, %ebp
	notl	%ebp
	movzbl	(%r11,%r12), %r12d
	movl	%esi, %ecx
	shrl	%cl, %r12d
	andl	%ebp, %r12d
	movl	%eax, %ecx
	shlq	%cl, %r12
	orq	%r12, %r14
	addq	%rdi, %r10
	addq	%rdi, %rax
	subq	%rdi, %r15
	jne	.LBB13_15
	movb	%r14b, (%rdx,%rbx)
	incq	%rbx
	cmpq	$24, %rbx
	jne	.LBB13_14
	movq	%r10, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32792(%rip)
	movq	%r8, %rbx
	addq	$-192, %rbx
	je	.LBB13_18
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32776(%rip), %r14
	xorl	%r11d, %r11d
	xorl	%eax, %eax
	.p2align	4
.LBB13_20:
	movq	%r10, %r15
	shrq	$3, %r15
	movl	%r10d, %esi
	andl	$7, %esi
	movl	$8, %edi
	subq	%rsi, %rdi
	cmpq	%rdi, %rbx
	cmovbq	%rbx, %rdi
	movl	$-1, %ebp
	movl	%edi, %ecx
	shll	%cl, %ebp
	notl	%ebp
	movzbl	(%r14,%r15), %r15d
	movl	%esi, %ecx
	shrl	%cl, %r15d
	andl	%ebp, %r15d
	movl	%eax, %ecx
	shlq	%cl, %r15
	orq	%r15, %r11
	addq	%rdi, %r10
	addq	%rdi, %rax
	subq	%rdi, %rbx
	jne	.LBB13_20
	jmp	.LBB13_21
.LBB13_18:
	xorl	%r11d, %r11d
.LBB13_21:
	negb	%r8b
	movl	%r8d, %ecx
	shlq	%cl, %r11
	movq	%r10, _ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32792(%rip)
	movq	%r11, 24(%rdx)
	addq	$7, %r10
	shrq	$3, %r10
	movq	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E+32784(%rip), %rax
	xorl	%ecx, %ecx
	subq	%r10, %rax
	cmovaeq	%rax, %rcx
	movq	%rcx, (%r9)
	movl	$1, %eax
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
	retq
.Lfunc_end13:
	.size	c4_sib_unpack_next, .Lfunc_end13-c4_sib_unpack_next
	.cfi_endproc

	.section	.text.c4_trim_pair64,"ax",@progbits
	.globl	c4_trim_pair64
	.p2align	4
	.type	c4_trim_pair64,@function
c4_trim_pair64:
	.cfi_startproc
	leaq	(,%rsi,8), %rax
	cmpq	$33, %rsi
	cmovaeq	%rsi, %rax
	cmpq	$255, %rax
	ja	.LBB14_2
	movl	%eax, %ecx
	negb	%cl
	movq	$-1, %rdx
	shlq	%cl, %rdx
	xorl	%ecx, %ecx
	cmpq	$193, %rax
	cmovaeq	%rdx, %rcx
	andq	%rcx, 24(%rdi)
	andq	%rcx, 56(%rdi)
.LBB14_2:
	retq
.Lfunc_end14:
	.size	c4_trim_pair64, .Lfunc_end14-c4_trim_pair64
	.cfi_endproc

	.type	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E,@object
	.section	.bss._ZN3lib10SIB_PACKER17h213bdb0bb2e55412E,"aw",@nobits
	.p2align	3, 0x0
_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E:
	.zero	32800
	.size	_ZN3lib10SIB_PACKER17h213bdb0bb2e55412E, 32800

	.type	_ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0,@object
	.section	.bss._ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0,"aw",@nobits
	.p2align	3, 0x0
_ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0:
	.quad	0
	.size	_ZN3lib11PREFIX_BITS17h13bb96a9008173afE.0, 8

	.type	_ZN3lib11USED_HASHES17h531f937d2cee1e6aE,@object
	.section	.bss._ZN3lib11USED_HASHES17h531f937d2cee1e6aE,"aw",@nobits
	.p2align	3, 0x0
_ZN3lib11USED_HASHES17h531f937d2cee1e6aE:
	.zero	8
	.size	_ZN3lib11USED_HASHES17h531f937d2cee1e6aE, 8

	.type	_ZN3lib13POLY_SEGMENTS17hcf133e4cec835b3cE,@object
	.section	.rodata._ZN3lib13POLY_SEGMENTS17hcf133e4cec835b3cE,"a",@progbits
	.p2align	1, 0x0
_ZN3lib13POLY_SEGMENTS17hcf133e4cec835b3cE:
	.ascii	"H\003(\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000h\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\000H\000H\000H\000H\000H\000H\000H\000H\000H\000\230\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\0008\0008\0008\0008\0008\0008\0008\0008\0008\000H\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\0008\0008\0008\0008\0008\0008\0008\0008\0008\000H\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\0008\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000\030\000\360\001\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\250\000\000\000\000\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\350\000\000\000h\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000`\000\b\000\000\000\000\000\b\020\250\000\000\000\000\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\350\000\000\000h\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000`\000\b\000\000\000\000\000\b\f\250\000\000\000\000\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\350\000\000\000@\b"
	.size	_ZN3lib13POLY_SEGMENTS17hcf133e4cec835b3cE, 666

	.type	_ZN3lib6B0_MIN17hea47954ccd09e473E,@object
	.section	.rodata._ZN3lib6B0_MIN17hea47954ccd09e473E,"a",@progbits
	.p2align	2, 0x0
_ZN3lib6B0_MIN17hea47954ccd09e473E:
	.asciz	"?B\017\000\245\020\001\000T\022\001\000[\023\001\000\r\024\001\000\216\024\001\000\363\024\001\000<\025\001\000s\025\001\000\237\025\001\000\301\025\001\000\333\025\001\000\357\025\001\000\374\025\001\000\004\026\001\000\t\026\001\000\n\026\001\000\373\025\001\000\337\025\001\000\302\025\001\000\245\025\001\000\211\025\001\000n\025\001\000S\025\001\000:\025\001\000!\025\001\000\t\025\001\000\356\024\001\000\323\024\001\000\272\024\001\000\241\024\001\000\213\024\001\000u\024\001\000`\024\001\000L\024\001\0008\024\001\000$\024\001\000\020\024\001\000\374\023\001\000\350\023\001\000\324\023\001\000\302\023\001\000\260\023\001\000\236\023\001\000\215\023\001\000|\023\001\000l\023\001\000]\023\001\000M\023\001\000>\023\001\000/\023\001\000 \023\001\000\021\023\001\000\002\023\001\000\363\022\001\000\344\022\001\000\325\022\001\000\306\022\001\000\270\022\001\000\253\022\001\000\235\022\001\000\221\022\001\000\204\022\001\000x\022\001\000k\022\001\000_\022\001\000T\022\001\000H\022\001\000<\022\001\0001\022\001\000%\022\001\000\031\022\001\000\r\022\001\000\001\022\001\000\365\021\001\000\352\021\001\000\336\021\001\000\323\021\001\000\310\021\001\000\275\021\001\000\262\021\001\000\250\021\001\000\236\021\001\000\224\021\001\000\212\021\001\000\200\021\001\000w\021\001\000n\021\001\000d\021\001\000[\021\001\000R\021\001\000I\021\001\000@\021\001\0007\021\001\000.\021\001\000%\021\001\000\033\021\001\000\022\021\001\000\t\021\001\000\000\021\001\000\367\020\001\000\356\020\001\000\345\020\001\000\335\020\001\000\324\020\001\000\314\020\001\000\303\020\001\000\273\020\001\000\263\020\001\000\254\020\001\000\244\020\001\000\235\020\001\000\225\020\001\000\216\020\001\000\207\020\001\000\200\020\001\000y\020\001\000r\020\001\000k\020\001\000d\020\001\000]\020\001\000V\020\001\000O\020\001\000H\020\001\000A\020\001\000;\020\001\0004\020\001\000-\020\001\000&\020\001\000\037\020\001\000\030\020\001\000\021\020\001\000\013\020\001"
	.size	_ZN3lib6B0_MIN17hea47954ccd09e473E, 532

	.type	_ZN3lib6B1_MIN17h34e84ef5e2a63c06E,@object
	.section	.rodata._ZN3lib6B1_MIN17h34e84ef5e2a63c06E,"a",@progbits
	.p2align	2, 0x0
_ZN3lib6B1_MIN17h34e84ef5e2a63c06E:
	.asciz	"?B\017\000=\300\000\000\203\301\000\000O\302\000\000\337\302\000\000R\303\000\000\252\303\000\000\356\303\000\000+\304\000\000^\304\000\000\206\304\000\000\245\304\000\000\277\304\000\000\325\304\000\000\346\304\000\000\365\304\000\000\001\305\000\000\n\305\000\000\021\305\000\000\025\305\000\000\027\305\000\000\030\305\000\000\n\305\000\000\364\304\000\000\334\304\000\000\304\304\000\000\256\304\000\000\232\304\000\000\203\304\000\000n\304\000\000W\304\000\000A\304\000\000,\304\000\000\025\304\000\000\376\303\000\000\352\303\000\000\324\303\000\000\277\303\000\000\255\303\000\000\232\303\000\000\207\303\000\000s\303\000\000_\303\000\000K\303\000\0008\303\000\000#\303\000\000\020\303\000\000\377\302\000\000\356\302\000\000\336\302\000\000\316\302\000\000\276\302\000\000\257\302\000\000\240\302\000\000\222\302\000\000\203\302\000\000t\302\000\000e\302\000\000V\302\000\000G\302\000\0008\302\000\000*\302\000\000\034\302\000\000\016\302\000\000\001\302\000\000\365\301\000\000\351\301\000\000\335\301\000\000\322\301\000\000\307\301\000\000\274\301\000\000\262\301\000\000\247\301\000\000\235\301\000\000\223\301\000\000\210\301\000\000}\301\000\000s\301\000\000h\301\000\000^\301\000\000S\301\000\000I\301\000\000?\301\000\0005\301\000\000,\301\000\000#\301\000\000\031\301\000\000\021\301\000\000\b\301\000\000\000\301\000\000\367\300\000\000\357\300\000\000\350\300\000\000\340\300\000\000\331\300\000\000\321\300\000\000\312\300\000\000\303\300\000\000\274\300\000\000\265\300\000\000\256\300\000\000\250\300\000\000\241\300\000\000\232\300\000\000\223\300\000\000\214\300\000\000\205\300\000\000\177\300\000\000x\300\000\000q\300\000\000j\300\000\000c\300\000\000\\\300\000\000V\300\000\000O\300\000\000I\300\000\000B\300\000\000<\300\000\0006\300\000\0000\300\000\000*\300\000\000$\300\000\000\036\300\000\000\030\300\000\000\023\300\000\000\r\300\000\000\b\300\000\000\002\300\000\000\375\277\000\000\370\277\000\000\363\277\000\000\356\277\000\000\351\277\000"
	.size	_ZN3lib6B1_MIN17h34e84ef5e2a63c06E, 532

	.type	_ZN3lib6B2_MIN17h4929056884159279E,@object
	.section	.rodata._ZN3lib6B2_MIN17h4929056884159279E,"a",@progbits
	.p2align	2, 0x0
_ZN3lib6B2_MIN17h4929056884159279E:
	.asciz	"?B\017\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000\000\366\215\000"
	.size	_ZN3lib6B2_MIN17h4929056884159279E, 532

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.0,@object
	.section	.rodata..Lanon.68ca31a60b8cd626befa707ff8f41335.0,"a",@progbits
	.p2align	3, 0x0
.Lanon.68ca31a60b8cd626befa707ff8f41335.0:
	.asciz	"\030\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\026\000\000\000\000\000\000"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.0, 24

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.1,@object
	.section	.rodata.cst16,"aM",@progbits,16
.Lanon.68ca31a60b8cd626befa707ff8f41335.1:
	.ascii	"\004\004\004\004\005\006\007\b\t\n\013\f\r\016\020\023"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.1, 16

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.2,@object
	.section	.rodata..Lanon.68ca31a60b8cd626befa707ff8f41335.2,"a",@progbits
.Lanon.68ca31a60b8cd626befa707ff8f41335.2:
	.ascii	"\005\005\006\007\b\t\n\013\f\r\017\021\023"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.2, 13

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.3,@object
	.section	.rodata..Lanon.68ca31a60b8cd626befa707ff8f41335.3,"a",@progbits
.Lanon.68ca31a60b8cd626befa707ff8f41335.3:
	.ascii	"\007\b\t\n\013\f\r\017\021\023"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.3, 10

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.4,@object
	.section	.rodata..Lanon.68ca31a60b8cd626befa707ff8f41335.4,"a",@progbits
	.p2align	3, 0x0
.Lanon.68ca31a60b8cd626befa707ff8f41335.4:
	.asciz	"\000\000\320\000\000\000\000\000\000\000L\000\000\000\000\000\000\0004\000\000\000\000"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.4, 24

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.5,@object
	.section	.rodata..Lanon.68ca31a60b8cd626befa707ff8f41335.5,"a",@progbits
	.p2align	2, 0x0
.Lanon.68ca31a60b8cd626befa707ff8f41335.5:
	.asciz	"\036\000\000\000\036\000\000\000\"\000\000"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.5, 12

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.6,@object
	.section	.rodata.str1.1,"aMS",@progbits,1
.Lanon.68ca31a60b8cd626befa707ff8f41335.6:
	.asciz	"/tmp/c4b_dense_hdr.bin"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.6, 23

	.type	.Lanon.68ca31a60b8cd626befa707ff8f41335.7,@object
.Lanon.68ca31a60b8cd626befa707ff8f41335.7:
	.asciz	"wb"
	.size	.Lanon.68ca31a60b8cd626befa707ff8f41335.7, 3

	.globl	c4_merkle_bw
	.type	c4_merkle_bw,@function
c4_merkle_bw = c4_layer_width
	.ident	"rustc version 1.95.0 (59807616e 2026-04-14)"
	.section	".note.GNU-stack","",@progbits
