	.file	"lib.c6f551dc431569fb-cgu.0"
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
	js	.LBB0_3
	movq	88(%rbx), %r15
	imulq	$44, %r15, %r14
	movq	%r15, %r12
	shlq	$5, %r12
	leaq	(%r14,%r12), %rdi
	addq	$32, %rdi
	callq	*malloc@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB0_2
	movq	%rax, %r8
	movl	$1, (%rax)
	movl	%r15d, 4(%rax)
	movq	%r14, 8(%rax)
	testq	%r15, %r15
	je	.LBB0_9
	cmpq	$1, %r15
	jne	.LBB0_17
	xorl	%eax, %eax
	jmp	.LBB0_8
.LBB0_2:
	movq	64(%rbx), %rdi
	movl	4(%rsp), %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB0_3:
	movq	$1, 112(%rbx)
	jmp	.LBB0_43
.LBB0_17:
	movq	%r15, %rcx
	andq	$-2, %rcx
	leaq	64(%r8), %rdx
	xorl	%eax, %eax
	.p2align	4
.LBB0_18:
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
	jne	.LBB0_18
	testb	$1, %r15b
	je	.LBB0_9
.LBB0_8:
	imulq	$44, %rax, %rax
	movl	$40, 16(%r8,%rax)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	%xmm0, 20(%r8,%rax)
	movups	%xmm1, 36(%r8,%rax)
.LBB0_9:
	movq	112(%rbx), %rax
	testq	%rax, %rax
	jne	.LBB0_42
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
.LBB0_11:
	movl	$1, %eax
	lock		xaddq	%rax, 96(%rbx)
	mulq	%r15
	jo	.LBB0_42
	movq	72(%rbx), %rcx
	movq	%rcx, %rbp
	addq	%rax, %rbp
	jb	.LBB0_42
	movq	104(%rbx), %rdx
	cmpq	%rdx, %rbp
	jae	.LBB0_42
	movq	%rsi, 16(%rsp)
	testq	%r15, %r15
	movq	%rdi, 40(%rsp)
	je	.LBB0_22
	cmpq	$4, %r15
	jae	.LBB0_32
	xorl	%edx, %edx
	jmp	.LBB0_20
.LBB0_32:
	movq	80(%rsp), %rsi
	xorl	%edx, %edx
	movq	88(%rsp), %r14
	.p2align	4
.LBB0_33:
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
	jne	.LBB0_33
	testq	%r11, %r11
	movq	40(%rsp), %rdi
	je	.LBB0_22
.LBB0_20:
	imulq	$44, %rdx, %rsi
	addq	96(%rsp), %rsi
	addq	%rdx, %rcx
	addq	%rax, %rcx
	xorl	%eax, %eax
	.p2align	4
.LBB0_21:
	movq	%rcx, (%rsi,%rax)
	addq	$44, %rax
	incq	%rcx
	cmpq	%rax, %rdi
	jne	.LBB0_21
.LBB0_22:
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
	je	.LBB0_29
	.p2align	4
.LBB0_23:
	movl	4(%rsp), %edi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	*write@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB0_27
	jns	.LBB0_26
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB0_23
	jmp	.LBB0_26
.LBB0_27:
	addq	%rax, %r12
	subq	%rax, %r14
	jne	.LBB0_23
	movq	8(%rsp), %r15
	movq	32(%rsp), %r13
	jmp	.LBB0_29
.LBB0_34:
	addq	%rax, %r15
	subq	%rax, %r13
	je	.LBB0_35
	.p2align	4
.LBB0_29:
	movl	4(%rsp), %edi
	movq	%r15, %rsi
	movq	%r13, %rdx
	callq	*read@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB0_34
	jns	.LBB0_26
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB0_29
	jmp	.LBB0_26
.LBB0_35:
	movq	8(%rsp), %rax
	cmpb	$0, (%rax)
	jne	.LBB0_26
	movq	8(%rsp), %rax
	movl	4(%rax), %eax
	cmpq	%rax, 24(%rsp)
	jne	.LBB0_26
	movq	72(%rsp), %rax
	movq	8(%rsp), %rcx
	cmpq	%rax, 8(%rcx)
	jne	.LBB0_26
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
	je	.LBB0_41
.LBB0_40:
	cmpq	%rax, %rbp
	jae	.LBB0_41
	movq	(%rcx), %rsi
	cmpq	80(%rbx), %rsi
	jb	.LBB0_45
	incq	%rbp
	addq	$32, %rcx
	decq	%rdx
	movq	16(%rsp), %rsi
	jne	.LBB0_40
	jmp	.LBB0_41
.LBB0_45:
	xorl	%eax, %eax
	movl	$1, %edx
	lock		cmpxchgq	%rdx, 120(%rbx)
	je	.LBB0_47
.LBB0_50:
	pause
	xorl	%eax, %eax
	lock		cmpxchgq	%rdx, 120(%rbx)
	jne	.LBB0_50
.LBB0_47:
	movq	104(%rbx), %rax
	cmpq	%rax, %rbp
	jae	.LBB0_49
	addq	$-16, %rcx
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	leaq	32(%rbx), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rbp, 104(%rbx)
.LBB0_49:
	movq	$0, 120(%rbx)
	movq	24(%rsp), %r15
	movq	48(%rsp), %r8
	movq	64(%rsp), %r9
	movq	32(%rsp), %r13
	movq	56(%rsp), %r11
	movq	40(%rsp), %rdi
	movq	16(%rsp), %rsi
.LBB0_41:
	movq	112(%rbx), %rax
	testq	%rax, %rax
	movq	72(%rsp), %r12
	movq	8(%rsp), %r10
	je	.LBB0_11
	jmp	.LBB0_42
.LBB0_26:
	movq	$1, 112(%rbx)
	movq	48(%rsp), %r8
.LBB0_42:
	movq	%r8, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	64(%rbx), %rdi
	movl	4(%rsp), %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB0_43:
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
.Lfunc_end0:
	.size	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E, .Lfunc_end0-_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E
	.cfi_endproc

	.section	.text._ZN3lib17eval_ticket_bytes17h664d7056e23a4466E,"ax",@progbits
	.p2align	4
	.type	_ZN3lib17eval_ticket_bytes17h664d7056e23a4466E,@function
_ZN3lib17eval_ticket_bytes17h664d7056e23a4466E:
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
	movq	%rsi, %r14
	movq	%rdi, %rbx
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 48(%rsp)
	movaps	%xmm0, 32(%rsp)
	movq	$0, 80(%rsp)
	leaq	32(%rsp), %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	movq	%r14, %rcx
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	32(%rsp), %r13
	movq	40(%rsp), %r15
	movq	48(%rsp), %r12
	movups	56(%rsp), %xmm0
	movaps	%xmm0, 96(%rsp)
	movups	72(%rsp), %xmm0
	movaps	%xmm0, 112(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, (%rsp)
	movq	$0, 16(%rsp)
	movq	%rsp, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	movq	%r12, %rcx
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	16(%rsp), %rcx
	testq	%rcx, %rcx
	je	.LBB1_1
	movq	8(%rsp), %rdx
	shlq	$3, %rcx
	xorl	%eax, %eax
	cmpq	$2, %r14
	adcq	$22, %rax
	testq	%r14, %r14
	je	.LBB1_11
	cmpq	$1, %r14
	jne	.LBB1_9
	xorl	%r14d, %r14d
	xorl	%esi, %esi
	jmp	.LBB1_5
	.p2align	4
.LBB1_8:
	addq	%rdi, %r14
	addq	$8, %rsi
	cmpq	%rsi, %rcx
	je	.LBB1_22
.LBB1_5:
	movq	(%rdx,%rsi), %r8
	movl	$32, %edi
	cmpq	$2, %r8
	jb	.LBB1_8
	bsrq	%r8, %rdi
	movq	%rax, %r9
	subq	%rdi, %r9
	movl	$0, %r8d
	cmovaeq	%r9, %r8
	movl	$29, %edi
	cmpq	$5, %r8
	jb	.LBB1_8
	cmpq	$11, %r8
	movl	$31, %edi
	sbbq	$0, %rdi
	jmp	.LBB1_8
.LBB1_1:
	xorl	%r14d, %r14d
	jmp	.LBB1_22
.LBB1_11:
	xorl	%esi, %esi
	jmp	.LBB1_12
	.p2align	4
.LBB1_15:
	addq	%rdi, %r14
	addq	$8, %rsi
	cmpq	%rsi, %rcx
	je	.LBB1_22
.LBB1_12:
	movq	(%rdx,%rsi), %r8
	movl	$32, %edi
	cmpq	$2, %r8
	jb	.LBB1_15
	bsrq	%r8, %rdi
	movq	%rax, %r9
	subq	%rdi, %r9
	movl	$0, %r8d
	cmovaeq	%r9, %r8
	movl	$29, %edi
	cmpq	$7, %r8
	jb	.LBB1_15
	cmpq	$14, %r8
	movl	$31, %edi
	sbbq	$0, %rdi
	jmp	.LBB1_15
.LBB1_9:
	leaq	-8(%rax), %rsi
	addq	$-8, %rcx
	je	.LBB1_10
	shrq	$3, %rcx
	incq	%rcx
	movq	%rcx, %rdi
	andq	$-2, %rdi
	xorl	%r14d, %r14d
	jmp	.LBB1_26
	.p2align	4
.LBB1_32:
	addq	%r9, %r14
	addq	%rdx, %r14
	leaq	16(%r8), %rdx
	addq	$-2, %rdi
	je	.LBB1_16
.LBB1_26:
	movq	%rdx, %r8
	movq	(%rdx), %r10
	movl	$32, %edx
	movl	$32, %r9d
	cmpq	$2, %r10
	jb	.LBB1_29
	bsrq	%r10, %r10
	movl	$29, %r9d
	cmpq	%r10, %rax
	jbe	.LBB1_29
	cmpq	%r10, %rsi
	movl	$31, %r9d
	sbbq	$0, %r9
.LBB1_29:
	movq	8(%r8), %r10
	cmpq	$2, %r10
	jb	.LBB1_32
	bsrq	%r10, %r10
	movl	$29, %edx
	cmpq	%r10, %rax
	jbe	.LBB1_32
	cmpq	%r10, %rsi
	movl	$31, %edx
	sbbq	$0, %rdx
	jmp	.LBB1_32
.LBB1_16:
	testb	$1, %cl
	je	.LBB1_22
	addq	$16, %r8
	movq	%r8, %rdx
	movq	(%rdx), %rdx
	movl	$32, %ecx
	cmpq	$2, %rdx
	jae	.LBB1_19
	jmp	.LBB1_21
.LBB1_10:
	xorl	%r14d, %r14d
	movq	(%rdx), %rdx
	movl	$32, %ecx
	cmpq	$2, %rdx
	jb	.LBB1_21
.LBB1_19:
	bsrq	%rdx, %rdx
	movl	$29, %ecx
	cmpq	%rdx, %rax
	jbe	.LBB1_21
	cmpq	%rdx, %rsi
	movl	$31, %ecx
	sbbq	$0, %rcx
.LBB1_21:
	addq	%rcx, %r14
.LBB1_22:
	cmpq	$0, (%rsp)
	je	.LBB1_24
	movq	8(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB1_24:
	movaps	96(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	movq	%r13, 32(%rbx)
	movq	%r15, 40(%rbx)
	movq	%r12, 48(%rbx)
	movq	%r14, 56(%rbx)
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
.Lfunc_end1:
	.size	_ZN3lib17eval_ticket_bytes17h664d7056e23a4466E, .Lfunc_end1-_ZN3lib17eval_ticket_bytes17h664d7056e23a4466E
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

	.section	.text.c4_layer_width,"ax",@progbits
	.globl	c4_layer_width
	.p2align	4
	.type	c4_layer_width,@function
c4_layer_width:
	.cfi_startproc
	movl	$32, %eax
	cmpq	$2, %rsi
	jb	.LBB3_8
	bsrq	%rsi, %rax
	xorl	%edx, %edx
	cmpq	$2, %rdi
	movl	$0, %ecx
	adcq	$22, %rcx
	subq	%rax, %rcx
	cmovbq	%rdx, %rcx
	cmpq	$1, %rdi
	je	.LBB3_5
	testq	%rdi, %rdi
	jne	.LBB3_3
	movl	$7, %esi
	movl	$14, %edx
	movl	$29, %eax
	cmpq	%rsi, %rcx
	jae	.LBB3_7
	jmp	.LBB3_8
.LBB3_5:
	movl	$5, %esi
	movl	$11, %edx
	movl	$29, %eax
	cmpq	%rsi, %rcx
	jb	.LBB3_8
.LBB3_7:
	cmpq	%rdx, %rcx
	movl	$31, %eax
	sbbq	$0, %rax
.LBB3_8:
	retq
.LBB3_3:
	movl	$1, %esi
	movl	$8, %edx
	movl	$29, %eax
	cmpq	%rsi, %rcx
	jae	.LBB3_7
	jmp	.LBB3_8
.Lfunc_end3:
	.size	c4_layer_width, .Lfunc_end3-c4_layer_width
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
	subq	$3368, %rsp
	.cfi_def_cfa_offset 3424
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rsi, %r14
	movq	%rdi, 104(%rsp)
	testq	%rsi, %rsi
	jne	.LBB4_2
	movq	$0, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
.LBB4_2:
	cmpq	$2, %r14
	movl	$2, %r13d
	cmovbq	%r14, %r13
	movq	24(%rcx), %r12
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 208(%rsp)
	movaps	%xmm0, 192(%rsp)
	movaps	%xmm0, 176(%rsp)
	leaq	176(%rsp), %rdi
	movq	%r15, %rsi
	movq	%rcx, 24(%rsp)
	movq	%rcx, %rdx
	movq	%r8, 80(%rsp)
	movq	%r8, %rcx
	xorl	%r8d, %r8d
	movq	%r9, 64(%rsp)
	callq	*c4_next_pow_nonce_from_t@GOTPCREL(%rip)
	movq	208(%rsp), %rax
	incq	%rax
	movq	$-1, %rbx
	cmoveq	%rbx, %rax
	movq	%rax, %rbp
	lock		xaddq	%rbp, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
	movq	%rax, 8(%rsp)
	addq	%rax, %rbp
	cmovbq	%rbx, %rbp
	movaps	176(%rsp), %xmm0
	movaps	192(%rsp), %xmm1
	movaps	%xmm1, 400(%rsp)
	movaps	%xmm0, 384(%rsp)
	leaq	712(%rsp), %rdi
	leaq	384(%rsp), %r8
	movq	%r13, %rsi
	movq	%r15, 72(%rsp)
	movq	%r15, %rdx
	movq	%r12, 88(%rsp)
	movq	%r12, %rcx
	callq	_ZN3lib17eval_ticket_bytes17h664d7056e23a4466E
	movq	208(%rsp), %rdi
	movq	%rdi, %r15
	incq	%r15
	cmoveq	%rbx, %r15
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.0(%rip), %rcx
	movq	%r13, 96(%rsp)
	movl	%r13d, %eax
	movl	(%rcx,%rax,4), %r13d
	movups	712(%rsp), %xmm0
	movups	728(%rsp), %xmm1
	movaps	%xmm0, 144(%rsp)
	movaps	%xmm1, 160(%rsp)
	movq	744(%rsp), %r8
	movq	752(%rsp), %rsi
	movq	760(%rsp), %rbx
	movq	768(%rsp), %r9
	testq	%r14, %r14
	je	.LBB4_10
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.1(%rip), %rcx
	cmpq	(%rcx,%rax,8), %r9
	jbe	.LBB4_10
	cmpq	$1, %r14
	jne	.LBB4_7
	cmpq	$98304000, %rbp
	jae	.LBB4_10
	movl	$98304000, %eax
	subl	%ebp, %eax
	andl	$67092480, %eax
	cmpq	$45875200, %rax
	movl	$45875200, %r12d
	cmovbq	%rax, %r12
	cmpl	$16384, %r12d
	jae	.LBB4_9
	jmp	.LBB4_10
.LBB4_7:
	cmpq	$131072000, %rbp
	jae	.LBB4_10
	movl	$131072000, %eax
	subl	%ebp, %eax
	andl	$134201344, %eax
	cmpq	$85196800, %rax
	movl	$85196800, %r12d
	cmovbq	%rax, %r12
	cmpl	$16384, %r12d
	jb	.LBB4_10
.LBB4_9:
	movq	%r15, %rax
	addq	%r12, %rax
	movq	$-1, %rdx
	cmovaeq	%rax, %rdx
	andl	$63, %r13d
	movl	%r13d, %ecx
	shrq	%cl, %rdx
	testq	%rdx, %rdx
	je	.LBB4_12
.LBB4_10:
	movq	8(%rsp), %rcx
.LBB4_11:
	movaps	144(%rsp), %xmm0
	movaps	160(%rsp), %xmm1
	movq	104(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rdi, 32(%rax)
	movq	%rcx, 40(%rax)
	movq	%r9, 48(%rax)
	movq	%r8, 56(%rax)
	movq	%rsi, 64(%rax)
	movq	%rbx, 72(%rax)
	addq	$3368, %rsp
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
.LBB4_12:
	.cfi_def_cfa_offset 3424
	movq	%r9, 40(%rsp)
	movq	%r8, 48(%rsp)
	movq	%rdi, 16(%rsp)
	movq	%rsi, 56(%rsp)
	leaq	384(%rsp), %rdi
	movl	$320, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	24(%rsp), %rax
	movq	184(%rax), %rax
	movq	$-1, 112(%rsp)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 120(%rsp)
	movq	64(%rsp), %rcx
	movq	%rcx, (%rsp)
	leaq	112(%rsp), %rdi
	movl	$32, %ecx
	movq	72(%rsp), %r14
	movq	%r14, %rsi
	movq	80(%rsp), %rdx
	movq	%r15, %r8
	movq	%r12, %r9
	callq	*%rax
	movq	112(%rsp), %rbp
	cmpq	$-1, %rbp
	je	.LBB4_31
	movq	120(%rsp), %r14
	movq	128(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r15d
	cmovbq	%rax, %r15
	testq	%rax, %rax
	je	.LBB4_15
	leaq	(,%r15,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	384(%rsp), %rdi
	movq	%r14, %rsi
	callq	*memcpy@GOTPCREL(%rip)
.LBB4_15:
	testq	%rbp, %rbp
	je	.LBB4_18
	testq	%r14, %r14
	je	.LBB4_18
	movq	%r14, %rdi
	callq	*free@GOTPCREL(%rip)
.LBB4_18:
	movq	56(%rsp), %rsi
	movq	16(%rsp), %rdi
	movq	48(%rsp), %r8
	movq	40(%rsp), %r9
.LBB4_19:
	movq	8(%rsp), %rax
	addq	%r12, %rax
	movq	$-1, %rcx
	cmovaeq	%rax, %rcx
	lock		addq	%r12, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
	testq	%r15, %r15
	je	.LBB4_11
	movq	%rcx, 64(%rsp)
	shlq	$3, %r15
	leaq	(%r15,%r15,4), %rax
	movq	%rax, 24(%rsp)
	xorl	%r15d, %r15d
	movq	%r13, 32(%rsp)
	jmp	.LBB4_22
.LBB4_21:
	movq	8(%rsp), %rbx
	movq	16(%rsp), %rdi
	movq	32(%rsp), %r13
	addq	$40, %r15
	cmpq	%r15, 24(%rsp)
	je	.LBB4_39
.LBB4_22:
	movq	384(%rsp,%r15), %r12
	leaq	392(%rsp), %rax
	movups	(%rax,%r15), %xmm0
	movups	16(%rax,%r15), %xmm1
	movaps	%xmm0, 256(%rsp)
	movaps	%xmm1, 272(%rsp)
	movq	%r12, %rax
	movl	%r13d, %ecx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB4_39
	movq	%r8, %r13
	movq	%rdi, 16(%rsp)
	movq	%rbx, 8(%rsp)
	movq	%rsi, %rbx
	leaq	712(%rsp), %rdi
	movq	96(%rsp), %rsi
	movq	72(%rsp), %rdx
	movq	88(%rsp), %rcx
	leaq	256(%rsp), %r8
	movq	%r9, %r14
	callq	_ZN3lib17eval_ticket_bytes17h664d7056e23a4466E
	movups	712(%rsp), %xmm0
	movups	728(%rsp), %xmm1
	movaps	%xmm1, 240(%rsp)
	movaps	%xmm0, 224(%rsp)
	movq	744(%rsp), %r8
	movq	752(%rsp), %rcx
	movq	768(%rsp), %rbp
	cmpq	%r14, %rbp
	jae	.LBB4_28
	movq	760(%rsp), %rax
	movq	%rax, 8(%rsp)
	testq	%r13, %r13
	je	.LBB4_27
	testq	%rbx, %rbx
	je	.LBB4_27
	movq	%rbx, %rdi
	movq	%rcx, %rbx
	movq	%r8, %r14
	callq	*free@GOTPCREL(%rip)
	movq	%r14, %r8
	movq	%rbx, %rcx
.LBB4_27:
	movaps	224(%rsp), %xmm0
	movaps	240(%rsp), %xmm1
	movaps	%xmm1, 160(%rsp)
	movaps	%xmm0, 144(%rsp)
	movq	%rcx, %rsi
	movq	%r12, %rdi
	movq	%rbp, %r9
	movq	8(%rsp), %rbx
	movq	32(%rsp), %r13
	addq	$40, %r15
	cmpq	%r15, 24(%rsp)
	jne	.LBB4_22
	jmp	.LBB4_39
.LBB4_28:
	movq	%r14, %r9
	testq	%r8, %r8
	movq	%rbx, %rsi
	movq	%r13, %r8
	je	.LBB4_21
	testq	%rcx, %rcx
	je	.LBB4_21
	movq	%rcx, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	%r14, %r9
	movq	%r13, %r8
	movq	%rbx, %rsi
	jmp	.LBB4_21
.LBB4_39:
	movq	64(%rsp), %rcx
	jmp	.LBB4_11
.LBB4_31:
	testq	%r14, %r14
	je	.LBB4_45
	movq	24(%rsp), %rax
	movq	104(%rax), %rax
	cmpq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %rax
	jne	.LBB4_45
	movq	72(%rsp), %rax
	movq	(%rax), %r14
	testq	%r14, %r14
	je	.LBB4_45
	movq	%r12, %rbp
	movq	%r13, 32(%rsp)
	addq	$16, %r14
	leaq	712(%rsp), %rdi
	xorl	%r13d, %r13d
	movl	$2560, %edx
	movq	%rdi, %r12
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%rbp, 24(%rsp)
	movl	%ebp, %eax
	shrl	$14, %eax
	cmpq	$12, %rax
	movl	$12, %ebp
	cmovbq	%rax, %rbp
	movq	%r14, 3304(%rsp)
	movq	80(%rsp), %rcx
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	movups	%xmm0, 3272(%rsp)
	movups	%xmm1, 3288(%rsp)
	movq	%r15, 3312(%rsp)
	movq	%rax, 3320(%rsp)
	movq	64(%rsp), %rax
	movq	%rax, 3328(%rsp)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 3336(%rsp)
	movups	%xmm0, 3352(%rsp)
	movaps	%xmm0, 368(%rsp)
	movaps	%xmm0, 352(%rsp)
	movaps	%xmm0, 336(%rsp)
	movaps	%xmm0, 320(%rsp)
	movaps	%xmm0, 304(%rsp)
	movaps	%xmm0, 288(%rsp)
	leaq	288(%rsp), %r15
	movq	pthread_create@GOTPCREL(%rip), %r14
.LBB4_35:
	movq	%r15, %rdi
	xorl	%esi, %esi
	leaq	_ZN3lib19window_worker_entry17h85ebbd7571d98112E(%rip), %rdx
	movq	%r12, %rcx
	callq	*%r14
	testl	%eax, %eax
	jne	.LBB4_40
	incq	%r13
	addq	$8, %r15
	cmpq	%r13, %rbp
	jne	.LBB4_35
	movq	%rbp, %r13
	jmp	.LBB4_41
.LBB4_40:
	movq	$1, 3344(%rsp)
	testq	%r13, %r13
	je	.LBB4_43
.LBB4_41:
	xorl	%r15d, %r15d
	leaq	136(%rsp), %r14
	movq	pthread_join@GOTPCREL(%rip), %rbp
.LBB4_42:
	movq	$0, 136(%rsp)
	movq	288(%rsp,%r15,8), %rdi
	movq	%r14, %rsi
	callq	*%rbp
	incq	%r15
	cmpq	%r15, %r13
	jne	.LBB4_42
.LBB4_43:
	movq	3344(%rsp), %rax
	testq	%rax, %rax
	je	.LBB4_46
	movq	24(%rsp), %r12
.LBB4_45:
	movq	8(%rsp), %rax
	addq	%r12, %rax
	movq	$-1, %rcx
	cmovaeq	%rax, %rcx
	lock		addq	%r12, _ZN3lib11USED_HASHES17h531f937d2cee1e6aE(%rip)
	movq	56(%rsp), %rsi
	movq	16(%rsp), %rdi
	movq	48(%rsp), %r8
	movq	40(%rsp), %r9
	jmp	.LBB4_11
.LBB4_46:
	movq	3360(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r15d
	cmovbq	%rax, %r15
	testq	%rax, %rax
	je	.LBB4_48
	leaq	(,%r15,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	384(%rsp), %rdi
	leaq	712(%rsp), %rsi
	callq	*memcpy@GOTPCREL(%rip)
.LBB4_48:
	movq	56(%rsp), %rsi
	movq	16(%rsp), %rdi
	movq	48(%rsp), %r8
	movq	40(%rsp), %r9
	movq	32(%rsp), %r13
	movq	24(%rsp), %r12
	jmp	.LBB4_19
.Lfunc_end4:
	.size	c4_select_ticket, .Lfunc_end4-c4_select_ticket
	.cfi_endproc

	.section	.text.c4_service_pow_parallel,"ax",@progbits
	.globl	c4_service_pow_parallel
	.p2align	4
	.type	c4_service_pow_parallel,@function
c4_service_pow_parallel:
	.cfi_startproc
	xorl	%eax, %eax
	testq	%r8, %r8
	je	.LBB5_10
	testq	%r9, %r9
	je	.LBB5_10
	movq	104(%r9), %r9
	cmpq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %r9
	jne	.LBB5_10
	movq	(%r8), %r8
	testq	%r8, %r8
	je	.LBB5_10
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
	je	.LBB5_14
	movq	$1, 128(%rsp)
	jmp	.LBB5_6
.LBB5_14:
	leaq	152(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$1, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	160(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$2, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	168(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$3, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	176(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$4, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	184(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$5, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	192(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$6, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	200(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$7, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	208(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$8, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	216(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$9, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	224(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$10, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	232(%rsp), %rdi
	leaq	_ZN3lib16pow_worker_entry17he7df6b5bdbfd9e60E(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$11, %r12d
	testl	%eax, %eax
	je	.LBB5_25
.LBB5_11:
	movq	$1, 128(%rsp)
.LBB5_12:
	xorl	%r13d, %r13d
	leaq	8(%rsp), %rbx
	movq	pthread_join@GOTPCREL(%rip), %rbp
	.p2align	4
.LBB5_13:
	movq	$0, 8(%rsp)
	movq	144(%rsp,%r13,8), %rdi
	movq	%rbx, %rsi
	callq	*%rbp
	incq	%r13
	cmpq	%r13, %r12
	jne	.LBB5_13
.LBB5_6:
	movq	120(%rsp), %rcx
	movq	128(%rsp), %rdx
	xorl	%eax, %eax
	cmpq	$-1, %rcx
	je	.LBB5_9
	testq	%rdx, %rdx
	jne	.LBB5_9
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
.LBB5_9:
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
.LBB5_10:
	retq
.LBB5_25:
	.cfi_def_cfa_offset 304
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movl	$12, %r12d
	jmp	.LBB5_12
.Lfunc_end5:
	.size	c4_service_pow_parallel, .Lfunc_end5-c4_service_pow_parallel
	.cfi_endproc

	.type	_ZN3lib11USED_HASHES17h531f937d2cee1e6aE,@object
	.section	.bss._ZN3lib11USED_HASHES17h531f937d2cee1e6aE,"aw",@nobits
	.p2align	3, 0x0
_ZN3lib11USED_HASHES17h531f937d2cee1e6aE:
	.zero	8
	.size	_ZN3lib11USED_HASHES17h531f937d2cee1e6aE, 8

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.0,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.0,"a",@progbits
	.p2align	2, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.0:
	.asciz	"#\000\000\000%\000\000\000\"\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.0, 12

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.1,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.1,"a",@progbits
	.p2align	3, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.1:
	.asciz	"\312!\000\000\000\000\000\000\344\026\000\000\000\000\000\000\200\021\000\000\000\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.1, 24

	.ident	"rustc version 1.95.0 (59807616e 2026-04-14)"
	.section	".note.GNU-stack","",@progbits
