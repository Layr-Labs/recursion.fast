	.att_syntax
	.file	"lib.63312569f7dd6ee3-cgu.0"
	.section	.text._RNvCs8vZMNLDlXs5_3lib16pow_worker_entry,"ax",@progbits
	.p2align 4
	.type	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry,@function
_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry:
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
	js	.LBB0_49
	movq	88(%rbx), %r15
	imulq	$44, %r15, %r14
	movq	%r15, %r12
	shlq	$5, %r12
	leaq	(%r14,%r12), %rdi
	addq	$32, %rdi
	callq	*malloc@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB0_5
	movq	%rax, %r8
	movl	$1, (%rax)
	movl	%r15d, 4(%rax)
	movq	%r14, 8(%rax)
	testq	%r15, %r15
	je	.LBB0_8
	cmpq	$1, %r15
	jne	.LBB0_16
	xorl	%eax, %eax
	jmp	.LBB0_7
.LBB0_49:
	movq	$1, 112(%rbx)
	jmp	.LBB0_42
.LBB0_5:
	movq	64(%rbx), %rdi
	movl	4(%rsp), %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	$1, 112(%rbx)
	jmp	.LBB0_42
.LBB0_16:
	movq	%r15, %rcx
	andq	$-2, %rcx
	leaq	64(%r8), %rdx
	xorl	%eax, %eax
	.p2align	4
.LBB0_17:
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
	jne	.LBB0_17
	testb	$1, %r15b
	je	.LBB0_8
.LBB0_7:
	imulq	$44, %rax, %rax
	movl	$40, 16(%r8,%rax)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	%xmm0, 20(%r8,%rax)
	movups	%xmm1, 36(%r8,%rax)
.LBB0_8:
	movq	112(%rbx), %rax
	testq	%rax, %rax
	jne	.LBB0_41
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
.LBB0_10:
	movl	$1, %eax
	lock		xaddq	%rax, 96(%rbx)
	mulq	%r15
	jo	.LBB0_41
	movq	72(%rbx), %rcx
	movq	%rcx, %rbp
	addq	%rax, %rbp
	jb	.LBB0_41
	movq	104(%rbx), %rdx
	cmpq	%rdx, %rbp
	jae	.LBB0_41
	movq	%rsi, 16(%rsp)
	testq	%r15, %r15
	movq	%rdi, 40(%rsp)
	je	.LBB0_21
	cmpq	$4, %r15
	jae	.LBB0_31
	xorl	%edx, %edx
	jmp	.LBB0_19
.LBB0_31:
	movq	80(%rsp), %rsi
	xorl	%edx, %edx
	movq	88(%rsp), %r14
	.p2align	4
.LBB0_32:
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
	jne	.LBB0_32
	testq	%r11, %r11
	movq	40(%rsp), %rdi
	je	.LBB0_21
.LBB0_19:
	imulq	$44, %rdx, %rsi
	addq	96(%rsp), %rsi
	addq	%rdx, %rcx
	addq	%rax, %rcx
	xorl	%eax, %eax
	.p2align	4
.LBB0_20:
	movq	%rcx, (%rsi,%rax)
	addq	$44, %rax
	incq	%rcx
	cmpq	%rax, %rdi
	jne	.LBB0_20
.LBB0_21:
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
	je	.LBB0_28
	.p2align	4
.LBB0_22:
	movl	4(%rsp), %edi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	*write@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB0_26
	jns	.LBB0_25
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB0_22
	jmp	.LBB0_25
.LBB0_26:
	addq	%rax, %r12
	subq	%rax, %r14
	jne	.LBB0_22
	movq	8(%rsp), %r15
	movq	32(%rsp), %r13
	jmp	.LBB0_28
.LBB0_33:
	addq	%rax, %r15
	subq	%rax, %r13
	je	.LBB0_34
	.p2align	4
.LBB0_28:
	movl	4(%rsp), %edi
	movq	%r15, %rsi
	movq	%r13, %rdx
	callq	*read@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB0_33
	jns	.LBB0_25
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB0_28
	jmp	.LBB0_25
.LBB0_34:
	movq	8(%rsp), %rax
	cmpb	$0, (%rax)
	jne	.LBB0_25
	movq	8(%rsp), %rax
	movl	4(%rax), %eax
	cmpq	%rax, 24(%rsp)
	jne	.LBB0_25
	movq	72(%rsp), %rax
	movq	8(%rsp), %rcx
	cmpq	%rax, 8(%rcx)
	jne	.LBB0_25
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
	je	.LBB0_40
.LBB0_39:
	cmpq	%rax, %rbp
	jae	.LBB0_40
	movq	(%rcx), %rsi
	cmpq	80(%rbx), %rsi
	jb	.LBB0_44
	incq	%rbp
	addq	$32, %rcx
	decq	%rdx
	movq	16(%rsp), %rsi
	jne	.LBB0_39
	jmp	.LBB0_40
.LBB0_44:
	xorl	%eax, %eax
	movl	$1, %edx
	lock		cmpxchgq	%rdx, 120(%rbx)
	je	.LBB0_46
.LBB0_50:
	pause
	xorl	%eax, %eax
	lock		cmpxchgq	%rdx, 120(%rbx)
	jne	.LBB0_50
.LBB0_46:
	movq	104(%rbx), %rax
	cmpq	%rax, %rbp
	jae	.LBB0_48
	addq	$-16, %rcx
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	leaq	32(%rbx), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rbp, 104(%rbx)
.LBB0_48:
	movq	$0, 120(%rbx)
	movq	24(%rsp), %r15
	movq	48(%rsp), %r8
	movq	64(%rsp), %r9
	movq	32(%rsp), %r13
	movq	56(%rsp), %r11
	movq	40(%rsp), %rdi
	movq	16(%rsp), %rsi
.LBB0_40:
	movq	112(%rbx), %rax
	testq	%rax, %rax
	movq	72(%rsp), %r12
	movq	8(%rsp), %r10
	je	.LBB0_10
	jmp	.LBB0_41
.LBB0_25:
	movq	$1, 112(%rbx)
	movq	48(%rsp), %r8
.LBB0_41:
	movq	%r8, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	64(%rbx), %rdi
	movl	4(%rsp), %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB0_42:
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
	.size	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry, .Lfunc_end0-_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry
	.cfi_endproc

	.section	.text._RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes,"ax",@progbits
	.p2align 4
	.type	_RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes,@function
_RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes:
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
	movups	72(%rsp), %xmm0
	movaps	%xmm0, 112(%rsp)
	movups	56(%rsp), %xmm0
	movaps	%xmm0, 96(%rsp)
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
	movq	%rcx, %rdi
	shrq	$3, %rdi
	incq	%rdi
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
	testb	$8, %cl
	jne	.LBB1_22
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
	.size	_RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes, .Lfunc_end1-_RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes
	.cfi_endproc

	.section	.text._RNvCs8vZMNLDlXs5_3lib19window_worker_entry,"ax",@progbits
	.p2align 4
	.type	_RNvCs8vZMNLDlXs5_3lib19window_worker_entry,@function
_RNvCs8vZMNLDlXs5_3lib19window_worker_entry:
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
	subq	$24, %rsp
	.cfi_def_cfa_offset 80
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
	js	.LBB2_48
	movl	%eax, %ebp
	movl	$1245216, %edi
	callq	*malloc@GOTPCREL(%rip)
	testq	%rax, %rax
	je	.LBB2_47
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
	jne	.LBB2_14
	leaq	720912(%rax), %r10
	movq	%rax, %rcx
	addq	$52, %rcx
	movq	write@GOTPCREL(%rip), %r12
.LBB2_6:
	movl	$1, %r13d
	lock		xaddq	%r13, 2624(%rbx)
	cmpq	2608(%rbx), %r13
	jae	.LBB2_14
	movq	%r10, 8(%rsp)
	shlq	$14, %r13
	addq	2600(%rbx), %r13
	movq	%rcx, 16(%rsp)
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
	movq	%rax, (%rsp)
	movq	%rax, %r15
	.p2align	4
.LBB2_10:
	movl	%ebp, %edi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*%r12
	testq	%rax, %rax
	jg	.LBB2_15
	jns	.LBB2_13
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB2_10
	jmp	.LBB2_13
.LBB2_15:
	addq	%rax, %r15
	subq	%rax, %r14
	jne	.LBB2_10
	movl	$524304, %r14d
	movq	8(%rsp), %r15
.LBB2_17:
	movl	%ebp, %edi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*read@GOTPCREL(%rip)
	testq	%rax, %rax
	jg	.LBB2_20
	jns	.LBB2_13
	callq	*__errno_location@GOTPCREL(%rip)
	cmpl	$4, (%rax)
	je	.LBB2_17
	jmp	.LBB2_13
.LBB2_20:
	addq	%rax, %r15
	subq	%rax, %r14
	jne	.LBB2_17
	movq	8(%rsp), %rax
	cmpb	$0, (%rax)
	jne	.LBB2_13
	movq	(%rsp), %rax
	cmpl	$16384, 720916(%rax)
	jne	.LBB2_13
	movq	(%rsp), %rax
	cmpq	$524288, 720920(%rax)
	jne	.LBB2_13
	xorl	%ecx, %ecx
	movq	8(%rsp), %r10
	leaq	2440(%rbx), %r11
	leaq	-40(%rbx), %r14
	movl	$1, %r15d
	jmp	.LBB2_29
.LBB2_43:
	xorl	%esi, %esi
.LBB2_44:
	leaq	(%rsi,%rsi,4), %rsi
	movq	%rax, (%rbx,%rsi,8)
	movups	(%rdx), %xmm0
	movups	16(%rdx), %xmm1
	movups	%xmm0, 8(%rbx,%rsi,8)
	movups	%xmm1, 24(%rbx,%rsi,8)
.LBB2_27:
	movq	$0, 2640(%rbx)
.LBB2_28:
	incq	%rcx
	cmpq	$16384, %rcx
	je	.LBB2_45
.LBB2_29:
	movq	%rcx, %rdx
	shlq	$5, %rdx
	movq	32(%r10,%rdx), %rax
	cmpq	2616(%rbx), %rax
	jae	.LBB2_28
	xorl	%eax, %eax
	lock		cmpxchgq	%r15, 2640(%rbx)
	je	.LBB2_32
.LBB2_31:
	pause
	xorl	%eax, %eax
	lock		cmpxchgq	%r15, 2640(%rbx)
	jne	.LBB2_31
.LBB2_32:
	addq	%r10, %rdx
	addq	$16, %rdx
	leaq	(%rcx,%r13), %rax
	movq	2648(%rbx), %rsi
	cmpq	$63, %rsi
	ja	.LBB2_37
	testq	%rsi, %rsi
	je	.LBB2_25
	leaq	(%rsi,%rsi,4), %rdi
	leaq	(%r14,%rdi,8), %r8
	movq	%rsi, %rdi
.LBB2_35:
	cmpq	%rax, (%r8)
	jbe	.LBB2_26
	decq	%rdi
	movq	32(%r8), %r9
	movq	%r9, 72(%r8)
	movups	(%r8), %xmm0
	movups	16(%r8), %xmm1
	movups	%xmm1, 56(%r8)
	movups	%xmm0, 40(%r8)
	addq	$-40, %r8
	testq	%rdi, %rdi
	jne	.LBB2_35
.LBB2_25:
	xorl	%edi, %edi
.LBB2_26:
	leaq	(%rdi,%rdi,4), %rdi
	movq	%rax, (%rbx,%rdi,8)
	movups	(%rdx), %xmm0
	movups	16(%rdx), %xmm1
	movups	%xmm0, 8(%rbx,%rdi,8)
	movups	%xmm1, 24(%rbx,%rdi,8)
	incq	%rsi
	movq	%rsi, 2648(%rbx)
	jmp	.LBB2_27
.LBB2_37:
	cmpq	2520(%rbx), %rax
	jae	.LBB2_27
	movl	$62, %esi
	movq	%r11, %rdi
	cmpq	%rax, 40(%rdi)
	jbe	.LBB2_42
.LBB2_39:
	leaq	40(%rdi), %r8
	movq	32(%r8), %r9
	movq	%r9, 112(%rdi)
	movups	(%r8), %xmm0
	movups	16(%r8), %xmm1
	movups	%xmm1, 96(%rdi)
	movups	%xmm0, 80(%rdi)
	testq	%rsi, %rsi
	je	.LBB2_43
	cmpq	%rax, (%rdi)
	jbe	.LBB2_44
	movq	32(%rdi), %r8
	movq	%r8, 72(%rdi)
	movups	(%rdi), %xmm0
	movups	16(%rdi), %xmm1
	movups	%xmm1, 56(%rdi)
	movups	%xmm0, 40(%rdi)
	addq	$-80, %rdi
	addq	$-2, %rsi
	cmpq	%rax, 40(%rdi)
	ja	.LBB2_39
.LBB2_42:
	incq	%rsi
	jmp	.LBB2_44
.LBB2_45:
	movq	2632(%rbx), %rax
	testq	%rax, %rax
	movq	(%rsp), %rax
	movq	16(%rsp), %rcx
	je	.LBB2_6
	jmp	.LBB2_14
.LBB2_47:
	movq	2592(%rbx), %rdi
	movl	%ebp, %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB2_48:
	movq	$1, 2632(%rbx)
	jmp	.LBB2_49
.LBB2_13:
	movq	$1, 2632(%rbx)
	movq	(%rsp), %rax
.LBB2_14:
	movq	%rax, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	2592(%rbx), %rdi
	movl	%ebp, %esi
	callq	*_RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated@GOTPCREL(%rip)
.LBB2_49:
	xorl	%eax, %eax
	addq	$24, %rsp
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
	.size	_RNvCs8vZMNLDlXs5_3lib19window_worker_entry, .Lfunc_end2-_RNvCs8vZMNLDlXs5_3lib19window_worker_entry
	.cfi_endproc

	.section	.text.c4_layer_width,"ax",@progbits
	.globl	c4_layer_width
	.p2align 4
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
	.p2align 4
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
	movq	%r9, %r12
	movq	%r8, %r13
	movq	%rdx, %r15
	movq	%rdi, 240(%rsp)
	testq	%rsi, %rsi
	jne	.LBB4_2
	movq	$0, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	movq	$0, _RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip)
.LBB4_2:
	cmpq	$2, %rsi
	movl	$2, %ebp
	cmovbq	%rsi, %rbp
	movq	24(%rcx), %rbx
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 80(%rsp)
	movaps	%xmm0, 448(%rsp)
	movaps	%xmm0, 464(%rsp)
	movaps	%xmm0, 480(%rsp)
	movq	%rsi, 136(%rsp)
	leaq	448(%rsp), %rdi
	movq	%r15, %rsi
	movq	%rcx, 128(%rsp)
	movq	%rcx, %rdx
	movq	%r13, %rcx
	xorl	%r8d, %r8d
	movq	%r12, %r9
	callq	*c4_next_pow_nonce_from_t@GOTPCREL(%rip)
	movq	%r15, %rdx
	movq	480(%rsp), %r14
	incq	%r14
	movq	$-1, %rax
	cmoveq	%rax, %r14
	movq	%r14, %r15
	lock		xaddq	%r15, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	addq	%r14, %r15
	cmovbq	%rax, %r15
	movaps	448(%rsp), %xmm0
	movaps	464(%rsp), %xmm1
	movaps	%xmm1, 512(%rsp)
	movaps	%xmm0, 496(%rsp)
	leaq	816(%rsp), %rdi
	leaq	496(%rsp), %r8
	movq	%rbp, %rsi
	movq	%rdx, 32(%rsp)
	movq	%rbx, 264(%rsp)
	movq	%rbx, %rcx
	callq	_RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes
	movl	$88080384, %eax
	subq	%r15, %rax
	movl	$0, %ecx
	cmovbq	%rcx, %rax
	movq	136(%rsp), %rdi
	movq	%rbp, 272(%rsp)
	movl	%ebp, %ecx
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.0(%rip), %rdx
	movl	(%rdx,%rcx,4), %ecx
	movq	%rcx, 48(%rsp)
	movups	816(%rsp), %xmm0
	movups	832(%rsp), %xmm1
	movaps	%xmm0, 416(%rsp)
	movaps	%xmm1, 432(%rsp)
	movq	848(%rsp), %rdx
	movq	856(%rsp), %rcx
	movq	%rcx, 40(%rsp)
	movq	864(%rsp), %rsi
	movq	872(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	480(%rsp), %r9
	movq	_RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip), %rcx
	movq	%rcx, 104(%rsp)
	testq	%rdi, %rdi
	movq	%r14, 24(%rsp)
	movq	%rdx, 96(%rsp)
	movq	%rsi, 160(%rsp)
	movq	%r9, 152(%rsp)
	je	.LBB4_90
	shrl	$22, %eax
	testq	%rax, %rax
	je	.LBB4_90
	movq	%r15, %r8
	movq	%r13, 112(%rsp)
	incq	%r9
	movq	$-1, %rdx
	cmoveq	%rdx, %r9
	movq	%r9, 144(%rsp)
	movq	104(%rsp), %rsi
	movq	%rsi, %rcx
	addq	$4, %rcx
	cmovbq	%rdx, %rcx
	xorl	%r13d, %r13d
	subq	$13552, %rcx
	cmovbq	%r13, %rcx
	shrq	$3, %rcx
	cmpq	$325, %rcx
	movl	$325, %edx
	cmovbq	%rcx, %rdx
	movl	%edx, %ecx
	leaq	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN(%rip), %rdx
	subq	$8240, %rsi
	cmovbq	%r13, %rsi
	shrq	$5, %rsi
	cmpq	$45, %rsi
	movl	$45, %r9d
	cmovbq	%rsi, %r9
	movq	%r9, 256(%rsp)
	leaq	(%rdx,%rcx,2), %rcx
	movq	%rcx, 248(%rsp)
	movq	48(%rsp), %rcx
	andl	$63, %ecx
	movq	%rcx, 48(%rsp)
	cmpq	$2, %rdi
	adcq	$22, %r13
	movq	32(%rsp), %r15
	movq	%r8, %rbp
	movq	%r12, 120(%rsp)
	jmp	.LBB4_7
	.p2align	4
.LBB4_68:
	movq	16(%rsp), %rbp
.LBB4_6:
	movl	$88080384, %ecx
	subq	%rbp, %rcx
	movl	$0, %eax
	cmovaeq	%rcx, %rax
	shrl	$22, %eax
	movq	120(%rsp), %r12
	je	.LBB4_90
.LBB4_7:
	movq	144(%rsp), %rbx
	imulq	$92, %rax, %rax
	leaq	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN(%rip), %rcx
	addq	%rcx, %rax
	cmpq	$1, 136(%rsp)
	movq	256(%rsp), %rcx
	leaq	-92(%rax,%rcx,2), %rax
	cmovneq	248(%rsp), %rax
	movzwl	(%rax), %eax
	cmpq	%rax, 56(%rsp)
	jb	.LBB4_90
	movq	%rbx, %rcx
	addq	$4194304, %rcx
	movq	$-1, %rax
	cmovbq	%rax, %rcx
	movq	%rcx, 144(%rsp)
	movq	%rcx, %rax
	movq	48(%rsp), %rcx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB4_90
	movq	%rbp, 16(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	leaq	784(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	$0, 496(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -264(%rax)
	movups	%xmm0, -280(%rax)
	movq	$0, 536(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -224(%rax)
	movups	%xmm0, -240(%rax)
	movq	$0, 576(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -184(%rax)
	movups	%xmm0, -200(%rax)
	movq	$0, 616(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -144(%rax)
	movups	%xmm0, -160(%rax)
	movq	$0, 656(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -104(%rax)
	movups	%xmm0, -120(%rax)
	movq	$0, 696(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -64(%rax)
	movups	%xmm0, -80(%rax)
	movq	$0, 736(%rsp)
	movaps	64(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movups	%xmm1, -24(%rax)
	movups	%xmm0, -40(%rax)
	movq	$0, 776(%rsp)
	movq	128(%rsp), %rax
	movq	184(%rax), %rax
	movq	$-1, 208(%rsp)
	leaq	216(%rsp), %rcx
	xorps	%xmm0, %xmm0
	movups	%xmm0, (%rcx)
	movq	%r12, (%rsp)
	movl	$32, %ecx
	movl	$4194304, %r9d
	leaq	208(%rsp), %rdi
	movq	%r15, %rsi
	movq	112(%rsp), %rdx
	movq	%rbx, %r8
	callq	*%rax
	movq	208(%rsp), %r14
	cmpq	$-1, %r14
	je	.LBB4_15
	movq	216(%rsp), %rbx
	movq	224(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r12d
	cmovbq	%rax, %r12
	testq	%rax, %rax
	je	.LBB4_12
	leaq	(,%r12,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	496(%rsp), %rdi
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
.LBB4_12:
	testq	%r14, %r14
	je	.LBB4_20
	testq	%rbx, %rbx
	movq	16(%rsp), %rbp
	je	.LBB4_21
	movq	%rbx, %rdi
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB4_21
	.p2align	4
.LBB4_15:
	testq	%r15, %r15
	je	.LBB4_5
	movq	128(%rsp), %rax
	movq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %rcx
	cmpq	%rcx, 104(%rax)
	jne	.LBB4_5
	movq	(%r15), %r14
	testq	%r14, %r14
	je	.LBB4_5
	addq	$16, %r14
	movl	$2560, %edx
	movq	pthread_create@GOTPCREL(%rip), %rbp
	leaq	816(%rsp), %r12
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%r14, 3408(%rsp)
	movq	112(%rsp), %rax
	movups	(%rax), %xmm0
	movups	16(%rax), %xmm1
	leaq	3376(%rsp), %rax
	movups	%xmm0, (%rax)
	movups	%xmm1, 16(%rax)
	movq	%rbx, 3416(%rsp)
	movq	%r12, %r14
	leaq	_RNvCs8vZMNLDlXs5_3lib19window_worker_entry(%rip), %r12
	movq	$256, 3424(%rsp)
	movq	120(%rsp), %rcx
	movq	%rcx, 3432(%rsp)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 80(%rax)
	movups	%xmm0, 64(%rax)
	movaps	%xmm0, 368(%rsp)
	movaps	%xmm0, 352(%rsp)
	movaps	%xmm0, 336(%rsp)
	movaps	%xmm0, 320(%rsp)
	movaps	%xmm0, 304(%rsp)
	movaps	%xmm0, 288(%rsp)
	leaq	288(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbp
	testl	%eax, %eax
	je	.LBB4_71
	movq	$1, 3448(%rsp)
	jmp	.LBB4_85
.LBB4_20:
	movq	16(%rsp), %rbp
.LBB4_21:
	leaq	816(%rsp), %rdi
.LBB4_22:
	movq	24(%rsp), %rax
	addq	$4194304, %rax
	movq	$-1, %rcx
	cmovbq	%rcx, %rax
	movq	%rax, 24(%rsp)
	addq	$4194304, %rbp
	cmovbq	%rcx, %rbp
	movq	%rbp, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	testq	%r12, %r12
	je	.LBB4_6
	movq	%rbp, 16(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB4_27
	.p2align	4
.LBB4_24:
	movaps	384(%rsp), %xmm0
	movaps	400(%rsp), %xmm1
	movaps	%xmm1, 432(%rsp)
	movaps	%xmm0, 416(%rsp)
	movq	168(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	%rbx, 40(%rsp)
	movq	280(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	%rbp, 152(%rsp)
	movq	%r15, 56(%rsp)
.LBB4_25:
	movq	32(%rsp), %r15
.LBB4_26:
	decq	%r12
	addq	$40, %r14
	testq	%r12, %r12
	leaq	816(%rsp), %rdi
	je	.LBB4_68
.LBB4_27:
	cmpq	$320, %r14
	je	.LBB4_68
	movq	496(%rsp,%r14), %rbp
	movups	504(%rsp,%r14), %xmm0
	movaps	%xmm0, 208(%rsp)
	movups	520(%rsp,%r14), %xmm0
	movaps	%xmm0, 224(%rsp)
	movq	%rbp, %rax
	movq	48(%rsp), %rcx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB4_68
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 848(%rsp)
	movaps	%xmm0, 832(%rsp)
	movaps	%xmm0, 816(%rsp)
	movq	$0, 864(%rsp)
	movq	%r15, %rsi
	movq	264(%rsp), %rdx
	movq	272(%rsp), %r15
	movq	%r15, %rcx
	leaq	208(%rsp), %r8
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	816(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	824(%rsp), %rbx
	movq	832(%rsp), %rcx
	leaq	3376(%rsp), %rax
	movups	-2536(%rax), %xmm0
	movups	-2520(%rax), %xmm1
	movaps	%xmm1, 304(%rsp)
	movaps	%xmm0, 288(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 176(%rsp)
	movq	$0, 192(%rsp)
	leaq	176(%rsp), %rdi
	movq	%r15, %rsi
	movq	%rbx, %rdx
	movq	%rcx, 280(%rsp)
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	192(%rsp), %rax
	testq	%rax, %rax
	je	.LBB4_37
	movq	184(%rsp), %rcx
	shlq	$3, %rax
	testq	%r15, %r15
	je	.LBB4_38
	cmpq	$1, %r15
	jne	.LBB4_43
	xorl	%edx, %edx
	xorl	%r15d, %r15d
	jmp	.LBB4_34
	.p2align	4
.LBB4_33:
	addq	%rsi, %r15
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB4_58
.LBB4_34:
	movq	(%rcx,%rdx), %rdi
	movl	$32, %esi
	cmpq	$2, %rdi
	jb	.LBB4_33
	bsrq	%rdi, %rsi
	movq	%r13, %r8
	subq	%rsi, %r8
	movl	$0, %edi
	cmovaeq	%r8, %rdi
	movl	$29, %esi
	cmpq	$5, %rdi
	jb	.LBB4_33
	cmpq	$11, %rdi
	movl	$31, %esi
	sbbq	$0, %rsi
	jmp	.LBB4_33
	.p2align	4
.LBB4_37:
	xorl	%r15d, %r15d
	jmp	.LBB4_58
.LBB4_38:
	xorl	%edx, %edx
	jmp	.LBB4_40
	.p2align	4
.LBB4_39:
	addq	%rsi, %r15
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB4_58
.LBB4_40:
	movq	(%rcx,%rdx), %rdi
	movl	$32, %esi
	cmpq	$2, %rdi
	jb	.LBB4_39
	bsrq	%rdi, %rsi
	movq	%r13, %r8
	subq	%rsi, %r8
	movl	$0, %edi
	cmovaeq	%r8, %rdi
	movl	$29, %esi
	cmpq	$7, %rdi
	jb	.LBB4_39
	cmpq	$14, %rdi
	movl	$31, %esi
	sbbq	$0, %rsi
	jmp	.LBB4_39
.LBB4_43:
	addq	$-8, %rax
	je	.LBB4_54
	movq	%rax, %rdx
	shrq	$3, %rdx
	incq	%rdx
	andq	$-2, %rdx
	xorl	%r15d, %r15d
	jmp	.LBB4_46
	.p2align	4
.LBB4_45:
	addq	%rdi, %r15
	addq	%rcx, %r15
	leaq	16(%rsi), %rcx
	addq	$-2, %rdx
	je	.LBB4_52
.LBB4_46:
	movq	%rcx, %rsi
	movq	(%rcx), %r8
	movl	$32, %ecx
	movl	$32, %edi
	cmpq	$2, %r8
	jb	.LBB4_49
	bsrq	%r8, %r8
	movl	$29, %edi
	cmpq	%r8, %r13
	jbe	.LBB4_49
	cmpl	$15, %r8d
	movl	$0, %edi
	adcq	$30, %rdi
.LBB4_49:
	movq	8(%rsi), %r8
	cmpq	$2, %r8
	jb	.LBB4_45
	bsrq	%r8, %r8
	movl	$29, %ecx
	cmpq	%r8, %r13
	jbe	.LBB4_45
	cmpl	$15, %r8d
	movl	$0, %ecx
	adcq	$30, %rcx
	jmp	.LBB4_45
.LBB4_52:
	testb	$8, %al
	jne	.LBB4_58
	addq	$16, %rsi
	movq	%rsi, %rcx
	movq	(%rcx), %rcx
	movl	$32, %eax
	cmpq	$2, %rcx
	jae	.LBB4_55
	jmp	.LBB4_57
.LBB4_54:
	xorl	%r15d, %r15d
	movq	(%rcx), %rcx
	movl	$32, %eax
	cmpq	$2, %rcx
	jb	.LBB4_57
.LBB4_55:
	bsrq	%rcx, %rcx
	movl	$29, %eax
	cmpq	%rcx, %r13
	jbe	.LBB4_57
	cmpl	$15, %ecx
	movl	$0, %eax
	adcq	$30, %rax
.LBB4_57:
	addq	%rax, %r15
	.p2align	4
.LBB4_58:
	cmpq	$0, 176(%rsp)
	je	.LBB4_60
	movq	184(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB4_60:
	movaps	288(%rsp), %xmm0
	movaps	304(%rsp), %xmm1
	movaps	%xmm1, 400(%rsp)
	movaps	%xmm0, 384(%rsp)
	cmpq	56(%rsp), %r15
	jae	.LBB4_64
	cmpq	$0, 96(%rsp)
	je	.LBB4_24
	cmpq	$0, 40(%rsp)
	je	.LBB4_24
	movq	40(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB4_24
	.p2align	4
.LBB4_64:
	cmpq	$0, 168(%rsp)
	je	.LBB4_25
	testq	%rbx, %rbx
	movq	32(%rsp), %r15
	je	.LBB4_26
	movq	%rbx, %rdi
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB4_26
.LBB4_71:
	leaq	296(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	movq	%rbp, %rbx
	callq	*%rbp
	movl	$1, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	304(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$2, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	312(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$3, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	320(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$4, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	328(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$5, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	336(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$6, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	344(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$7, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	352(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$8, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	360(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$9, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	368(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$10, %ebp
	testl	%eax, %eax
	jne	.LBB4_82
	leaq	376(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$11, %ebp
	testl	%eax, %eax
	je	.LBB4_89
.LBB4_82:
	movq	$1, 3448(%rsp)
.LBB4_83:
	xorl	%r14d, %r14d
	leaq	384(%rsp), %r12
	movq	pthread_join@GOTPCREL(%rip), %rbx
	.p2align	4
.LBB4_84:
	movq	$0, 384(%rsp)
	movq	288(%rsp,%r14,8), %rdi
	movq	%r12, %rsi
	callq	*%rbx
	incq	%r14
	cmpq	%r14, %rbp
	jne	.LBB4_84
.LBB4_85:
	movq	3448(%rsp), %rax
	testq	%rax, %rax
	je	.LBB4_86
	.p2align	4
.LBB4_5:
	movq	24(%rsp), %rax
	addq	$4194304, %rax
	movq	$-1, %rcx
	cmovbq	%rcx, %rax
	movq	%rax, 24(%rsp)
	movq	16(%rsp), %rbp
	addq	$4194304, %rbp
	cmovbq	%rcx, %rbp
	movq	%rbp, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	jmp	.LBB4_6
.LBB4_86:
	movq	3464(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r12d
	cmovbq	%rax, %r12
	testq	%rax, %rax
	leaq	816(%rsp), %rdi
	je	.LBB4_88
	leaq	(,%r12,8), %rax
	leaq	(%rax,%rax,4), %rdx
	movq	%rdi, %rbx
	leaq	496(%rsp), %rdi
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbx, %rdi
.LBB4_88:
	movq	16(%rsp), %rbp
	jmp	.LBB4_22
.LBB4_89:
	movl	$12, %ebp
	jmp	.LBB4_83
.LBB4_90:
	movq	104(%rsp), %rcx
	movq	56(%rsp), %rdx
	addq	%rdx, %rcx
	movq	$-1, %rax
	cmovbq	%rax, %rcx
	movq	%rcx, _RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip)
	movaps	416(%rsp), %xmm0
	movaps	432(%rsp), %xmm1
	movq	240(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	152(%rsp), %rcx
	movq	%rcx, 32(%rax)
	movq	24(%rsp), %rcx
	movq	%rcx, 40(%rax)
	movq	%rdx, 48(%rax)
	movq	96(%rsp), %rcx
	movq	%rcx, 56(%rax)
	movq	40(%rsp), %rcx
	movq	%rcx, 64(%rax)
	movq	160(%rsp), %rcx
	movq	%rcx, 72(%rax)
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
.Lfunc_end4:
	.size	c4_select_ticket, .Lfunc_end4-c4_select_ticket
	.cfi_endproc

	.section	.text.c4_service_pow_parallel,"ax",@progbits
	.globl	c4_service_pow_parallel
	.p2align 4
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
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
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
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$1, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	160(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$2, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	168(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$3, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	176(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$4, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	184(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$5, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	192(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$6, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	200(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$7, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	208(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$8, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	216(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$9, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	224(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$10, %r12d
	testl	%eax, %eax
	jne	.LBB5_11
	leaq	232(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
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

	.type	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN:
	.ascii	"\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\3774\0314\0314\0314\031\024\031\024\031\024\031\024\031\024\0314\0314\0314\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\3774\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\024\031\024\031\024\031\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\024\031\024\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\334\030\334\030\334\030\334\030\274\030\274\030\274\030\274\030\274\030\334\030\334\030\334\030\334\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030\274\030\274\030\274\030\274\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030|\030|\030|\030\234\030\234\030\234\030\234\030\234\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\234\030\234\030\234\030\234\030\234\030\234\030|\030|\030|\030|\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030|\030|\030|\030|\030|\030|\030|\030|\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030|\030|\030|\030|\030|\030|\030\\\030\\\030\\\030\\\030<\030<\030<\030<\030<\030<\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030|\030|\030|\030\\\030\\\030\\\030\\\030<\030<\030$\030$\030$\030$\030<\030<\030<\030<\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030<\030<\030$\030$\030\034\030\034\030\034\030$\030$\030<\030<\030<\030<\030<\030<\030<\030\\\030\\\030\\\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030\\\030\\\030\\\030\\\030\\\030\\\030\\\030<\030<\030$\030\034\030\034\030\034\030\034\030\034\030\034\030$\030$\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030\\\030\\\030\\\030\\\030<\030<\030<\030$\030\034\030\034\030\004\030\004\030\034\030\034\030\034\030\034\030$\030$\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030<\030\\\030<\030<\030<\030$\030\034\030\034\030\004\030\004\030\004\030\004\030\004\030\034\030\034\030\034\030$\030$\030$\030$\030<\030<\030<\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030<\030<\030<\030<\030<\030<\030<\030<\030$\030\034\030\034\030\004\030\004\030\004\030\004\030\004\030\004\030\034\030\034\030\034\030\034\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030$\030<\030<\030<\030<\030<\030<\030$\030\034\030\034\030\004\030\004\030\004\030\004\030\004\030\004\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030$\030$\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030$\030$\030$\030<\030<\030<\030$\030$\030\034\030\004\030\004\030\004\030\004\030\004\030\004\030\004\030\004\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030$\030<\030<\030<\030$\030\034\030\034\030\004\030\004\030\004\030\344\027\344\027\004\030\004\030\004\030\004\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030$\030$\030<\030$\030\034\030\034\030\004\030\004\030\004\030\344\027\344\027\004\030\004\030\004\030\004\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030"
	.size	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN, 1932

	.type	_RNvCs8vZMNLDlXs5_3lib11USED_HASHES,@object
	.section	.bss._RNvCs8vZMNLDlXs5_3lib11USED_HASHES,"aw",@nobits
	.p2align	3, 0x0
_RNvCs8vZMNLDlXs5_3lib11USED_HASHES:
	.zero	8
	.size	_RNvCs8vZMNLDlXs5_3lib11USED_HASHES, 8

	.type	_RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0,@object
	.section	.bss._RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0,"aw",@nobits
	.p2align	3, 0x0
_RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0:
	.quad	0
	.size	_RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0, 8

	.type	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib8LAST_MIN,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib8LAST_MIN:
	.ascii	"\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\204\022|\022t\022t\022d\022\\\022T\022T\022D\022<\0224\0224\022$\022\034\022\034\022\034\022$\022D\022T\022T\022T\022d\022d\022d\022t\022t\022t\022t\022t\022|\022|\022|\022|\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022\214\022"
	.size	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN, 652

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.0,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.0,"a",@progbits
	.p2align	2, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.0:
	.asciz	"#\000\000\000%\000\000\000\"\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.0, 12

	.ident	"rustc version 1.99.0 (b940084d7 2026-09-28)"
	.section	".note.GNU-stack","",@progbits
