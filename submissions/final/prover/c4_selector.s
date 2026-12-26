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
	movq	%rsi, %r12
	movq	%rdi, %rbx
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 96(%rsp)
	movaps	%xmm0, 80(%rsp)
	movaps	%xmm0, 64(%rsp)
	movq	$0, 112(%rsp)
	leaq	64(%rsp), %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	movq	%r12, %rcx
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	64(%rsp), %r13
	movq	72(%rsp), %r14
	movq	80(%rsp), %r15
	movups	104(%rsp), %xmm0
	movaps	%xmm0, 144(%rsp)
	movups	88(%rsp), %xmm0
	movaps	%xmm0, 128(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 32(%rsp)
	movq	$0, 48(%rsp)
	leaq	32(%rsp), %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	48(%rsp), %rax
	testq	%rax, %rax
	je	.LBB1_1
	movq	40(%rsp), %rcx
	shlq	$3, %rax
	cmpq	$3, %r12
	movl	$2, %edx
	cmovbq	%r12, %rdx
	jae	.LBB1_3
	xorl	%ebp, %ebp
	movl	$29, %esi
	xorl	%edi, %edi
	jmp	.LBB1_8
	.p2align	4
.LBB1_10:
	addq	%r8, %rbp
	addq	$8, %rdi
	cmpq	%rdi, %rax
	je	.LBB1_11
.LBB1_8:
	movq	(%rcx,%rdi), %r9
	movl	$32, %r8d
	cmpq	$2, %r9
	jb	.LBB1_10
	bsrq	%r9, %r8
	movq	$24, 8(%rsp)
	movq	$23, 16(%rsp)
	movq	$22, 24(%rsp)
	movq	8(%rsp,%rdx,8), %r9
	subq	%r8, %r9
	movl	$0, %r10d
	cmovaeq	%r9, %r10
	movq	$8, 8(%rsp)
	movq	$4, 16(%rsp)
	movq	$1, 24(%rsp)
	movq	8(%rsp,%r12,8), %r9
	movq	$14, 8(%rsp)
	movq	$11, 16(%rsp)
	movq	$8, 24(%rsp)
	cmpq	8(%rsp,%r12,8), %r10
	movl	$31, %r8d
	sbbq	$0, %r8
	cmpq	%r9, %r10
	cmovbq	%rsi, %r8
	jmp	.LBB1_10
.LBB1_1:
	xorl	%ebp, %ebp
.LBB1_11:
	cmpq	$0, 32(%rsp)
	je	.LBB1_13
	movq	40(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB1_13:
	movaps	128(%rsp), %xmm0
	movaps	144(%rsp), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	movq	%r13, 32(%rbx)
	movq	%r14, 40(%rbx)
	movq	%r15, 48(%rbx)
	movq	%rbp, 56(%rbx)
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
	retq
.LBB1_3:
	.cfi_def_cfa_offset 224
	xorl	%ebp, %ebp
	movl	$29, %esi
	xorl	%edi, %edi
	jmp	.LBB1_4
	.p2align	4
.LBB1_6:
	addq	%r8, %rbp
	addq	$8, %rdi
	cmpq	%rdi, %rax
	je	.LBB1_11
.LBB1_4:
	movq	(%rcx,%rdi), %r9
	movl	$32, %r8d
	cmpq	$2, %r9
	jb	.LBB1_6
	bsrq	%r9, %r9
	movq	$24, 8(%rsp)
	movq	$23, 16(%rsp)
	movq	$22, 24(%rsp)
	movq	8(%rsp,%rdx,8), %r10
	movq	%r10, %r8
	subq	%r9, %r8
	movl	$0, %r11d
	cmovaeq	%r8, %r11
	cmpq	$8, %r11
	movl	$31, %r8d
	sbbq	$0, %r8
	cmpq	%r9, %r10
	cmovbeq	%rsi, %r8
	jmp	.LBB1_6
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
	jb	.LBB3_4
	bsrq	%rsi, %rdx
	movq	$24, -24(%rsp)
	movq	$23, -16(%rsp)
	movq	$22, -8(%rsp)
	cmpq	$3, %rdi
	movl	$2, %ecx
	movl	$2, %eax
	cmovbq	%rdi, %rax
	movq	-24(%rsp,%rax,8), %rsi
	xorl	%eax, %eax
	subq	%rdx, %rsi
	cmovaeq	%rsi, %rax
	movq	$8, -24(%rsp)
	movq	$4, -16(%rsp)
	movq	$1, -8(%rsp)
	movl	$1, %edx
	cmpq	$2, %rdi
	ja	.LBB3_3
	movq	-24(%rsp,%rdi,8), %rdx
	movq	%rdi, %rcx
.LBB3_3:
	movq	$14, -24(%rsp)
	movq	$11, -16(%rsp)
	movq	$8, -8(%rsp)
	cmpq	-24(%rsp,%rcx,8), %rax
	movl	$31, %ecx
	sbbq	$0, %rcx
	cmpq	%rdx, %rax
	movl	$29, %eax
	cmovaeq	%rcx, %rax
.LBB3_4:
	retq
.Lfunc_end3:
	.size	c4_layer_width, .Lfunc_end3-c4_layer_width
	.cfi_endproc

	.section	.text.c4_poly_pack,"ax",@progbits
	.globl	c4_poly_pack
	.p2align 4
	.type	c4_poly_pack,@function
c4_poly_pack:
	.cfi_startproc
	xorl	%eax, %eax
	testq	%rdx, %rdx
	je	.LBB4_18
	testq	%rdi, %rdi
	je	.LBB4_18
	cmpq	$20728, %rsi
	jb	.LBB4_18
	cmpq	$334, %rcx
	jb	.LBB4_18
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
	leaq	_RNvCs8vZMNLDlXs5_3lib13POLY_SEGMENTS(%rip), %r13
	xorl	%ebp, %ebp
.LBB4_5:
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
	jmp	.LBB4_7
	.p2align	4
.LBB4_6:
	decq	%r9
	addq	$56, %rcx
	cmpq	%r9, %rbx
	je	.LBB4_16
.LBB4_7:
	cmpq	%r8, (%r14,%rcx)
	jne	.LBB4_6
	movq	-8(%r14,%rcx), %r10
	movdqu	(%r10), %xmm0
	movdqu	16(%r10), %xmm1
	pcmpeqb	112(%rsp), %xmm1
	pcmpeqb	96(%rsp), %xmm0
	pand	%xmm1, %xmm0
	pmovmskb	%xmm0, %r10d
	cmpl	$65535, %r10d
	jne	.LBB4_6
	cmpq	%r9, %rbx
	je	.LBB4_16
	testq	%r9, %r9
	je	.LBB4_12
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
.LBB4_12:
	incq	%rbx
	addq	$56, %r14
	cmpq	$666, %r15
	jne	.LBB4_5
	cmpq	$2144, 18664(%rdx)
	jne	.LBB4_16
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
	je	.LBB4_20
.LBB4_16:
	xorl	%eax, %eax
.LBB4_17:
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
.LBB4_18:
	retq
.LBB4_20:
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
	jmp	.LBB4_17
.Lfunc_end4:
	.size	c4_poly_pack, .Lfunc_end4-c4_poly_pack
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
	subq	$3464, %rsp
	.cfi_def_cfa_offset 3520
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r15
	movq	%rdx, %r14
	movq	%rdi, 264(%rsp)
	testq	%rsi, %rsi
	jne	.LBB5_2
	movq	$0, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	movq	$0, _RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip)
.LBB5_2:
	cmpq	$2, %rsi
	movl	$2, %ebp
	cmovbq	%rsi, %rbp
	movq	24(%rcx), %rbx
	movl	%ebp, %eax
	leaq	.Lanon.fdb0ea7d801f7fa7050a8676c332d1e6.0(%rip), %rdx
	movl	(%rdx,%rax,4), %eax
	movq	%rax, 16(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 48(%rsp)
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 432(%rsp)
	movaps	%xmm0, 448(%rsp)
	movaps	%xmm0, 464(%rsp)
	leaq	432(%rsp), %rdi
	movq	%r14, %rsi
	movq	%rcx, 152(%rsp)
	movq	%rcx, %rdx
	movq	%r8, 144(%rsp)
	movq	%r8, %rcx
	xorl	%r8d, %r8d
	movq	%r15, %r9
	callq	*c4_next_pow_nonce_from_t@GOTPCREL(%rip)
	movq	464(%rsp), %r13
	incq	%r13
	movq	$-1, %r12
	cmoveq	%r12, %r13
	movq	%r13, %rax
	lock		xaddq	%rax, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	addq	%r13, %rax
	cmovbq	%r12, %rax
	movaps	432(%rsp), %xmm0
	movaps	448(%rsp), %xmm1
	movaps	%xmm1, 496(%rsp)
	movaps	%xmm0, 480(%rsp)
	leaq	800(%rsp), %rdi
	leaq	480(%rsp), %r8
	movq	%rbp, %rsi
	movq	%r14, 8(%rsp)
	movq	%r14, %rdx
	movq	%rbx, 288(%rsp)
	movq	%rbx, %rcx
	movq	%rax, %rbx
	callq	_RNvCs8vZMNLDlXs5_3lib17eval_ticket_bytes
	movups	800(%rsp), %xmm0
	movups	816(%rsp), %xmm1
	movaps	%xmm0, 400(%rsp)
	movaps	%xmm1, 416(%rsp)
	movq	832(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	840(%rsp), %rax
	movq	%rax, 136(%rsp)
	movq	848(%rsp), %rax
	movq	%rax, 176(%rsp)
	movq	856(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	464(%rsp), %rdx
	movq	_RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip), %rcx
	movl	$89128960, %eax
	subq	%rbx, %rax
	movl	$0, %esi
	cmovbq	%rsi, %rax
	shrl	$20, %eax
	movq	%rcx, 256(%rsp)
	movq	%rdx, 168(%rsp)
	je	.LBB5_71
	movq	%rbx, 24(%rsp)
	incq	%rdx
	cmoveq	%r12, %rdx
	movq	%rdx, 160(%rsp)
	addq	$4, %rcx
	cmovbq	%r12, %rcx
	xorl	%edx, %edx
	movq	%rcx, %rsi
	subq	$7952, %rsi
	cmovbq	%rdx, %rsi
	shrq	$3, %rsi
	cmpq	$180, %rsi
	movl	$180, %edi
	cmovbq	%rsi, %rdi
	movq	%rdi, 280(%rsp)
	subq	$13432, %rcx
	cmovbq	%rdx, %rcx
	shrq	$3, %rcx
	cmpq	$339, %rcx
	movl	$339, %edx
	cmovbq	%rcx, %rdx
	movq	%rdx, 272(%rsp)
	movq	16(%rsp), %rcx
	andl	$63, %ecx
	movq	%r15, 32(%rsp)
	movq	8(%rsp), %rbx
	movq	$-1, %r14
	movq	%rcx, 16(%rsp)
	jmp	.LBB5_7
	.p2align	4
.LBB5_4:
	movq	32(%rsp), %r15
	movq	120(%rsp), %r13
.LBB5_5:
	movq	24(%rsp), %rax
.LBB5_6:
	movl	$89128960, %edx
	movq	%rax, 24(%rsp)
	subq	%rax, %rdx
	movl	$0, %eax
	cmovaeq	%rdx, %rax
	shrl	$20, %eax
	je	.LBB5_72
.LBB5_7:
	movq	160(%rsp), %r12
	cmpq	$1, %rbp
	je	.LBB5_10
	testq	%rbp, %rbp
	jne	.LBB5_11
	leaq	_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN(%rip), %rdx
	leaq	(%rdx,%rax,2), %rax
	addq	$-2, %rax
	movzwl	(%rax), %eax
	cmpq	%rax, 40(%rsp)
	jae	.LBB5_12
	jmp	.LBB5_72
	.p2align	4
.LBB5_10:
	imulq	$362, %rax, %rax
	leaq	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN(%rip), %rdx
	addq	%rdx, %rax
	movq	280(%rsp), %rdx
	leaq	(%rax,%rdx,2), %rax
	addq	$-362, %rax
	movzwl	(%rax), %eax
	cmpq	%rax, 40(%rsp)
	jae	.LBB5_12
	jmp	.LBB5_72
	.p2align	4
.LBB5_11:
	imulq	$680, %rax, %rax
	leaq	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN(%rip), %rdx
	addq	%rdx, %rax
	movq	272(%rsp), %rdx
	leaq	(%rax,%rdx,2), %rax
	addq	$-680, %rax
	movzwl	(%rax), %eax
	cmpq	%rax, 40(%rsp)
	jb	.LBB5_72
.LBB5_12:
	movq	%r12, %rdx
	addq	$1048576, %rdx
	cmovbq	%r14, %rdx
	movq	%rdx, %rax
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB5_72
	movq	%rdx, 160(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	leaq	768(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	$0, 480(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -264(%rax)
	movups	%xmm0, -280(%rax)
	movq	$0, 520(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -224(%rax)
	movups	%xmm0, -240(%rax)
	movq	$0, 560(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -184(%rax)
	movups	%xmm0, -200(%rax)
	movq	$0, 600(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -144(%rax)
	movups	%xmm0, -160(%rax)
	movq	$0, 640(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -104(%rax)
	movups	%xmm0, -120(%rax)
	movq	$0, 680(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -64(%rax)
	movups	%xmm0, -80(%rax)
	movq	$0, 720(%rsp)
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
	movups	%xmm1, -24(%rax)
	movups	%xmm0, -40(%rax)
	movq	$0, 760(%rsp)
	movq	152(%rsp), %rax
	movq	184(%rax), %rax
	movq	$-1, 224(%rsp)
	xorps	%xmm0, %xmm0
	leaq	232(%rsp), %rcx
	movups	%xmm0, (%rcx)
	movq	%r15, (%rsp)
	movl	$32, %ecx
	movl	$1048576, %r9d
	leaq	224(%rsp), %rdi
	movq	%rbx, %rsi
	movq	144(%rsp), %rdx
	movq	%r12, %r8
	callq	*%rax
	movq	224(%rsp), %r14
	cmpq	$-1, %r14
	je	.LBB5_20
	movq	232(%rsp), %rbx
	movq	240(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r15d
	cmovbq	%rax, %r15
	testq	%rax, %rax
	je	.LBB5_16
	leaq	(,%r15,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	480(%rsp), %rdi
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
.LBB5_16:
	testq	%r14, %r14
	je	.LBB5_25
	testq	%rbx, %rbx
	movq	$-1, %r14
	je	.LBB5_19
	movq	%rbx, %rdi
	callq	*free@GOTPCREL(%rip)
.LBB5_19:
	movq	8(%rsp), %rbx
	jmp	.LBB5_26
	.p2align	4
.LBB5_20:
	testq	%rbx, %rbx
	movq	$-1, %r14
	je	.LBB5_67
	movq	152(%rsp), %rax
	movq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %rcx
	cmpq	%rcx, 104(%rax)
	jne	.LBB5_67
	movq	8(%rsp), %rax
	movq	(%rax), %rbx
	testq	%rbx, %rbx
	je	.LBB5_67
	addq	$16, %rbx
	movl	$2560, %edx
	leaq	800(%rsp), %r14
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%rbx, 3392(%rsp)
	movq	144(%rsp), %rax
	movups	(%rax), %xmm0
	movups	16(%rax), %xmm1
	leaq	3360(%rsp), %rax
	movups	%xmm0, (%rax)
	movups	%xmm1, 16(%rax)
	movq	%r12, 3400(%rsp)
	movq	$64, 3408(%rsp)
	movq	%r15, 3416(%rsp)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 80(%rax)
	movups	%xmm0, 64(%rax)
	movaps	%xmm0, 384(%rsp)
	movaps	%xmm0, 368(%rsp)
	movaps	%xmm0, 352(%rsp)
	movaps	%xmm0, 336(%rsp)
	movaps	%xmm0, 320(%rsp)
	movaps	%xmm0, 304(%rsp)
	leaq	304(%rsp), %rdi
	xorl	%esi, %esi
	leaq	_RNvCs8vZMNLDlXs5_3lib19window_worker_entry(%rip), %r12
	movq	%r12, %rdx
	movq	%r14, %rcx
	movq	pthread_create@GOTPCREL(%rip), %rbx
	callq	*%rbx
	testl	%eax, %eax
	je	.LBB5_51
	movq	$1, 3432(%rsp)
	jmp	.LBB5_65
.LBB5_25:
	movq	8(%rsp), %rbx
	movq	$-1, %r14
.LBB5_26:
	movq	16(%rsp), %rcx
	addq	$1048576, %r13
	cmovbq	%r14, %r13
	movq	24(%rsp), %rax
	addq	$1048576, %rax
	cmovbq	%r14, %rax
	movq	%rax, 24(%rsp)
	movq	%rax, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	testq	%r15, %r15
	je	.LBB5_49
	movq	%r13, 120(%rsp)
	xorl	%r13d, %r13d
	jmp	.LBB5_31
	.p2align	4
.LBB5_28:
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movaps	%xmm1, 416(%rsp)
	movaps	%xmm0, 400(%rsp)
	movq	184(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	%r12, 136(%rsp)
	movq	296(%rsp), %rax
	movq	%rax, 176(%rsp)
	movq	%r14, 168(%rsp)
	movq	%rbx, 40(%rsp)
	movq	8(%rsp), %rbx
	movq	$-1, %r14
.LBB5_29:
	movq	16(%rsp), %rcx
.LBB5_30:
	decq	%r15
	addq	$40, %r13
	testq	%r15, %r15
	je	.LBB5_4
.LBB5_31:
	cmpq	$320, %r13
	je	.LBB5_4
	movq	480(%rsp,%r13), %r14
	movups	488(%rsp,%r13), %xmm0
	movaps	%xmm0, 224(%rsp)
	movups	504(%rsp,%r13), %xmm0
	movaps	%xmm0, 240(%rsp)
	movq	%r14, %rax
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB5_50
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 832(%rsp)
	movaps	%xmm0, 816(%rsp)
	movaps	%xmm0, 800(%rsp)
	movq	$0, 848(%rsp)
	leaq	800(%rsp), %rdi
	movq	%rbx, %rsi
	movq	288(%rsp), %rdx
	movq	%rbp, %rcx
	leaq	224(%rsp), %r8
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	800(%rsp), %rax
	movq	%rax, 184(%rsp)
	movq	808(%rsp), %r12
	movq	816(%rsp), %rcx
	leaq	3360(%rsp), %rax
	movups	-2536(%rax), %xmm0
	movups	-2520(%rax), %xmm1
	movaps	%xmm1, 320(%rsp)
	movaps	%xmm0, 304(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 192(%rsp)
	movq	$0, 208(%rsp)
	leaq	192(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%r12, %rdx
	movq	%rcx, 296(%rsp)
	callq	*_RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated@GOTPCREL(%rip)
	movq	208(%rsp), %rax
	testq	%rax, %rax
	je	.LBB5_38
	movq	200(%rsp), %rcx
	shlq	$3, %rax
	xorl	%edx, %edx
	xorl	%ebx, %ebx
	movl	$29, %r9d
	jmp	.LBB5_36
	.p2align	4
.LBB5_35:
	addq	%rsi, %rbx
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB5_39
.LBB5_36:
	movq	(%rcx,%rdx), %rdi
	movl	$32, %esi
	cmpq	$2, %rdi
	jb	.LBB5_35
	bsrq	%rdi, %rsi
	movq	$24, 80(%rsp)
	movq	$23, 88(%rsp)
	movq	$22, 96(%rsp)
	movq	80(%rsp,%rbp,8), %rdi
	subq	%rsi, %rdi
	movl	$0, %r8d
	cmovaeq	%rdi, %r8
	movq	$8, 80(%rsp)
	movq	$4, 88(%rsp)
	movq	$1, 96(%rsp)
	movq	80(%rsp,%rbp,8), %rdi
	movq	$14, 80(%rsp)
	movq	$11, 88(%rsp)
	movq	$8, 96(%rsp)
	cmpq	80(%rsp,%rbp,8), %r8
	movl	$31, %esi
	sbbq	$0, %rsi
	cmpq	%rdi, %r8
	cmovbq	%r9, %rsi
	jmp	.LBB5_35
	.p2align	4
.LBB5_38:
	xorl	%ebx, %ebx
.LBB5_39:
	cmpq	$0, 192(%rsp)
	je	.LBB5_41
	movq	200(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB5_41:
	movaps	304(%rsp), %xmm0
	movaps	320(%rsp), %xmm1
	movaps	%xmm1, 96(%rsp)
	movaps	%xmm0, 80(%rsp)
	cmpq	40(%rsp), %rbx
	jae	.LBB5_45
	cmpq	$0, 128(%rsp)
	movq	136(%rsp), %rdi
	je	.LBB5_28
	testq	%rdi, %rdi
	je	.LBB5_28
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB5_28
	.p2align	4
.LBB5_45:
	cmpq	$0, 184(%rsp)
	movq	16(%rsp), %rcx
	je	.LBB5_48
	testq	%r12, %r12
	movq	8(%rsp), %rbx
	movq	$-1, %r14
	je	.LBB5_30
	movq	%r12, %rdi
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB5_29
.LBB5_48:
	movq	8(%rsp), %rbx
	movq	$-1, %r14
	jmp	.LBB5_30
	.p2align	4
.LBB5_49:
	movq	32(%rsp), %r15
	jmp	.LBB5_5
.LBB5_50:
	movq	32(%rsp), %r15
	movq	120(%rsp), %r13
	movq	$-1, %r14
	jmp	.LBB5_5
.LBB5_51:
	leaq	312(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$1, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	320(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$2, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	328(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$3, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	336(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$4, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	344(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$5, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	352(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$6, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	360(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$7, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	368(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$8, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	376(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$9, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	384(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movq	pthread_create@GOTPCREL(%rip), %r8
	movl	$10, %ebx
	testl	%eax, %eax
	jne	.LBB5_62
	leaq	392(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%r8
	movl	$11, %ebx
	testl	%eax, %eax
	je	.LBB5_70
.LBB5_62:
	movq	$1, 3432(%rsp)
.LBB5_63:
	xorl	%r14d, %r14d
	leaq	80(%rsp), %r12
	movq	pthread_join@GOTPCREL(%rip), %r15
	.p2align	4
.LBB5_64:
	movq	$0, 80(%rsp)
	movq	304(%rsp,%r14,8), %rdi
	movq	%r12, %rsi
	callq	*%r15
	incq	%r14
	cmpq	%r14, %rbx
	jne	.LBB5_64
.LBB5_65:
	movq	3432(%rsp), %rax
	testq	%rax, %rax
	je	.LBB5_68
	movq	$-1, %r14
	movq	32(%rsp), %r15
	.p2align	4
.LBB5_67:
	addq	$1048576, %r13
	cmovbq	%r14, %r13
	movq	24(%rsp), %rax
	addq	$1048576, %rax
	cmovbq	%r14, %rax
	movq	%rax, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	movq	8(%rsp), %rbx
	movq	16(%rsp), %rcx
	jmp	.LBB5_6
.LBB5_68:
	movq	3448(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r15d
	cmovbq	%rax, %r15
	testq	%rax, %rax
	movq	$-1, %r14
	je	.LBB5_19
	leaq	(,%r15,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	480(%rsp), %rdi
	leaq	800(%rsp), %rsi
	callq	*memcpy@GOTPCREL(%rip)
	jmp	.LBB5_19
.LBB5_70:
	movl	$12, %ebx
	jmp	.LBB5_63
.LBB5_71:
	movq	$-1, %r14
.LBB5_72:
	movq	256(%rsp), %rax
	movq	40(%rsp), %rcx
	addq	%rcx, %rax
	cmovbq	%r14, %rax
	movq	%rax, _RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip)
	movaps	400(%rsp), %xmm0
	movaps	416(%rsp), %xmm1
	movq	264(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	168(%rsp), %rdx
	movq	%rdx, 32(%rax)
	movq	%r13, 40(%rax)
	movq	%rcx, 48(%rax)
	movq	128(%rsp), %rcx
	movq	%rcx, 56(%rax)
	movq	136(%rsp), %rcx
	movq	%rcx, 64(%rax)
	movq	176(%rsp), %rcx
	movq	%rcx, 72(%rax)
	addq	$3464, %rsp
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
.Lfunc_end5:
	.size	c4_select_ticket, .Lfunc_end5-c4_select_ticket
	.cfi_endproc

	.section	.text.c4_service_pow_parallel,"ax",@progbits
	.globl	c4_service_pow_parallel
	.p2align 4
	.type	c4_service_pow_parallel,@function
c4_service_pow_parallel:
	.cfi_startproc
	xorl	%eax, %eax
	testq	%r8, %r8
	je	.LBB6_10
	testq	%r9, %r9
	je	.LBB6_10
	movq	104(%r9), %r9
	cmpq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %r9
	jne	.LBB6_10
	movq	(%r8), %r8
	testq	%r8, %r8
	je	.LBB6_10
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
	je	.LBB6_14
	movq	$1, 128(%rsp)
	jmp	.LBB6_6
.LBB6_14:
	leaq	152(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$1, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	160(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$2, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	168(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$3, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	176(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$4, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	184(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$5, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	192(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$6, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	200(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$7, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	208(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$8, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	216(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$9, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	224(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$10, %r12d
	testl	%eax, %eax
	jne	.LBB6_11
	leaq	232(%rsp), %rdi
	leaq	_RNvCs8vZMNLDlXs5_3lib16pow_worker_entry(%rip), %rdx
	leaq	16(%rsp), %rcx
	xorl	%esi, %esi
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$11, %r12d
	testl	%eax, %eax
	je	.LBB6_25
.LBB6_11:
	movq	$1, 128(%rsp)
.LBB6_12:
	xorl	%r13d, %r13d
	leaq	8(%rsp), %rbx
	movq	pthread_join@GOTPCREL(%rip), %rbp
	.p2align	4
.LBB6_13:
	movq	$0, 8(%rsp)
	movq	144(%rsp,%r13,8), %rdi
	movq	%rbx, %rsi
	callq	*%rbp
	incq	%r13
	cmpq	%r13, %r12
	jne	.LBB6_13
.LBB6_6:
	movq	120(%rsp), %rcx
	movq	128(%rsp), %rdx
	xorl	%eax, %eax
	cmpq	$-1, %rcx
	je	.LBB6_9
	testq	%rdx, %rdx
	jne	.LBB6_9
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
.LBB6_9:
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
.LBB6_10:
	retq
.LBB6_25:
	.cfi_def_cfa_offset 304
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movl	$12, %r12d
	jmp	.LBB6_12
.Lfunc_end6:
	.size	c4_service_pow_parallel, .Lfunc_end6-c4_service_pow_parallel
	.cfi_endproc

	.type	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN:
	.ascii	"\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032D\032<\032<\032<\032$\032\034\032\034\032\034\032$\032\034\032\034\032\f\032\034\032\034\032\f\032\f\032\f\032\f\032\f\032\f\032\f\032\f\032\f\032\f\032\034\032\034\032\f\032$\032$\032$\032$\032<\032<\032<\032D\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\374\031\374\031\374\031\354\031\344\031\334\031\334\031\314\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\314\031\304\031\274\031\274\031\304\031\304\031\274\031\274\031\304\031\304\031\274\031\274\031\314\031\334\031\314\031\314\031\344\031\344\031\334\031\344\031\374\031\374\031\374\031\004\032\034\032\034\032\034\032$\032<\032<\032<\032D\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\f\032\004\032\374\031\374\031\354\031\374\031\354\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\274\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\254\031\244\031\234\031\234\031\244\031\244\031\234\031\234\031\244\031\244\031\234\031\234\031\244\031\244\031\234\031\234\031\254\031\254\031\254\031\254\031\304\031\274\031\274\031\304\031\334\031\334\031\334\031\344\031\374\031\374\031\374\031\374\031\f\032\f\032\f\032\034\032<\032<\032<\032D\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\354\031\344\031\334\031\334\031\314\031\334\031\314\031\314\031\304\031\274\031\274\031\254\031\244\031\244\031\234\031\244\031\244\031\234\031\234\031\214\031\234\031\234\031\214\031\214\031\204\031|\031|\031\214\031\204\031|\031t\031\214\031\204\031|\031\204\031\214\031\234\031\214\031\214\031\244\031\234\031\234\031\244\031\274\031\274\031\274\031\274\031\314\031\314\031\314\031\334\031\344\031\344\031\344\031\374\031\374\031\374\031\004\032\034\032\034\032\034\032$\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\234\031\234\031\234\031\214\031\204\031|\031t\031\204\031\204\031|\031t\031l\031\204\031|\031t\031t\031|\031t\031t\031\204\031\204\031|\031t\031\204\031\204\031\204\031\214\031\234\031\234\031\234\031\244\031\274\031\274\031\274\031\304\031\314\031\314\031\314\031\334\031\344\031\344\031\344\031\374\031\374\031\374\031\004\032\034\032$\032$\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\374\031\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\304\031\274\031\274\031\254\031\244\031\244\031\254\031\244\031\234\031\234\031\214\031\204\031\204\031|\031\214\031\204\031|\031t\031l\031|\031t\031l\031l\031d\031d\031l\031l\031d\031\\\031l\031l\031t\031l\031l\031|\031|\031t\031t\031\214\031\204\031\204\031\214\031\244\031\234\031\234\031\254\031\274\031\274\031\274\031\304\031\334\031\334\031\334\031\344\031\354\031\354\031\354\031\374\031\004\032\004\032\f\032$\032<\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\f\032\004\032\374\031\374\031\354\031\344\031\344\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\274\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\204\031|\031t\031t\031\204\031|\031t\031l\031l\031d\031\\\031l\031d\031\\\031T\031l\031d\031\\\031T\031d\031d\031\\\031d\031l\031l\031d\031l\031\204\031|\031t\031\204\031\234\031\234\031\234\031\234\031\254\031\254\031\254\031\274\031\304\031\304\031\304\031\334\031\334\031\334\031\334\031\354\031\374\031\374\031\374\031\f\032\034\032\034\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\204\031|\031t\031l\031|\031t\031t\031l\031d\031\\\031T\031d\031d\031\\\031T\031\\\031d\031\\\031T\031d\031\\\031\\\031T\031d\031d\031\\\031d\031l\031t\031l\031t\031\204\031\204\031|\031\214\031\234\031\234\031\234\031\254\031\274\031\274\031\274\031\304\031\314\031\314\031\314\031\334\031\344\031\344\031\344\031\374\031\004\032\004\032\034\032<\032D\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\374\031\354\031\344\031\334\031\334\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\234\031\234\031\234\031\214\031\204\031|\031t\031l\031l\031d\031\\\031l\031d\031\\\031T\031T\031\\\031\\\031T\031L\031\\\031T\031T\031L\031\\\031T\031T\031\\\031\\\031T\031T\031d\031d\031\\\031l\031|\031|\031t\031\204\031\214\031\234\031\214\031\234\031\254\031\254\031\254\031\274\031\274\031\274\031\274\031\314\031\334\031\334\031\334\031\344\031\354\031\374\031\374\031\034\032$\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\354\031\344\031\334\031\334\031\314\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\244\031\244\031\234\031\234\031\214\031\214\031\214\031\214\031\204\031|\031t\031l\031d\031\\\031\\\031l\031d\031\\\031T\031L\031T\031T\031L\031L\031D\031<\031L\031L\031D\031<\031L\031L\031L\031L\031T\031\\\031\\\031T\031\\\031l\031l\031l\031t\031\204\031\204\031\204\031\214\031\234\031\234\031\234\031\254\031\274\031\274\031\274\031\304\031\304\031\304\031\314\031\334\031\334\031\344\031\354\031\374\031\004\032\f\032$\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\344\031\334\031\334\031\314\031\304\031\274\031\304\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\234\031\214\031\204\031|\031\214\031\204\031|\031t\031l\031d\031\\\031T\031d\031d\031\\\031T\031L\031L\031D\031<\031L\031D\031<\0314\031L\031D\031<\0314\031L\031D\031<\031L\031L\031T\031L\031T\031d\031d\031\\\031l\031|\031|\031t\031\204\031\234\031\234\031\234\031\234\031\244\031\244\031\254\031\274\031\274\031\274\031\274\031\314\031\334\031\334\031\334\031\354\031\374\031\374\031\f\032<\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\234\031\214\031\204\031|\031\204\031\204\031|\031t\031l\031d\031\\\031T\031T\031d\031\\\031T\031L\031D\031<\0314\031L\031D\031<\0314\031D\031D\031<\0314\031D\031D\031<\0314\031L\031D\031<\031L\031T\031\\\031T\031\\\031l\031l\031l\031t\031\204\031\204\031\204\031\234\031\234\031\234\031\234\031\254\031\274\031\254\031\274\031\274\031\304\031\304\031\314\031\334\031\344\031\344\031\374\031\f\032\f\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032$\032$\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031\204\031|\031t\031l\031d\031\\\031T\031T\031d\031\\\031T\031L\031D\031<\0314\031D\031D\031<\0314\031,\031<\0314\0314\031,\031<\0314\0314\031D\031<\031<\031<\031L\031D\031D\031T\031d\031\\\031\\\031l\031|\031|\031t\031\204\031\214\031\214\031\214\031\234\031\244\031\244\031\244\031\274\031\274\031\274\031\274\031\314\031\334\031\334\031\334\031\374\031\374\031\004\032$\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\034\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\254\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031\204\031|\031t\031l\031d\031\\\031T\031L\031T\031T\031T\031L\031D\031<\0314\0314\031<\0314\0314\031,\031$\031$\031,\031,\031$\031$\031,\031,\031<\0314\0314\031D\031<\031<\031L\031T\031T\031T\031d\031l\031l\031l\031|\031\204\031|\031\204\031\234\031\234\031\234\031\234\031\244\031\254\031\254\031\254\031\274\031\304\031\304\031\314\031\334\031\334\031\354\031\004\032$\032$\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\304\031\274\031\274\031\254\031\244\031\244\031\254\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031|\031|\031t\031l\031d\031\\\031T\031L\031L\031D\031L\031L\031D\031<\0314\031,\0314\0314\031,\031,\031$\031$\031\024\031,\031$\031$\031$\031,\031$\031$\031,\0314\031<\0314\0314\031D\031D\031D\031T\031d\031d\031\\\031l\031|\031t\031t\031\204\031\214\031\214\031\214\031\234\031\234\031\234\031\244\031\254\031\274\031\274\031\274\031\314\031\314\031\334\031\344\031\004\032\004\032<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\304\031\274\031\274\031\254\031\244\031\234\031\244\031\244\031\234\031\234\031\214\031\204\031\204\031|\031t\031l\031t\031l\031l\031d\031\\\031T\031L\031L\031D\031<\031L\031D\031<\0314\031,\031,\031$\031,\031,\031$\031$\031\024\031$\031$\031$\031\024\031$\031$\031$\031$\031,\031$\031$\031,\031<\031<\0314\031L\031T\031T\031T\031d\031l\031d\031l\031|\031\204\031|\031\204\031\214\031\234\031\234\031\234\031\244\031\244\031\244\031\254\031\274\031\274\031\304\031\334\031\344\031\344\031\374\031<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\274\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\204\031|\031t\031t\031l\031d\031\\\031l\031d\031\\\031T\031L\031D\031<\031<\031L\031D\031<\0314\031,\031$\031$\031$\031,\031$\031$\031\024\031$\031$\031$\031\024\031$\031$\031\024\031\024\031$\031$\031$\031$\031,\031,\031,\0314\031D\031D\031D\031T\031\\\031\\\031\\\031l\031t\031t\031t\031\204\031\204\031\204\031\214\031\234\031\234\031\234\031\234\031\254\031\254\031\274\031\274\031\314\031\314\031\334\031\374\031$\032$\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\354\031\354\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\204\031|\031t\031t\031l\031d\031\\\031l\031d\031\\\031T\031L\031D\031<\0314\031D\031D\031<\0314\031,\031$\031$\031$\031$\031$\031$\031\024\031\f\031\024\031\024\031\024\031\f\031\004\031\004\031\f\031\024\031$\031\024\031\024\031$\031$\031$\031,\031<\031<\0314\031L\031L\031L\031T\031d\031d\031d\031l\031t\031|\031|\031|\031\214\031\214\031\214\031\234\031\234\031\234\031\244\031\254\031\274\031\274\031\304\031\334\031\374\031\374\031<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\234\031\234\031\234\031\214\031\204\031|\031t\031l\031l\031d\031\\\031d\031d\031\\\031T\031L\031D\031<\0314\0314\031D\031<\0314\031,\031$\031$\031\024\031$\031$\031$\031\024\031\f\031\004\031\374\030\f\031\f\031\004\031\374\030\f\031\f\031\004\031\374\030\024\031\024\031$\031\024\031$\031,\031,\031$\0314\031D\031<\031D\031T\031\\\031T\031\\\031l\031l\031l\031t\031|\031|\031|\031\204\031\214\031\214\031\234\031\234\031\244\031\244\031\274\031\304\031\334\031\334\031\374\031<\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\244\031\244\031\234\031\234\031\214\031\234\031\234\031\214\031\204\031|\031t\031l\031l\031d\031\\\031T\031d\031\\\031T\031L\031D\031<\0314\0314\031D\031<\0314\031,\031$\031$\031\024\031\024\031$\031\024\031\024\031\f\031\004\031\374\030\374\030\f\031\004\031\374\030\364\030\004\031\004\031\374\030\004\031\f\031\004\031\374\030\024\031$\031$\031$\031,\0314\0314\0314\031D\031L\031L\031L\031\\\031d\031\\\031d\031l\031t\031t\031t\031\204\031\204\031\204\031\214\031\234\031\234\031\234\031\254\031\274\031\274\031\314\031\354\031\034\032\034\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\234\031\214\031\204\031|\031\214\031\204\031|\031t\031l\031l\031d\031\\\031T\031d\031\\\031T\031L\031D\031<\0314\031,\031<\0314\0314\031,\031$\031$\031\024\031\024\031$\031\024\031\024\031\f\031\004\031\374\030\364\030\f\031\004\031\374\030\364\030\004\031\374\030\364\030\364\030\004\031\004\031\374\030\f\031\f\031\f\031\f\031\024\031$\031$\031$\0314\031<\031<\031<\031L\031T\031T\031T\031d\031d\031d\031l\031t\031t\031t\031|\031\204\031\204\031\214\031\234\031\244\031\244\031\274\031\314\031\344\031\344\031$\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\304\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\234\031\214\031\204\031|\031|\031\204\031|\031t\031l\031d\031d\031\\\031T\031\\\031T\031T\031L\031D\031<\0314\031,\031,\031$\031,\031,\031$\031$\031\024\031\024\031\f\031\f\031\f\031\f\031\004\031\374\030\364\030\004\031\004\031\374\030\364\030\354\030\364\030\364\030\364\030\364\030\374\030\364\030\364\030\004\031\004\031\374\030\f\031\024\031\024\031\024\031,\031,\031,\0314\031D\031D\031D\031L\031T\031\\\031T\031\\\031d\031d\031d\031l\031t\031t\031|\031\204\031\234\031\234\031\234\031\254\031\274\031\274\031\344\031\034\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031\204\031|\031t\031l\031d\031\\\031T\031T\031L\031L\031L\031L\031D\031<\0314\031,\031,\031$\031$\031,\031$\031$\031\024\031\f\031\f\031\004\031\f\031\f\031\004\031\374\030\364\030\364\030\374\030\364\030\364\030\354\030\344\030\344\030\354\030\354\030\344\030\344\030\364\030\364\030\364\030\364\030\374\030\004\031\004\031\004\031\024\031$\031$\031$\031,\0314\0314\031<\031L\031L\031L\031L\031\\\031\\\031\\\031\\\031l\031l\031l\031t\031|\031|\031\204\031\234\031\244\031\244\031\274\031\334\031\374\031\374\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\274\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031\204\031|\031t\031l\031d\031\\\031T\031T\031L\031D\031<\031L\031D\031<\0314\031,\031$\031$\031$\031,\031$\031$\031\024\031\f\031\004\031\004\031\374\030\f\031\004\031\374\030\364\030\354\030\354\030\364\030\364\030\354\030\344\030\344\030\354\030\354\030\344\030\344\030\354\030\354\030\354\030\344\030\354\030\374\030\364\030\364\030\f\031\f\031\f\031\024\031$\031$\031$\031,\031<\031<\031<\031D\031L\031L\031L\031T\031\\\031\\\031\\\031d\031l\031l\031t\031|\031\214\031\214\031\234\031\254\031\304\031\304\031\f\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031|\031|\031t\031l\031d\031\\\031T\031T\031L\031D\031<\031L\031D\031<\0314\031,\031$\031$\031\024\031,\031$\031$\031\024\031\f\031\004\031\374\030\374\030\f\031\004\031\374\030\364\030\354\030\344\030\344\030\354\030\354\030\344\030\344\030\324\030\344\030\344\030\344\030\324\030\344\030\344\030\344\030\354\030\354\030\344\030\344\030\364\030\004\031\374\030\374\030\024\031$\031\024\031$\031,\031,\031,\0314\031<\031<\031<\031D\031L\031L\031L\031T\031\\\031\\\031d\031l\031t\031t\031\204\031\234\031\244\031\244\031\304\031\374\031\374\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\254\031\244\031\234\031\234\031\214\031\204\031\204\031|\031t\031l\031l\031l\031l\031d\031\\\031T\031L\031L\031D\031<\031D\031D\031<\0314\031,\031$\031$\031\024\031$\031$\031$\031\024\031\f\031\004\031\374\030\374\030\004\031\004\031\374\030\364\030\354\030\344\030\344\030\354\030\354\030\344\030\344\030\324\030\344\030\344\030\324\030\324\030\344\030\344\030\324\030\324\030\344\030\344\030\324\030\354\030\354\030\344\030\364\030\004\031\004\031\004\031\f\031$\031$\031$\031$\0314\0314\0314\0314\031D\031D\031<\031D\031L\031L\031L\031\\\031d\031d\031l\031t\031\204\031\204\031\234\031\274\031\274\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\004\032\374\031\374\031\354\031\344\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\204\031|\031t\031t\031l\031d\031\\\031l\031d\031\\\031T\031L\031L\031D\031<\0314\031D\031<\0314\031,\031$\031$\031\024\031\024\031$\031$\031\024\031\f\031\004\031\374\030\364\030\004\031\374\030\374\030\364\030\354\030\344\030\344\030\324\030\354\030\344\030\344\030\324\030\314\030\344\030\324\030\324\030\314\030\314\030\304\030\324\030\314\030\304\030\324\030\324\030\344\030\344\030\344\030\354\030\364\030\364\030\364\030\f\031\f\031\f\031\024\031$\031$\031$\031,\0314\0314\0314\031<\031<\031<\031<\031D\031L\031L\031T\031d\031l\031l\031|\031\214\031\214\031\334\031\334\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\374\031\374\031\354\031\344\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\204\031|\031t\031l\031l\031d\031\\\031d\031d\031\\\031T\031L\031L\031D\031<\0314\031D\031<\0314\031,\031$\031$\031\024\031\024\031$\031$\031\024\031\f\031\004\031\374\030\364\030\374\030\374\030\364\030\364\030\354\030\344\030\344\030\324\030\354\030\344\030\344\030\324\030\314\030\304\030\304\030\314\030\314\030\314\030\274\030\314\030\314\030\304\030\274\030\314\030\314\030\304\030\324\030\344\030\344\030\344\030\354\030\374\030\374\030\374\030\004\031\024\031\024\031\024\031$\031$\031$\031$\031,\0314\0314\0314\031<\031<\031<\031D\031L\031T\031T\031\\\031l\031l\031\234\031\234\031\304\031\304\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\344\031\344\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\234\031\234\031\214\031\204\031|\031t\031l\031l\031d\031\\\031T\031d\031\\\031T\031L\031D\031D\031<\0314\031<\031<\0314\031,\031$\031$\031\024\031\f\031$\031\024\031\024\031\f\031\004\031\374\030\364\030\364\030\374\030\364\030\364\030\354\030\344\030\344\030\324\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\314\030\314\030\314\030\274\030\314\030\304\030\304\030\274\030\314\030\304\030\274\030\274\030\324\030\324\030\324\030\324\030\354\030\354\030\354\030\364\030\004\031\004\031\004\031\f\031$\031$\031$\031$\031$\031$\031$\031,\031,\031,\0314\031<\031<\031<\031D\031T\031T\031t\031t\031\214\031\214\031\274\031\004\032\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\334\031\334\031\334\031\314\031\304\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\214\031\214\031\214\031\204\031|\031t\031l\031l\031d\031\\\031T\031d\031\\\031T\031L\031D\031<\0314\0314\031,\0314\031,\031,\031$\031$\031\024\031\f\031\f\031\004\031\f\031\f\031\004\031\374\030\364\030\364\030\354\030\344\030\354\030\354\030\344\030\344\030\324\030\344\030\344\030\324\030\324\030\314\030\304\030\274\030\314\030\314\030\314\030\274\030\264\030\304\030\274\030\274\030\264\030\304\030\274\030\264\030\314\030\304\030\304\030\304\030\324\030\344\030\344\030\344\030\354\030\354\030\364\030\374\030\f\031\f\031\f\031\024\031$\031$\031$\031$\031$\031$\031$\031,\031,\031,\0314\031<\031<\031T\031T\031d\031d\031\204\031\234\031\334\031\334\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\214\031\204\031|\031\204\031\204\031|\031t\031l\031d\031d\031\\\031T\031d\031\\\031T\031L\031D\031<\0314\0314\031,\031$\031$\031,\031$\031$\031\024\031\f\031\f\031\004\031\004\031\f\031\004\031\374\030\364\030\354\030\354\030\344\030\354\030\354\030\344\030\344\030\324\030\314\030\344\030\324\030\324\030\314\030\304\030\274\030\304\030\304\030\304\030\274\030\264\030\304\030\274\030\264\030\264\030\254\030\254\030\264\030\264\030\274\030\274\030\274\030\314\030\304\030\304\030\324\030\344\030\344\030\344\030\354\030\374\030\374\030\374\030\004\031\f\031\f\031\f\031\024\031\024\031\024\031\024\031$\031$\031$\031$\031$\031$\0314\0314\031D\031D\031T\031l\031\204\031\204\031\314\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032\034\032\034\032\f\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\214\031\204\031|\031t\031\204\031|\031t\031l\031d\031\\\031T\031T\031L\031T\031T\031L\031D\031<\0314\0314\031,\031$\031$\031,\031$\031$\031\024\031\f\031\004\031\374\030\374\030\f\031\004\031\374\030\364\030\354\030\344\030\344\030\354\030\354\030\344\030\344\030\324\030\314\030\304\030\304\030\324\030\314\030\304\030\274\030\264\030\304\030\304\030\264\030\264\030\254\030\244\030\264\030\264\030\254\030\244\030\244\030\254\030\254\030\244\030\264\030\264\030\274\030\274\030\274\030\314\030\314\030\324\030\324\030\354\030\354\030\354\030\364\030\374\030\374\030\374\030\004\031\f\031\f\031\f\031\024\031\024\031\024\031\024\031$\031$\031$\031$\031,\031,\0314\031D\031T\031T\031|\031\234\031\344\031\344\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\304\031\274\031\274\031\254\031\244\031\244\031\234\031\234\031\214\031\204\031|\031t\031\204\031|\031t\031l\031d\031\\\031T\031T\031L\031D\031<\031L\031D\031<\0314\031,\031,\031$\031$\031,\031$\031$\031\024\031\f\031\004\031\374\030\374\030\f\031\004\031\374\030\364\030\354\030\344\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\304\030\274\030\314\030\314\030\304\030\274\030\264\030\304\030\304\030\264\030\264\030\254\030\244\030\234\030\254\030\254\030\244\030\234\030\254\030\244\030\234\030\234\030\254\030\254\030\244\030\264\030\304\030\304\030\274\030\314\030\324\030\324\030\344\030\344\030\354\030\354\030\364\030\374\030\374\030\374\030\374\030\004\031\f\031\f\031\f\031\f\031\f\031\024\031\024\031\024\031\024\031$\031$\0314\0314\031L\031\\\031|\031|\031\334\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\f\032\f\032\f\032\004\032\374\031\374\031\354\031\344\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\274\031\274\031\254\031\244\031\234\031\234\031\234\031\214\031\204\031|\031t\031t\031|\031t\031l\031d\031\\\031T\031T\031L\031D\031<\031L\031D\031<\0314\031,\031,\031$\031$\031$\031$\031$\031\024\031\f\031\004\031\374\030\364\030\f\031\004\031\374\030\364\030\354\030\344\030\344\030\344\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\314\030\314\030\304\030\274\030\264\030\274\030\274\030\264\030\264\030\254\030\244\030\234\030\254\030\254\030\244\030\234\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\234\030\254\030\254\030\254\030\264\030\304\030\304\030\304\030\324\030\344\030\344\030\344\030\354\030\364\030\364\030\364\030\374\030\374\030\374\030\374\030\004\031\004\031\004\031\004\031\f\031\f\031\f\031\f\031\024\031\024\031$\0314\031D\031D\031l\031\234\031\234\031\234\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\374\031\374\031\374\031\354\031\344\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\244\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031l\031l\031l\031l\031d\031\\\031T\031L\031L\031D\031<\031<\031D\031<\0314\031,\031,\031$\031$\031\024\031$\031$\031\024\031\f\031\004\031\374\030\364\030\004\031\004\031\374\030\364\030\354\030\344\030\344\030\324\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\314\030\314\030\304\030\274\030\264\030\254\030\254\030\264\030\264\030\254\030\244\030\234\030\254\030\244\030\244\030\234\030\224\030\244\030\234\030\224\030\224\030\244\030\234\030\234\030\244\030\244\030\234\030\254\030\264\030\264\030\264\030\304\030\314\030\314\030\314\030\344\030\344\030\344\030\344\030\354\030\364\030\364\030\364\030\364\030\364\030\374\030\374\030\374\030\374\030\374\030\004\031\004\031\004\031\004\031\f\031$\031$\0314\031L\031L\031L\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032D\032<\032<\032<\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\344\031\344\031\344\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031l\031d\031\\\031l\031d\031\\\031T\031L\031L\031D\031<\0314\031D\031<\0314\031,\031$\031$\031$\031\024\031$\031$\031\024\031\f\031\004\031\374\030\364\030\364\030\004\031\374\030\364\030\354\030\344\030\344\030\324\030\344\030\344\030\324\030\324\030\314\030\304\030\274\030\264\030\314\030\304\030\274\030\264\030\254\030\254\030\234\030\254\030\254\030\244\030\234\030\244\030\244\030\234\030\234\030\224\030\224\030\224\030\224\030\224\030\214\030\214\030\224\030\224\030\224\030\234\030\224\030\254\030\254\030\244\030\264\030\274\030\274\030\274\030\314\030\324\030\324\030\324\030\344\030\344\030\344\030\344\030\354\030\354\030\364\030\364\030\364\030\364\030\364\030\364\030\374\030\374\030\374\030\374\030\004\031\004\031\f\031\024\031\024\031\024\031|\031|\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\334\031\334\031\334\031\314\031\304\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\234\031\234\031\234\031\214\031\214\031\204\031|\031t\031l\031d\031\\\031T\031d\031\\\031T\031L\031L\031D\031<\0314\031D\031<\0314\031,\031$\031$\031\024\031\024\031$\031\024\031\024\031\f\031\004\031\374\030\364\030\364\030\374\030\364\030\364\030\354\030\344\030\344\030\324\030\324\030\344\030\324\030\324\030\314\030\304\030\274\030\264\030\304\030\304\030\274\030\264\030\254\030\254\030\234\030\254\030\254\030\244\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\204\030\224\030\214\030\214\030\204\030\224\030\224\030\224\030\204\030\224\030\224\030\224\030\234\030\234\030\254\030\254\030\254\030\274\030\304\030\304\030\304\030\324\030\324\030\324\030\344\030\344\030\344\030\344\030\344\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\364\030\364\030\364\030\364\030\374\030\374\030\374\030,\031,\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032$\032\034\032\034\032\f\032\f\032\f\032\f\032\004\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\314\031\304\031\304\031\304\031\304\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\214\031\214\031\214\031\214\031\204\031|\031|\031t\031l\031d\031\\\031T\031d\031\\\031T\031L\031D\031<\031<\0314\031<\031<\0314\031,\031$\031$\031\024\031\024\031\f\031\004\031\f\031\f\031\004\031\374\030\364\030\354\030\354\030\344\030\364\030\354\030\344\030\344\030\324\030\324\030\344\030\324\030\324\030\314\030\304\030\274\030\264\030\304\030\274\030\274\030\264\030\254\030\254\030\234\030\254\030\244\030\244\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\204\030\214\030\214\030\214\030\204\030|\030\214\030\214\030\204\030\214\030\214\030\214\030\204\030\224\030\244\030\244\030\234\030\254\030\264\030\264\030\264\030\304\030\314\030\314\030\314\030\324\030\324\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\354\030\354\030\344\030\354\030\354\030\354\030\374\030\374\030\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377D\032<\032<\032<\032<\032<\032<\032$\032$\032\034\032\034\032\f\032\004\032\374\031\374\031\374\031\374\031\374\031\354\031\354\031\344\031\334\031\334\031\314\031\304\031\274\031\274\031\274\031\274\031\274\031\254\031\254\031\244\031\234\031\234\031\214\031\204\031|\031|\031\204\031|\031t\031t\031l\031d\031\\\031T\031\\\031\\\031T\031L\031D\031<\0314\0314\031,\031,\0314\031,\031$\031$\031\024\031\024\031\f\031\004\031\004\031\f\031\004\031\374\030\364\030\354\030\354\030\344\030\354\030\354\030\344\030\344\030\324\030\324\030\314\030\304\030\324\030\314\030\304\030\274\030\264\030\304\030\274\030\264\030\264\030\254\030\254\030\234\030\254\030\244\030\234\030\234\030\224\030\214\030\214\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030\214\030\214\030|\030|\030\214\030\214\030|\030\214\030\214\030\214\030\224\030\224\030\244\030\244\030\244\030\264\030\274\030\274\030\274\030\314\030\314\030\314\030\314\030\324\030\324\030\324\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030D\032D\032D\032D\032D\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032<\032$\032$\032$\032$\032$\032\034\032\034\032\f\032\f\032\f\032\f\032\004\032\004\032\374\031\374\031\354\031\344\031\334\031\334\031\334\031\334\031\334\031\334\031\314\031\304\031\274\031\274\031\254\031\254\031\254\031\254\031\244\031\234\031\234\031\234\031\214\031\204\031|\031t\031\204\031|\031t\031l\031l\031d\031\\\031T\031L\031T\031T\031L\031D\031<\0314\0314\031,\031$\031$\031,\031$\031$\031\024\031\024\031\f\031\004\031\374\030\f\031\004\031\374\030\364\030\354\030\344\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\314\030\304\030\314\030\314\030\304\030\274\030\264\030\254\030\274\030\264\030\264\030\254\030\254\030\234\030\234\030\244\030\234\030\224\030\224\030\214\030\204\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030\204\030\204\030|\030|\030\204\030\204\030|\030|\030\214\030\214\030|\030\224\030\224\030\224\030\234\030\244\030\254\030\254\030\264\030\274\030\274\030\304\030\304\030\314\030\314\030\314\030\314\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\344\030\344\030\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\034\032\f\032\f\032\f\032\f\032\f\032\f\032\f\032\f\032\004\032\004\032\004\032\004\032\004\032\374\031\374\031\354\031\354\031\354\031\354\031\354\031\344\031\334\031\334\031\314\031\314\031\314\031\314\031\314\031\304\031\274\031\274\031\254\031\244\031\234\031\234\031\244\031\234\031\234\031\214\031\214\031\204\031|\031t\031t\031|\031t\031l\031l\031d\031\\\031T\031L\031D\031D\031L\031D\031<\0314\031,\031,\031$\031$\031,\031$\031$\031\024\031\f\031\f\031\004\031\374\030\f\031\004\031\374\030\364\030\354\030\344\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\314\030\304\030\314\030\314\030\304\030\274\030\264\030\254\030\244\030\264\030\264\030\254\030\254\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\204\030|\030\214\030\214\030\204\030|\030\214\030\204\030|\030t\030t\030t\030|\030t\030t\030t\030t\030t\030\204\030\204\030|\030|\030\214\030\214\030\204\030\224\030\234\030\234\030\234\030\254\030\254\030\264\030\264\030\274\030\274\030\304\030\304\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\374\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\354\031\344\031\344\031\344\031\344\031\344\031\334\031\334\031\334\031\334\031\334\031\314\031\314\031\304\031\274\031\274\031\274\031\274\031\274\031\274\031\254\031\244\031\234\031\234\031\214\031\234\031\234\031\214\031\214\031\204\031|\031t\031l\031l\031l\031l\031d\031d\031\\\031T\031L\031D\031<\031D\031D\031<\0314\031,\031,\031$\031$\031$\031$\031$\031\024\031\f\031\f\031\004\031\374\030\004\031\004\031\374\030\364\030\354\030\344\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\304\030\274\030\314\030\314\030\304\030\274\030\264\030\254\030\244\030\234\030\264\030\254\030\254\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\204\030|\030\214\030\214\030\204\030|\030|\030\204\030|\030t\030t\030t\030l\030t\030t\030t\030d\030t\030t\030t\030t\030t\030\204\030\204\030|\030\214\030\214\030\214\030\224\030\244\030\244\030\254\030\254\030\264\030\264\030\264\030\274\030\274\030\274\030\274\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\334\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\314\031\304\031\304\031\304\031\304\031\304\031\274\031\274\031\274\031\274\031\274\031\274\031\254\031\244\031\244\031\244\031\244\031\244\031\234\031\234\031\214\031\204\031\204\031\204\031\204\031|\031|\031t\031l\031d\031\\\031\\\031d\031\\\031T\031T\031L\031D\031<\0314\031D\031<\0314\031,\031,\031$\031$\031\024\031$\031$\031\024\031\f\031\f\031\004\031\374\030\004\031\004\031\374\030\364\030\354\030\344\030\344\030\324\030\354\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\314\030\304\030\274\030\264\030\254\030\244\030\234\030\254\030\254\030\254\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\204\030|\030\214\030\204\030\204\030|\030t\030\204\030|\030t\030t\030t\030d\030t\030t\030t\030d\030t\030l\030l\030d\030t\030t\030t\030t\030t\030\204\030\204\030\204\030\224\030\224\030\234\030\234\030\254\030\254\030\244\030\254\030\264\030\264\030\264\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\304\030\304\030\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\274\031\254\031\254\031\254\031\254\031\254\031\254\031\254\031\254\031\244\031\244\031\244\031\244\031\244\031\234\031\234\031\234\031\234\031\234\031\234\031\214\031\204\031|\031t\031|\031|\031t\031l\031l\031d\031\\\031T\031d\031\\\031T\031T\031L\031D\031<\0314\031D\031<\0314\031,\031$\031$\031$\031\024\031$\031$\031\024\031\f\031\004\031\004\031\374\030\364\030\004\031\374\030\364\030\354\030\344\030\344\030\324\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\304\030\304\030\274\030\264\030\254\030\244\030\234\030\254\030\254\030\254\030\234\030\224\030\214\030\224\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030t\030l\030t\030t\030t\030t\030d\030t\030l\030l\030d\030l\030l\030l\030\\\030l\030l\030l\030d\030t\030t\030t\030|\030\214\030\214\030\224\030\224\030\234\030\234\030\234\030\244\030\254\030\254\030\254\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\274\030\274\030\244\031\244\031\244\031\244\031\244\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\234\031\214\031\214\031\214\031\214\031\214\031\204\031|\031|\031\204\031\204\031|\031t\031l\031l\031l\031l\031l\031d\031\\\031T\031T\031\\\031T\031L\031L\031D\031<\0314\031<\031<\0314\031,\031$\031$\031$\031\024\031$\031$\031\024\031\f\031\004\031\374\030\374\030\364\030\374\030\374\030\364\030\354\030\344\030\344\030\324\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\304\030\304\030\274\030\264\030\254\030\244\030\234\030\254\030\254\030\254\030\234\030\224\030\214\030\204\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030t\030l\030d\030t\030l\030l\030d\030\\\030l\030l\030\\\030\\\030l\030l\030\\\030\\\030l\030l\030\\\030l\030l\030l\030t\030t\030t\030\204\030\204\030\224\030\224\030\224\030\224\030\244\030\244\030\244\030\244\030\254\030\254\030\254\030\264\030\264\030\264\030\264\030\264\030\214\031\214\031\214\031\214\031\214\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031\204\031|\031|\031|\031|\031|\031|\031|\031|\031|\031t\031|\031|\031|\031t\031l\031t\031t\031l\031l\031d\031\\\031\\\031d\031\\\031\\\031T\031L\031L\031L\031L\031L\031D\031<\0314\031,\0314\0314\031,\031$\031$\031\024\031\024\031\024\031$\031\024\031\f\031\004\031\374\030\364\030\364\030\374\030\364\030\364\030\354\030\344\030\344\030\324\030\324\030\344\030\344\030\324\030\314\030\304\030\274\030\264\030\304\030\274\030\274\030\264\030\254\030\244\030\234\030\254\030\254\030\254\030\234\030\224\030\214\030\204\030\204\030\214\030\214\030\204\030|\030\204\030\204\030|\030|\030t\030l\030d\030t\030l\030l\030d\030\\\030l\030l\030\\\030\\\030d\030d\030\\\030\\\030d\030d\030\\\030d\030l\030l\030\\\030t\030t\030|\030|\030\204\030\204\030\204\030\214\030\224\030\224\030\234\030\234\030\244\030\244\030\244\030\254\030\254\030\254\030\254\030\254\030t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031t\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031l\031d\031d\031d\031d\031d\031\\\031\\\031d\031d\031\\\031T\031T\031\\\031T\031L\031L\031D\031<\031D\031D\031<\031<\0314\031,\031$\031$\031,\031$\031$\031\024\031\024\031\f\031\f\031\024\031\f\031\004\031\374\030\364\030\364\030\354\030\364\030\364\030\354\030\344\030\344\030\324\030\324\030\344\030\324\030\324\030\314\030\304\030\274\030\264\030\304\030\274\030\264\030\264\030\254\030\244\030\234\030\234\030\254\030\254\030\234\030\224\030\214\030\204\030|\030\214\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030l\030l\030l\030\\\030\\\030l\030l\030\\\030\\\030d\030d\030\\\030T\030\\\030\\\030\\\030\\\030d\030d\030\\\030l\030l\030l\030l\030t\030t\030|\030\204\030\214\030\214\030\214\030\224\030\234\030\234\030\234\030\234\030\234\030\234\030\244\030\244\030\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031\\\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031T\031L\031L\031L\031L\031L\031D\031<\0314\031D\031<\0314\0314\031,\031$\031$\031$\031$\031$\031\024\031\024\031\f\031\004\031\004\031\f\031\004\031\374\030\364\030\364\030\354\030\344\030\354\030\354\030\344\030\344\030\324\030\324\030\324\030\324\030\324\030\314\030\304\030\274\030\264\030\304\030\274\030\264\030\264\030\254\030\244\030\234\030\224\030\244\030\244\030\234\030\224\030\214\030\204\030|\030\214\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030l\030\\\030\\\030l\030l\030\\\030\\\030T\030T\030\\\030T\030T\030T\030T\030T\030T\030T\030\\\030\\\030\\\030\\\030\\\030l\030l\030t\030|\030\204\030\204\030\204\030\214\030\224\030\224\030\224\030\234\030\234\030\234\030\234\030\234\030L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031L\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031D\031<\031<\031D\031<\031<\0314\0314\031<\0314\031,\031,\031$\031$\031$\031$\031$\031\024\031\f\031\f\031\004\031\374\030\f\031\004\031\374\030\364\030\364\030\354\030\344\030\354\030\354\030\344\030\344\030\324\030\324\030\314\030\304\030\324\030\314\030\304\030\274\030\264\030\264\030\274\030\264\030\264\030\254\030\244\030\234\030\224\030\244\030\244\030\234\030\224\030\214\030\204\030|\030\214\030\204\030\204\030|\030t\030|\030|\030t\030t\030l\030d\030\\\030l\030l\030\\\030\\\030\\\030\\\030\\\030T\030T\030T\030T\030T\030T\030T\030L\030T\030T\030T\030T\030T\030T\030\\\030\\\030l\030l\030d\030t\030t\030t\030|\030|\030\214\030\214\030\214\030\224\030\224\030\224\030\234\030\234\030<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\031<\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031,\031,\031,\031,\031,\031$\031$\031\024\031$\031$\031\024\031\f\031\f\031\004\031\374\030\f\031\004\031\374\030\364\030\364\030\354\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\314\030\304\030\324\030\314\030\304\030\274\030\264\030\264\030\274\030\264\030\264\030\254\030\244\030\234\030\224\030\244\030\244\030\234\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030t\030l\030d\030t\030t\030l\030d\030\\\030l\030l\030\\\030\\\030T\030T\030\\\030T\030T\030T\030D\030T\030L\030L\030D\030T\030L\030L\030D\030T\030T\030T\030T\030T\030T\030\\\030d\030t\030t\030t\030t\030|\030|\030\204\030\214\030\214\030\214\030\224\030\224\030,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031,\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031,\031,\031,\031,\031,\031$\031$\031,\031,\031$\031$\031$\031$\031$\031$\031\024\031$\031$\031\024\031\f\031\f\031\004\031\374\030\004\031\004\031\374\030\364\030\364\030\354\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\314\030\304\030\324\030\314\030\304\030\274\030\264\030\264\030\254\030\264\030\264\030\254\030\244\030\234\030\224\030\244\030\244\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030t\030l\030d\030t\030t\030l\030d\030\\\030l\030l\030\\\030T\030T\030T\030T\030T\030T\030T\030D\030T\030L\030L\030D\030T\030L\030L\030D\030T\030T\030T\030T\030T\030T\030\\\030\\\030l\030l\030d\030t\030t\030t\030|\030|\030|\030|\030\214\030\214\030$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031\024\031$\031$\031\024\031\024\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031$\031\024\031$\031$\031\024\031\024\031\f\031\024\031\024\031\f\031\004\031\004\031\374\030\364\030\004\031\374\030\364\030\354\030\354\030\344\030\344\030\354\030\344\030\344\030\324\030\314\030\304\030\304\030\314\030\314\030\304\030\274\030\264\030\264\030\254\030\244\030\264\030\254\030\244\030\234\030\224\030\244\030\244\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030t\030l\030d\030t\030t\030l\030d\030\\\030l\030l\030\\\030T\030T\030T\030D\030T\030T\030T\030D\030L\030L\030L\030<\030L\030L\030L\030<\030L\030L\030<\030<\030T\030T\030D\030T\030\\\030\\\030d\030d\030l\030l\030l\030t\030t\030t\030\204\030\204\030\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\f\031\004\031\004\031\f\031\004\031\374\030\374\030\364\030\004\031\374\030\364\030\354\030\354\030\344\030\344\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\314\030\314\030\304\030\274\030\264\030\254\030\254\030\244\030\254\030\254\030\244\030\234\030\224\030\234\030\234\030\224\030\224\030\214\030\204\030|\030\214\030\204\030|\030|\030t\030l\030d\030t\030l\030l\030d\030\\\030d\030d\030\\\030T\030T\030T\030D\030T\030L\030L\030D\030L\030L\030L\030<\030<\030L\030L\030<\030D\030D\030<\030<\030L\030L\030D\030L\030T\030T\030\\\030\\\030l\030l\030d\030t\030t\030t\030|\030|\030\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\004\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\f\031\004\031\374\030\f\031\004\031\374\030\364\030\364\030\374\030\374\030\364\030\354\030\354\030\344\030\344\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\314\030\304\030\274\030\264\030\254\030\254\030\244\030\254\030\254\030\244\030\234\030\224\030\214\030\214\030\224\030\224\030\214\030\204\030|\030|\030\204\030|\030t\030t\030l\030d\030\\\030l\030l\030d\030\\\030T\030T\030\\\030T\030T\030T\030D\030T\030L\030L\030D\030<\030L\030L\030<\030<\030L\030L\030<\030<\030<\030<\030<\030L\030L\030D\030<\030T\030T\030L\030\\\030\\\030\\\030\\\030d\030d\030d\030t\030t\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\364\030\374\030\374\030\374\030\374\030\004\031\004\031\004\031\004\031\004\031\004\031\004\031\374\030\374\030\004\031\374\030\364\030\364\030\364\030\364\030\364\030\354\030\344\030\344\030\344\030\344\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\314\030\304\030\274\030\264\030\254\030\244\030\244\030\254\030\254\030\244\030\234\030\224\030\214\030\214\030\224\030\224\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030l\030d\030\\\030T\030T\030\\\030T\030T\030T\030D\030T\030L\030L\030D\030<\030L\030L\030<\030<\030D\030D\030<\030<\030<\030<\030<\0304\0304\030D\030<\030L\030L\030D\030T\030T\030T\030\\\030\\\030\\\030\\\030t\030t\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\354\030\364\030\364\030\364\030\364\030\374\030\374\030\374\030\374\030\004\031\374\030\374\030\364\030\004\031\374\030\364\030\364\030\354\030\354\030\364\030\354\030\344\030\344\030\344\030\324\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\314\030\304\030\274\030\264\030\254\030\244\030\244\030\254\030\254\030\244\030\234\030\224\030\214\030\214\030\224\030\224\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030d\030\\\030T\030T\030\\\030T\030T\030T\030D\030L\030L\030L\030<\030<\030L\030L\030<\0304\030<\030<\030<\0304\0304\030<\030<\0304\0304\030<\030<\030D\030D\030D\030L\030T\030T\030T\030T\030T\030T\030l\030l\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\354\030\354\030\354\030\364\030\364\030\364\030\364\030\364\030\374\030\374\030\364\030\354\030\354\030\344\030\354\030\354\030\344\030\344\030\344\030\324\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\314\030\304\030\274\030\264\030\254\030\244\030\234\030\254\030\254\030\244\030\234\030\224\030\214\030\214\030\204\030\224\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030T\030T\030L\030L\030D\030D\030L\030L\030<\030<\030D\030D\030<\0304\0304\0304\030<\0304\0304\0304\0304\0304\0304\0304\030<\0304\0304\030<\030<\030L\030L\030D\030T\030T\030T\030d\030d\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\354\030\354\030\354\030\364\030\364\030\364\030\364\030\354\030\354\030\344\030\344\030\354\030\344\030\344\030\324\030\324\030\344\030\344\030\324\030\314\030\304\030\274\030\274\030\314\030\304\030\274\030\264\030\254\030\244\030\234\030\254\030\254\030\244\030\234\030\224\030\214\030\214\030|\030\224\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030D\030T\030L\030L\030D\030<\030L\030L\030<\030<\030<\030<\030<\0304\0304\0304\0304\0304\0304\0304\0304\0304\0304\030$\0304\0304\0304\030<\030<\030L\030L\030D\030L\030L\030L\030\\\030\\\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\324\030\344\030\344\030\344\030\344\030\344\030\354\030\344\030\354\030\354\030\354\030\344\030\344\030\354\030\344\030\344\030\324\030\324\030\324\030\324\030\324\030\314\030\304\030\274\030\264\030\304\030\304\030\274\030\264\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\224\030\214\030\214\030|\030\224\030\214\030\204\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030D\030T\030L\030L\030D\030<\030L\030L\030<\030<\0304\0304\030<\0304\0304\0304\0304\0304\0304\030$\030$\0304\0304\030$\0304\0304\0304\030,\0304\030<\030<\030<\030D\030D\030D\030T\030T\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\314\030\324\030\324\030\344\030\344\030\344\030\344\030\344\030\354\030\344\030\344\030\344\030\344\030\344\030\344\030\324\030\324\030\314\030\324\030\324\030\314\030\304\030\274\030\264\030\304\030\304\030\274\030\264\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\224\030\214\030\214\030|\030\224\030\214\030\204\030|\030t\030t\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030D\030T\030L\030L\030D\030<\030L\030L\030<\030<\0304\0304\0304\0304\030,\030,\030$\0304\0304\030$\030$\0304\0304\030$\030$\0304\0304\030$\0304\0304\0304\030<\030<\030<\030<\030T\030T\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\304\030\314\030\314\030\324\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\344\030\324\030\324\030\314\030\314\030\324\030\314\030\304\030\274\030\264\030\304\030\304\030\274\030\264\030\254\030\244\030\234\030\234\030\244\030\244\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030l\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030D\030T\030L\030L\030<\030<\030L\030L\030<\030<\0304\0304\0304\0304\030,\030,\030$\0304\0304\030$\030$\030,\030,\030$\030\034\0304\0304\030$\030,\0304\0304\0304\030<\030<\030<\030D\030D\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\304\030\304\030\324\030\324\030\324\030\324\030\344\030\344\030\324\030\324\030\344\030\344\030\324\030\324\030\314\030\304\030\314\030\314\030\304\030\274\030\264\030\274\030\304\030\274\030\264\030\254\030\244\030\234\030\234\030\244\030\244\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030D\030T\030L\030L\030<\030<\030L\030L\030<\030<\0304\0304\030,\0304\030,\030,\030$\0304\0304\030\034\030\034\030,\030,\030$\030\034\030,\030,\030$\030$\0304\0304\030,\0304\0304\0304\030<\030<\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\274\030\274\030\274\030\274\030\274\030\274\030\314\030\314\030\324\030\324\030\324\030\324\030\324\030\344\030\344\030\324\030\324\030\314\030\304\030\314\030\314\030\304\030\274\030\264\030\264\030\274\030\274\030\264\030\254\030\244\030\234\030\234\030\244\030\244\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030T\030D\030T\030L\030L\030<\030<\030D\030D\030<\0304\0304\0304\030$\0304\030,\030,\030$\0304\0304\030\034\030\034\030,\030,\030$\030\034\030,\030,\030$\030\034\030,\030,\030$\0304\0304\0304\030<\030<\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\264\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\264\030\264\030\264\030\274\030\274\030\274\030\304\030\304\030\314\030\324\030\324\030\324\030\324\030\324\030\324\030\314\030\314\030\304\030\304\030\314\030\304\030\274\030\264\030\264\030\274\030\274\030\264\030\254\030\244\030\234\030\234\030\244\030\234\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030t\030l\030l\030d\030\\\030d\030d\030\\\030\\\030T\030T\030D\030L\030L\030L\030<\030<\030D\030D\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030,\030,\030\034\030\034\030$\030$\030$\030\034\030$\030$\030$\030\034\030,\030,\030$\030,\030,\030,\0304\0304\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\254\030\264\030\264\030\264\030\274\030\274\030\314\030\314\030\314\030\314\030\314\030\324\030\314\030\314\030\304\030\274\030\314\030\304\030\274\030\264\030\264\030\274\030\264\030\264\030\254\030\244\030\234\030\234\030\244\030\234\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030t\030l\030l\030d\030\\\030T\030d\030\\\030T\030T\030T\030D\030<\030L\030L\030<\030<\0304\0304\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030,\030,\030\034\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\034\030\034\030$\030$\030\034\030$\030$\030$\0304\0304\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\244\030\254\030\254\030\254\030\274\030\274\030\304\030\304\030\314\030\304\030\314\030\314\030\314\030\304\030\274\030\314\030\304\030\274\030\264\030\264\030\264\030\264\030\264\030\254\030\244\030\234\030\234\030\244\030\234\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030d\030l\030l\030d\030\\\030T\030d\030\\\030T\030T\030T\030D\030<\030L\030L\030<\030<\0304\0304\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030$\030$\030\034\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\0304\0304\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\244\030\244\030\244\030\244\030\244\030\244\030\264\030\264\030\264\030\304\030\304\030\304\030\304\030\314\030\304\030\304\030\274\030\314\030\304\030\274\030\264\030\264\030\254\030\264\030\264\030\254\030\244\030\234\030\224\030\244\030\234\030\234\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030\\\030l\030l\030d\030\\\030T\030d\030\\\030T\030T\030T\030D\030<\030L\030L\030<\030<\0304\0304\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\034\030\034\030\024\030\024\030\034\030\034\030\034\030\034\030,\030,\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\244\030\244\030\254\030\254\030\274\030\274\030\274\030\274\030\314\030\304\030\274\030\274\030\304\030\304\030\274\030\264\030\264\030\254\030\254\030\264\030\254\030\244\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030\\\030l\030l\030d\030\\\030T\030d\030\\\030T\030T\030T\030D\030<\030L\030L\030<\030<\0304\0304\0304\0304\0304\0304\030$\030,\030,\030,\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\f\030\034\030\024\030\024\030\034\030\034\030\034\030\034\030$\030$\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\234\030\234\030\234\030\244\030\244\030\264\030\264\030\274\030\304\030\304\030\274\030\274\030\304\030\304\030\274\030\264\030\254\030\254\030\244\030\264\030\254\030\244\030\234\030\224\030\244\030\234\030\224\030\224\030\214\030\214\030|\030\214\030\214\030\204\030|\030t\030l\030d\030\\\030l\030l\030d\030\\\030T\030d\030\\\030T\030T\030T\030D\030<\030L\030L\030<\030<\0304\0304\0304\0304\0304\0304\030$\030,\030,\030,\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\f\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\f\030\024\030\024\030\024\030\034\030\034\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\224\030\234\030\234\030\244\030\264\030\264\030\274\030\304\030\274\030\274\030\274\030\304\030\274\030\264\030\254\030\254\030\244\030\264\030\254\030\244\030\234\030\224\030\234\030\234\030\224\030\224\030\214\030\214\030|\030\214\030\204\030\204\030|\030t\030l\030d\030\\\030l\030l\030d\030\\\030T\030\\\030\\\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030$\030,\030,\030,\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\f\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\034\030\034\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\224\030\224\030\224\030\234\030\234\030\254\030\254\030\274\030\274\030\274\030\274\030\274\030\304\030\274\030\264\030\254\030\254\030\244\030\264\030\254\030\244\030\234\030\224\030\234\030\234\030\224\030\224\030\214\030\214\030|\030\204\030\204\030\204\030|\030t\030l\030d\030\\\030l\030d\030d\030\\\030T\030L\030\\\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030$\030\034\030,\030,\030\034\030\034\030\034\030\034\030\034\030\024\030\024\030\f\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\034\030\034\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\214\030\224\030\224\030\244\030\264\030\264\030\274\030\264\030\264\030\274\030\274\030\264\030\254\030\244\030\244\030\254\030\254\030\244\030\234\030\224\030\224\030\234\030\224\030\224\030\214\030\214\030|\030|\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030d\030\\\030T\030L\030T\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030$\030\034\030,\030,\030\034\030\024\030\024\030\034\030\034\030\024\030\024\030\f\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\004\030\024\030\024\030\024\030\034\030\034\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\214\030\224\030\224\030\224\030\244\030\264\030\264\030\264\030\264\030\274\030\264\030\264\030\254\030\244\030\244\030\254\030\254\030\244\030\234\030\224\030\224\030\234\030\224\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030$\030\034\030,\030,\030\034\030\024\030\024\030\034\030\034\030\024\030\024\030\f\030\024\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\f\030\f\030\f\030\024\030\024\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\204\030\214\030\214\030\234\030\234\030\254\030\254\030\264\030\264\030\264\030\264\030\254\030\244\030\234\030\254\030\254\030\244\030\234\030\224\030\224\030\234\030\224\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030$\030\034\030,\030,\030\034\030\024\030\024\030\024\030\024\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\024\030\024\030\004\030\004\030\004\030\004\030\024\030\024\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\204\030\204\030\204\030\224\030\244\030\254\030\264\030\254\030\254\030\264\030\254\030\244\030\234\030\244\030\254\030\244\030\234\030\224\030\224\030\224\030\224\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030$\030\034\030$\030$\030\034\030\024\030\024\030\024\030\024\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\f\030\f\030\004\030\374\027\374\027\374\027\024\030\024\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\204\030\204\030\224\030\224\030\244\030\254\030\254\030\254\030\264\030\254\030\244\030\234\030\244\030\254\030\244\030\234\030\224\030\224\030\214\030\224\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030L\030L\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030\034\030$\030$\030\034\030\024\030\024\030\024\030\024\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\f\030\f\030\004\030\374\027\374\027\374\027\f\030\f\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030|\030|\030|\030|\030|\030|\030\214\030\214\030\244\030\254\030\244\030\254\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\224\030\224\030\214\030\224\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030D\030D\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030\034\030$\030$\030\034\030\024\030\024\030\024\030\024\030\024\030\024\030\004\030\004\030\f\030\f\030\004\030\374\027\f\030\f\030\004\030\374\027\374\027\374\027\f\030\f\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030|\030|\030|\030\214\030\234\030\244\030\244\030\244\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\224\030\224\030\214\030\214\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030D\030D\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030\034\030$\030$\030\034\030\024\030\024\030\f\030\f\030\024\030\024\030\004\030\004\030\f\030\f\030\004\030\374\027\f\030\f\030\004\030\374\027\374\027\374\027\374\027\374\027t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030t\030t\030t\030t\030t\030t\030t\030t\030t\030t\030\204\030\234\030\234\030\234\030\244\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\224\030\224\030\214\030\204\030\224\030\214\030\214\030|\030t\030\204\030|\030|\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030T\030T\030D\030<\030<\030<\030<\0304\0304\0304\030$\0304\030,\030,\030\034\030\034\030\024\030\024\030\034\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\004\030\f\030\f\030\004\030\374\027\004\030\004\030\004\030\374\027\374\027\374\027\374\027\374\027l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030t\030t\030t\030\204\030\224\030\224\030\234\030\254\030\244\030\234\030\234\030\254\030\244\030\234\030\224\030\224\030\214\030\204\030\224\030\214\030\214\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030L\030L\030D\030<\0304\0304\030<\0304\0304\0304\030$\030,\030,\030,\030\034\030\034\030\024\030\024\030\034\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\f\030\f\030\004\030\374\027\374\027\374\027\374\027\374\027\374\027\374\027\374\027\374\027l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030l\030|\030\224\030\224\030\234\030\244\030\244\030\234\030\234\030\244\030\244\030\234\030\224\030\214\030\214\030\204\030\224\030\214\030\214\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030L\030L\030D\030<\0304\0304\030<\0304\0304\0304\030$\030,\030,\030,\030\034\030\034\030\024\030\024\030\034\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\f\030\f\030\004\030\374\027\364\027\364\027\374\027\374\027\374\027\374\027\374\027\374\027d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030l\030l\030l\030|\030|\030\214\030\234\030\244\030\244\030\234\030\224\030\244\030\244\030\234\030\224\030\214\030\214\030\204\030\224\030\214\030\214\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030T\030L\030L\030D\030<\0304\0304\030<\0304\0304\0304\030$\030$\030,\030,\030\034\030\034\030\024\030\024\030\034\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\f\030\f\030\004\030\374\027\364\027\364\027\374\027\374\027\374\027\374\027\374\027\374\027d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030l\030l\030l\030t\030t\030\214\030\234\030\244\030\234\030\224\030\244\030\244\030\234\030\224\030\214\030\214\030\204\030\214\030\214\030\214\030|\030t\030\204\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030L\030L\030L\030D\030<\0304\0304\030<\0304\030,\030,\030$\030\034\030,\030,\030\034\030\034\030\024\030\024\030\024\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\374\027\374\027\374\027\374\027\364\027\364\027\374\027\374\027\374\027\374\027\374\027\374\027d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030d\030t\030t\030\204\030\234\030\234\030\234\030\224\030\234\030\244\030\234\030\224\030\214\030\214\030\204\030\214\030\214\030\214\030|\030t\030|\030|\030t\030t\030l\030d\030\\\030l\030d\030\\\030\\\030T\030L\030D\030D\030L\030L\030D\030<\0304\0304\030<\0304\030,\030,\030$\030\034\030,\030,\030\034\030\034\030\024\030\024\030\024\030\024\030\024\030\004\030\004\030\024\030\024\030\004\030\374\027\374\027\374\027\374\027\374\027\364\027\364\027\374\027\374\027\374\027\374\027\374\027\374\027"
	.size	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN, 30770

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

	.type	_RNvCs8vZMNLDlXs5_3lib13POLY_SEGMENTS,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib13POLY_SEGMENTS,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib13POLY_SEGMENTS:
	.ascii	"H\003(\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000h\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\0008\000H\000H\000H\000H\000H\000H\000H\000H\000H\000\230\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\0008\0008\0008\0008\0008\0008\0008\0008\0008\000H\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\0008\0008\0008\0008\0008\0008\0008\0008\0008\000H\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000\b\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\0008\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000(\000\030\000\360\001\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\250\000\000\000\000\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\350\000\000\000h\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000`\000\b\000\000\000\000\000\b\020\250\000\000\000\000\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\350\000\000\000h\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000`\000\b\000\000\000\000\000\b\f\250\000\000\000\000\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\350\000\000\000@\b"
	.size	_RNvCs8vZMNLDlXs5_3lib13POLY_SEGMENTS, 666

	.type	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib8LAST_MIN,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib8LAST_MIN:
	.ascii	"\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\304\022\024\023\374\022\024\023l\023\214\023t\023t\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\364\022\344\022\364\022\\\023l\023l\023l\023\264\023\373\377\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\324\022\304\022\324\022T\023T\023T\023T\023\254\023\254\023\254\023\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\264\0224\023<\023<\023<\023\224\023\254\023\224\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\034\0234\0234\0234\023\214\023\214\023\214\023\224\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\024\023\024\023\024\023\024\023l\023\214\023t\023\214\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\344\022\364\022\364\022\364\022\\\023l\023l\023t\023\264\023\254\023\254\023\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\304\022\334\022\324\022\334\022T\023T\023T\023\\\023\254\023\254\023\254\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\244\022\274\022\264\022\274\0224\023T\023<\023T\023\224\023\224\023\214\023\224\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\224\022\034\0234\0234\0234\023\214\023\214\023\214\023\214\023\373\377\264\023\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022\024\023\024\023\024\023\034\023t\023l\023l\023t\023\254\023\254\023\254\023\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022\344\022\374\022\364\022\024\023l\023\\\023\\\023l\023\254\023\254\023\224\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022\304\022\334\022\324\022\364\022T\023T\023T\023T\023\214\023\214\023\214\023\254\023\264\023\264\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022\234\022\264\022\264\022\324\022<\0234\0234\023<\023\214\023\214\023t\023\214\023\254\023\254\023\254\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022\224\022\224\022\244\0224\023\034\023\034\0234\023l\023l\023l\023\214\023\254\023\224\023\224\023\254\023\264\023\264\023\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022|\022\024\023\024\023\374\022\024\023\\\023T\023T\023l\023\214\023\214\023\214\023\224\023\254\023\254\023\254\023\264\023\373\377\373\377\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\264\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\364\022\344\022\344\022\364\022T\023T\023T\023T\023\214\023\214\023t\023\214\023\254\023\254\023\224\023\254\023\254\023\254\023\254\023\264\023\264\023\264\023\264\023\373\377\373\377\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\254\023\254\023\254\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\324\022\304\022\304\022\334\0224\0234\0234\023T\023l\023l\023l\023t\023\214\023\214\023\214\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\244\022\234\022\234\022\264\022\034\023\034\023\024\0234\023\\\023T\023T\023l\023\214\023\214\023\214\023\214\023\224\023\224\023\224\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\224\023\224\023\224\023\224\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022t\022t\022t\022\224\022\024\023\374\022\374\022\034\023T\023T\023T\023T\023t\023l\023l\023\214\023\214\023\214\023\214\023\214\023\224\023\224\023\224\023\254\023\254\023\224\023\224\023\254\023\224\023\224\023\224\023\224\023\224\023\224\023\214\023\224\023\214\023\214\023\214\023\214\023\214\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022\\\022\344\022\344\022\334\022\024\0234\0234\0234\023T\023l\023\\\023\\\023l\023\214\023\214\023t\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023t\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022\304\022\304\022\274\022\344\022\034\023\034\023\034\0234\023T\023T\023T\023l\023l\023l\023l\023t\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023t\023t\023t\023t\023l\023l\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022\234\022\224\022\224\022\304\022\024\023\024\023\024\023\034\023<\023<\023<\023T\023\\\023\\\023\\\023l\023l\023l\023l\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023l\023l\023l\023l\023l\023l\023l\023l\023\\\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022t\022d\022\\\022\234\022\364\022\364\022\344\022\024\0234\0234\0234\023T\023T\023T\023T\023T\023l\023\\\023\\\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023\\\023\\\023\\\023\\\023T\023T\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022t\022\324\022\324\022\304\022\364\022\034\023\024\023\024\0234\023<\023<\023<\023T\023T\023T\023T\023\\\023\\\023\\\023\\\023\\\023l\023\\\023\\\023l\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023T\023T\023T\023T\023T\023T\023T\023T\023T\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022,\022\264\022\244\022\244\022\324\022\024\023\374\022\374\022\034\0234\0234\0234\023<\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023<\023<\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022|\022t\022t\022\244\022\364\022\344\022\344\022\024\023\034\023\034\023\024\0234\0234\0234\0234\023<\023T\023<\023<\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023<\023<\023<\023<\023<\023<\0234\0234\0234\0234\0234\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022<\022<\022<\022t\022\324\022\304\022\304\022\364\022\024\023\024\023\024\023\024\0234\0234\0234\0234\0234\0234\0234\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022<\022\244\022\244\022\244\022\324\022\364\022\364\022\364\022\024\023\024\023\024\023\024\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\023\034\023\034\023\034\023\034\023\034\023\024\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022|\022t\022t\022\264\022\324\022\324\022\324\022\364\022\374\022\374\022\374\022\024\023\024\023\024\023\024\023\034\023\034\023\034\023\034\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022<\022<\022<\022\224\022\274\022\264\022\264\022\324\022\364\022\364\022\364\022\374\022\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\034\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\374\022\374\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\\\022\224\022\224\022\224\022\274\022\324\022\324\022\324\022\364\022\364\022\364\022\364\022\374\022\024\023\374\022\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\374\022\374\022\374\022\374\022\374\022\374\022\364\022\364\022\364\022\364\022\364\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\034\022d\022d\022d\022\234\022\274\022\264\022\274\022\324\022\334\022\334\022\334\022\364\022\364\022\364\022\364\022\374\022\374\022\364\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\344\022\344\022\344\022\344\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021$\022\034\022$\022t\022\234\022\224\022\234\022\274\022\304\022\304\022\304\022\334\022\334\022\334\022\334\022\364\022\364\022\344\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\334\022\334\022\334\022\334\022\334\022\324\022\324\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021<\022t\022t\022t\022\244\022\264\022\264\022\264\022\304\022\324\022\324\022\324\022\334\022\334\022\324\022\334\022\344\022\334\022\334\022\334\022\344\022\334\022\334\022\334\022\344\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\304\022\304\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\334\021<\022<\022D\022\204\022\224\022\224\022\224\022\264\022\264\022\264\022\274\022\324\022\304\022\304\022\304\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\304\022\304\022\304\022\304\022\304\022\304\022\274\022\274\022\274\022\274\022\274\022\264\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\354\021\344\021\374\021\\\022t\022t\022t\022\224\022\234\022\234\022\244\022\264\022\264\022\264\022\264\022\274\022\274\022\274\022\274\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\034\022<\022<\022D\022t\022\204\022|\022\204\022\244\022\234\022\234\022\244\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\234\022\234\022\234\022\234\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\274\021\374\021\354\021\004\022\\\022\\\022\\\022t\022\224\022\204\022\204\022\224\022\234\022\234\022\224\022\234\022\244\022\234\022\234\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\234\021\034\022<\022,\022D\022t\022t\022t\022t\022\204\022\204\022\204\022\204\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022|\022|\022|\022|\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\264\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\224\023\214\023\214\023\214\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\304\021\354\021\354\021\f\022\\\022\\\022D\022\\\022t\022t\022t\022t\022|\022|\022t\022|\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022|\022|\022|\022|\022|\022|\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\254\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\224\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023t\023t\023t\023l\023l\023\\\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021\254\021$\022\034\022\034\022,\022\\\022\\\022\\\022\\\022d\022d\022d\022d\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022d\022d\022d\022d\022d\022d\022\\\022\\\022\\\022\\\022\\\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023\214\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023t\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023l\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023T\023T\023T\023T\023T\023T\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021\344\021\334\021\334\021\374\021,\022,\022,\022<\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022D\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023\\\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023T\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\0234\0234\0234\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021l\021d\021d\021\234\021\004\022\004\022\004\022\034\022,\022,\022,\022<\022D\022D\022D\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022D\022D\022D\022D\022D\022D\022D\022<\022<\022<\022<\022<\022<\022<\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\023<\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\0234\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021\304\021\274\021\274\021\344\021\004\022\004\022\004\022\034\022,\022,\022,\022<\022<\022<\022<\022<\022<\022<\022<\022D\022D\022<\022<\022D\022D\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022,\022,\022,\022,\022,\022,\022$\022$\022$\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\3774\0234\0234\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\034\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\374\022\364\022\364\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\021D\021\234\021\334\021\334\021\334\021\354\021\f\022\f\022\f\022\034\022$\022$\022$\022$\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022$\022$\022$\022$\022$\022$\022$\022$\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\024\023\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\374\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\364\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\334\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021|\021|\021|\021\274\021\344\021\344\021\344\021\374\021\f\022\f\022\f\022\f\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\004\022\004\022\004\022\004\022\004\022\004\022\374\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\344\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\334\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\304\022\274\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021D\021\254\021\254\021\274\021\334\021\354\021\354\021\354\021\374\021\374\021\374\021\374\021\004\022\004\022\004\022\004\022\f\022\f\022\004\022\004\022\f\022\f\022\f\022\f\022\f\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\354\021\354\021\354\021\354\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\324\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\304\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\274\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\244\022\234\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021L\021D\021T\021\254\021\304\021\304\021\304\021\334\021\344\021\334\021\344\021\354\021\354\021\354\021\354\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\344\021\344\021\344\021\344\021\344\021\344\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\264\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\244\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\234\022\224\022\224\022\224\022\224\022\224\022\224\022\204\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020d\021\234\021\214\021\234\021\254\021\304\021\274\021\304\021\314\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\304\021\304\021\304\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\224\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022\204\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022t\022t\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\0204\021,\021D\021|\021\234\021\234\021\234\021\254\021\274\021\274\021\274\021\304\021\314\021\304\021\304\021\314\021\314\021\314\021\314\021\334\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\254\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022|\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022t\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\364\020T\021L\021d\021\204\021\234\021\214\021\234\021\254\021\254\021\254\021\254\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\244\021\244\021\244\021\244\021\244\021\244\021\234\021\234\021\234\021\234\021\234\021\234\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022d\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022\\\022D\022<\022<\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\344\020D\021d\021d\021l\021\214\021\234\021\214\021\234\021\234\021\234\021\234\021\244\021\254\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\204\021\204\021\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\\\022\\\022\\\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022D\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022<\022,\022,\022,\022,\022$\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\304\020\004\021\004\021$\021d\021l\021l\021l\021\204\021\204\021\204\021\214\021\234\021\234\021\214\021\214\021\234\021\214\021\214\021\234\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021l\021\373\377\373\377\373\377\373\377\373\377,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022,\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022$\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\f\022\004\022\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020$\021D\021D\021D\021d\021d\021l\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021l\021l\021l\021l\021l\021l\021l\021l\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021T\021\373\377\373\377\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\034\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\f\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\004\022\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\354\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\354\020\344\020\364\020D\021D\021D\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021T\021T\021T\021T\021T\021T\021T\021T\021L\021L\021L\021L\021L\021L\021L\021L\021D\021D\021D\021D\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\374\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\354\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\344\021\334\021\334\021\314\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020\f\021\f\021\024\021D\021L\021D\021D\021D\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\0214\0214\0214\0214\0214\0214\0214\021,\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\334\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\314\021\304\021\304\021\274\021\274\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020\244\020\244\020\304\020\024\021,\021,\021,\021$\0214\021,\021,\0214\0214\0214\0214\0214\0214\0214\021D\021D\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\021,\021,\021,\021,\021,\021,\021,\021,\021,\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\304\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\274\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\244\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020\344\020\f\021\f\021\004\021\004\021\024\021\024\021\024\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\254\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\244\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\234\021\214\021\204\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020l\020\344\020\344\020\344\020\324\020\364\020\364\020\364\020\004\021\004\021\004\021\004\021\004\021\004\021\004\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\364\020\364\020\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\214\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021\204\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021l\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020\204\020\204\020\204\020\204\020\304\020\304\020\304\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\004\021\004\021\004\021\004\021\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\344\020\344\020\344\020\344\020\344\020\344\020|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021|\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021l\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021d\021T\021L\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020l\020l\020l\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\314\020\314\020T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021T\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021L\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\0214\021,\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\224\020\224\020\214\020\214\020\214\020\214\020\214\020\324\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\021D\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\0214\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021,\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021\024\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\304\020\304\020\304\020\304\020\304\020\304\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021$\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\024\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\f\021\004\021\004\021\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\224\020\224\020\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\004\021\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\364\020\354\020\344\020\344\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\204\020\204\020\204\020\204\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\354\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\344\020\324\020\324\020\324\020\324\020\314\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020t\020t\020t\020t\020t\020t\020t\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\324\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\314\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\264\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\304\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\264\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\254\020\244\020\244\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020l\020l\020l\020l\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020T\020T\020T\020T\020T\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\244\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\224\020\214\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\214\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020t\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020\204\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020t\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020\024\020\024\020\024\020\024\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020l\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020\\\020T\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020T\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020L\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020,\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020\024\020"
	.size	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN, 57800

	.type	_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib9FIRST_MIN,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN:
	.ascii	"\373\377\373\377\373\377\373\377\373\377\373\377<$\024$\364#\324#\304#\264#\234#\224#\204#t#d#\\#L#D#<#,#$#\034#\024#\f#\004#\004#\004#\374\"\364\"\354\"\354\"\354\"\344\"\344\"\344\"\344\"\344\"\344\"\334\"\334\"\334\"\314\"\314\"\314\"\314\"\314\"\314\"\314\"\304\"\304\"\304\"\304\"\304\"\304\"\304\"\304\"\304\"\304\"\304\"\304\"\274\"\274\"\264\"\264\"\264\"\264\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\254\"\244\"\244\"\244\""
	.size	_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN, 170

	.type	.Lanon.fdb0ea7d801f7fa7050a8676c332d1e6.0,@object
	.section	.rodata..Lanon.fdb0ea7d801f7fa7050a8676c332d1e6.0,"a",@progbits
	.p2align	2, 0x0
.Lanon.fdb0ea7d801f7fa7050a8676c332d1e6.0:
	.asciz	"\036\000\000\000\036\000\000\000\"\000\000"
	.size	.Lanon.fdb0ea7d801f7fa7050a8676c332d1e6.0, 12

	.ident	"rustc version 1.99.0 (b940084d7 2026-09-28)"
	.section	".note.GNU-stack","",@progbits
