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
	movq	$5, 16(%rsp)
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
	movq	$5, -16(%rsp)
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
	jne	.LBB4_2
	movq	$0, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	movq	$0, _RNvCs8vZMNLDlXs5_3lib12PREFIX_BYTES.0(%rip)
.LBB4_2:
	cmpq	$2, %rsi
	movl	$2, %ebp
	cmovbq	%rsi, %rbp
	movq	24(%rcx), %rbx
	movl	%ebp, %eax
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.0(%rip), %rdx
	movl	(%rdx,%rax,4), %eax
	movq	%rax, 16(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 80(%rsp)
	movaps	%xmm0, 96(%rsp)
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
	movl	$37748736, %eax
	subq	%rbx, %rax
	movl	$0, %esi
	cmovbq	%rsi, %rax
	shrl	$21, %eax
	movq	%rcx, 256(%rsp)
	movq	%rdx, 168(%rsp)
	je	.LBB4_71
	movq	%rbx, 24(%rsp)
	incq	%rdx
	cmoveq	%r12, %rdx
	movq	%rdx, 160(%rsp)
	addq	$4, %rcx
	cmovbq	%r12, %rcx
	xorl	%edx, %edx
	movq	%rcx, %rsi
	subq	$8088, %rsi
	cmovbq	%rdx, %rsi
	shrq	$3, %rsi
	cmpq	$167, %rsi
	movl	$167, %edi
	cmovbq	%rsi, %rdi
	movq	%rdi, 272(%rsp)
	subq	$13432, %rcx
	cmovbq	%rdx, %rcx
	shrq	$3, %rcx
	cmpq	$306, %rcx
	movl	$306, %edx
	cmovbq	%rcx, %rdx
	movl	%edx, %ecx
	leaq	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN(%rip), %rdx
	leaq	(%rdx,%rcx,2), %rcx
	movq	%rcx, 280(%rsp)
	movq	16(%rsp), %rcx
	andl	$63, %ecx
	movq	%r15, 32(%rsp)
	movq	8(%rsp), %rbx
	movq	$-1, %r14
	movq	%rcx, 16(%rsp)
	jmp	.LBB4_7
	.p2align	4
.LBB4_4:
	movq	32(%rsp), %r15
	movq	120(%rsp), %r13
.LBB4_5:
	movq	24(%rsp), %rax
.LBB4_6:
	movl	$37748736, %edx
	movq	%rax, 24(%rsp)
	subq	%rax, %rdx
	movl	$0, %eax
	cmovaeq	%rdx, %rax
	shrl	$21, %eax
	je	.LBB4_72
.LBB4_7:
	movq	160(%rsp), %r12
	cmpq	$1, %rbp
	je	.LBB4_11
	movq	280(%rsp), %rdx
	testq	%rbp, %rbp
	jne	.LBB4_10
	leaq	_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN(%rip), %rdx
	leaq	(%rdx,%rax,2), %rdx
	addq	$-2, %rdx
.LBB4_10:
	movzwl	(%rdx), %eax
	cmpq	%rax, 40(%rsp)
	jae	.LBB4_12
	jmp	.LBB4_72
	.p2align	4
.LBB4_11:
	imulq	$336, %rax, %rax
	leaq	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN(%rip), %rdx
	addq	%rdx, %rax
	movq	272(%rsp), %rdx
	leaq	(%rax,%rdx,2), %rdx
	addq	$-336, %rdx
	movzwl	(%rdx), %eax
	cmpq	%rax, 40(%rsp)
	jb	.LBB4_72
.LBB4_12:
	movq	%r12, %rdx
	addq	$2097152, %rdx
	cmovbq	%r14, %rdx
	movq	%rdx, %rax
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB4_72
	movq	%rdx, 160(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	leaq	768(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	$0, 480(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movups	%xmm1, -264(%rax)
	movups	%xmm0, -280(%rax)
	movq	$0, 520(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movups	%xmm1, -224(%rax)
	movups	%xmm0, -240(%rax)
	movq	$0, 560(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movups	%xmm1, -184(%rax)
	movups	%xmm0, -200(%rax)
	movq	$0, 600(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movups	%xmm1, -144(%rax)
	movups	%xmm0, -160(%rax)
	movq	$0, 640(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movups	%xmm1, -104(%rax)
	movups	%xmm0, -120(%rax)
	movq	$0, 680(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
	movups	%xmm1, -64(%rax)
	movups	%xmm0, -80(%rax)
	movq	$0, 720(%rsp)
	movaps	80(%rsp), %xmm0
	movaps	96(%rsp), %xmm1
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
	movl	$2097152, %r9d
	leaq	224(%rsp), %rdi
	movq	%rbx, %rsi
	movq	144(%rsp), %rdx
	movq	%r12, %r8
	callq	*%rax
	movq	224(%rsp), %r14
	cmpq	$-1, %r14
	je	.LBB4_20
	movq	232(%rsp), %rbx
	movq	240(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r15d
	cmovbq	%rax, %r15
	testq	%rax, %rax
	je	.LBB4_16
	leaq	(,%r15,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	480(%rsp), %rdi
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
.LBB4_16:
	testq	%r14, %r14
	je	.LBB4_25
	testq	%rbx, %rbx
	movq	$-1, %r14
	je	.LBB4_19
	movq	%rbx, %rdi
	callq	*free@GOTPCREL(%rip)
.LBB4_19:
	movq	8(%rsp), %rbx
	jmp	.LBB4_26
	.p2align	4
.LBB4_20:
	testq	%rbx, %rbx
	movq	$-1, %r14
	je	.LBB4_67
	movq	152(%rsp), %rax
	movq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %rcx
	cmpq	%rcx, 104(%rax)
	jne	.LBB4_67
	movq	8(%rsp), %rax
	movq	(%rax), %rbx
	testq	%rbx, %rbx
	je	.LBB4_67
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
	movq	$128, 3408(%rsp)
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
	je	.LBB4_51
	movq	$1, 3432(%rsp)
	jmp	.LBB4_65
.LBB4_25:
	movq	8(%rsp), %rbx
	movq	$-1, %r14
.LBB4_26:
	movq	16(%rsp), %rcx
	addq	$2097152, %r13
	cmovbq	%r14, %r13
	movq	24(%rsp), %rax
	addq	$2097152, %rax
	cmovbq	%r14, %rax
	movq	%rax, 24(%rsp)
	movq	%rax, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	testq	%r15, %r15
	je	.LBB4_49
	movq	%r13, 120(%rsp)
	xorl	%r13d, %r13d
	jmp	.LBB4_31
	.p2align	4
.LBB4_28:
	movaps	48(%rsp), %xmm0
	movaps	64(%rsp), %xmm1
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
.LBB4_29:
	movq	16(%rsp), %rcx
.LBB4_30:
	decq	%r15
	addq	$40, %r13
	testq	%r15, %r15
	je	.LBB4_4
.LBB4_31:
	cmpq	$320, %r13
	je	.LBB4_4
	movq	480(%rsp,%r13), %r14
	movups	488(%rsp,%r13), %xmm0
	movaps	%xmm0, 224(%rsp)
	movups	504(%rsp,%r13), %xmm0
	movaps	%xmm0, 240(%rsp)
	movq	%r14, %rax
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB4_50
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
	je	.LBB4_38
	movq	200(%rsp), %rcx
	shlq	$3, %rax
	xorl	%edx, %edx
	xorl	%ebx, %ebx
	movl	$29, %r9d
	jmp	.LBB4_36
	.p2align	4
.LBB4_35:
	addq	%rsi, %rbx
	addq	$8, %rdx
	cmpq	%rdx, %rax
	je	.LBB4_39
.LBB4_36:
	movq	(%rcx,%rdx), %rdi
	movl	$32, %esi
	cmpq	$2, %rdi
	jb	.LBB4_35
	bsrq	%rdi, %rsi
	movq	$24, 48(%rsp)
	movq	$23, 56(%rsp)
	movq	$22, 64(%rsp)
	movq	48(%rsp,%rbp,8), %rdi
	subq	%rsi, %rdi
	movl	$0, %r8d
	cmovaeq	%rdi, %r8
	movq	$8, 48(%rsp)
	movq	$5, 56(%rsp)
	movq	$1, 64(%rsp)
	movq	48(%rsp,%rbp,8), %rdi
	movq	$14, 48(%rsp)
	movq	$11, 56(%rsp)
	movq	$8, 64(%rsp)
	cmpq	48(%rsp,%rbp,8), %r8
	movl	$31, %esi
	sbbq	$0, %rsi
	cmpq	%rdi, %r8
	cmovbq	%r9, %rsi
	jmp	.LBB4_35
	.p2align	4
.LBB4_38:
	xorl	%ebx, %ebx
.LBB4_39:
	cmpq	$0, 192(%rsp)
	je	.LBB4_41
	movq	200(%rsp), %rdi
	callq	*free@GOTPCREL(%rip)
.LBB4_41:
	movaps	304(%rsp), %xmm0
	movaps	320(%rsp), %xmm1
	movaps	%xmm1, 64(%rsp)
	movaps	%xmm0, 48(%rsp)
	cmpq	40(%rsp), %rbx
	jae	.LBB4_45
	cmpq	$0, 128(%rsp)
	movq	136(%rsp), %rdi
	je	.LBB4_28
	testq	%rdi, %rdi
	je	.LBB4_28
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB4_28
	.p2align	4
.LBB4_45:
	cmpq	$0, 184(%rsp)
	movq	16(%rsp), %rcx
	je	.LBB4_48
	testq	%r12, %r12
	movq	8(%rsp), %rbx
	movq	$-1, %r14
	je	.LBB4_30
	movq	%r12, %rdi
	callq	*free@GOTPCREL(%rip)
	jmp	.LBB4_29
.LBB4_48:
	movq	8(%rsp), %rbx
	movq	$-1, %r14
	jmp	.LBB4_30
	.p2align	4
.LBB4_49:
	movq	32(%rsp), %r15
	jmp	.LBB4_5
.LBB4_50:
	movq	32(%rsp), %r15
	movq	120(%rsp), %r13
	movq	$-1, %r14
	jmp	.LBB4_5
.LBB4_51:
	leaq	312(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%rbx
	movl	$1, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	320(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$2, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	328(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$3, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	336(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$4, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	344(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$5, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	352(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$6, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	360(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$7, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	368(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$8, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	376(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movl	$9, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	384(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*pthread_create@GOTPCREL(%rip)
	movq	pthread_create@GOTPCREL(%rip), %r8
	movl	$10, %ebx
	testl	%eax, %eax
	jne	.LBB4_62
	leaq	392(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	*%r8
	movl	$11, %ebx
	testl	%eax, %eax
	je	.LBB4_70
.LBB4_62:
	movq	$1, 3432(%rsp)
.LBB4_63:
	leaq	48(%rsp), %r12
	xorl	%r14d, %r14d
	movq	pthread_join@GOTPCREL(%rip), %r15
	.p2align	4
.LBB4_64:
	movq	$0, 48(%rsp)
	movq	304(%rsp,%r14,8), %rdi
	movq	%r12, %rsi
	callq	*%r15
	incq	%r14
	cmpq	%r14, %rbx
	jne	.LBB4_64
.LBB4_65:
	movq	3432(%rsp), %rax
	testq	%rax, %rax
	je	.LBB4_68
	movq	$-1, %r14
	movq	32(%rsp), %r15
	.p2align	4
.LBB4_67:
	addq	$2097152, %r13
	cmovbq	%r14, %r13
	movq	24(%rsp), %rax
	addq	$2097152, %rax
	cmovbq	%r14, %rax
	movq	%rax, _RNvCs8vZMNLDlXs5_3lib11USED_HASHES(%rip)
	movq	8(%rsp), %rbx
	movq	16(%rsp), %rcx
	jmp	.LBB4_6
.LBB4_68:
	movq	3448(%rsp), %rax
	cmpq	$8, %rax
	movl	$8, %r15d
	cmovbq	%rax, %r15
	testq	%rax, %rax
	movq	$-1, %r14
	je	.LBB4_19
	leaq	(,%r15,8), %rax
	leaq	(%rax,%rax,4), %rdx
	leaq	480(%rsp), %rdi
	leaq	800(%rsp), %rsi
	callq	*memcpy@GOTPCREL(%rip)
	jmp	.LBB4_19
.LBB4_70:
	movl	$12, %ebx
	jmp	.LBB4_63
.LBB4_71:
	movq	$-1, %r14
.LBB4_72:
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
	.ascii	"\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\3774\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\3774\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\377\373\3774\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\374\030\024\031\024\031\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\0314\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\334\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\024\031\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\274\030\334\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\374\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\334\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\274\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030|\030\234\030\234\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030|\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030\234\030"
	.size	_RNvCs8vZMNLDlXs5_3lib10MIDDLE_MIN, 6048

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
	.ascii	"\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\234\022\224\022\214\022\204\022|\022t\022t\022d\022\\\022t\022t\022t\022|\022\204\022\204\022\204\022\214\022\224\022\224\022\224\022\234\022\234\022\234\022\234\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022\254\022"
	.size	_RNvCs8vZMNLDlXs5_3lib8LAST_MIN, 614

	.type	_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN,@object
	.section	.rodata._RNvCs8vZMNLDlXs5_3lib9FIRST_MIN,"a",@progbits
	.p2align	1, 0x0
_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN:
	.ascii	"\204\"\274\"\344\"\374\"\024#\034#,#4#<#<#D#D#D#<#<#4#,#$#"
	.size	_RNvCs8vZMNLDlXs5_3lib9FIRST_MIN, 36

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.0,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.0,"a",@progbits
	.p2align	2, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.0:
	.asciz	"#\000\000\000%\000\000\000\"\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.0, 12

	.ident	"rustc version 1.99.0 (b940084d7 2026-09-28)"
	.section	".note.GNU-stack","",@progbits
