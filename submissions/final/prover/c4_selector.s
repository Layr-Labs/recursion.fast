	.file	"c4_selector.3e5d42212dd57cea-cgu.0"
	.section	.text._ZN11c4_selector16pow_worker_entry17h0f4ff066dfe9509dE,"ax",@progbits
	.p2align	4
	.type	_ZN11c4_selector16pow_worker_entry17h0f4ff066dfe9509dE,@function
_ZN11c4_selector16pow_worker_entry17h0f4ff066dfe9509dE:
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
	.size	_ZN11c4_selector16pow_worker_entry17h0f4ff066dfe9509dE, .Lfunc_end0-_ZN11c4_selector16pow_worker_entry17h0f4ff066dfe9509dE
	.cfi_endproc

	.section	.text._ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE,"ax",@progbits
	.p2align	4
	.type	_ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE,@function
_ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE:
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
	.size	_ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE, .Lfunc_end1-_ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE
	.cfi_endproc

	.section	.text.c4_layer_width,"ax",@progbits
	.globl	c4_layer_width
	.p2align	4
	.type	c4_layer_width,@function
c4_layer_width:
	.cfi_startproc
	movl	$32, %eax
	cmpq	$2, %rsi
	jb	.LBB2_8
	bsrq	%rsi, %rax
	xorl	%edx, %edx
	cmpq	$2, %rdi
	movl	$0, %ecx
	adcq	$22, %rcx
	subq	%rax, %rcx
	cmovbq	%rdx, %rcx
	cmpq	$1, %rdi
	je	.LBB2_5
	testq	%rdi, %rdi
	jne	.LBB2_3
	movl	$7, %esi
	movl	$14, %edx
	movl	$29, %eax
	cmpq	%rsi, %rcx
	jae	.LBB2_7
	jmp	.LBB2_8
.LBB2_5:
	movl	$5, %esi
	movl	$11, %edx
	movl	$29, %eax
	cmpq	%rsi, %rcx
	jb	.LBB2_8
.LBB2_7:
	cmpq	%rdx, %rcx
	movl	$31, %eax
	sbbq	$0, %rax
.LBB2_8:
	retq
.LBB2_3:
	movl	$1, %esi
	movl	$8, %edx
	movl	$29, %eax
	cmpq	%rsi, %rcx
	jae	.LBB2_7
	jmp	.LBB2_8
.Lfunc_end2:
	.size	c4_layer_width, .Lfunc_end2-c4_layer_width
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
	subq	$440, %rsp
	.cfi_def_cfa_offset 496
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r13
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, 48(%rsp)
	testq	%rsi, %rsi
	jne	.LBB3_2
	movq	$0, _ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E(%rip)
.LBB3_2:
	cmpq	$2, %r14
	movl	$2, %ebp
	cmovaeq	%rbp, %r14
	movq	24(%rcx), %r12
	movl	%r14d, %eax
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.0(%rip), %rdx
	movl	(%rdx,%rax,4), %eax
	movq	%rax, 8(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 336(%rsp)
	movaps	%xmm0, 352(%rsp)
	movaps	%xmm0, 288(%rsp)
	movaps	%xmm0, 304(%rsp)
	movaps	%xmm0, 320(%rsp)
	leaq	288(%rsp), %rdi
	movq	%rbx, %rsi
	movq	%rcx, 112(%rsp)
	movq	%rcx, %rdx
	movq	%r8, %rcx
	movq	%r8, 128(%rsp)
	xorl	%r8d, %r8d
	movq	%r13, %r9
	callq	*c4_next_pow_nonce_from_t@GOTPCREL(%rip)
	movq	%rbx, %rdx
	movq	320(%rsp), %r15
	incq	%r15
	movq	$-1, %rax
	cmoveq	%rax, %r15
	movq	%r15, %rbx
	lock		xaddq	%rbx, _ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E(%rip)
	movaps	288(%rsp), %xmm0
	movaps	304(%rsp), %xmm1
	movaps	%xmm1, 160(%rsp)
	movaps	%xmm0, 144(%rsp)
	leaq	192(%rsp), %rdi
	leaq	144(%rsp), %r8
	movq	%r14, %rsi
	movq	%rdx, 120(%rsp)
	movq	%r12, 96(%rsp)
	movq	%r12, %rcx
	callq	_ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE
	movups	192(%rsp), %xmm0
	movups	208(%rsp), %xmm1
	movaps	%xmm0, 256(%rsp)
	movaps	%xmm1, 272(%rsp)
	movq	224(%rsp), %r12
	movq	232(%rsp), %rdx
	movq	240(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	248(%rsp), %rdi
	movq	320(%rsp), %rsi
	movq	%r14, 104(%rsp)
	leal	(,%r14,8), %eax
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.2(%rip), %rcx
	movq	(%rax,%rcx), %rcx
	movq	%rcx, 88(%rsp)
	cmpq	%rcx, %rdi
	movq	%r15, 24(%rsp)
	jbe	.LBB3_3
	movq	%rdx, (%rsp)
	movq	%r13, 64(%rsp)
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.1(%rip), %rcx
	movq	(%rax,%rcx), %rcx
	movq	%rcx, 56(%rsp)
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.3(%rip), %rcx
	movq	(%rax,%rcx), %rcx
	movq	%rcx, 80(%rsp)
	leaq	.Lanon.3e45e887ba32de4821682fe6aeedf203.4(%rip), %rcx
	movq	%rsi, %r14
	incq	%r14
	movq	$-1, %rdx
	cmoveq	%rdx, %r14
	movq	(%rax,%rcx), %rax
	movq	%rax, 72(%rsp)
	addq	%r15, %rbx
	cmovbq	%rdx, %rbx
	movq	8(%rsp), %rax
	andl	$63, %eax
	movq	%rax, 8(%rsp)
	movq	%rbx, %rcx
	.p2align	4
.LBB3_7:
	movq	$-1, %rax
	movq	$-1, %rdx
	addq	72(%rsp), %rcx
	jb	.LBB3_9
	movq	%rcx, %rdx
.LBB3_9:
	addq	80(%rsp), %rdx
	movq	24(%rsp), %rbx
	movq	128(%rsp), %rcx
	movq	120(%rsp), %r15
	jb	.LBB3_11
	movq	%rdx, %rax
.LBB3_11:
	cmpq	$110000000, %rax
	ja	.LBB3_12
	movq	%rdi, 40(%rsp)
	movq	%rsi, 16(%rsp)
	movaps	336(%rsp), %xmm0
	movaps	352(%rsp), %xmm1
	movaps	%xmm1, 160(%rsp)
	movaps	%xmm0, 144(%rsp)
	xorps	%xmm0, %xmm0
	leaq	176(%rsp), %rax
	movups	%xmm0, (%rax)
	leaq	144(%rsp), %rdi
	movq	%r15, %rsi
	movq	112(%rsp), %rdx
	movq	%r14, %r8
	movq	64(%rsp), %r9
	callq	*c4_next_pow_nonce_from_t@GOTPCREL(%rip)
	movq	176(%rsp), %rax
	movq	%rax, %rsi
	subq	%r14, %rsi
	movl	$0, %ecx
	cmovbq	%rcx, %rsi
	incq	%rsi
	addq	%rsi, %rbx
	movq	$-1, %rcx
	cmovbq	%rcx, %rbx
	movq	%rsi, %rdx
	lock		xaddq	%rdx, _ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E(%rip)
	movq	$-1, %rdi
	addq	%rsi, %rdx
	jb	.LBB3_15
	movq	%rdx, %rdi
.LBB3_15:
	movq	%rbx, 24(%rsp)
	movq	%rax, %r14
	incq	%r14
	cmoveq	%rcx, %r14
	movq	8(%rsp), %rcx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.LBB3_27
	movq	%rdi, 136(%rsp)
	movaps	144(%rsp), %xmm0
	movaps	160(%rsp), %xmm1
	movaps	%xmm1, 416(%rsp)
	movaps	%xmm0, 400(%rsp)
	leaq	192(%rsp), %rdi
	movq	104(%rsp), %rsi
	movq	%r15, %rdx
	movq	96(%rsp), %rcx
	leaq	400(%rsp), %r8
	callq	_ZN11c4_selector17eval_ticket_bytes17hcfa7434ce22e78beE
	movups	192(%rsp), %xmm0
	movups	208(%rsp), %xmm1
	movaps	%xmm0, 368(%rsp)
	movaps	%xmm1, 384(%rsp)
	movq	224(%rsp), %rbx
	movq	232(%rsp), %r15
	movq	248(%rsp), %r13
	movq	40(%rsp), %rax
	cmpq	%rax, %r13
	jae	.LBB3_17
	movq	240(%rsp), %rax
	movq	%rax, 32(%rsp)
	testq	%r12, %r12
	movq	(%rsp), %rdi
	je	.LBB3_25
	testq	%rdi, %rdi
	je	.LBB3_25
	callq	*free@GOTPCREL(%rip)
.LBB3_25:
	movaps	368(%rsp), %xmm0
	movaps	384(%rsp), %xmm1
	movaps	%xmm1, 272(%rsp)
	movaps	%xmm0, 256(%rsp)
	movq	176(%rsp), %rsi
	cmpq	56(%rsp), %rbp
	movq	136(%rsp), %rcx
	jb	.LBB3_22
	jmp	.LBB3_5
	.p2align	4
.LBB3_17:
	testq	%rbx, %rbx
	movq	16(%rsp), %rsi
	je	.LBB3_18
	testq	%r15, %r15
	je	.LBB3_18
	movq	%rax, %r13
	movq	%r15, %rdi
	callq	*free@GOTPCREL(%rip)
	movq	16(%rsp), %rsi
	movq	%r12, %rbx
	movq	(%rsp), %r15
	cmpq	56(%rsp), %rbp
	movq	136(%rsp), %rcx
	jb	.LBB3_22
	jmp	.LBB3_5
	.p2align	4
.LBB3_18:
	movq	%r12, %rbx
	movq	(%rsp), %r15
	movq	%rax, %r13
	cmpq	56(%rsp), %rbp
	movq	136(%rsp), %rcx
	jae	.LBB3_5
.LBB3_22:
	incq	%rbp
	movq	%r13, %rdi
	movq	%r15, (%rsp)
	movq	%rbx, %r12
	cmpq	88(%rsp), %r13
	ja	.LBB3_7
	jmp	.LBB3_5
.LBB3_3:
	movq	%r12, %rbx
	movq	%rdx, %r15
	jmp	.LBB3_4
.LBB3_12:
	movq	%r12, %rbx
	movq	(%rsp), %r15
.LBB3_4:
	movq	%rdi, %r13
.LBB3_5:
	movaps	256(%rsp), %xmm0
	movaps	272(%rsp), %xmm1
	movq	48(%rsp), %rax
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rsi, 32(%rax)
	movq	24(%rsp), %rcx
	movq	%rcx, 40(%rax)
	movq	%r13, 48(%rax)
	movq	%rbx, 56(%rax)
	movq	%r15, 64(%rax)
	movq	32(%rsp), %rcx
	movq	%rcx, 72(%rax)
	addq	$440, %rsp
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
.LBB3_27:
	.cfi_def_cfa_offset 496
	movq	%r12, %rbx
	movq	(%rsp), %r15
	movq	40(%rsp), %r13
	movq	16(%rsp), %rsi
	jmp	.LBB3_5
.Lfunc_end3:
	.size	c4_select_ticket, .Lfunc_end3-c4_select_ticket
	.cfi_endproc

	.section	.text.c4_service_pow_parallel,"ax",@progbits
	.globl	c4_service_pow_parallel
	.p2align	4
	.type	c4_service_pow_parallel,@function
c4_service_pow_parallel:
	.cfi_startproc
	xorl	%eax, %eax
	testq	%r8, %r8
	je	.LBB4_13
	testq	%r9, %r9
	je	.LBB4_13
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
	movq	104(%r9), %r9
	cmpq	_RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated@GOTPCREL(%rip), %r9
	jne	.LBB4_12
	movq	(%r8), %r8
	testq	%r8, %r8
	je	.LBB4_12
	movq	%rdi, 16(%rsp)
	addq	$16, %r8
	movups	(%rsi), %xmm0
	movups	16(%rsi), %xmm1
	movaps	%xmm1, 48(%rsp)
	movabsq	$8796093022209, %rax
	xorl	%esi, %esi
	cmpq	%rax, %rcx
	setb	%sil
	movabsq	$8796093022208, %rax
	cmpq	%rax, %rcx
	movl	$4096, %eax
	movl	$16384, %edi
	cmovaq	%rax, %rdi
	movaps	%xmm0, 32(%rsp)
	leaq	(%rsi,%rsi,2), %r12
	addq	$8, %r12
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 80(%rsp)
	movq	%r8, 96(%rsp)
	movq	%rdx, 8(%rsp)
	movq	%rdx, 104(%rsp)
	movq	%rcx, 112(%rsp)
	movq	%rdi, 120(%rsp)
	movq	$0, 128(%rsp)
	movq	$-1, 136(%rsp)
	movaps	%xmm0, 144(%rsp)
	movaps	%xmm0, 224(%rsp)
	movaps	%xmm0, 208(%rsp)
	movaps	%xmm0, 192(%rsp)
	movaps	%xmm0, 176(%rsp)
	movaps	%xmm0, 160(%rsp)
	movq	$0, 240(%rsp)
	leaq	160(%rsp), %rbx
	xorl	%r13d, %r13d
	leaq	_ZN11c4_selector16pow_worker_entry17h0f4ff066dfe9509dE(%rip), %r14
	leaq	32(%rsp), %r15
	movq	pthread_create@GOTPCREL(%rip), %rbp
	.p2align	4
.LBB4_5:
	movq	%rbx, %rdi
	xorl	%esi, %esi
	movq	%r14, %rdx
	movq	%r15, %rcx
	callq	*%rbp
	testl	%eax, %eax
	jne	.LBB4_6
	incq	%r13
	addq	$8, %rbx
	cmpq	%r13, %r12
	jne	.LBB4_5
	movq	%r12, %r13
	jmp	.LBB4_7
.LBB4_6:
	movq	$1, 144(%rsp)
	testq	%r13, %r13
	je	.LBB4_9
.LBB4_7:
	xorl	%r14d, %r14d
	leaq	24(%rsp), %rbx
	movq	pthread_join@GOTPCREL(%rip), %r15
	.p2align	4
.LBB4_8:
	movq	$0, 24(%rsp)
	movq	160(%rsp,%r14,8), %rdi
	movq	%rbx, %rsi
	callq	*%r15
	incq	%r14
	cmpq	%r14, %r13
	jne	.LBB4_8
.LBB4_9:
	movq	136(%rsp), %rcx
	movq	144(%rsp), %rdx
	xorl	%eax, %eax
	cmpq	$-1, %rcx
	je	.LBB4_12
	testq	%rdx, %rdx
	jne	.LBB4_12
	xorl	%eax, %eax
	movq	%rcx, %rdx
	subq	8(%rsp), %rdx
	cmovaeq	%rdx, %rax
	incq	%rax
	leaq	64(%rsp), %rdx
	movups	(%rdx), %xmm0
	movups	16(%rdx), %xmm1
	movq	16(%rsp), %rdx
	movups	%xmm1, 16(%rdx)
	movups	%xmm0, (%rdx)
	movq	%rcx, 32(%rdx)
	movq	%rax, 40(%rdx)
	movl	$1, %eax
.LBB4_12:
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
.LBB4_13:
	retq
.Lfunc_end4:
	.size	c4_service_pow_parallel, .Lfunc_end4-c4_service_pow_parallel
	.cfi_endproc

	.type	_ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E,@object
	.section	.bss._ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E,"aw",@nobits
	.p2align	3, 0x0
_ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E:
	.zero	8
	.size	_ZN11c4_selector11USED_HASHES17h12c6052b443fc7f9E, 8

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
	.asciz	"\002\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\005\000\000\000\000\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.1, 24

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.2,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.2,"a",@progbits
	.p2align	3, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.2:
	.asciz	"\312!\000\000\000\000\000\000\370\026\000\000\000\000\000\000\250\021\000\000\000\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.2, 24

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.3,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.3:
	.asciz	"\200\314\006\002\000\000\000\000@\307\336\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.3, 24

	.type	.Lanon.3e45e887ba32de4821682fe6aeedf203.4,@object
	.section	.rodata..Lanon.3e45e887ba32de4821682fe6aeedf203.4,"a",@progbits
	.p2align	3, 0x0
.Lanon.3e45e887ba32de4821682fe6aeedf203.4:
	.asciz	"\204\376\304\003\000\000\000\000\002c%\001\000\000\000\000\221T\336\000\000\000\000"
	.size	.Lanon.3e45e887ba32de4821682fe6aeedf203.4, 24

	.ident	"rustc version 1.95.0 (59807616e 2026-04-14)"
	.section	".note.GNU-stack","",@progbits
