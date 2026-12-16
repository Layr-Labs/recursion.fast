	.file	"forest.c"
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI0_0:
	.zero	16,85
.LCPI0_1:
	.zero	16,51
.LCPI0_2:
	.zero	16,15
.LCPI0_3:
	.long	32
	.long	32
	.long	32
	.long	32
	.text
	.globl	rf_select
	.p2align	4
	.type	rf_select,@function
rf_select:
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
	subq	$33048, %rsp
	.cfi_def_cfa_offset 33104
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r15
	movq	%rdx, %r13
	movq	%rsi, %rbp
	movq	136(%r8), %rdx
	leal	-15(%r9), %eax
	cmpl	$-4, %eax
	ja	.LBB0_1
	movq	%rbp, %rsi
	movq	%rdx, %rax
	movq	%r13, %rdx
	movq	%r15, %rcx
	xorl	%r8d, %r8d
	addq	$33048, %rsp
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
	jmpq	*%rax
.LBB0_1:
	.cfi_def_cfa_offset 33104
	leal	-14(%r9), %ecx
	negl	%ecx
	cmpl	$14, %r9d
	movq	%rdi, 40(%rsp)
	movq	%rdx, 144(%rsp)
	jne	.LBB0_2
	movl	$0, %fs:credit@TPOFF
	movl	$224, %r10d
	jmp	.LBB0_4
.LBB0_2:
	movl	$512, %r10d
.LBB0_4:
	movl	$48, %eax
	shll	%cl, %eax
	movl	%eax, 24(%rsp)
	movq	24(%r8), %rax
	movq	%rax, 168(%rsp)
	movq	40(%r8), %rax
	movq	%rax, 112(%rsp)
	movl	$64, %r11d
	subl	%r9d, %r11d
	movl	%ecx, %eax
	movq	%rax, 48(%rsp)
	addl	%ecx, %ecx
	movl	$11, %r12d
	subl	%ecx, %r12d
	movd	%r12d, %xmm0
	pshufd	$0, %xmm0, %xmm9
	movd	%r10d, %xmm0
	pshufd	$0, %xmm0, %xmm10
	xorl	%edi, %edi
	xorl	%esi, %esi
	xorl	%ebx, %ebx
	movl	$0, 12(%rsp)
	movq	%r9, 128(%rsp)
	movq	%r15, 120(%rsp)
	movq	%r13, 136(%rsp)
	movq	%rbp, %r14
	movl	%r10d, 32(%rsp)
	movq	%r11, 160(%rsp)
	movl	%r12d, 28(%rsp)
	movdqa	%xmm9, 224(%rsp)
	movdqa	%xmm10, 208(%rsp)
	jmp	.LBB0_5
	.p2align	4
.LBB0_42:
	movq	104(%rsp), %rax
	movq	40(%rsp), %rdx
	movq	%rax, 48(%rdx)
	movdqu	56(%rsp), %xmm0
	movdqu	72(%rsp), %xmm1
	movdqu	88(%rsp), %xmm2
	movdqu	%xmm2, 32(%rdx)
	movdqu	%xmm1, 16(%rdx)
	movdqu	%xmm0, (%rdx)
	movl	%fs:credit@TPOFF, %eax
	addl	%ecx, %eax
	movl	%ecx, 12(%rsp)
	movq	48(%rsp), %rcx
	leaq	.L__const.rf_select.goal(%rip), %rdx
	cmpl	(%rdx,%rcx,4), %eax
	jae	.LBB0_45
.LBB0_43:
	movq	96(%rsp), %rbx
	incq	%rbx
	incl	%edi
	cmpl	24(%rsp), %edi
	movq	128(%rsp), %r9
	movq	120(%rsp), %r15
	je	.LBB0_44
.LBB0_5:
	movl	%edi, 36(%rsp)
	movq	%rsi, 152(%rsp)
	leaq	56(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%r13, %rdx
	movq	%r15, %rcx
	movq	%rbx, %r8
	callq	*144(%rsp)
	cmpq	$0, 56(%rsp)
	je	.LBB0_7
	movq	104(%rsp), %rax
	movq	%rax, 16(%rsp)
	leaq	64(%rsp), %rdx
	jmp	.LBB0_19
	.p2align	4
.LBB0_7:
	xorl	%eax, %eax
.LBB0_8:
	movq	%rax, 16(%rsp)
	leaq	(%rax,%rbx), %r12
	movl	$1024, %r9d
	movq	%rbp, %rdi
	movq	%r13, %rsi
	movq	%r15, %rdx
	movq	%r12, %rcx
	leaq	272(%rsp), %r8
	callq	*112(%rsp)
	movl	$3, %eax
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB0_13:
	movq	%rsi, %rdi
	shlq	$5, %rdi
	movq	288(%rsp,%rdx), %r8
	movq	160(%rsp), %rcx
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.LBB0_14
	movq	320(%rsp,%rdx), %r8
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.LBB0_15
	movq	352(%rsp,%rdx), %r8
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.LBB0_16
	movq	384(%rsp,%rdx), %rdi
	shrq	%cl, %rdi
	testq	%rdi, %rdi
	je	.LBB0_17
	addq	$4, %rsi
	addq	$4, %rax
	subq	$-128, %rdx
	cmpq	$32768, %rdx
	jne	.LBB0_13
	movq	16(%rsp), %rax
	addq	$1024, %rax
	jmp	.LBB0_8
.LBB0_14:
	leaq	(%rsp,%rdi), %rcx
	addq	$272, %rcx
	addq	$-3, %rax
	jmp	.LBB0_18
.LBB0_15:
	leaq	(%rsp,%rdi), %rcx
	addq	$304, %rcx
	addq	$-2, %rax
	jmp	.LBB0_18
.LBB0_16:
	leaq	(%rsp,%rdi), %rcx
	addq	$336, %rcx
	decq	%rax
	jmp	.LBB0_18
.LBB0_17:
	leaq	(%rsp,%rdx), %rcx
	addq	$368, %rcx
.LBB0_18:
	leaq	64(%rsp), %rdx
	addq	%r12, %rax
	movq	16(%rsp), %rsi
	addq	$1024, %rsi
	movq	$1, 56(%rsp)
	movdqu	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	movups	%xmm1, 16(%rdx)
	movdqu	%xmm0, (%rdx)
	movq	%rax, 96(%rsp)
	movq	%rsi, 16(%rsp)
	movq	%rsi, 104(%rsp)
.LBB0_19:
	movq	48(%rsp), %rax
	leaq	.L__const.savings.height(%rip), %rcx
	movl	(%rcx,%rax,4), %r12d
	leaq	.L__const.savings.count(%rip), %rcx
	movl	(%rcx,%rax,4), %r15d
	movdqu	(%rdx), %xmm0
	movdqu	16(%rdx), %xmm1
	movdqa	%xmm1, 192(%rsp)
	movdqa	%xmm0, 176(%rsp)
	xorl	%ebp, %ebp
	movl	$-1, %r13d
	movl	%r12d, %ecx
	shll	%cl, %r13d
	movl	$128, %eax
	xorl	%edx, %edx
	divl	%r12d
	movl	%eax, %ebx
	notl	%r13d
	cmpl	%r15d, %ebp
	jae	.LBB0_21
	.p2align	4
.LBB0_27:
	movq	176(%rsp), %rax
	movq	184(%rsp), %rsi
	movl	%ebp, %ebp
	xorl	%edx, %edx
	movdqa	224(%rsp), %xmm9
	movdqa	208(%rsp), %xmm10
	pcmpeqd	%xmm11, %xmm11
	movdqa	.LCPI0_0(%rip), %xmm12
	movdqa	.LCPI0_1(%rip), %xmm13
	movdqa	.LCPI0_2(%rip), %xmm14
	pxor	%xmm15, %xmm15
	.p2align	4
.LBB0_28:
	movl	%eax, %edi
	andl	%r13d, %edi
	testq	%rbp, %rbp
	je	.LBB0_29
	movq	%rbp, %rcx
	.p2align	4
.LBB0_31:
	leal	-1(%rcx), %r8d
	movl	272(%rsp,%r8,4), %r9d
	cmpl	%edi, %r9d
	jbe	.LBB0_34
	movl	%r9d, 272(%rsp,%rcx,4)
	decq	%rcx
	testq	%r8, %r8
	jne	.LBB0_31
	xorl	%ecx, %ecx
.LBB0_34:
	movl	%ecx, %r8d
	jmp	.LBB0_35
	.p2align	4
.LBB0_29:
	xorl	%r8d, %r8d
.LBB0_35:
	movl	%r12d, %ecx
	shrdq	%cl, %rsi, %rax
	incq	%rbp
	movl	%edi, 272(%rsp,%r8,4)
	movq	%rsi, %rdi
	shrq	%cl, %rdi
	incl	%edx
	testb	$64, %r12b
	cmovneq	%rdi, %rax
	movl	$0, %esi
	cmoveq	%rdi, %rsi
	cmpl	%ebx, %edx
	jae	.LBB0_22
	cmpl	%ebp, %r15d
	ja	.LBB0_28
	jmp	.LBB0_22
	.p2align	4
.LBB0_21:
	movdqa	224(%rsp), %xmm9
	movdqa	208(%rsp), %xmm10
	pcmpeqd	%xmm11, %xmm11
	movdqa	.LCPI0_0(%rip), %xmm12
	movdqa	.LCPI0_1(%rip), %xmm13
	movdqa	.LCPI0_2(%rip), %xmm14
	pxor	%xmm15, %xmm15
.LBB0_22:
	cmpl	%r15d, %ebp
	je	.LBB0_23
	movl	$32, %ecx
	leaq	240(%rsp), %rdi
	movq	%r14, %rsi
	leaq	176(%rsp), %rdx
	callq	*168(%rsp)
	movdqu	240(%rsp), %xmm0
	movdqu	256(%rsp), %xmm1
	movdqa	%xmm1, 192(%rsp)
	movdqa	%xmm0, 176(%rsp)
	cmpl	%r15d, %ebp
	jae	.LBB0_21
	jmp	.LBB0_27
	.p2align	4
.LBB0_23:
	cmpl	$3, %r15d
	movl	$2, %eax
	cmovbl	%eax, %r15d
	leaq	-1(%r15), %rcx
	movq	%rcx, %rdx
	andq	$-8, %rdx
	leaq	1(%rdx), %rax
	movd	272(%rsp), %xmm0
	pshufd	$0, %xmm0, %xmm3
	pxor	%xmm0, %xmm0
	xorl	%esi, %esi
	pxor	%xmm1, %xmm1
	.p2align	4
.LBB0_24:
	movups	276(%rsp,%rsi,4), %xmm2
	shufps	$3, %xmm2, %xmm3
	shufps	$152, %xmm2, %xmm3
	movaps	%xmm2, %xmm4
	xorps	%xmm3, %xmm4
	pcmpeqd	%xmm2, %xmm3
	movdqa	%xmm3, %xmm5
	pand	%xmm10, %xmm3
	paddd	%xmm3, %xmm0
	movups	292(%rsp,%rsi,4), %xmm3
	shufps	$3, %xmm3, %xmm2
	shufps	$152, %xmm3, %xmm2
	movaps	%xmm3, %xmm6
	xorps	%xmm2, %xmm6
	pcmpeqd	%xmm3, %xmm2
	movaps	%xmm4, %xmm7
	psrld	$1, %xmm7
	por	%xmm4, %xmm7
	movdqa	%xmm7, %xmm4
	psrld	$2, %xmm4
	por	%xmm7, %xmm4
	movdqa	%xmm4, %xmm7
	psrld	$4, %xmm7
	por	%xmm4, %xmm7
	movdqa	%xmm7, %xmm4
	psrld	$8, %xmm4
	por	%xmm7, %xmm4
	movdqa	%xmm4, %xmm7
	psrld	$16, %xmm7
	por	%xmm4, %xmm7
	pxor	%xmm11, %xmm7
	movdqa	%xmm7, %xmm4
	psrlw	$1, %xmm4
	pand	%xmm12, %xmm4
	psubb	%xmm4, %xmm7
	movdqa	%xmm7, %xmm4
	pand	%xmm13, %xmm4
	psrlw	$2, %xmm7
	pand	%xmm13, %xmm7
	paddb	%xmm4, %xmm7
	movdqa	%xmm7, %xmm4
	psrlw	$4, %xmm4
	paddb	%xmm7, %xmm4
	pand	%xmm14, %xmm4
	movdqa	%xmm4, %xmm7
	punpckhdq	%xmm15, %xmm7
	psadbw	%xmm15, %xmm7
	punpckldq	%xmm15, %xmm4
	psadbw	%xmm15, %xmm4
	packuswb	%xmm7, %xmm4
	movaps	%xmm6, %xmm7
	psrld	$1, %xmm7
	por	%xmm6, %xmm7
	movdqa	%xmm7, %xmm6
	psrld	$2, %xmm6
	por	%xmm7, %xmm6
	movdqa	%xmm6, %xmm7
	psrld	$4, %xmm7
	por	%xmm6, %xmm7
	movdqa	%xmm7, %xmm6
	psrld	$8, %xmm6
	por	%xmm7, %xmm6
	movdqa	%xmm6, %xmm7
	psrld	$16, %xmm7
	por	%xmm6, %xmm7
	pxor	%xmm11, %xmm7
	movdqa	%xmm7, %xmm6
	psrlw	$1, %xmm6
	pand	%xmm12, %xmm6
	psubb	%xmm6, %xmm7
	movdqa	%xmm7, %xmm6
	pand	%xmm13, %xmm6
	psrlw	$2, %xmm7
	pand	%xmm13, %xmm7
	paddb	%xmm6, %xmm7
	movdqa	%xmm7, %xmm6
	psrlw	$4, %xmm6
	paddb	%xmm7, %xmm6
	pand	%xmm14, %xmm6
	movdqa	%xmm6, %xmm7
	punpckhdq	%xmm15, %xmm7
	psadbw	%xmm15, %xmm7
	punpckldq	%xmm15, %xmm6
	psadbw	%xmm15, %xmm6
	packuswb	%xmm7, %xmm6
	movdqa	.LCPI0_3(%rip), %xmm8
	movdqa	%xmm8, %xmm7
	psubd	%xmm4, %xmm7
	movdqa	%xmm8, %xmm4
	psubd	%xmm6, %xmm4
	pandn	%xmm7, %xmm5
	movdqa	%xmm2, %xmm6
	pandn	%xmm4, %xmm6
	movdqa	%xmm9, %xmm4
	pcmpgtd	%xmm5, %xmm4
	movdqa	%xmm9, %xmm7
	pcmpgtd	%xmm6, %xmm7
	movdqa	%xmm9, %xmm8
	psubd	%xmm5, %xmm8
	movdqa	%xmm9, %xmm5
	psubd	%xmm6, %xmm5
	pslld	$5, %xmm8
	paddd	%xmm11, %xmm8
	pand	%xmm4, %xmm8
	pslld	$5, %xmm5
	paddd	%xmm11, %xmm5
	pand	%xmm7, %xmm5
	paddd	%xmm8, %xmm0
	pand	%xmm10, %xmm2
	paddd	%xmm2, %xmm1
	paddd	%xmm5, %xmm1
	addq	$8, %rsi
	cmpq	%rsi, %rdx
	jne	.LBB0_24
	paddd	%xmm0, %xmm1
	pshufd	$238, %xmm1, %xmm0
	paddd	%xmm1, %xmm0
	pshufd	$85, %xmm0, %xmm1
	paddd	%xmm0, %xmm1
	movd	%xmm1, %esi
	cmpq	%rdx, %rcx
	movq	136(%rsp), %r13
	movq	%r14, %rbp
	movl	32(%rsp), %r10d
	movl	28(%rsp), %r12d
	movl	$0, %r9d
	jne	.LBB0_38
	movl	%esi, %ecx
	jmp	.LBB0_40
	.p2align	4
.LBB0_38:
	pshufd	$255, %xmm3, %xmm0
	movd	%xmm0, %edx
	.p2align	4
.LBB0_39:
	movl	272(%rsp,%rax,4), %edi
	movl	%edi, %ecx
	xorl	%edx, %ecx
	bsrl	%ecx, %r8d
	incl	%r8d
	xorl	%edi, %edx
	cmovel	%r9d, %r8d
	movl	$0, %ecx
	cmovel	%r10d, %ecx
	movl	%r12d, %edx
	subl	%r8d, %edx
	shll	$5, %edx
	decl	%edx
	cmpl	%r8d, %r12d
	cmovbel	%r9d, %edx
	addl	%esi, %ecx
	addl	%edx, %ecx
	incq	%rax
	movl	%edi, %edx
	movl	%ecx, %esi
	cmpq	%rax, %r15
	jne	.LBB0_39
.LBB0_40:
	movq	152(%rsp), %rsi
	addq	16(%rsp), %rsi
	movl	36(%rsp), %edi
	testl	%edi, %edi
	je	.LBB0_42
	cmpl	12(%rsp), %ecx
	jbe	.LBB0_43
	jmp	.LBB0_42
.LBB0_44:
	movl	12(%rsp), %eax
	addl	%fs:credit@TPOFF, %eax
.LBB0_45:
	movl	%eax, %fs:credit@TPOFF
	movq	40(%rsp), %rax
	movq	%rsi, 48(%rax)
	addq	$33048, %rsp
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
	.size	rf_select, .Lfunc_end0-rf_select
	.cfi_endproc

	.type	credit,@object
	.section	.tbss,"awT",@nobits
	.p2align	2, 0x0
credit:
	.long	0
	.size	credit, 4

	.type	.L__const.rf_select.goal,@object
	.section	.rodata,"a",@progbits
	.p2align	2, 0x0
.L__const.rf_select.goal:
	.long	5459
	.long	7155
	.long	8083
	.size	.L__const.rf_select.goal, 12

	.type	.L__const.savings.height,@object
	.p2align	2, 0x0
.L__const.savings.height:
	.long	18
	.long	15
	.long	13
	.size	.L__const.savings.height, 12

	.type	.L__const.savings.count,@object
	.p2align	2, 0x0
.L__const.savings.count:
	.long	233
	.long	80
	.long	43
	.size	.L__const.savings.count, 12

	.section	".note.GNU-stack","",@progbits
