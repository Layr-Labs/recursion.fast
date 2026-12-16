	.file	"suffix.c"
	.text
	.globl	rf_suffix_pack
	.p2align	4
	.type	rf_suffix_pack,@function
rf_suffix_pack:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	pushq	%rax
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	%rdi, %rbx
	movq	$-1, (%rdi)
	cmpq	$324408, %rdx
	jne	.LBB0_6
	cmpb	$83, (%rsi)
	jne	.LBB0_6
	movl	$316504, %edi
	movq	%rsi, %r14
	callq	malloc@PLT
	testq	%rax, %rax
	je	.LBB0_6
	movq	%r14, %rsi
	movq	%rax, %r14
	movq	%rax, %rdi
	movl	$1, %edx
	callq	process
	testl	%eax, %eax
	je	.LBB0_4
	movq	$316504, (%rbx)
	movq	%r14, 8(%rbx)
	movq	$316504, 16(%rbx)
	jmp	.LBB0_6
.LBB0_4:
	movq	%r14, %rdi
	callq	free@PLT
.LBB0_6:
	movq	%rbx, %rax
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end0:
	.size	rf_suffix_pack, .Lfunc_end0-rf_suffix_pack
	.cfi_endproc

	.p2align	4
	.type	process,@function
process:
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
	movq	%rsi, %r14
	movq	%rdi, %r13
	leaq	89256(%rdi), %rbx
	leaq	223464(%rsi), %r15
	leaq	91776(%rdi), %rax
	movq	%rax, 8(%rsp)
	leaq	289984(%rsi), %rbp
	leaq	94272(%rdi), %rax
	movq	%rax, (%rsp)
	leaq	324128(%rsi), %rax
	movq	%rax, 16(%rsp)
	leaq	94552(%rdi), %r12
	movl	%edx, 60(%rsp)
	testl	%edx, %edx
	movq	%rdi, 40(%rsp)
	movq	%r12, 24(%rsp)
	movl	$89256, %edx
	je	.LBB1_1
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	memcpy@PLT
	movl	$2520, %edx
	movq	%rbx, %rdi
	movq	%r15, %rsi
	callq	memcpy@PLT
	movl	$2496, %edx
	movq	8(%rsp), %rdi
	movq	%rbp, %rsi
	callq	memcpy@PLT
	movl	$280, %edx
	movq	(%rsp), %rdi
	movq	16(%rsp), %rsi
	callq	memcpy@PLT
	pxor	%xmm0, %xmm0
	movdqu	%xmm0, (%r12)
	movdqu	%xmm0, 16(%r12)
	movdqu	%xmm0, 32(%r12)
	movdqu	%xmm0, 48(%r12)
	movdqu	%xmm0, 64(%r12)
	movdqu	%xmm0, 80(%r12)
	movdqu	%xmm0, 96(%r12)
	movq	$0, 109(%r12)
	leaq	89256(%r14), %rax
	movq	%rax, 32(%rsp)
	movl	$94669, %edx
	xorl	%ebp, %ebp
	xorl	%r8d, %r8d
	movq	%r13, %r15
	jmp	.LBB1_30
	.p2align	4
.LBB1_53:
	movq	%r12, %r15
	movq	(%rsp), %r8
	incq	%r8
	addq	$576, %rbp
	cmpq	$233, %r8
	movq	24(%rsp), %r12
	je	.LBB1_54
.LBB1_30:
	movl	%r8d, %eax
	shll	$6, %eax
	leal	(%rax,%rax,8), %esi
	addq	32(%rsp), %rsi
	testq	%r8, %r8
	je	.LBB1_31
	xorl	%r15d, %r15d
	xorl	%r13d, %r13d
	xorl	%r9d, %r9d
	xorl	%ebx, %ebx
	jmp	.LBB1_33
	.p2align	4
.LBB1_48:
	incl	%r13d
	addq	$576, %r15
	cmpq	%r15, %rbp
	je	.LBB1_49
.LBB1_33:
	movdqu	544(%rsi), %xmm0
	movdqu	560(%rsi), %xmm1
	movdqu	89800(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89816(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %eax
	cmpl	$65535, %eax
	jne	.LBB1_48
	movdqu	512(%rsi), %xmm0
	movdqu	528(%rsi), %xmm1
	movdqu	89768(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89784(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$1, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	480(%rsi), %xmm0
	movdqu	496(%rsi), %xmm1
	movdqu	89736(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89752(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$2, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	448(%rsi), %xmm0
	movdqu	464(%rsi), %xmm1
	movdqu	89704(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89720(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$3, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	416(%rsi), %xmm0
	movdqu	432(%rsi), %xmm1
	movdqu	89672(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89688(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$4, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	384(%rsi), %xmm0
	movdqu	400(%rsi), %xmm1
	movdqu	89640(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89656(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$5, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	352(%rsi), %xmm0
	movdqu	368(%rsi), %xmm1
	movdqu	89608(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89624(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$6, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	320(%rsi), %xmm0
	movdqu	336(%rsi), %xmm1
	movdqu	89576(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89592(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$7, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	288(%rsi), %xmm0
	movdqu	304(%rsi), %xmm1
	movdqu	89544(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89560(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$8, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	256(%rsi), %xmm0
	movdqu	272(%rsi), %xmm1
	movdqu	89512(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89528(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$9, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	movdqu	224(%rsi), %xmm0
	movdqu	240(%rsi), %xmm1
	movdqu	89480(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	89496(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$10, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_45
	leaq	(%r14,%r15), %rax
	addq	$89256, %rax
	movq	%rdx, (%rsp)
	movl	$224, %edx
	movq	%rsi, %rdi
	movq	%rsi, 8(%rsp)
	movq	%rax, %rsi
	movq	%r8, %r12
	movl	%r9d, 16(%rsp)
	callq	bcmp@PLT
	movl	16(%rsp), %r9d
	movq	%r12, %r8
	movq	24(%rsp), %r12
	movq	(%rsp), %rdx
	movq	8(%rsp), %rsi
	cmpl	$1, %eax
	movl	$0, %eax
	adcl	$11, %eax
	.p2align	4
.LBB1_45:
	cmpl	%ebx, %eax
	jbe	.LBB1_48
	movl	%r13d, %r9d
	movl	%eax, %ebx
	cmpl	$11, %eax
	jbe	.LBB1_48
	movl	$12, %ebx
	movl	%r13d, %r9d
	.p2align	4
.LBB1_49:
	movq	40(%rsp), %r15
	jmp	.LBB1_50
	.p2align	4
.LBB1_31:
	xorl	%r9d, %r9d
	xorl	%ebx, %ebx
.LBB1_50:
	leal	(,%r8,4), %ecx
	andl	$4, %ecx
	movl	%ebx, %eax
	shll	%cl, %eax
	movl	%r8d, %ecx
	shrl	%ecx
	orb	%al, (%r12,%rcx)
	movl	%ebx, %eax
	shll	$5, %eax
	movl	$576, %r13d
	subl	%eax, %r13d
	xorl	%ecx, %ecx
	cmpl	$12, %ebx
	movl	$0, %eax
	movq	%rax, 8(%rsp)
	cmovael	%ecx, %r13d
	xorl	%eax, %eax
	testl	%ebx, %ebx
	setne	%al
	orl	%r13d, %eax
	movl	$316504, %ecx
	subl	%edx, %ecx
	cmpl	%ecx, %eax
	ja	.LBB1_107
	movl	%r9d, 16(%rsp)
	movq	%r8, (%rsp)
	movl	%edx, %edi
	addq	%r15, %rdi
	movq	%r15, %r12
	movq	%rdx, %r15
	movl	%r13d, %edx
	callq	memcpy@PLT
	movq	%r15, %rdx
	addl	%r13d, %edx
	testl	%ebx, %ebx
	je	.LBB1_53
	movl	%edx, %eax
	movl	16(%rsp), %ecx
	movb	%cl, (%r12,%rax)
	incl	%edx
	jmp	.LBB1_53
.LBB1_1:
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	memcpy@PLT
	movl	$2520, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	memcpy@PLT
	movl	$2496, %edx
	movq	%rbp, %rdi
	movq	8(%rsp), %rsi
	callq	memcpy@PLT
	movl	$280, %edx
	movq	16(%rsp), %rdi
	movq	(%rsp), %rsi
	callq	memcpy@PLT
	cmpb	$16, 94668(%r13)
	jae	.LBB1_106
	leaq	89256(%r14), %rdi
	movl	$94669, %edx
	movq	$0, 8(%rsp)
	movq	%rdi, 64(%rsp)
	xorl	%esi, %esi
	xorl	%r8d, %r8d
	movq	24(%rsp), %rcx
	jmp	.LBB1_3
	.p2align	4
.LBB1_6:
	movq	%rbp, %r15
	movq	24(%rsp), %rcx
	movq	48(%rsp), %rbp
	movl	(%rsp), %r8d
.LBB1_28:
	incl	%r8d
	movl	32(%rsp), %esi
	addl	$4, %esi
	addq	$576, %rbp
	cmpl	$233, %r8d
	movq	%rbp, %rdi
	je	.LBB1_7
.LBB1_3:
	movl	%r8d, %eax
	shrl	%eax
	movzbl	(%rcx,%rax), %r13d
	movl	%esi, %ecx
	andb	$4, %cl
	shrl	%cl, %r13d
	andl	$15, %r13d
	cmpl	$12, %r13d
	ja	.LBB1_107
	movl	%r13d, %r12d
	shll	$5, %r12d
	cmpl	$12, %r13d
	movl	$576, %eax
	cmovel	%eax, %r12d
	movl	$576, %r15d
	subl	%r12d, %r15d
	xorl	%eax, %eax
	testl	%r13d, %r13d
	setne	%al
	orl	%r15d, %eax
	movl	$316504, %ecx
	subl	%edx, %ecx
	cmpl	%ecx, %eax
	ja	.LBB1_107
	movl	%r8d, (%rsp)
	movl	%esi, 32(%rsp)
	movl	%edx, %esi
	movq	40(%rsp), %rbp
	addq	%rbp, %rsi
	movl	%r15d, %ebx
	movq	%rdi, 48(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%rbx, %rdx
	callq	memcpy@PLT
	movq	16(%rsp), %rdx
	addl	%r15d, %edx
	testl	%r13d, %r13d
	je	.LBB1_6
	movl	%edx, %eax
	movzbl	(%rbp,%rax), %eax
	cmpl	%eax, (%rsp)
	jbe	.LBB1_107
	movq	%rbp, %r15
	movq	48(%rsp), %rbp
	leaq	(%rbx,%rbp), %rdi
	leaq	(%rax,%rax,8), %rax
	shll	$6, %eax
	addq	64(%rsp), %rbx
	addq	%rax, %rbx
	movq	%rdx, %r13
	movl	%r12d, %edx
	movq	%rbx, %rsi
	callq	memcpy@PLT
	movl	(%rsp), %r8d
	movq	%r13, %rdx
	incl	%edx
	movq	24(%rsp), %rcx
	jmp	.LBB1_28
.LBB1_54:
	leal	-316465(%rdx), %eax
	cmpl	$40, %eax
	jb	.LBB1_107
	movl	%edx, %eax
	leaq	(%r15,%rax), %rcx
	movq	%rcx, 24(%rsp)
	pxor	%xmm0, %xmm0
	movdqu	%xmm0, 16(%r15,%rax)
	movdqu	%xmm0, (%r15,%rax)
	movq	$0, 32(%r15,%rax)
	leaq	225984(%r14), %rax
	movq	%rax, 32(%rsp)
	addl	$40, %edx
	xorl	%ebp, %ebp
	xorl	%r12d, %r12d
	jmp	.LBB1_56
	.p2align	4
.LBB1_77:
	movq	%r12, %r15
	movq	(%rsp), %r12
	incq	%r12
	addq	$800, %rbp
	cmpq	$80, %r12
	je	.LBB1_78
.LBB1_56:
	imull	$800, %r12d, %esi
	addq	32(%rsp), %rsi
	testq	%r12, %r12
	je	.LBB1_57
	xorl	%r15d, %r15d
	xorl	%ebx, %ebx
	xorl	%r8d, %r8d
	xorl	%r13d, %r13d
	jmp	.LBB1_59
	.p2align	4
.LBB1_72:
	incl	%ebx
	addq	$800, %r15
	cmpq	%r15, %rbp
	je	.LBB1_73
.LBB1_59:
	movdqu	768(%rsi), %xmm0
	movdqu	784(%rsi), %xmm1
	movdqu	226752(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226768(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %eax
	cmpl	$65535, %eax
	jne	.LBB1_72
	movdqu	736(%rsi), %xmm0
	movdqu	752(%rsi), %xmm1
	movdqu	226720(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226736(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$1, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	704(%rsi), %xmm0
	movdqu	720(%rsi), %xmm1
	movdqu	226688(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226704(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$2, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	672(%rsi), %xmm0
	movdqu	688(%rsi), %xmm1
	movdqu	226656(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226672(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$3, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	640(%rsi), %xmm0
	movdqu	656(%rsi), %xmm1
	movdqu	226624(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226640(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$4, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	608(%rsi), %xmm0
	movdqu	624(%rsi), %xmm1
	movdqu	226592(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226608(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$5, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	576(%rsi), %xmm0
	movdqu	592(%rsi), %xmm1
	movdqu	226560(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226576(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$6, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	544(%rsi), %xmm0
	movdqu	560(%rsi), %xmm1
	movdqu	226528(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226544(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$7, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	movdqu	512(%rsi), %xmm0
	movdqu	528(%rsi), %xmm1
	movdqu	226496(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	226512(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$8, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_69
	leaq	(%r14,%r15), %rax
	addq	$225984, %rax
	movq	%rdx, (%rsp)
	movl	$512, %edx
	movq	%rsi, %rdi
	movq	%rsi, 8(%rsp)
	movq	%rax, %rsi
	movl	%r8d, 16(%rsp)
	callq	bcmp@PLT
	movl	16(%rsp), %r8d
	movq	(%rsp), %rdx
	movq	8(%rsp), %rsi
	cmpl	$1, %eax
	movl	$0, %eax
	adcl	$9, %eax
	.p2align	4
.LBB1_69:
	cmpl	%r13d, %eax
	jbe	.LBB1_72
	movl	%ebx, %r8d
	movl	%eax, %r13d
	cmpl	$9, %eax
	jbe	.LBB1_72
	movl	$10, %r13d
	movl	%ebx, %r8d
	.p2align	4
.LBB1_73:
	movq	40(%rsp), %r15
	jmp	.LBB1_74
	.p2align	4
.LBB1_57:
	xorl	%r8d, %r8d
	xorl	%r13d, %r13d
.LBB1_74:
	leal	(,%r12,4), %ecx
	andl	$4, %ecx
	movl	%r13d, %eax
	shll	%cl, %eax
	movl	%r12d, %ecx
	shrl	%ecx
	movq	24(%rsp), %rdi
	orb	%al, (%rdi,%rcx)
	movl	%r13d, %eax
	shll	$5, %eax
	movl	$800, %ebx
	subl	%eax, %ebx
	xorl	%ecx, %ecx
	cmpl	$10, %r13d
	movl	$0, %eax
	movq	%rax, 8(%rsp)
	cmovael	%ecx, %ebx
	xorl	%eax, %eax
	testl	%r13d, %r13d
	setne	%al
	orl	%ebx, %eax
	movl	$316504, %ecx
	subl	%edx, %ecx
	cmpl	%ecx, %eax
	ja	.LBB1_107
	movl	%r8d, 16(%rsp)
	movq	%r12, (%rsp)
	movl	%edx, %edi
	addq	%r15, %rdi
	movq	%r15, %r12
	movq	%rdx, %r15
	movl	%ebx, %edx
	callq	memcpy@PLT
	movq	%r15, %rdx
	addl	%ebx, %edx
	testl	%r13d, %r13d
	je	.LBB1_77
	movl	%edx, %eax
	movl	16(%rsp), %ecx
	movb	%cl, (%r12,%rax)
	incl	%edx
	jmp	.LBB1_77
.LBB1_78:
	leal	-316483(%rdx), %eax
	cmpl	$22, %eax
	jb	.LBB1_107
	movl	%edx, %eax
	leaq	(%r15,%rax), %rcx
	movq	%rcx, 24(%rsp)
	pxor	%xmm0, %xmm0
	movdqu	%xmm0, (%r15,%rax)
	movq	$0, 14(%r15,%rax)
	leaq	292480(%r14), %rax
	movq	%rax, 32(%rsp)
	addl	$22, %edx
	xorl	%r13d, %r13d
	xorl	%ebp, %ebp
	jmp	.LBB1_80
	.p2align	4
.LBB1_99:
	movq	%rbp, %r15
	movq	(%rsp), %rbp
	incq	%rbp
	addq	$736, %r13
	movl	%ebx, %edx
	cmpq	$43, %rbp
	je	.LBB1_100
.LBB1_80:
	imull	$736, %ebp, %esi
	addq	32(%rsp), %rsi
	testq	%rbp, %rbp
	je	.LBB1_81
	xorl	%r15d, %r15d
	xorl	%ebx, %ebx
	xorl	%r8d, %r8d
	xorl	%r12d, %r12d
	jmp	.LBB1_83
	.p2align	4
.LBB1_94:
	incl	%ebx
	addq	$736, %r15
	cmpq	%r15, %r13
	je	.LBB1_95
.LBB1_83:
	movdqu	704(%rsi), %xmm0
	movdqu	720(%rsi), %xmm1
	movdqu	293184(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293200(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %eax
	cmpl	$65535, %eax
	jne	.LBB1_94
	movdqu	672(%rsi), %xmm0
	movdqu	688(%rsi), %xmm1
	movdqu	293152(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293168(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$1, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_91
	movdqu	640(%rsi), %xmm0
	movdqu	656(%rsi), %xmm1
	movdqu	293120(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293136(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$2, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_91
	movdqu	608(%rsi), %xmm0
	movdqu	624(%rsi), %xmm1
	movdqu	293088(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293104(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$3, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_91
	movdqu	576(%rsi), %xmm0
	movdqu	592(%rsi), %xmm1
	movdqu	293056(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293072(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$4, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_91
	movdqu	544(%rsi), %xmm0
	movdqu	560(%rsi), %xmm1
	movdqu	293024(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293040(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$5, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_91
	movdqu	512(%rsi), %xmm0
	movdqu	528(%rsi), %xmm1
	movdqu	292992(%r14,%r15), %xmm2
	pcmpeqb	%xmm0, %xmm2
	movdqu	293008(%r14,%r15), %xmm0
	pcmpeqb	%xmm1, %xmm0
	pand	%xmm2, %xmm0
	pmovmskb	%xmm0, %ecx
	movl	$6, %eax
	cmpl	$65535, %ecx
	jne	.LBB1_91
	leaq	(%r14,%r15), %rax
	addq	$292480, %rax
	movq	%rdx, (%rsp)
	movl	$512, %edx
	movq	%rsi, %rdi
	movq	%rsi, 8(%rsp)
	movq	%rax, %rsi
	movl	%r8d, 16(%rsp)
	callq	bcmp@PLT
	movl	16(%rsp), %r8d
	movq	(%rsp), %rdx
	movq	8(%rsp), %rsi
	cmpl	$1, %eax
	movl	$0, %eax
	adcl	$7, %eax
	.p2align	4
.LBB1_91:
	cmpl	%r12d, %eax
	jbe	.LBB1_94
	movl	%ebx, %r8d
	movl	%eax, %r12d
	cmpl	$7, %eax
	jbe	.LBB1_94
	movl	$8, %r12d
	movl	%ebx, %r8d
	.p2align	4
.LBB1_95:
	movq	40(%rsp), %r15
	jmp	.LBB1_96
	.p2align	4
.LBB1_81:
	xorl	%r8d, %r8d
	xorl	%r12d, %r12d
.LBB1_96:
	leal	(,%rbp,4), %ecx
	andl	$4, %ecx
	movl	%r12d, %eax
	shll	%cl, %eax
	movl	%ebp, %ecx
	shrl	%ecx
	movq	24(%rsp), %rdi
	orb	%al, (%rdi,%rcx)
	movl	%r12d, %eax
	shll	$5, %eax
	movl	$736, %ebx
	subl	%eax, %ebx
	xorl	%ecx, %ecx
	cmpl	$8, %r12d
	movl	$0, %eax
	movq	%rax, 8(%rsp)
	cmovael	%ecx, %ebx
	xorl	%eax, %eax
	testl	%r12d, %r12d
	setne	%al
	orl	%ebx, %eax
	movl	$316504, %ecx
	subl	%edx, %ecx
	cmpl	%ecx, %eax
	ja	.LBB1_107
	movl	%r8d, 16(%rsp)
	movq	%rbp, (%rsp)
	movl	%edx, %edi
	addq	%r15, %rdi
	movq	%r15, %rbp
	movq	%rdx, %r15
	movl	%ebx, %edx
	callq	memcpy@PLT
	addl	%r15d, %ebx
	testl	%r12d, %r12d
	je	.LBB1_99
	movl	%ebx, %eax
	movl	16(%rsp), %ecx
	movb	%cl, (%rbp,%rax)
	incl	%ebx
	jmp	.LBB1_99
.LBB1_7:
	leal	-316465(%rdx), %eax
	cmpl	$40, %eax
	jb	.LBB1_107
	movl	%edx, %eax
	addq	%r15, %rax
	movq	%rax, 32(%rsp)
	leaq	225984(%r14), %rdi
	addl	$40, %edx
	movq	$0, 8(%rsp)
	movq	%rdi, 48(%rsp)
	xorl	%esi, %esi
	xorl	%r8d, %r8d
	jmp	.LBB1_9
.LBB1_12:
	movq	24(%rsp), %rbp
	movq	(%rsp), %r8
.LBB1_15:
	incq	%r8
	movl	40(%rsp), %esi
	addl	$4, %esi
	addq	$800, %rbp
	cmpq	$80, %r8
	movq	%rbp, %rdi
	je	.LBB1_16
.LBB1_9:
	movl	%r8d, %eax
	shrl	%eax
	movq	32(%rsp), %rcx
	movzbl	(%rcx,%rax), %ebp
	movl	%esi, %ecx
	andb	$4, %cl
	shrl	%cl, %ebp
	andl	$15, %ebp
	cmpl	$10, %ebp
	ja	.LBB1_107
	movl	%ebp, %r12d
	shll	$5, %r12d
	cmpl	$10, %ebp
	movl	$800, %eax
	cmovel	%eax, %r12d
	movl	$800, %r13d
	subl	%r12d, %r13d
	xorl	%eax, %eax
	testl	%ebp, %ebp
	setne	%al
	orl	%r13d, %eax
	movl	$316504, %ecx
	subl	%edx, %ecx
	cmpl	%ecx, %eax
	ja	.LBB1_107
	movq	%r8, (%rsp)
	movl	%esi, 40(%rsp)
	movl	%edx, %esi
	addq	%r15, %rsi
	movl	%r13d, %ebx
	movq	%rdi, 24(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%rbx, %rdx
	callq	memcpy@PLT
	movq	16(%rsp), %rdx
	addl	%r13d, %edx
	testl	%ebp, %ebp
	je	.LBB1_12
	movl	%edx, %eax
	movzbl	(%r15,%rax), %eax
	cmpq	%rax, (%rsp)
	jbe	.LBB1_107
	movq	24(%rsp), %rbp
	leaq	(%rbx,%rbp), %rdi
	imulq	$800, %rax, %rax
	addq	48(%rsp), %rbx
	addq	%rax, %rbx
	movq	%rdx, %r13
	movl	%r12d, %edx
	movq	%rbx, %rsi
	callq	memcpy@PLT
	movq	(%rsp), %r8
	movq	%r13, %rdx
	incl	%edx
	jmp	.LBB1_15
.LBB1_16:
	leal	-316483(%rdx), %eax
	cmpl	$22, %eax
	jb	.LBB1_107
	movl	%edx, %esi
	cmpb	$15, 21(%r15,%rsi)
	ja	.LBB1_107
	addq	%r15, %rsi
	addq	$292480, %r14
	addl	$22, %edx
	movq	$0, 8(%rsp)
	movq	%r14, %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rsi, 32(%rsp)
	jmp	.LBB1_19
.LBB1_22:
	movq	32(%rsp), %rsi
	movq	24(%rsp), %rbp
	movq	(%rsp), %r9
.LBB1_25:
	incq	%r9
	movl	40(%rsp), %r8d
	addl	$4, %r8d
	addq	$736, %rbp
	movl	%ebx, %edx
	cmpq	$43, %r9
	movq	%rbp, %rdi
	je	.LBB1_100
.LBB1_19:
	movl	%r9d, %eax
	shrl	%eax
	movzbl	(%rsi,%rax), %ebp
	movl	%r8d, %ecx
	andb	$4, %cl
	shrl	%cl, %ebp
	andl	$15, %ebp
	cmpl	$8, %ebp
	ja	.LBB1_107
	movl	%ebp, %r12d
	shll	$5, %r12d
	cmpl	$8, %ebp
	movl	$736, %eax
	cmovel	%eax, %r12d
	movl	$736, %ebx
	subl	%r12d, %ebx
	xorl	%eax, %eax
	testl	%ebp, %ebp
	setne	%al
	orl	%ebx, %eax
	movl	$316504, %ecx
	subl	%edx, %ecx
	cmpl	%ecx, %eax
	ja	.LBB1_107
	movq	%r9, (%rsp)
	movl	%r8d, 40(%rsp)
	movl	%edx, %esi
	addq	%r15, %rsi
	movl	%ebx, %r13d
	movq	%rdi, 24(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%r13, %rdx
	callq	memcpy@PLT
	addl	16(%rsp), %ebx
	testl	%ebp, %ebp
	je	.LBB1_22
	movl	%ebx, %eax
	movzbl	(%r15,%rax), %eax
	cmpq	%rax, (%rsp)
	jbe	.LBB1_107
	movq	24(%rsp), %rbp
	movq	%rbp, %rdi
	addq	%r13, %rdi
	imulq	$736, %rax, %rax
	addq	%r14, %r13
	addq	%rax, %r13
	movl	%r12d, %edx
	movq	%r13, %rsi
	callq	memcpy@PLT
	movq	(%rsp), %r9
	incl	%ebx
	movq	32(%rsp), %rsi
	jmp	.LBB1_25
.LBB1_100:
	movl	%ebx, %eax
	cmpl	$0, 60(%rsp)
	je	.LBB1_101
	addq	%rax, %r15
	movl	$316504, %edx
	subl	%eax, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	memset@PLT
	jmp	.LBB1_102
.LBB1_101:
	cmpl	$316505, %eax
	movl	$316504, %ecx
	cmovael	%eax, %ecx
	cmpl	$316503, %eax
	ja	.LBB1_102
.LBB1_105:
	cmpb	$0, (%r15,%rax)
	jne	.LBB1_106
	incq	%rax
	cmpq	%rax, %rcx
	jne	.LBB1_105
.LBB1_102:
	movl	$1, %eax
	movq	%rax, 8(%rsp)
	jmp	.LBB1_107
.LBB1_106:
	movq	$0, 8(%rsp)
.LBB1_107:
	movq	8(%rsp), %rax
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
.Lfunc_end1:
	.size	process, .Lfunc_end1-process
	.cfi_endproc

	.globl	rf_suffix_unpack
	.p2align	4
	.type	rf_suffix_unpack,@function
rf_suffix_unpack:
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
	movq	%rdi, %rbx
	movq	$-1, (%rdi)
	cmpb	$83, (%rsi)
	jne	.LBB2_5
	movq	%rsi, %r15
	movl	$324408, %edi
	callq	malloc@PLT
	testq	%rax, %rax
	je	.LBB2_5
	movq	%rax, %r14
	movq	%r15, %rdi
	movq	%rax, %rsi
	xorl	%edx, %edx
	callq	process
	testl	%eax, %eax
	je	.LBB2_3
	movq	$324408, (%rbx)
	movq	%r14, 8(%rbx)
	movq	$324408, 16(%rbx)
	jmp	.LBB2_5
.LBB2_3:
	movq	%r14, %rdi
	callq	free@PLT
.LBB2_5:
	movq	%rbx, %rax
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end2:
	.size	rf_suffix_unpack, .Lfunc_end2-rf_suffix_unpack
	.cfi_endproc

	.section	".note.GNU-stack","",@progbits
