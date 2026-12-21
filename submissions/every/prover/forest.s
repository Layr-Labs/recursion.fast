	.file	"forest.c"
	.text
	.p2align 4
	.type	scan.constprop.0, @function
scan.constprop.0:
	pushq	%r15
	movq	%rsi, %r15
	pushq	%r14
	movq	%rdx, %r14
	movq	%rcx, %rdx
	pushq	%r13
	movq	%rdi, %r13
	pushq	%r12
	movq	%r9, %r12
	pushq	%rbp
	movl	$64, %ebp
	pushq	%rbx
	subl	%r8d, %ebp
	xorl	%ebx, %ebx
	subq	$32792, %rsp
	movq	%rcx, 8(%rsp)
.L5:
	movq	%r14, %rsi
	movl	$1024, %r9d
	movq	%rbx, %rcx
	movq	%r15, %rdi
	leaq	16(%rsp), %r8
	call	*%r12
	leaq	32(%rsp), %rsi
	xorl	%eax, %eax
.L3:
	movq	(%rsi), %rdx
	movl	%ebp, %ecx
	shrq	%cl, %rdx
	testq	%rdx, %rdx
	jne	.L27
.L2:
	movq	%rax, %rbp
	movq	%rbx, %xmm1
	movq	%rax, %xmm0
	movq	$1, 0(%r13)
	salq	$5, %rbp
	movhps	.LC0(%rip), %xmm0
	punpcklqdq	%xmm1, %xmm1
	movdqa	16(%rsp,%rbp), %xmm2
	movdqa	32(%rsp,%rbp), %xmm3
	paddq	%xmm1, %xmm0
	movups	%xmm0, 40(%r13)
	movups	%xmm2, 8(%r13)
	movups	%xmm3, 24(%r13)
	addq	$32792, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L27:
	movq	32(%rsi), %r8
	leal	1(%rax), %edi
	movl	%edi, %eax
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.L2
	movq	64(%rsi), %r9
	addl	$1, %eax
	shrq	%cl, %r9
	testq	%r9, %r9
	je	.L2
	movq	96(%rsi), %r10
	leal	2(%rdi), %eax
	shrq	%cl, %r10
	testq	%r10, %r10
	je	.L2
	movq	128(%rsi), %r11
	leal	3(%rdi), %eax
	shrq	%cl, %r11
	testq	%r11, %r11
	je	.L2
	movq	160(%rsi), %rdx
	leal	4(%rdi), %eax
	shrq	%cl, %rdx
	testq	%rdx, %rdx
	je	.L2
	movq	192(%rsi), %r8
	leal	5(%rdi), %eax
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.L2
	movq	224(%rsi), %r9
	leal	6(%rdi), %eax
	shrq	%cl, %r9
	testq	%r9, %r9
	je	.L2
	leal	7(%rdi), %eax
	addq	$256, %rsi
	cmpl	$1017, %edi
	jne	.L3
	movq	8(%rsp), %rdx
	addq	$1024, %rbx
	jmp	.L5
	.size	scan.constprop.0, .-scan.constprop.0
	.p2align 4
	.globl	rf_select
	.type	rf_select, @function
rf_select:
	pushq	%r15
	movq	%rcx, %r15
	pushq	%r14
	pushq	%r13
	movq	%rdx, %r13
	leal	-12(%r9), %edx
	pushq	%r12
	movq	%rsi, %r12
	pushq	%rbp
	movl	%r9d, %ebp
	pushq	%rbx
	movq	%rdi, %rbx
	subq	$72, %rsp
	movq	40(%r8), %r14
	movq	136(%r8), %rax
	xorl	%r8d, %r8d
	cmpl	$2, %edx
	movq	%r13, %rdx
	ja	.L32
	movq	%rsp, %rdi
	call	*%rax
	cmpq	$0, (%rsp)
	je	.L33
.L30:
	movdqa	(%rsp), %xmm0
	movdqa	16(%rsp), %xmm1
	movdqa	32(%rsp), %xmm2
	movq	48(%rsp), %rcx
	movups	%xmm0, (%rbx)
	movq	%rcx, 48(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm2, 32(%rbx)
	addq	$72, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L33:
	movq	%r14, %r9
	movl	%ebp, %r8d
	movq	%r15, %rcx
	movq	%r13, %rdx
	movq	%r12, %rsi
	movq	%rsp, %rdi
	call	scan.constprop.0
	jmp	.L30
	.p2align 4,,10
	.p2align 3
.L32:
	addq	$72, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	jmp	*%rax
	.size	rf_select, .-rf_select
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC0:
	.quad	1024
	.ident	"GCC: (Debian 12.2.0-14+deb12u1) 12.2.0"
	.section	.note.GNU-stack,"",@progbits
