	.file	"forest.c"
	.text
	.p2align 4
	.type	scan, @function
scan:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	leaq	-32768(%rsp), %r11
.LPSRL0:
	subq	$4096, %rsp
	orq	$0, (%rsp)
	cmpq	%r11, %rsp
	jne	.LPSRL0
	subq	$72, %rsp
	xorl	%r14d, %r14d
	movq	%r14, %rbp
	movq	32896(%rsp), %r15
	movq	%r8, 16(%rsp)
	movq	%rsi, %r13
	movq	%rdx, %r12
	movq	%rdi, %rbx
	movq	%fs:40, %rax
	movq	%rax, 32824(%rsp)
	movl	$64, %eax
	movq	%rcx, 40(%rsp)
	subl	%r9d, %eax
	movl	%eax, 12(%rsp)
	leaq	48(%rsp), %rax
	movq	%rax, 32(%rsp)
	leaq	64(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	%r8, %rax
.L5:
	leaq	0(%rbp,%rax), %r14
	movq	%r12, %rsi
	movq	32(%rsp), %r8
	movq	%r13, %rdi
	movq	%r14, %rcx
	movq	40(%rsp), %rdx
	movl	$1024, %r9d
	call	*%r15
	movq	24(%rsp), %rsi
	movl	12(%rsp), %ecx
	xorl	%eax, %eax
.L3:
	movq	(%rsi), %rdx
	shrq	%cl, %rdx
	testq	%rdx, %rdx
	jne	.L12
	movq	%rax, %rdx
	leaq	1024(%rbp), %r10
	addq	%r14, %rax
	movq	$1, (%rbx)
	salq	$5, %rdx
	movq	%rax, 40(%rbx)
	movdqa	48(%rsp,%rdx), %xmm0
	movdqa	64(%rsp,%rdx), %xmm1
	movq	%r10, 48(%rbx)
	movups	%xmm0, 8(%rbx)
	movups	%xmm1, 24(%rbx)
	movq	32824(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L13
	addq	$32840, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L12:
	addl	$1, %eax
	addq	$32, %rsi
	cmpl	$1024, %eax
	jne	.L3
	movq	16(%rsp), %rax
	addq	$1024, %rbp
	jmp	.L5
.L13:
	call	__stack_chk_fail@PLT
	.size	scan, .-scan
	.p2align 4
	.type	savings, @function
savings:
	pushq	%r15
	movl	$128, %eax
	pushq	%r14
	pushq	%r13
	movl	%ecx, %r13d
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	subq	$1112, %rsp
	movdqu	(%rdi), %xmm2
	movdqu	16(%rdi), %xmm3
	movq	%rsi, 24(%rsp)
	leaq	160(%rsp), %rsi
	movq	%rdx, 32(%rsp)
	movq	%fs:40, %rdx
	movq	%rdx, 1096(%rsp)
	xorl	%edx, %edx
	movq	.LC0(%rip), %rdx
	movl	$13, 72(%rsp)
	movl	$43, 88(%rsp)
	movq	%rdx, 64(%rsp)
	movq	.LC1(%rip), %rdx
	movaps	%xmm2, 96(%rsp)
	movq	%rdx, 80(%rsp)
	movl	%ecx, %edx
	movl	64(%rsp,%rdx,4), %ebx
	movl	80(%rsp,%rdx,4), %r14d
	leal	(%rcx,%rcx), %edx
	movl	$11, %ecx
	subl	%edx, %ecx
	xorl	%edx, %edx
	movaps	%xmm3, 112(%rsp)
	divl	%ebx
	movl	%ebx, 16(%rsp)
	movl	%ecx, %r12d
	movl	%ebx, %ecx
	movl	%eax, 60(%rsp)
	movl	$-1, %eax
	sall	%cl, %eax
	cmpl	$128, %ebx
	notl	%eax
	setbe	51(%rsp)
	movl	60(%rsp), %ebp
	xorl	%ebx, %ebx
	movq	%rsi, 40(%rsp)
	movl	%eax, 20(%rsp)
	movl	%r14d, 12(%rsp)
	movl	%r12d, 52(%rsp)
	movl	%r13d, 56(%rsp)
	.p2align 4,,10
	.p2align 3
.L29:
	movl	12(%rsp), %eax
	movq	96(%rsp), %r14
	movq	104(%rsp), %r15
	cmpl	%eax, %ebx
	jnb	.L15
	cmpb	$0, 51(%rsp)
	je	.L15
	movq	40(%rsp), %rax
	movl	%ebx, %r9d
	movl	$1, %r13d
	leal	-1(%rbx), %r11d
	subl	%ebx, %r13d
	leaq	(%rax,%r9,4), %r12
	.p2align 4,,10
	.p2align 3
.L20:
	movl	20(%rsp), %r10d
	movl	%r11d, %edi
	movl	%ebx, %eax
	movl	%r9d, %r8d
	addl	$1, %ebx
	movq	%r12, %rdx
	subq	%r9, %rdi
	andl	%r14d, %r10d
	testl	%r9d, %r9d
	jne	.L16
	jmp	.L18
	.p2align 4,,10
	.p2align 3
.L19:
	movl	%ecx, (%rdx)
	subq	$4, %rdx
	testl	%eax, %eax
	je	.L18
.L16:
	movl	(%rdx,%rdi,4), %ecx
	movl	%eax, %esi
	subl	$1, %eax
	cmpl	%ecx, %r10d
	jb	.L19
.L17:
	movzbl	16(%rsp), %ecx
	xorl	%eax, %eax
	movl	%r10d, 160(%rsp,%rsi,4)
	shrdq	%r15, %r14
	shrq	%cl, %r15
	testb	$64, %cl
	cmovne	%r15, %r14
	cmovne	%rax, %r15
	addl	%r13d, %r8d
	addq	$4, %r12
	addl	$1, %r11d
	addq	$1, %r9
	cmpl	%ebp, %r8d
	jnb	.L22
	movl	12(%rsp), %eax
	cmpl	%eax, %ebx
	jb	.L20
.L22:
	cmpl	%ebx, 12(%rsp)
	je	.L56
	movq	24(%rsp), %rsi
	movq	32(%rsp), %rax
	leaq	96(%rsp), %rdx
	leaq	128(%rsp), %rdi
	movl	$32, %ecx
	call	*%rax
	movdqa	128(%rsp), %xmm0
	movdqa	144(%rsp), %xmm1
	movaps	%xmm0, 96(%rsp)
	movaps	%xmm1, 112(%rsp)
	jmp	.L29
	.p2align 4,,10
	.p2align 3
.L18:
	xorl	%esi, %esi
	jmp	.L17
.L56:
	movl	52(%rsp), %r12d
	movl	56(%rsp), %r13d
.L23:
	cmpl	$1, %ebx
	jbe	.L34
	movl	%r12d, %esi
	leal	-2(%rbx), %edi
	movl	160(%rsp), %ecx
	leaq	164(%rsp), %rdx
	sall	$5, %esi
	cmpl	$1, %r13d
	leaq	168(%rsp,%rdi,4), %rdi
	movl	$32, %r9d
	sbbl	%eax, %eax
	xorl	%r8d, %r8d
	andl	$-288, %eax
	leal	511(%rsi,%rax), %r10d
	jmp	.L28
.L58:
	xorl	%ecx, %eax
	movl	%r9d, %esi
	bsrl	%eax, %eax
	xorl	$31, %eax
	subl	%eax, %esi
	cmpl	%r12d, %esi
	jb	.L57
.L27:
	addq	$4, %rdx
	cmpq	%rdx, %rdi
	je	.L14
.L28:
	movl	%ecx, %eax
	movl	(%rdx), %ecx
	cmpl	%eax, %ecx
	jne	.L58
	addq	$4, %rdx
	addl	%r10d, %r8d
	cmpq	%rdx, %rdi
	jne	.L28
.L14:
	movq	1096(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L59
	addq	$1112, %rsp
	movl	%r8d, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
.L57:
	movl	%r12d, %eax
	subl	%esi, %eax
	sall	$5, %eax
	leal	-1(%r8,%rax), %r8d
	jmp	.L27
.L34:
	xorl	%r8d, %r8d
	jmp	.L14
.L59:
	call	__stack_chk_fail@PLT
.L15:
	movl	12(%rsp), %r14d
	movl	52(%rsp), %r12d
	movl	56(%rsp), %r13d
	cmpl	%r14d, %ebx
	je	.L23
	leaq	96(%rsp), %rbp
	leaq	128(%rsp), %rbx
.L55:
	movq	24(%rsp), %rsi
	movq	32(%rsp), %rax
	movq	%rbp, %rdx
	movq	%rbx, %rdi
	movl	$32, %ecx
	call	*%rax
	movdqa	128(%rsp), %xmm4
	movdqa	144(%rsp), %xmm5
	movaps	%xmm4, 96(%rsp)
	movaps	%xmm5, 112(%rsp)
	jmp	.L55
	.size	savings, .-savings
	.p2align 4
	.globl	rf_select
	.type	rf_select, @function
rf_select:
	endbr64
	pushq	%r15
	movq	%r8, %rax
	movq	%rdi, %r15
	movq	%rcx, %r11
	pushq	%r14
	pushq	%r13
	pushq	%r12
	movq	%rsi, %r12
	movq	%rdx, %rsi
	pushq	%rbp
	pushq	%rbx
	subq	$168, %rsp
	movq	136(%rax), %r10
	movq	24(%r8), %r8
	movq	%fs:40, %rdx
	movq	%rdx, 152(%rsp)
	xorl	%edx, %edx
	movq	40(%rax), %rdx
	leal	-12(%r9), %eax
	cmpl	$2, %eax
	ja	.L79
	movl	$14, %ecx
	subl	%r9d, %ecx
	je	.L80
.L63:
	movq	.LC2(%rip), %rax
	xorl	%edi, %edi
	movq	%r8, 40(%rsp)
	xorl	%ebp, %ebp
	movl	$10083, 88(%rsp)
	xorl	%r13d, %r13d
	xorl	%ebx, %ebx
	movq	%rax, 80(%rsp)
	movl	$128, %eax
	sall	%cl, %eax
	movq	%rdx, 72(%rsp)
	movl	%eax, 60(%rsp)
	leaq	96(%rsp), %rax
	movq	%rax, (%rsp)
	leaq	104(%rsp), %rax
	movq	%rax, 32(%rsp)
	movl	%ecx, %eax
	movq	%rax, 64(%rsp)
	movl	%edi, 28(%rsp)
	movl	%ecx, 56(%rsp)
	movq	%r10, 48(%rsp)
	movq	%rsi, 8(%rsp)
	movq	%r11, 16(%rsp)
	movl	%r9d, 24(%rsp)
	jmp	.L68
	.p2align 4,,10
	.p2align 3
.L64:
	movq	144(%rsp), %r14
	movl	56(%rsp), %ecx
	movq	%r12, %rsi
	movq	40(%rsp), %rdx
	movq	32(%rsp), %rdi
	addq	%r13, %r14
	movq	%r14, %r13
	call	savings
	testl	%ebp, %ebp
	je	.L71
	cmpl	%eax, 28(%rsp)
	jb	.L71
.L65:
	movq	136(%rsp), %rax
	addl	$1, %ebp
	leaq	1(%rax), %rbx
	movl	60(%rsp), %eax
	cmpl	%eax, %ebp
	jnb	.L81
.L68:
	movl	24(%rsp), %r9d
	movq	16(%rsp), %rcx
	movq	%rbx, %r8
	movq	%r12, %rsi
	movq	8(%rsp), %rdx
	movq	(%rsp), %rdi
	movq	48(%rsp), %rax
	call	*%rax
	cmpq	$0, 96(%rsp)
	jne	.L64
	subq	$8, %rsp
	movq	%rbx, %r8
	movq	%r12, %rsi
	pushq	80(%rsp)
	movl	40(%rsp), %r9d
	movq	32(%rsp), %rcx
	movq	24(%rsp), %rdx
	movq	16(%rsp), %rdi
	call	scan
	popq	%rax
	popq	%rdx
	jmp	.L64
	.p2align 4,,10
	.p2align 3
.L71:
	movq	144(%rsp), %rdx
	movdqa	96(%rsp), %xmm0
	movdqa	112(%rsp), %xmm1
	movq	64(%rsp), %rsi
	movdqa	128(%rsp), %xmm2
	movq	%rdx, 48(%r15)
	movups	%xmm0, (%r15)
	movups	%xmm1, 16(%r15)
	movups	%xmm2, 32(%r15)
	movl	%fs:credit@tpoff, %edx
	addl	%eax, %edx
	cmpl	80(%rsp,%rsi,4), %edx
	jnb	.L76
	movl	%eax, 28(%rsp)
	jmp	.L65
	.p2align 4,,10
	.p2align 3
.L80:
	movl	$0, %fs:credit@tpoff
	jmp	.L63
	.p2align 4,,10
	.p2align 3
.L81:
	movl	28(%rsp), %eax
	addl	%fs:credit@tpoff, %eax
.L69:
	movl	%eax, %fs:credit@tpoff
	movq	%r14, 48(%r15)
	movq	152(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L78
	addq	$168, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L79:
	movq	152(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L78
	addq	$168, %rsp
	movq	%rsi, %rdx
	xorl	%r8d, %r8d
	movq	%r12, %rsi
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	jmp	*%r10
	.p2align 4,,10
	.p2align 3
.L76:
	movl	%edx, %eax
	jmp	.L69
.L78:
	call	__stack_chk_fail@PLT
	.size	rf_select, .-rf_select
	.section	.tbss,"awT",@nobits
	.align 4
	.type	credit, @object
	.size	credit, 4
credit:
	.zero	4
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC0:
	.long	18
	.long	15
	.align 8
.LC1:
	.long	233
	.long	80
	.align 8
.LC2:
	.long	6453
	.long	8671
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:
