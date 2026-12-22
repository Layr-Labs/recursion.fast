	.file	"suffix.c"
	.text
	.p2align 4
	.type	process, @function
process:
	pushq	%r15
	movl	$2, %ecx
	movq	%rsi, %r9
	xorl	%r11d, %r11d
	pushq	%r14
	leaq	4+nonce_slots(%rip), %r14
	xorl	%eax, %eax
	pushq	%r13
	movq	%r14, %r15
	movl	$2, %r13d
	pushq	%r12
	movl	$4976, %r12d
	pushq	%rbp
	leaq	4324(%r14), %rbp
	movl	%ecx, %r14d
	pushq	%rbx
	movl	$87016, %ebx
	subq	$120, %rsp
	movq	%rdi, 40(%rsp)
	movl	%edx, 32(%rsp)
.L2:
	leal	-1(%r13), %edx
	cmpl	$1, %edx
	ja	.L25
	leal	(%r12,%r13), %edx
	movl	%ebx, %esi
	movl	%edx, %r10d
	subl	%r11d, %esi
	subl	%eax, %r10d
	cmpl	%r10d, %esi
	jb	.L25
	movl	32(%rsp), %esi
	testl	%esi, %esi
	jne	.L76
	leaq	(%r9,%rax), %rdi
	movq	40(%rsp), %rax
	movl	%r11d, %esi
	movl	%r10d, %edx
	movq	%r9, 16(%rsp)
	addq	%rax, %rsi
	movl	%r10d, 8(%rsp)
	movl	%r11d, (%rsp)
	call	memcpy@PLT
	movq	16(%rsp), %r9
	movl	%r12d, %edx
	xorl	%esi, %esi
	movl	$8, %eax
	movzbl	%r14b, %ecx
	movl	(%rsp), %r11d
	movl	8(%rsp), %r10d
	addq	%rcx, %rdx
	subl	%r13d, %eax
	addq	%r9, %rdx
	cmpl	$8, %eax
	jnb	.L7
	testb	$4, %al
	jne	.L77
	testl	%eax, %eax
	jne	.L78
.L6:
	addl	%r10d, %r11d
	leal	8(%r12), %eax
	cmpq	%rbp, %r15
	je	.L79
	movzwl	(%r15), %edx
	movzbl	2(%r15), %r13d
	addq	$4, %r15
	leal	0(,%rdx,8), %r12d
	movl	%r13d, %r14d
	cmpl	$11156, %edx
	ja	.L25
	cmpl	%eax, %r12d
	jnb	.L2
.L25:
	xorl	%eax, %eax
.L1:
	addq	$120, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
.L76:
	cmpb	$0, (%r9,%rdx)
	jne	.L25
	leal	1(%r12,%r13), %edx
	cmpb	$0, (%r9,%rdx)
	jne	.L25
	leal	2(%r12,%r13), %edx
	cmpb	$0, (%r9,%rdx)
	jne	.L25
	leal	3(%r12,%r13), %edx
	cmpb	$0, (%r9,%rdx)
	jne	.L25
	leal	4(%r12,%r13), %edx
	cmpb	$0, (%r9,%rdx)
	jne	.L25
	leal	5(%r12,%r13), %edx
	cmpb	$0, (%r9,%rdx)
	jne	.L25
	cmpl	$1, %r13d
	jne	.L5
	leal	7(%r12), %edx
	cmpb	$0, (%r9,%rdx)
	jne	.L25
.L5:
	movq	40(%rsp), %rsi
	movl	%r11d, %edi
	movl	%r10d, %edx
	movl	%r11d, 16(%rsp)
	movl	%r10d, 8(%rsp)
	addq	%rsi, %rdi
	leaq	(%r9,%rax), %rsi
	movq	%r9, (%rsp)
	call	memcpy@PLT
	movq	(%rsp), %r9
	movl	8(%rsp), %r10d
	movl	16(%rsp), %r11d
	jmp	.L6
.L7:
	movl	%eax, %ecx
	movq	$0, (%rdx)
	movq	$0, -8(%rdx,%rcx)
	leaq	8(%rdx), %rcx
	andq	$-8, %rcx
	subq	%rcx, %rdx
	addl	%edx, %eax
	andl	$-8, %eax
	cmpl	$8, %eax
	jb	.L6
	andl	$-8, %eax
	xorl	%edx, %edx
.L11:
	movl	%edx, %edi
	addl	$8, %edx
	movq	%rsi, (%rcx,%rdi)
	cmpl	%eax, %edx
	jb	.L11
	jmp	.L6
.L78:
	movb	$0, (%rdx)
	testb	$2, %al
	je	.L6
	xorl	%ecx, %ecx
	movw	%cx, -2(%rdx,%rax)
	jmp	.L6
.L77:
	movl	$0, (%rdx)
	movl	$0, -4(%rdx,%rax)
	jmp	.L6
.L79:
	movl	32(%rsp), %r14d
	leaq	spans(%rip), %r13
	leaq	32(%r13), %rbp
	testl	%r14d, %r14d
	jne	.L14
	xorl	%edx, %edx
	movl	4(%r13), %r12d
	movl	$324408, %ebx
	movl	%r11d, %r14d
	movq	%r9, %r15
	cmpl	$324408, %edx
	ja	.L25
.L80:
	movl	%ebx, %ecx
	subl	%edx, %ecx
	cmpl	%r12d, %ecx
	jb	.L25
	cmpl	%eax, %r12d
	jb	.L25
	movl	$87016, %ecx
	subl	%eax, %r12d
	subl	%r14d, %ecx
	cmpl	%r12d, %ecx
	jb	.L25
	movl	%eax, %edi
	movq	40(%rsp), %rax
	movl	%r14d, %esi
	addq	$8, %r13
	addq	%rdx, %rdi
	movl	%r12d, %edx
	addl	%r12d, %r14d
	addq	%r15, %rdi
	addq	%rax, %rsi
	call	memcpy@PLT
	cmpq	%r13, %rbp
	je	.L71
	movl	0(%r13), %edx
	movl	4(%r13), %r12d
	xorl	%eax, %eax
	cmpl	$324408, %edx
	jbe	.L80
	jmp	.L25
	.p2align 4,,10
	.p2align 3
.L71:
	movl	%r14d, %r11d
	cmpl	$87016, %r14d
	jne	.L25
	leaq	levels(%rip), %rax
	movq	%r15, 104(%rsp)
	movq	%rax, 96(%rsp)
.L50:
	movq	96(%rsp), %rax
	movl	12(%rax), %ebx
	movl	4(%rax), %esi
	movl	8(%rax), %edi
	movl	%ebx, %eax
	leal	1(%rsi), %ebp
	movl	%esi, 68(%rsp)
	sall	$5, %eax
	shrl	%ebp
	movl	%edi, 92(%rsp)
	addl	%edi, %eax
	movl	%eax, 28(%rsp)
	movl	$307968, %eax
	subl	%r11d, %eax
	cmpl	%ebp, %eax
	jb	.L25
	movq	40(%rsp), %rsi
	movl	%r11d, %eax
	movl	32(%rsp), %r12d
	addq	%rsi, %rax
	movq	%rax, 72(%rsp)
	testl	%r12d, %r12d
	jne	.L81
	movl	68(%rsp), %eax
	andl	$1, %eax
	movl	%eax, (%rsp)
	je	.L31
	movq	72(%rsp), %rsi
	leal	-1(%rbp), %eax
	cmpb	$15, (%rsi,%rax)
	ja	.L25
	movq	96(%rsp), %rax
	addl	%ebp, %r11d
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	movl	$0, (%rsp)
	movl	(%rax), %ebp
	movq	104(%rsp), %rax
	addq	%rax, %rbp
	movq	%rbp, 56(%rsp)
	jmp	.L49
	.p2align 4,,10
	.p2align 3
.L83:
	movl	28(%rsp), %eax
	movl	%r13d, %r12d
	movl	%esi, %r14d
	sall	$5, %r12d
	subl	%r12d, %eax
	cmpl	$1, %r13d
	movl	%eax, %edx
	sbbl	$-1, %edx
.L41:
	movl	$307968, %ecx
	subl	%r11d, %ecx
	cmpl	%edx, %ecx
	jb	.L25
	movq	40(%rsp), %rsi
	movl	32(%rsp), %r9d
	movl	%r11d, %edi
	movl	%eax, %r15d
	addl	%eax, %r11d
	movq	%r15, %rdx
	addq	%rsi, %rdi
	testl	%r9d, %r9d
	movl	%r11d, 8(%rsp)
	je	.L42
	movq	%rbp, %rsi
	call	memcpy@PLT
	testl	%r13d, %r13d
	movl	8(%rsp), %r11d
	je	.L44
	movq	40(%rsp), %rsi
	movzbl	36(%rsp), %edi
	movl	%r11d, %eax
	movb	%dil, (%rsi,%rax)
.L47:
	addl	$1, %r11d
.L44:
	movl	28(%rsp), %edi
	leal	1(%r14), %esi
	addl	%edi, (%rsp)
	movl	(%rsp), %eax
	cmpl	%esi, 68(%rsp)
	je	.L30
	movl	%eax, %ebp
	movq	56(%rsp), %rax
	movl	32(%rsp), %r8d
	addq	%rax, %rbp
	movl	%esi, %eax
	andl	$1, %eax
	leal	0(,%rax,4), %ecx
	testl	%r8d, %r8d
	jne	.L82
.L49:
	movq	72(%rsp), %rdi
	movl	%esi, %eax
	shrl	%eax
	movzbl	(%rdi,%rax), %r13d
	leal	1(%rbx), %eax
	sarl	%cl, %r13d
	andl	$15, %r13d
	cmpl	%r13d, %eax
	jb	.L25
	movl	$0, 36(%rsp)
.L40:
	xorl	%eax, %eax
	movl	$1, %edx
	cmpl	%r13d, %ebx
	jnb	.L83
	movl	28(%rsp), %r12d
	movl	%esi, %r14d
	jmp	.L41
	.p2align 4,,10
	.p2align 3
.L42:
	movq	%rdi, %rsi
	movq	%rbp, %rdi
	call	memcpy@PLT
	testl	%r13d, %r13d
	movl	8(%rsp), %r11d
	je	.L44
	movq	40(%rsp), %rsi
	movl	%r11d, %eax
	movl	%r11d, 8(%rsp)
	movzbl	(%rsi,%rax), %eax
	cmpl	%r14d, %eax
	jnb	.L25
	movl	28(%rsp), %esi
	leaq	0(%rbp,%r15), %rdi
	movl	%r12d, %edx
	imull	%esi, %eax
	movq	56(%rsp), %rsi
	addq	%r15, %rax
	addq	%rax, %rsi
	call	memcpy@PLT
	movl	8(%rsp), %r11d
	jmp	.L47
.L82:
	movl	%edi, %r8d
	movl	92(%rsp), %edi
	movq	56(%rsp), %r9
	movl	%ecx, 80(%rsp)
	movl	%r11d, 84(%rsp)
	xorl	%r12d, %r12d
	movl	%r14d, %eax
	xorl	%r13d, %r13d
	movq	%rdi, 48(%rsp)
	leal	1(%rbx), %edi
	movl	%r12d, %r14d
	leal	-32(%r8), %r15d
	movl	$0, 36(%rsp)
	movq	%r9, %r12
	movq	%rbp, %r9
	movl	%eax, %ebp
	movl	%edi, 64(%rsp)
	movl	%esi, 88(%rsp)
	.p2align 4,,10
	.p2align 3
.L48:
	movl	%r15d, %r10d
	xorl	%edi, %edi
	jmp	.L39
	.p2align 4,,10
	.p2align 3
.L33:
	movl	$1, %eax
	subl	$32, %r10d
	testl	%eax, %eax
	jne	.L35
.L85:
	movl	%r11d, %edi
.L39:
	cmpl	%edi, %ebx
	je	.L84
	movl	%r10d, %eax
	leal	1(%rdi), %r11d
	leaq	(%r9,%rax), %rsi
	addq	%r12, %rax
	movq	(%rsi), %rdx
	movq	8(%rsi), %rcx
	xorq	(%rax), %rdx
	xorq	8(%rax), %rcx
	orq	%rcx, %rdx
	jne	.L33
	movq	16(%rsi), %rdx
	movq	24(%rsi), %rcx
	xorq	16(%rax), %rdx
	xorq	24(%rax), %rcx
	orq	%rcx, %rdx
	jne	.L33
	xorl	%eax, %eax
	subl	$32, %r10d
	testl	%eax, %eax
	je	.L85
	.p2align 4,,10
	.p2align 3
.L35:
	cmpl	%edi, %r13d
	jnb	.L37
	cmpl	%edi, %ebx
	jb	.L56
	movl	%r14d, 36(%rsp)
	movl	%edi, %r13d
.L37:
	leal	1(%r14), %eax
	addq	%r8, %r12
	cmpl	%ebp, %r14d
	je	.L73
	movl	%eax, %r14d
	jmp	.L48
	.p2align 4,,10
	.p2align 3
.L84:
	movq	48(%rsp), %rdx
	movq	%r9, %rdi
	movq	%r12, %rsi
	movq	%r8, 16(%rsp)
	movq	%r9, 8(%rsp)
	call	memcmp@PLT
	movl	64(%rsp), %edi
	movq	8(%rsp), %r9
	testl	%eax, %eax
	movq	16(%rsp), %r8
	cmovne	%ebx, %edi
	jmp	.L35
.L73:
	movl	80(%rsp), %ecx
	movl	84(%rsp), %r11d
	movq	%r9, %rbp
	movl	88(%rsp), %esi
.L38:
	movq	72(%rsp), %rdi
	movl	%esi, %eax
	movl	%r13d, %edx
	shrl	%eax
	sall	%cl, %edx
	orb	%dl, (%rdi,%rax)
	jmp	.L40
.L31:
	movq	96(%rsp), %rax
	addl	%ebp, %r11d
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	movl	(%rax), %ebp
	movq	104(%rsp), %rax
	addq	%rax, %rbp
	movl	68(%rsp), %eax
	movq	%rbp, 56(%rsp)
	testl	%eax, %eax
	jne	.L49
.L30:
	addq	$16, 96(%rsp)
	movq	96(%rsp), %rax
	leaq	48+levels(%rip), %rbx
	cmpq	%rbx, %rax
	jne	.L50
	movl	32(%rsp), %edx
	testl	%edx, %edx
	jne	.L51
	movq	40(%rsp), %rbx
	movl	%r11d, %eax
	movl	%r11d, %ecx
	addq	%rax, %rbx
	movq	%rbx, %rax
	subl	%ebx, %ecx
	jmp	.L52
.L53:
	addq	$1, %rax
	cmpb	$0, -1(%rax)
	jne	.L25
.L52:
	leal	(%rcx,%rax), %edx
	cmpl	$307967, %edx
	jbe	.L53
.L54:
	movl	$1, %eax
	jmp	.L1
.L81:
	movl	%ebp, %edx
	xorl	%esi, %esi
	movq	%rax, %rdi
	movl	%r11d, (%rsp)
	call	memset@PLT
	movq	96(%rsp), %rax
	movl	(%rsp), %r11d
	movl	68(%rsp), %r10d
	addl	%ebp, %r11d
	movl	(%rax), %ebp
	movq	104(%rsp), %rax
	addq	%rax, %rbp
	testl	%r10d, %r10d
	je	.L30
	movl	28(%rsp), %eax
	movq	%rbp, 56(%rsp)
	xorl	%r14d, %r14d
	xorl	%r12d, %r12d
	movl	$0, (%rsp)
	xorl	%r13d, %r13d
	movl	$0, 36(%rsp)
	movl	%eax, %edx
	jmp	.L41
.L56:
	movl	%r14d, 36(%rsp)
	movl	80(%rsp), %ecx
	movq	%r9, %rbp
	movl	%edi, %r13d
	movl	84(%rsp), %r11d
	movl	88(%rsp), %esi
	jmp	.L38
.L51:
	movq	40(%rsp), %rdi
	movl	$307968, %edx
	xorl	%esi, %esi
	subl	%r11d, %edx
	addq	%r11, %rdi
	call	memset@PLT
	jmp	.L54
.L14:
	xorl	%edx, %edx
	movl	4(%r13), %r12d
	movl	$324408, %ebx
	movl	%r11d, %r14d
	movq	%r9, %r15
	cmpl	$324408, %edx
	ja	.L25
.L86:
	movl	%ebx, %ecx
	subl	%edx, %ecx
	cmpl	%r12d, %ecx
	jb	.L25
	cmpl	%eax, %r12d
	jb	.L25
	movl	$87016, %ecx
	subl	%eax, %r12d
	subl	%r14d, %ecx
	cmpl	%r12d, %ecx
	jb	.L25
	movq	40(%rsp), %rsi
	movl	%r14d, %edi
	movl	%r12d, %ecx
	addq	$8, %r13
	addl	%r12d, %r14d
	addq	%rsi, %rdi
	movl	%edx, %esi
	movq	%rcx, %rdx
	addq	%rax, %rsi
	addq	%r15, %rsi
	call	memcpy@PLT
	cmpq	%r13, %rbp
	je	.L71
	movl	0(%r13), %edx
	movl	4(%r13), %r12d
	xorl	%eax, %eax
	cmpl	$324408, %edx
	jbe	.L86
	jmp	.L25
	.size	process, .-process
	.p2align 4
	.globl	rf_suffix_kat_fixture
	.type	rf_suffix_kat_fixture, @function
rf_suffix_kat_fixture:
	endbr64
	pushq	%r13
	leaq	nonce_slots(%rip), %r13
	pushq	%r12
	leaq	4328(%r13), %r12
	pushq	%rbp
	movl	$8, %ebp
	pushq	%rbx
	movq	%rdi, %rbx
	subq	$8, %rsp
	.p2align 4,,10
	.p2align 3
.L88:
	movzwl	0(%r13), %edi
	movzbl	2(%r13), %ecx
	movl	%ebp, %edx
	xorl	%esi, %esi
	addq	$4, %r13
	sall	$3, %edi
	subl	%ecx, %edx
	addq	%rcx, %rdi
	addq	%rbx, %rdi
	call	memset@PLT
	cmpq	%r13, %r12
	jne	.L88
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.size	rf_suffix_kat_fixture, .-rf_suffix_kat_fixture
	.p2align 4
	.globl	rf_suffix_pack
	.type	rf_suffix_pack, @function
rf_suffix_pack:
	endbr64
	pushq	%rbp
	pushq	%rbx
	movq	%rdi, %rbx
	subq	$24, %rsp
	movq	$-1, (%rdi)
	cmpq	$324408, %rdx
	jne	.L93
	cmpb	$83, (%rsi)
	je	.L100
.L93:
	addq	$24, %rsp
	movq	%rbx, %rax
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L100:
	movl	$307968, %edi
	movq	%rsi, 8(%rsp)
	call	malloc@PLT
	movq	%rax, %rbp
	testq	%rax, %rax
	je	.L93
	movq	8(%rsp), %rsi
	movl	$1, %edx
	movq	%rax, %rdi
	call	process
	testl	%eax, %eax
	je	.L101
	movq	$307968, (%rbx)
	movq	%rbx, %rax
	movq	%rbp, 8(%rbx)
	movq	$307968, 16(%rbx)
	addq	$24, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L101:
	movq	%rbp, %rdi
	call	free@PLT
	jmp	.L93
	.size	rf_suffix_pack, .-rf_suffix_pack
	.p2align 4
	.globl	rf_suffix_unpack
	.type	rf_suffix_unpack, @function
rf_suffix_unpack:
	endbr64
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rdi, %rbx
	movq	$-1, (%rdi)
	cmpb	$83, (%rsi)
	je	.L111
.L104:
	movq	%rbx, %rax
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L111:
	movl	$324408, %edi
	movq	%rsi, %rbp
	call	malloc@PLT
	movq	%rax, %r12
	testq	%rax, %rax
	je	.L104
	xorl	%edx, %edx
	movq	%rax, %rsi
	movq	%rbp, %rdi
	call	process
	testl	%eax, %eax
	je	.L112
	movq	$324408, (%rbx)
	movq	%rbx, %rax
	movq	%r12, 8(%rbx)
	movq	$324408, 16(%rbx)
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L112:
	movq	%r12, %rdi
	call	free@PLT
	jmp	.L104
	.size	rf_suffix_unpack, .-rf_suffix_unpack
	.section	.rodata
	.align 32
	.type	nonce_slots, @object
	.size	nonce_slots, 4328
nonce_slots:
	.value	622
	.byte	2
	.zero	1
	.value	639
	.byte	1
	.zero	1
	.value	682
	.byte	1
	.zero	1
	.value	777
	.byte	2
	.zero	1
	.value	782
	.byte	1
	.zero	1
	.value	787
	.byte	1
	.zero	1
	.value	792
	.byte	1
	.zero	1
	.value	797
	.byte	1
	.zero	1
	.value	802
	.byte	1
	.zero	1
	.value	807
	.byte	1
	.zero	1
	.value	812
	.byte	1
	.zero	1
	.value	817
	.byte	1
	.zero	1
	.value	822
	.byte	1
	.zero	1
	.value	827
	.byte	1
	.zero	1
	.value	832
	.byte	1
	.zero	1
	.value	837
	.byte	1
	.zero	1
	.value	842
	.byte	1
	.zero	1
	.value	847
	.byte	1
	.zero	1
	.value	854
	.byte	1
	.zero	1
	.value	861
	.byte	1
	.zero	1
	.value	868
	.byte	1
	.zero	1
	.value	875
	.byte	1
	.zero	1
	.value	882
	.byte	1
	.zero	1
	.value	889
	.byte	1
	.zero	1
	.value	896
	.byte	1
	.zero	1
	.value	903
	.byte	1
	.zero	1
	.value	910
	.byte	1
	.zero	1
	.value	917
	.byte	1
	.zero	1
	.value	924
	.byte	1
	.zero	1
	.value	931
	.byte	1
	.zero	1
	.value	1026
	.byte	2
	.zero	1
	.value	1031
	.byte	1
	.zero	1
	.value	1036
	.byte	1
	.zero	1
	.value	1041
	.byte	1
	.zero	1
	.value	1046
	.byte	1
	.zero	1
	.value	1051
	.byte	1
	.zero	1
	.value	1056
	.byte	1
	.zero	1
	.value	1061
	.byte	1
	.zero	1
	.value	1066
	.byte	1
	.zero	1
	.value	1071
	.byte	1
	.zero	1
	.value	1076
	.byte	1
	.zero	1
	.value	1081
	.byte	1
	.zero	1
	.value	1086
	.byte	1
	.zero	1
	.value	1091
	.byte	1
	.zero	1
	.value	1096
	.byte	1
	.zero	1
	.value	1103
	.byte	1
	.zero	1
	.value	1110
	.byte	1
	.zero	1
	.value	1117
	.byte	1
	.zero	1
	.value	1124
	.byte	1
	.zero	1
	.value	1131
	.byte	1
	.zero	1
	.value	1138
	.byte	1
	.zero	1
	.value	1145
	.byte	1
	.zero	1
	.value	1152
	.byte	1
	.zero	1
	.value	1159
	.byte	1
	.zero	1
	.value	1166
	.byte	1
	.zero	1
	.value	1173
	.byte	1
	.zero	1
	.value	1180
	.byte	1
	.zero	1
	.value	1275
	.byte	2
	.zero	1
	.value	1280
	.byte	1
	.zero	1
	.value	1285
	.byte	1
	.zero	1
	.value	1290
	.byte	1
	.zero	1
	.value	1295
	.byte	1
	.zero	1
	.value	1300
	.byte	1
	.zero	1
	.value	1305
	.byte	1
	.zero	1
	.value	1310
	.byte	1
	.zero	1
	.value	1315
	.byte	1
	.zero	1
	.value	1320
	.byte	1
	.zero	1
	.value	1325
	.byte	1
	.zero	1
	.value	1330
	.byte	1
	.zero	1
	.value	1335
	.byte	1
	.zero	1
	.value	1340
	.byte	1
	.zero	1
	.value	1345
	.byte	1
	.zero	1
	.value	1352
	.byte	1
	.zero	1
	.value	1359
	.byte	1
	.zero	1
	.value	1366
	.byte	1
	.zero	1
	.value	1373
	.byte	1
	.zero	1
	.value	1380
	.byte	1
	.zero	1
	.value	1387
	.byte	1
	.zero	1
	.value	1394
	.byte	1
	.zero	1
	.value	1401
	.byte	1
	.zero	1
	.value	1408
	.byte	1
	.zero	1
	.value	1415
	.byte	1
	.zero	1
	.value	1422
	.byte	1
	.zero	1
	.value	1429
	.byte	1
	.zero	1
	.value	1524
	.byte	2
	.zero	1
	.value	1529
	.byte	1
	.zero	1
	.value	1534
	.byte	1
	.zero	1
	.value	1539
	.byte	1
	.zero	1
	.value	1544
	.byte	1
	.zero	1
	.value	1549
	.byte	1
	.zero	1
	.value	1554
	.byte	1
	.zero	1
	.value	1559
	.byte	1
	.zero	1
	.value	1564
	.byte	1
	.zero	1
	.value	1569
	.byte	1
	.zero	1
	.value	1574
	.byte	1
	.zero	1
	.value	1579
	.byte	1
	.zero	1
	.value	1584
	.byte	1
	.zero	1
	.value	1589
	.byte	1
	.zero	1
	.value	1594
	.byte	1
	.zero	1
	.value	1601
	.byte	1
	.zero	1
	.value	1608
	.byte	1
	.zero	1
	.value	1615
	.byte	1
	.zero	1
	.value	1622
	.byte	1
	.zero	1
	.value	1629
	.byte	1
	.zero	1
	.value	1636
	.byte	1
	.zero	1
	.value	1643
	.byte	1
	.zero	1
	.value	1650
	.byte	1
	.zero	1
	.value	1657
	.byte	1
	.zero	1
	.value	1664
	.byte	1
	.zero	1
	.value	1671
	.byte	1
	.zero	1
	.value	1678
	.byte	1
	.zero	1
	.value	1773
	.byte	2
	.zero	1
	.value	1778
	.byte	1
	.zero	1
	.value	1783
	.byte	1
	.zero	1
	.value	1788
	.byte	1
	.zero	1
	.value	1793
	.byte	1
	.zero	1
	.value	1798
	.byte	1
	.zero	1
	.value	1803
	.byte	1
	.zero	1
	.value	1808
	.byte	1
	.zero	1
	.value	1813
	.byte	1
	.zero	1
	.value	1818
	.byte	1
	.zero	1
	.value	1823
	.byte	1
	.zero	1
	.value	1828
	.byte	1
	.zero	1
	.value	1833
	.byte	1
	.zero	1
	.value	1838
	.byte	1
	.zero	1
	.value	1843
	.byte	1
	.zero	1
	.value	1850
	.byte	1
	.zero	1
	.value	1857
	.byte	1
	.zero	1
	.value	1864
	.byte	1
	.zero	1
	.value	1871
	.byte	1
	.zero	1
	.value	1878
	.byte	1
	.zero	1
	.value	1885
	.byte	1
	.zero	1
	.value	1892
	.byte	1
	.zero	1
	.value	1899
	.byte	1
	.zero	1
	.value	1906
	.byte	1
	.zero	1
	.value	1913
	.byte	1
	.zero	1
	.value	1920
	.byte	1
	.zero	1
	.value	1927
	.byte	1
	.zero	1
	.value	2022
	.byte	2
	.zero	1
	.value	2027
	.byte	1
	.zero	1
	.value	2032
	.byte	1
	.zero	1
	.value	2037
	.byte	1
	.zero	1
	.value	2042
	.byte	1
	.zero	1
	.value	2047
	.byte	1
	.zero	1
	.value	2052
	.byte	1
	.zero	1
	.value	2057
	.byte	1
	.zero	1
	.value	2062
	.byte	1
	.zero	1
	.value	2067
	.byte	1
	.zero	1
	.value	2072
	.byte	1
	.zero	1
	.value	2077
	.byte	1
	.zero	1
	.value	2082
	.byte	1
	.zero	1
	.value	2087
	.byte	1
	.zero	1
	.value	2092
	.byte	1
	.zero	1
	.value	2099
	.byte	1
	.zero	1
	.value	2106
	.byte	1
	.zero	1
	.value	2113
	.byte	1
	.zero	1
	.value	2120
	.byte	1
	.zero	1
	.value	2127
	.byte	1
	.zero	1
	.value	2134
	.byte	1
	.zero	1
	.value	2141
	.byte	1
	.zero	1
	.value	2148
	.byte	1
	.zero	1
	.value	2155
	.byte	1
	.zero	1
	.value	2162
	.byte	1
	.zero	1
	.value	2169
	.byte	1
	.zero	1
	.value	2176
	.byte	1
	.zero	1
	.value	2271
	.byte	2
	.zero	1
	.value	2276
	.byte	1
	.zero	1
	.value	2281
	.byte	1
	.zero	1
	.value	2286
	.byte	1
	.zero	1
	.value	2291
	.byte	1
	.zero	1
	.value	2296
	.byte	1
	.zero	1
	.value	2301
	.byte	1
	.zero	1
	.value	2306
	.byte	1
	.zero	1
	.value	2311
	.byte	1
	.zero	1
	.value	2316
	.byte	1
	.zero	1
	.value	2321
	.byte	1
	.zero	1
	.value	2326
	.byte	1
	.zero	1
	.value	2331
	.byte	1
	.zero	1
	.value	2336
	.byte	1
	.zero	1
	.value	2341
	.byte	1
	.zero	1
	.value	2348
	.byte	1
	.zero	1
	.value	2355
	.byte	1
	.zero	1
	.value	2362
	.byte	1
	.zero	1
	.value	2369
	.byte	1
	.zero	1
	.value	2376
	.byte	1
	.zero	1
	.value	2383
	.byte	1
	.zero	1
	.value	2390
	.byte	1
	.zero	1
	.value	2397
	.byte	1
	.zero	1
	.value	2404
	.byte	1
	.zero	1
	.value	2411
	.byte	1
	.zero	1
	.value	2418
	.byte	1
	.zero	1
	.value	2425
	.byte	1
	.zero	1
	.value	2520
	.byte	2
	.zero	1
	.value	2525
	.byte	1
	.zero	1
	.value	2530
	.byte	1
	.zero	1
	.value	2535
	.byte	1
	.zero	1
	.value	2540
	.byte	1
	.zero	1
	.value	2545
	.byte	1
	.zero	1
	.value	2550
	.byte	1
	.zero	1
	.value	2555
	.byte	1
	.zero	1
	.value	2560
	.byte	1
	.zero	1
	.value	2565
	.byte	1
	.zero	1
	.value	2570
	.byte	1
	.zero	1
	.value	2575
	.byte	1
	.zero	1
	.value	2580
	.byte	1
	.zero	1
	.value	2585
	.byte	1
	.zero	1
	.value	2590
	.byte	1
	.zero	1
	.value	2597
	.byte	1
	.zero	1
	.value	2604
	.byte	1
	.zero	1
	.value	2611
	.byte	1
	.zero	1
	.value	2618
	.byte	1
	.zero	1
	.value	2625
	.byte	1
	.zero	1
	.value	2632
	.byte	1
	.zero	1
	.value	2639
	.byte	1
	.zero	1
	.value	2646
	.byte	1
	.zero	1
	.value	2653
	.byte	1
	.zero	1
	.value	2660
	.byte	1
	.zero	1
	.value	2667
	.byte	1
	.zero	1
	.value	2674
	.byte	1
	.zero	1
	.value	2769
	.byte	2
	.zero	1
	.value	2774
	.byte	1
	.zero	1
	.value	2779
	.byte	1
	.zero	1
	.value	2784
	.byte	1
	.zero	1
	.value	2789
	.byte	1
	.zero	1
	.value	2794
	.byte	1
	.zero	1
	.value	2799
	.byte	1
	.zero	1
	.value	2804
	.byte	1
	.zero	1
	.value	2809
	.byte	1
	.zero	1
	.value	2814
	.byte	1
	.zero	1
	.value	2819
	.byte	1
	.zero	1
	.value	2824
	.byte	1
	.zero	1
	.value	2829
	.byte	1
	.zero	1
	.value	2834
	.byte	1
	.zero	1
	.value	2839
	.byte	1
	.zero	1
	.value	2846
	.byte	1
	.zero	1
	.value	2853
	.byte	1
	.zero	1
	.value	2860
	.byte	1
	.zero	1
	.value	2867
	.byte	1
	.zero	1
	.value	2874
	.byte	1
	.zero	1
	.value	2881
	.byte	1
	.zero	1
	.value	2888
	.byte	1
	.zero	1
	.value	2895
	.byte	1
	.zero	1
	.value	2902
	.byte	1
	.zero	1
	.value	2909
	.byte	1
	.zero	1
	.value	2916
	.byte	1
	.zero	1
	.value	2923
	.byte	1
	.zero	1
	.value	3018
	.byte	2
	.zero	1
	.value	3023
	.byte	1
	.zero	1
	.value	3028
	.byte	1
	.zero	1
	.value	3033
	.byte	1
	.zero	1
	.value	3038
	.byte	1
	.zero	1
	.value	3043
	.byte	1
	.zero	1
	.value	3048
	.byte	1
	.zero	1
	.value	3053
	.byte	1
	.zero	1
	.value	3058
	.byte	1
	.zero	1
	.value	3063
	.byte	1
	.zero	1
	.value	3068
	.byte	1
	.zero	1
	.value	3073
	.byte	1
	.zero	1
	.value	3078
	.byte	1
	.zero	1
	.value	3083
	.byte	1
	.zero	1
	.value	3088
	.byte	1
	.zero	1
	.value	3095
	.byte	1
	.zero	1
	.value	3102
	.byte	1
	.zero	1
	.value	3109
	.byte	1
	.zero	1
	.value	3116
	.byte	1
	.zero	1
	.value	3123
	.byte	1
	.zero	1
	.value	3130
	.byte	1
	.zero	1
	.value	3137
	.byte	1
	.zero	1
	.value	3144
	.byte	1
	.zero	1
	.value	3151
	.byte	1
	.zero	1
	.value	3158
	.byte	1
	.zero	1
	.value	3165
	.byte	1
	.zero	1
	.value	3172
	.byte	1
	.zero	1
	.value	3267
	.byte	2
	.zero	1
	.value	3272
	.byte	1
	.zero	1
	.value	3277
	.byte	1
	.zero	1
	.value	3282
	.byte	1
	.zero	1
	.value	3287
	.byte	1
	.zero	1
	.value	3292
	.byte	1
	.zero	1
	.value	3297
	.byte	1
	.zero	1
	.value	3302
	.byte	1
	.zero	1
	.value	3307
	.byte	1
	.zero	1
	.value	3312
	.byte	1
	.zero	1
	.value	3317
	.byte	1
	.zero	1
	.value	3322
	.byte	1
	.zero	1
	.value	3327
	.byte	1
	.zero	1
	.value	3332
	.byte	1
	.zero	1
	.value	3337
	.byte	1
	.zero	1
	.value	3344
	.byte	1
	.zero	1
	.value	3351
	.byte	1
	.zero	1
	.value	3358
	.byte	1
	.zero	1
	.value	3365
	.byte	1
	.zero	1
	.value	3372
	.byte	1
	.zero	1
	.value	3379
	.byte	1
	.zero	1
	.value	3386
	.byte	1
	.zero	1
	.value	3393
	.byte	1
	.zero	1
	.value	3400
	.byte	1
	.zero	1
	.value	3407
	.byte	1
	.zero	1
	.value	3414
	.byte	1
	.zero	1
	.value	3421
	.byte	1
	.zero	1
	.value	3516
	.byte	2
	.zero	1
	.value	3521
	.byte	1
	.zero	1
	.value	3526
	.byte	1
	.zero	1
	.value	3531
	.byte	1
	.zero	1
	.value	3536
	.byte	1
	.zero	1
	.value	3541
	.byte	1
	.zero	1
	.value	3546
	.byte	1
	.zero	1
	.value	3551
	.byte	1
	.zero	1
	.value	3556
	.byte	1
	.zero	1
	.value	3561
	.byte	1
	.zero	1
	.value	3566
	.byte	1
	.zero	1
	.value	3571
	.byte	1
	.zero	1
	.value	3576
	.byte	1
	.zero	1
	.value	3581
	.byte	1
	.zero	1
	.value	3586
	.byte	1
	.zero	1
	.value	3593
	.byte	1
	.zero	1
	.value	3600
	.byte	1
	.zero	1
	.value	3607
	.byte	1
	.zero	1
	.value	3614
	.byte	1
	.zero	1
	.value	3621
	.byte	1
	.zero	1
	.value	3628
	.byte	1
	.zero	1
	.value	3635
	.byte	1
	.zero	1
	.value	3642
	.byte	1
	.zero	1
	.value	3649
	.byte	1
	.zero	1
	.value	3656
	.byte	1
	.zero	1
	.value	3663
	.byte	1
	.zero	1
	.value	3670
	.byte	1
	.zero	1
	.value	3765
	.byte	2
	.zero	1
	.value	3770
	.byte	1
	.zero	1
	.value	3775
	.byte	1
	.zero	1
	.value	3780
	.byte	1
	.zero	1
	.value	3785
	.byte	1
	.zero	1
	.value	3790
	.byte	1
	.zero	1
	.value	3795
	.byte	1
	.zero	1
	.value	3800
	.byte	1
	.zero	1
	.value	3805
	.byte	1
	.zero	1
	.value	3810
	.byte	1
	.zero	1
	.value	3815
	.byte	1
	.zero	1
	.value	3820
	.byte	1
	.zero	1
	.value	3825
	.byte	1
	.zero	1
	.value	3830
	.byte	1
	.zero	1
	.value	3835
	.byte	1
	.zero	1
	.value	3842
	.byte	1
	.zero	1
	.value	3849
	.byte	1
	.zero	1
	.value	3856
	.byte	1
	.zero	1
	.value	3863
	.byte	1
	.zero	1
	.value	3870
	.byte	1
	.zero	1
	.value	3877
	.byte	1
	.zero	1
	.value	3884
	.byte	1
	.zero	1
	.value	3891
	.byte	1
	.zero	1
	.value	3898
	.byte	1
	.zero	1
	.value	3905
	.byte	1
	.zero	1
	.value	3912
	.byte	1
	.zero	1
	.value	3919
	.byte	1
	.zero	1
	.value	4014
	.byte	2
	.zero	1
	.value	4019
	.byte	1
	.zero	1
	.value	4024
	.byte	1
	.zero	1
	.value	4029
	.byte	1
	.zero	1
	.value	4034
	.byte	1
	.zero	1
	.value	4039
	.byte	1
	.zero	1
	.value	4044
	.byte	1
	.zero	1
	.value	4049
	.byte	1
	.zero	1
	.value	4054
	.byte	1
	.zero	1
	.value	4059
	.byte	1
	.zero	1
	.value	4064
	.byte	1
	.zero	1
	.value	4069
	.byte	1
	.zero	1
	.value	4074
	.byte	1
	.zero	1
	.value	4079
	.byte	1
	.zero	1
	.value	4084
	.byte	1
	.zero	1
	.value	4091
	.byte	1
	.zero	1
	.value	4098
	.byte	1
	.zero	1
	.value	4105
	.byte	1
	.zero	1
	.value	4112
	.byte	1
	.zero	1
	.value	4119
	.byte	1
	.zero	1
	.value	4126
	.byte	1
	.zero	1
	.value	4133
	.byte	1
	.zero	1
	.value	4140
	.byte	1
	.zero	1
	.value	4147
	.byte	1
	.zero	1
	.value	4154
	.byte	1
	.zero	1
	.value	4161
	.byte	1
	.zero	1
	.value	4168
	.byte	1
	.zero	1
	.value	4263
	.byte	2
	.zero	1
	.value	4268
	.byte	1
	.zero	1
	.value	4273
	.byte	1
	.zero	1
	.value	4278
	.byte	1
	.zero	1
	.value	4283
	.byte	1
	.zero	1
	.value	4288
	.byte	1
	.zero	1
	.value	4293
	.byte	1
	.zero	1
	.value	4298
	.byte	1
	.zero	1
	.value	4303
	.byte	1
	.zero	1
	.value	4308
	.byte	1
	.zero	1
	.value	4313
	.byte	1
	.zero	1
	.value	4318
	.byte	1
	.zero	1
	.value	4323
	.byte	1
	.zero	1
	.value	4328
	.byte	1
	.zero	1
	.value	4333
	.byte	1
	.zero	1
	.value	4340
	.byte	1
	.zero	1
	.value	4347
	.byte	1
	.zero	1
	.value	4354
	.byte	1
	.zero	1
	.value	4361
	.byte	1
	.zero	1
	.value	4368
	.byte	1
	.zero	1
	.value	4375
	.byte	1
	.zero	1
	.value	4382
	.byte	1
	.zero	1
	.value	4389
	.byte	1
	.zero	1
	.value	4396
	.byte	1
	.zero	1
	.value	4403
	.byte	1
	.zero	1
	.value	4410
	.byte	1
	.zero	1
	.value	4417
	.byte	1
	.zero	1
	.value	4512
	.byte	2
	.zero	1
	.value	4517
	.byte	1
	.zero	1
	.value	4522
	.byte	1
	.zero	1
	.value	4527
	.byte	1
	.zero	1
	.value	4532
	.byte	1
	.zero	1
	.value	4537
	.byte	1
	.zero	1
	.value	4542
	.byte	1
	.zero	1
	.value	4547
	.byte	1
	.zero	1
	.value	4552
	.byte	1
	.zero	1
	.value	4557
	.byte	1
	.zero	1
	.value	4562
	.byte	1
	.zero	1
	.value	4567
	.byte	1
	.zero	1
	.value	4572
	.byte	1
	.zero	1
	.value	4577
	.byte	1
	.zero	1
	.value	4582
	.byte	1
	.zero	1
	.value	4589
	.byte	1
	.zero	1
	.value	4596
	.byte	1
	.zero	1
	.value	4603
	.byte	1
	.zero	1
	.value	4610
	.byte	1
	.zero	1
	.value	4617
	.byte	1
	.zero	1
	.value	4624
	.byte	1
	.zero	1
	.value	4631
	.byte	1
	.zero	1
	.value	4638
	.byte	1
	.zero	1
	.value	4645
	.byte	1
	.zero	1
	.value	4652
	.byte	1
	.zero	1
	.value	4659
	.byte	1
	.zero	1
	.value	4666
	.byte	1
	.zero	1
	.value	4761
	.byte	2
	.zero	1
	.value	4766
	.byte	1
	.zero	1
	.value	4771
	.byte	1
	.zero	1
	.value	4776
	.byte	1
	.zero	1
	.value	4781
	.byte	1
	.zero	1
	.value	4786
	.byte	1
	.zero	1
	.value	4791
	.byte	1
	.zero	1
	.value	4796
	.byte	1
	.zero	1
	.value	4801
	.byte	1
	.zero	1
	.value	4806
	.byte	1
	.zero	1
	.value	4811
	.byte	1
	.zero	1
	.value	4816
	.byte	1
	.zero	1
	.value	4821
	.byte	1
	.zero	1
	.value	4826
	.byte	1
	.zero	1
	.value	4831
	.byte	1
	.zero	1
	.value	4838
	.byte	1
	.zero	1
	.value	4845
	.byte	1
	.zero	1
	.value	4852
	.byte	1
	.zero	1
	.value	4859
	.byte	1
	.zero	1
	.value	4866
	.byte	1
	.zero	1
	.value	4873
	.byte	1
	.zero	1
	.value	4880
	.byte	1
	.zero	1
	.value	4887
	.byte	1
	.zero	1
	.value	4894
	.byte	1
	.zero	1
	.value	4901
	.byte	1
	.zero	1
	.value	4908
	.byte	1
	.zero	1
	.value	4915
	.byte	1
	.zero	1
	.value	5010
	.byte	2
	.zero	1
	.value	5015
	.byte	1
	.zero	1
	.value	5020
	.byte	1
	.zero	1
	.value	5025
	.byte	1
	.zero	1
	.value	5030
	.byte	1
	.zero	1
	.value	5035
	.byte	1
	.zero	1
	.value	5040
	.byte	1
	.zero	1
	.value	5045
	.byte	1
	.zero	1
	.value	5050
	.byte	1
	.zero	1
	.value	5055
	.byte	1
	.zero	1
	.value	5060
	.byte	1
	.zero	1
	.value	5065
	.byte	1
	.zero	1
	.value	5070
	.byte	1
	.zero	1
	.value	5075
	.byte	1
	.zero	1
	.value	5080
	.byte	1
	.zero	1
	.value	5087
	.byte	1
	.zero	1
	.value	5094
	.byte	1
	.zero	1
	.value	5101
	.byte	1
	.zero	1
	.value	5108
	.byte	1
	.zero	1
	.value	5115
	.byte	1
	.zero	1
	.value	5122
	.byte	1
	.zero	1
	.value	5129
	.byte	1
	.zero	1
	.value	5136
	.byte	1
	.zero	1
	.value	5143
	.byte	1
	.zero	1
	.value	5150
	.byte	1
	.zero	1
	.value	5157
	.byte	1
	.zero	1
	.value	5164
	.byte	1
	.zero	1
	.value	5259
	.byte	2
	.zero	1
	.value	5264
	.byte	1
	.zero	1
	.value	5269
	.byte	1
	.zero	1
	.value	5274
	.byte	1
	.zero	1
	.value	5279
	.byte	1
	.zero	1
	.value	5284
	.byte	1
	.zero	1
	.value	5289
	.byte	1
	.zero	1
	.value	5294
	.byte	1
	.zero	1
	.value	5299
	.byte	1
	.zero	1
	.value	5304
	.byte	1
	.zero	1
	.value	5309
	.byte	1
	.zero	1
	.value	5314
	.byte	1
	.zero	1
	.value	5319
	.byte	1
	.zero	1
	.value	5324
	.byte	1
	.zero	1
	.value	5329
	.byte	1
	.zero	1
	.value	5336
	.byte	1
	.zero	1
	.value	5343
	.byte	1
	.zero	1
	.value	5350
	.byte	1
	.zero	1
	.value	5357
	.byte	1
	.zero	1
	.value	5364
	.byte	1
	.zero	1
	.value	5371
	.byte	1
	.zero	1
	.value	5378
	.byte	1
	.zero	1
	.value	5385
	.byte	1
	.zero	1
	.value	5392
	.byte	1
	.zero	1
	.value	5399
	.byte	1
	.zero	1
	.value	5406
	.byte	1
	.zero	1
	.value	5413
	.byte	1
	.zero	1
	.value	5508
	.byte	2
	.zero	1
	.value	5513
	.byte	1
	.zero	1
	.value	5518
	.byte	1
	.zero	1
	.value	5523
	.byte	1
	.zero	1
	.value	5528
	.byte	1
	.zero	1
	.value	5533
	.byte	1
	.zero	1
	.value	5538
	.byte	1
	.zero	1
	.value	5543
	.byte	1
	.zero	1
	.value	5548
	.byte	1
	.zero	1
	.value	5553
	.byte	1
	.zero	1
	.value	5558
	.byte	1
	.zero	1
	.value	5563
	.byte	1
	.zero	1
	.value	5568
	.byte	1
	.zero	1
	.value	5573
	.byte	1
	.zero	1
	.value	5578
	.byte	1
	.zero	1
	.value	5585
	.byte	1
	.zero	1
	.value	5592
	.byte	1
	.zero	1
	.value	5599
	.byte	1
	.zero	1
	.value	5606
	.byte	1
	.zero	1
	.value	5613
	.byte	1
	.zero	1
	.value	5620
	.byte	1
	.zero	1
	.value	5627
	.byte	1
	.zero	1
	.value	5634
	.byte	1
	.zero	1
	.value	5641
	.byte	1
	.zero	1
	.value	5648
	.byte	1
	.zero	1
	.value	5655
	.byte	1
	.zero	1
	.value	5662
	.byte	1
	.zero	1
	.value	5757
	.byte	2
	.zero	1
	.value	5762
	.byte	1
	.zero	1
	.value	5767
	.byte	1
	.zero	1
	.value	5772
	.byte	1
	.zero	1
	.value	5777
	.byte	1
	.zero	1
	.value	5782
	.byte	1
	.zero	1
	.value	5787
	.byte	1
	.zero	1
	.value	5792
	.byte	1
	.zero	1
	.value	5797
	.byte	1
	.zero	1
	.value	5802
	.byte	1
	.zero	1
	.value	5807
	.byte	1
	.zero	1
	.value	5812
	.byte	1
	.zero	1
	.value	5817
	.byte	1
	.zero	1
	.value	5822
	.byte	1
	.zero	1
	.value	5827
	.byte	1
	.zero	1
	.value	5834
	.byte	1
	.zero	1
	.value	5841
	.byte	1
	.zero	1
	.value	5848
	.byte	1
	.zero	1
	.value	5855
	.byte	1
	.zero	1
	.value	5862
	.byte	1
	.zero	1
	.value	5869
	.byte	1
	.zero	1
	.value	5876
	.byte	1
	.zero	1
	.value	5883
	.byte	1
	.zero	1
	.value	5890
	.byte	1
	.zero	1
	.value	5897
	.byte	1
	.zero	1
	.value	5904
	.byte	1
	.zero	1
	.value	5911
	.byte	1
	.zero	1
	.value	6006
	.byte	2
	.zero	1
	.value	6011
	.byte	1
	.zero	1
	.value	6016
	.byte	1
	.zero	1
	.value	6021
	.byte	1
	.zero	1
	.value	6026
	.byte	1
	.zero	1
	.value	6031
	.byte	1
	.zero	1
	.value	6036
	.byte	1
	.zero	1
	.value	6041
	.byte	1
	.zero	1
	.value	6046
	.byte	1
	.zero	1
	.value	6051
	.byte	1
	.zero	1
	.value	6056
	.byte	1
	.zero	1
	.value	6061
	.byte	1
	.zero	1
	.value	6066
	.byte	1
	.zero	1
	.value	6071
	.byte	1
	.zero	1
	.value	6076
	.byte	1
	.zero	1
	.value	6083
	.byte	1
	.zero	1
	.value	6090
	.byte	1
	.zero	1
	.value	6097
	.byte	1
	.zero	1
	.value	6104
	.byte	1
	.zero	1
	.value	6111
	.byte	1
	.zero	1
	.value	6118
	.byte	1
	.zero	1
	.value	6125
	.byte	1
	.zero	1
	.value	6132
	.byte	1
	.zero	1
	.value	6139
	.byte	1
	.zero	1
	.value	6146
	.byte	1
	.zero	1
	.value	6153
	.byte	1
	.zero	1
	.value	6160
	.byte	1
	.zero	1
	.value	6255
	.byte	2
	.zero	1
	.value	6260
	.byte	1
	.zero	1
	.value	6265
	.byte	1
	.zero	1
	.value	6270
	.byte	1
	.zero	1
	.value	6275
	.byte	1
	.zero	1
	.value	6280
	.byte	1
	.zero	1
	.value	6285
	.byte	1
	.zero	1
	.value	6290
	.byte	1
	.zero	1
	.value	6295
	.byte	1
	.zero	1
	.value	6300
	.byte	1
	.zero	1
	.value	6305
	.byte	1
	.zero	1
	.value	6310
	.byte	1
	.zero	1
	.value	6315
	.byte	1
	.zero	1
	.value	6320
	.byte	1
	.zero	1
	.value	6325
	.byte	1
	.zero	1
	.value	6332
	.byte	1
	.zero	1
	.value	6339
	.byte	1
	.zero	1
	.value	6346
	.byte	1
	.zero	1
	.value	6353
	.byte	1
	.zero	1
	.value	6360
	.byte	1
	.zero	1
	.value	6367
	.byte	1
	.zero	1
	.value	6374
	.byte	1
	.zero	1
	.value	6381
	.byte	1
	.zero	1
	.value	6388
	.byte	1
	.zero	1
	.value	6395
	.byte	1
	.zero	1
	.value	6402
	.byte	1
	.zero	1
	.value	6409
	.byte	1
	.zero	1
	.value	6504
	.byte	2
	.zero	1
	.value	6509
	.byte	1
	.zero	1
	.value	6514
	.byte	1
	.zero	1
	.value	6519
	.byte	1
	.zero	1
	.value	6524
	.byte	1
	.zero	1
	.value	6529
	.byte	1
	.zero	1
	.value	6534
	.byte	1
	.zero	1
	.value	6539
	.byte	1
	.zero	1
	.value	6544
	.byte	1
	.zero	1
	.value	6549
	.byte	1
	.zero	1
	.value	6554
	.byte	1
	.zero	1
	.value	6559
	.byte	1
	.zero	1
	.value	6564
	.byte	1
	.zero	1
	.value	6569
	.byte	1
	.zero	1
	.value	6574
	.byte	1
	.zero	1
	.value	6581
	.byte	1
	.zero	1
	.value	6588
	.byte	1
	.zero	1
	.value	6595
	.byte	1
	.zero	1
	.value	6602
	.byte	1
	.zero	1
	.value	6609
	.byte	1
	.zero	1
	.value	6616
	.byte	1
	.zero	1
	.value	6623
	.byte	1
	.zero	1
	.value	6630
	.byte	1
	.zero	1
	.value	6637
	.byte	1
	.zero	1
	.value	6644
	.byte	1
	.zero	1
	.value	6651
	.byte	1
	.zero	1
	.value	6658
	.byte	1
	.zero	1
	.value	6663
	.byte	1
	.zero	1
	.value	6668
	.byte	1
	.zero	1
	.value	6673
	.byte	1
	.zero	1
	.value	6678
	.byte	1
	.zero	1
	.value	6683
	.byte	1
	.zero	1
	.value	6688
	.byte	1
	.zero	1
	.value	6693
	.byte	1
	.zero	1
	.value	6698
	.byte	1
	.zero	1
	.value	6703
	.byte	1
	.zero	1
	.value	6708
	.byte	1
	.zero	1
	.value	6713
	.byte	1
	.zero	1
	.value	6842
	.byte	1
	.zero	1
	.value	6843
	.byte	1
	.zero	1
	.value	6844
	.byte	1
	.zero	1
	.value	6845
	.byte	1
	.zero	1
	.value	6846
	.byte	1
	.zero	1
	.value	6847
	.byte	1
	.zero	1
	.value	6848
	.byte	1
	.zero	1
	.value	6849
	.byte	1
	.zero	1
	.value	6850
	.byte	1
	.zero	1
	.value	6851
	.byte	1
	.zero	1
	.value	6852
	.byte	1
	.zero	1
	.value	6853
	.byte	1
	.zero	1
	.value	6854
	.byte	1
	.zero	1
	.value	6905
	.byte	1
	.zero	1
	.value	7002
	.byte	2
	.zero	1
	.value	7007
	.byte	1
	.zero	1
	.value	7012
	.byte	1
	.zero	1
	.value	7017
	.byte	1
	.zero	1
	.value	7022
	.byte	1
	.zero	1
	.value	7027
	.byte	1
	.zero	1
	.value	7032
	.byte	1
	.zero	1
	.value	7037
	.byte	1
	.zero	1
	.value	7042
	.byte	1
	.zero	1
	.value	7047
	.byte	1
	.zero	1
	.value	7052
	.byte	1
	.zero	1
	.value	7059
	.byte	1
	.zero	1
	.value	7066
	.byte	1
	.zero	1
	.value	7073
	.byte	1
	.zero	1
	.value	7080
	.byte	1
	.zero	1
	.value	7087
	.byte	1
	.zero	1
	.value	7094
	.byte	1
	.zero	1
	.value	7101
	.byte	1
	.zero	1
	.value	7108
	.byte	1
	.zero	1
	.value	7115
	.byte	1
	.zero	1
	.value	7122
	.byte	1
	.zero	1
	.value	7129
	.byte	1
	.zero	1
	.value	7136
	.byte	1
	.zero	1
	.value	7231
	.byte	2
	.zero	1
	.value	7236
	.byte	1
	.zero	1
	.value	7241
	.byte	1
	.zero	1
	.value	7246
	.byte	1
	.zero	1
	.value	7251
	.byte	1
	.zero	1
	.value	7256
	.byte	1
	.zero	1
	.value	7261
	.byte	1
	.zero	1
	.value	7266
	.byte	1
	.zero	1
	.value	7271
	.byte	1
	.zero	1
	.value	7276
	.byte	1
	.zero	1
	.value	7281
	.byte	1
	.zero	1
	.value	7288
	.byte	1
	.zero	1
	.value	7295
	.byte	1
	.zero	1
	.value	7302
	.byte	1
	.zero	1
	.value	7309
	.byte	1
	.zero	1
	.value	7316
	.byte	1
	.zero	1
	.value	7323
	.byte	1
	.zero	1
	.value	7330
	.byte	1
	.zero	1
	.value	7337
	.byte	1
	.zero	1
	.value	7344
	.byte	1
	.zero	1
	.value	7351
	.byte	1
	.zero	1
	.value	7358
	.byte	1
	.zero	1
	.value	7365
	.byte	1
	.zero	1
	.value	7460
	.byte	2
	.zero	1
	.value	7465
	.byte	1
	.zero	1
	.value	7470
	.byte	1
	.zero	1
	.value	7475
	.byte	1
	.zero	1
	.value	7480
	.byte	1
	.zero	1
	.value	7485
	.byte	1
	.zero	1
	.value	7490
	.byte	1
	.zero	1
	.value	7495
	.byte	1
	.zero	1
	.value	7500
	.byte	1
	.zero	1
	.value	7505
	.byte	1
	.zero	1
	.value	7510
	.byte	1
	.zero	1
	.value	7517
	.byte	1
	.zero	1
	.value	7524
	.byte	1
	.zero	1
	.value	7531
	.byte	1
	.zero	1
	.value	7538
	.byte	1
	.zero	1
	.value	7545
	.byte	1
	.zero	1
	.value	7552
	.byte	1
	.zero	1
	.value	7559
	.byte	1
	.zero	1
	.value	7566
	.byte	1
	.zero	1
	.value	7573
	.byte	1
	.zero	1
	.value	7580
	.byte	1
	.zero	1
	.value	7587
	.byte	1
	.zero	1
	.value	7594
	.byte	1
	.zero	1
	.value	7689
	.byte	2
	.zero	1
	.value	7694
	.byte	1
	.zero	1
	.value	7699
	.byte	1
	.zero	1
	.value	7704
	.byte	1
	.zero	1
	.value	7709
	.byte	1
	.zero	1
	.value	7714
	.byte	1
	.zero	1
	.value	7719
	.byte	1
	.zero	1
	.value	7724
	.byte	1
	.zero	1
	.value	7729
	.byte	1
	.zero	1
	.value	7734
	.byte	1
	.zero	1
	.value	7739
	.byte	1
	.zero	1
	.value	7746
	.byte	1
	.zero	1
	.value	7753
	.byte	1
	.zero	1
	.value	7760
	.byte	1
	.zero	1
	.value	7767
	.byte	1
	.zero	1
	.value	7774
	.byte	1
	.zero	1
	.value	7781
	.byte	1
	.zero	1
	.value	7788
	.byte	1
	.zero	1
	.value	7795
	.byte	1
	.zero	1
	.value	7802
	.byte	1
	.zero	1
	.value	7809
	.byte	1
	.zero	1
	.value	7816
	.byte	1
	.zero	1
	.value	7823
	.byte	1
	.zero	1
	.value	7918
	.byte	2
	.zero	1
	.value	7923
	.byte	1
	.zero	1
	.value	7928
	.byte	1
	.zero	1
	.value	7933
	.byte	1
	.zero	1
	.value	7938
	.byte	1
	.zero	1
	.value	7943
	.byte	1
	.zero	1
	.value	7948
	.byte	1
	.zero	1
	.value	7953
	.byte	1
	.zero	1
	.value	7958
	.byte	1
	.zero	1
	.value	7963
	.byte	1
	.zero	1
	.value	7968
	.byte	1
	.zero	1
	.value	7975
	.byte	1
	.zero	1
	.value	7982
	.byte	1
	.zero	1
	.value	7989
	.byte	1
	.zero	1
	.value	7996
	.byte	1
	.zero	1
	.value	8003
	.byte	1
	.zero	1
	.value	8010
	.byte	1
	.zero	1
	.value	8017
	.byte	1
	.zero	1
	.value	8024
	.byte	1
	.zero	1
	.value	8031
	.byte	1
	.zero	1
	.value	8038
	.byte	1
	.zero	1
	.value	8045
	.byte	1
	.zero	1
	.value	8052
	.byte	1
	.zero	1
	.value	8147
	.byte	2
	.zero	1
	.value	8152
	.byte	1
	.zero	1
	.value	8157
	.byte	1
	.zero	1
	.value	8162
	.byte	1
	.zero	1
	.value	8167
	.byte	1
	.zero	1
	.value	8172
	.byte	1
	.zero	1
	.value	8177
	.byte	1
	.zero	1
	.value	8182
	.byte	1
	.zero	1
	.value	8187
	.byte	1
	.zero	1
	.value	8192
	.byte	1
	.zero	1
	.value	8197
	.byte	1
	.zero	1
	.value	8204
	.byte	1
	.zero	1
	.value	8211
	.byte	1
	.zero	1
	.value	8218
	.byte	1
	.zero	1
	.value	8225
	.byte	1
	.zero	1
	.value	8232
	.byte	1
	.zero	1
	.value	8239
	.byte	1
	.zero	1
	.value	8246
	.byte	1
	.zero	1
	.value	8253
	.byte	1
	.zero	1
	.value	8260
	.byte	1
	.zero	1
	.value	8267
	.byte	1
	.zero	1
	.value	8274
	.byte	1
	.zero	1
	.value	8281
	.byte	1
	.zero	1
	.value	8376
	.byte	2
	.zero	1
	.value	8381
	.byte	1
	.zero	1
	.value	8386
	.byte	1
	.zero	1
	.value	8391
	.byte	1
	.zero	1
	.value	8396
	.byte	1
	.zero	1
	.value	8401
	.byte	1
	.zero	1
	.value	8406
	.byte	1
	.zero	1
	.value	8411
	.byte	1
	.zero	1
	.value	8416
	.byte	1
	.zero	1
	.value	8421
	.byte	1
	.zero	1
	.value	8426
	.byte	1
	.zero	1
	.value	8433
	.byte	1
	.zero	1
	.value	8440
	.byte	1
	.zero	1
	.value	8447
	.byte	1
	.zero	1
	.value	8454
	.byte	1
	.zero	1
	.value	8461
	.byte	1
	.zero	1
	.value	8468
	.byte	1
	.zero	1
	.value	8475
	.byte	1
	.zero	1
	.value	8482
	.byte	1
	.zero	1
	.value	8489
	.byte	1
	.zero	1
	.value	8496
	.byte	1
	.zero	1
	.value	8503
	.byte	1
	.zero	1
	.value	8510
	.byte	1
	.zero	1
	.value	8605
	.byte	2
	.zero	1
	.value	8610
	.byte	1
	.zero	1
	.value	8615
	.byte	1
	.zero	1
	.value	8620
	.byte	1
	.zero	1
	.value	8625
	.byte	1
	.zero	1
	.value	8630
	.byte	1
	.zero	1
	.value	8635
	.byte	1
	.zero	1
	.value	8640
	.byte	1
	.zero	1
	.value	8645
	.byte	1
	.zero	1
	.value	8650
	.byte	1
	.zero	1
	.value	8655
	.byte	1
	.zero	1
	.value	8662
	.byte	1
	.zero	1
	.value	8669
	.byte	1
	.zero	1
	.value	8676
	.byte	1
	.zero	1
	.value	8683
	.byte	1
	.zero	1
	.value	8690
	.byte	1
	.zero	1
	.value	8697
	.byte	1
	.zero	1
	.value	8704
	.byte	1
	.zero	1
	.value	8711
	.byte	1
	.zero	1
	.value	8718
	.byte	1
	.zero	1
	.value	8725
	.byte	1
	.zero	1
	.value	8732
	.byte	1
	.zero	1
	.value	8739
	.byte	1
	.zero	1
	.value	8834
	.byte	2
	.zero	1
	.value	8839
	.byte	1
	.zero	1
	.value	8844
	.byte	1
	.zero	1
	.value	8849
	.byte	1
	.zero	1
	.value	8854
	.byte	1
	.zero	1
	.value	8859
	.byte	1
	.zero	1
	.value	8864
	.byte	1
	.zero	1
	.value	8869
	.byte	1
	.zero	1
	.value	8874
	.byte	1
	.zero	1
	.value	8879
	.byte	1
	.zero	1
	.value	8884
	.byte	1
	.zero	1
	.value	8891
	.byte	1
	.zero	1
	.value	8898
	.byte	1
	.zero	1
	.value	8905
	.byte	1
	.zero	1
	.value	8912
	.byte	1
	.zero	1
	.value	8919
	.byte	1
	.zero	1
	.value	8926
	.byte	1
	.zero	1
	.value	8933
	.byte	1
	.zero	1
	.value	8940
	.byte	1
	.zero	1
	.value	8947
	.byte	1
	.zero	1
	.value	8954
	.byte	1
	.zero	1
	.value	8961
	.byte	1
	.zero	1
	.value	8968
	.byte	1
	.zero	1
	.value	9063
	.byte	2
	.zero	1
	.value	9068
	.byte	1
	.zero	1
	.value	9073
	.byte	1
	.zero	1
	.value	9078
	.byte	1
	.zero	1
	.value	9083
	.byte	1
	.zero	1
	.value	9088
	.byte	1
	.zero	1
	.value	9093
	.byte	1
	.zero	1
	.value	9098
	.byte	1
	.zero	1
	.value	9103
	.byte	1
	.zero	1
	.value	9108
	.byte	1
	.zero	1
	.value	9113
	.byte	1
	.zero	1
	.value	9120
	.byte	1
	.zero	1
	.value	9127
	.byte	1
	.zero	1
	.value	9134
	.byte	1
	.zero	1
	.value	9141
	.byte	1
	.zero	1
	.value	9148
	.byte	1
	.zero	1
	.value	9155
	.byte	1
	.zero	1
	.value	9162
	.byte	1
	.zero	1
	.value	9169
	.byte	1
	.zero	1
	.value	9176
	.byte	1
	.zero	1
	.value	9183
	.byte	1
	.zero	1
	.value	9190
	.byte	1
	.zero	1
	.value	9197
	.byte	1
	.zero	1
	.value	9292
	.byte	2
	.zero	1
	.value	9297
	.byte	1
	.zero	1
	.value	9302
	.byte	1
	.zero	1
	.value	9307
	.byte	1
	.zero	1
	.value	9312
	.byte	1
	.zero	1
	.value	9317
	.byte	1
	.zero	1
	.value	9322
	.byte	1
	.zero	1
	.value	9327
	.byte	1
	.zero	1
	.value	9332
	.byte	1
	.zero	1
	.value	9337
	.byte	1
	.zero	1
	.value	9342
	.byte	1
	.zero	1
	.value	9349
	.byte	1
	.zero	1
	.value	9356
	.byte	1
	.zero	1
	.value	9363
	.byte	1
	.zero	1
	.value	9370
	.byte	1
	.zero	1
	.value	9377
	.byte	1
	.zero	1
	.value	9384
	.byte	1
	.zero	1
	.value	9391
	.byte	1
	.zero	1
	.value	9398
	.byte	1
	.zero	1
	.value	9405
	.byte	1
	.zero	1
	.value	9412
	.byte	1
	.zero	1
	.value	9419
	.byte	1
	.zero	1
	.value	9426
	.byte	1
	.zero	1
	.value	9521
	.byte	2
	.zero	1
	.value	9526
	.byte	1
	.zero	1
	.value	9531
	.byte	1
	.zero	1
	.value	9536
	.byte	1
	.zero	1
	.value	9541
	.byte	1
	.zero	1
	.value	9546
	.byte	1
	.zero	1
	.value	9551
	.byte	1
	.zero	1
	.value	9556
	.byte	1
	.zero	1
	.value	9561
	.byte	1
	.zero	1
	.value	9566
	.byte	1
	.zero	1
	.value	9571
	.byte	1
	.zero	1
	.value	9578
	.byte	1
	.zero	1
	.value	9585
	.byte	1
	.zero	1
	.value	9592
	.byte	1
	.zero	1
	.value	9599
	.byte	1
	.zero	1
	.value	9606
	.byte	1
	.zero	1
	.value	9613
	.byte	1
	.zero	1
	.value	9620
	.byte	1
	.zero	1
	.value	9627
	.byte	1
	.zero	1
	.value	9634
	.byte	1
	.zero	1
	.value	9641
	.byte	1
	.zero	1
	.value	9648
	.byte	1
	.zero	1
	.value	9655
	.byte	1
	.zero	1
	.value	9660
	.byte	1
	.zero	1
	.value	9665
	.byte	1
	.zero	1
	.value	9670
	.byte	1
	.zero	1
	.value	9675
	.byte	1
	.zero	1
	.value	9680
	.byte	1
	.zero	1
	.value	9685
	.byte	1
	.zero	1
	.value	9692
	.byte	1
	.zero	1
	.value	9697
	.byte	1
	.zero	1
	.value	9702
	.byte	1
	.zero	1
	.value	9707
	.byte	1
	.zero	1
	.value	9712
	.byte	1
	.zero	1
	.value	9717
	.byte	1
	.zero	1
	.value	9722
	.byte	1
	.zero	1
	.value	9727
	.byte	1
	.zero	1
	.value	9732
	.byte	1
	.zero	1
	.value	9737
	.byte	1
	.zero	1
	.value	9866
	.byte	1
	.zero	1
	.value	9867
	.byte	1
	.zero	1
	.value	9868
	.byte	1
	.zero	1
	.value	9869
	.byte	1
	.zero	1
	.value	9870
	.byte	1
	.zero	1
	.value	9871
	.byte	1
	.zero	1
	.value	9872
	.byte	1
	.zero	1
	.value	9873
	.byte	1
	.zero	1
	.value	9874
	.byte	1
	.zero	1
	.value	9875
	.byte	1
	.zero	1
	.value	9876
	.byte	1
	.zero	1
	.value	9877
	.byte	1
	.zero	1
	.value	9878
	.byte	1
	.zero	1
	.value	9879
	.byte	1
	.zero	1
	.value	9880
	.byte	1
	.zero	1
	.value	9881
	.byte	1
	.zero	1
	.value	9882
	.byte	1
	.zero	1
	.value	9883
	.byte	1
	.zero	1
	.value	9888
	.byte	1
	.zero	1
	.value	9893
	.byte	1
	.zero	1
	.value	9898
	.byte	1
	.zero	1
	.value	9903
	.byte	1
	.zero	1
	.value	9908
	.byte	1
	.zero	1
	.value	9913
	.byte	1
	.zero	1
	.value	9918
	.byte	1
	.zero	1
	.value	9923
	.byte	1
	.zero	1
	.value	9928
	.byte	1
	.zero	1
	.value	9933
	.byte	1
	.zero	1
	.value	9938
	.byte	1
	.zero	1
	.value	9943
	.byte	1
	.zero	1
	.value	9948
	.byte	1
	.zero	1
	.value	9957
	.byte	1
	.zero	1
	.value	9958
	.byte	1
	.zero	1
	.value	9959
	.byte	1
	.zero	1
	.value	9960
	.byte	1
	.zero	1
	.value	9961
	.byte	1
	.zero	1
	.value	9962
	.byte	1
	.zero	1
	.value	9963
	.byte	1
	.zero	1
	.value	9964
	.byte	1
	.zero	1
	.value	9965
	.byte	1
	.zero	1
	.value	9966
	.byte	1
	.zero	1
	.value	9967
	.byte	1
	.zero	1
	.value	9968
	.byte	1
	.zero	1
	.value	9969
	.byte	1
	.zero	1
	.value	9970
	.byte	1
	.zero	1
	.value	9971
	.byte	1
	.zero	1
	.value	9972
	.byte	1
	.zero	1
	.value	9973
	.byte	1
	.zero	1
	.value	9974
	.byte	1
	.zero	1
	.value	9975
	.byte	1
	.zero	1
	.value	9976
	.byte	1
	.zero	1
	.value	9981
	.byte	1
	.zero	1
	.value	9986
	.byte	1
	.zero	1
	.value	9991
	.byte	1
	.zero	1
	.value	9996
	.byte	1
	.zero	1
	.value	10001
	.byte	1
	.zero	1
	.value	10006
	.byte	1
	.zero	1
	.value	10011
	.byte	1
	.zero	1
	.value	10016
	.byte	1
	.zero	1
	.value	10021
	.byte	1
	.zero	1
	.value	10026
	.byte	1
	.zero	1
	.value	10031
	.byte	1
	.zero	1
	.value	10036
	.byte	1
	.zero	1
	.value	10041
	.byte	1
	.zero	1
	.value	10046
	.byte	1
	.zero	1
	.value	10051
	.byte	1
	.zero	1
	.value	10056
	.byte	1
	.zero	1
	.value	10061
	.byte	1
	.zero	1
	.value	10066
	.byte	1
	.zero	1
	.value	10071
	.byte	1
	.zero	1
	.value	10076
	.byte	1
	.zero	1
	.value	10083
	.byte	1
	.zero	1
	.value	10088
	.byte	1
	.zero	1
	.value	10093
	.byte	1
	.zero	1
	.value	10098
	.byte	1
	.zero	1
	.value	10103
	.byte	1
	.zero	1
	.value	10108
	.byte	1
	.zero	1
	.value	10113
	.byte	1
	.zero	1
	.value	10118
	.byte	1
	.zero	1
	.value	10123
	.byte	1
	.zero	1
	.value	10128
	.byte	1
	.zero	1
	.value	10133
	.byte	1
	.zero	1
	.value	10138
	.byte	1
	.zero	1
	.value	10143
	.byte	1
	.zero	1
	.value	10148
	.byte	1
	.zero	1
	.value	10153
	.byte	1
	.zero	1
	.value	10158
	.byte	1
	.zero	1
	.value	10163
	.byte	1
	.zero	1
	.value	10168
	.byte	1
	.zero	1
	.value	10173
	.byte	1
	.zero	1
	.value	10178
	.byte	1
	.zero	1
	.value	10183
	.byte	1
	.zero	1
	.value	10188
	.byte	1
	.zero	1
	.value	10209
	.byte	1
	.zero	1
	.value	10214
	.byte	1
	.zero	1
	.value	10219
	.byte	1
	.zero	1
	.value	10224
	.byte	1
	.zero	1
	.value	10229
	.byte	1
	.zero	1
	.value	10234
	.byte	1
	.zero	1
	.value	10239
	.byte	1
	.zero	1
	.value	10244
	.byte	1
	.zero	1
	.value	10249
	.byte	1
	.zero	1
	.value	10254
	.byte	1
	.zero	1
	.value	10259
	.byte	1
	.zero	1
	.value	10264
	.byte	1
	.zero	1
	.value	10269
	.byte	1
	.zero	1
	.value	10274
	.byte	1
	.zero	1
	.value	10279
	.byte	1
	.zero	1
	.value	10284
	.byte	1
	.zero	1
	.value	10289
	.byte	1
	.zero	1
	.value	10294
	.byte	1
	.zero	1
	.value	10297
	.byte	1
	.zero	1
	.value	10298
	.byte	1
	.zero	1
	.value	10387
	.byte	2
	.zero	1
	.align 32
	.type	spans, @object
	.size	spans, 32
spans:
	.long	0
	.long	89256
	.long	223464
	.long	2520
	.long	289984
	.long	2496
	.long	324128
	.long	280
	.align 32
	.type	levels, @object
	.size	levels, 48
levels:
	.long	89256
	.long	233
	.long	224
	.long	11
	.long	225984
	.long	80
	.long	512
	.long	9
	.long	292480
	.long	43
	.long	512
	.long	7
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
