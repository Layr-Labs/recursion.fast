	.file	"unpad_iowrap.c"
	.text
	.p2align 4
	.type	rf_level_bytes, @function
rf_level_bytes:
	pushq	%r12
	movl	%esi, %esi
	movq	%rdi, %r9
	movl	%edx, %r11d
	pushq	%rbp
	leaq	(%rdi,%rsi,4), %r8
	movl	%ecx, %r10d
	movq	%rdi, %rsi
	pushq	%rbx
	xorl	%edi, %edi
	subq	$1040, %rsp
	movq	%fs:40, %rax
	movq	%rax, 1032(%rsp)
	xorl	%eax, %eax
.L5:
	movl	(%rsi), %edx
	xorl	%ebx, %ebx
	testl	%edi, %edi
	je	.L2
	movl	%edi, %ebx
	leaq	(%rsp,%rbx,4), %rcx
.L19:
	movq	%rsp, %rax
	jmp	.L4
	.p2align 4,,10
	.p2align 3
.L40:
	addq	$4, %rax
	cmpq	%rcx, %rax
	je	.L2
.L4:
	cmpl	%edx, (%rax)
	jne	.L40
	addq	$4, %rsi
	cmpq	%r8, %rsi
	je	.L18
	movl	(%rsi), %edx
	jmp	.L19
.L2:
	addq	$4, %rsi
	movl	%edx, (%rsp,%rbx,4)
	addl	$1, %edi
	cmpq	%r8, %rsi
	jne	.L5
	movl	%edi, %ebx
.L18:
	imulq	%r10, %rbx
	xorl	%ecx, %ecx
	xorl	%r10d, %r10d
	.p2align 4,,10
	.p2align 3
.L6:
	movq	%r9, %rbp
	xorl	%edi, %edi
.L10:
	movl	0(%rbp), %edx
	xorl	%r12d, %r12d
	shrl	%cl, %edx
	testl	%edi, %edi
	je	.L7
	movl	%edi, %r12d
	leaq	(%rsp,%r12,4), %rsi
.L17:
	movq	%rsp, %rax
	jmp	.L9
	.p2align 4,,10
	.p2align 3
.L41:
	addq	$4, %rax
	cmpq	%rsi, %rax
	je	.L7
.L9:
	cmpl	%edx, (%rax)
	jne	.L41
	addq	$4, %rbp
	cmpq	%r8, %rbp
	je	.L16
	movl	0(%rbp), %edx
	shrl	%cl, %edx
	jmp	.L17
	.p2align 4,,10
	.p2align 3
.L7:
	addq	$4, %rbp
	movl	%edx, (%rsp,%r12,4)
	addl	$1, %edi
	cmpq	%r8, %rbp
	jne	.L10
.L16:
	movq	%r9, %rbp
	.p2align 4,,10
	.p2align 3
.L14:
	movl	0(%rbp), %edx
	xorl	%r12d, %r12d
	shrl	%cl, %edx
	xorl	$1, %edx
	testl	%edi, %edi
	je	.L11
	movl	%edi, %r12d
	movq	%rsp, %rax
	leaq	(%rsp,%r12,4), %rsi
	jmp	.L13
	.p2align 4,,10
	.p2align 3
.L42:
	addq	$4, %rax
	cmpq	%rax, %rsi
	je	.L11
.L13:
	cmpl	%edx, (%rax)
	jne	.L42
	addq	$4, %rbp
	cmpq	%r8, %rbp
	jne	.L14
.L44:
	addl	$1, %ecx
	cmpl	%ecx, %r11d
	jne	.L6
	movq	%r10, %rax
	salq	$6, %rax
	subq	%r10, %rax
	addq	$1, %rax
	shrq	%rax
	addq	%rbx, %rax
	movq	1032(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L43
	addq	$1040, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L11:
	addq	$4, %rbp
	movl	%edx, (%rsp,%r12,4)
	addq	$1, %r10
	addl	$1, %edi
	cmpq	%r8, %rbp
	jne	.L14
	jmp	.L44
.L43:
	call	__stack_chk_fail
	.size	rf_level_bytes, .-rf_level_bytes
	.p2align 4
	.type	rf_lock, @function
rf_lock:
	pushq	%r12
	movl	$24, %r12d
	pushq	%rbp
	movl	$1, %ebp
	pushq	%rbx
	xorl	%ebx, %ebx
	.p2align 4,,10
	.p2align 3
.L46:
	movl	%ebp, %eax
	xchgl	rf_lk(%rip), %eax
	testl	%eax, %eax
	je	.L51
	addl	$1, %ebx
	testb	$63, %bl
	je	.L47
	rep nop
	jmp	.L46
	.p2align 4,,10
	.p2align 3
.L47:
	xorl	%edx, %edx
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r12, %rax
	movq	%rdx, %rdi
	movq	%rdx, %rsi
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L46
	.p2align 4,,10
	.p2align 3
.L51:
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.size	rf_lock, .-rf_lock
	.p2align 4
	.type	rf_named, @function
rf_named:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	movq	%rsi, %rbp
	pushq	%rbx
	subq	$8, %rsp
	cmpb	$0, (%rdi)
	je	.L53
	movq	%rdi, %rbx
	leaq	1(%rdi), %rdi
	call	strlen
	cmpb	$0, 0(%rbp)
	movq	%rax, %r12
	leaq	1(%rax), %r14
	je	.L55
	leaq	1(%rbp), %rdi
	xorl	%r15d, %r15d
	call	strlen
	leaq	1(%rax), %rdx
	movq	%rax, %r13
	cmpq	%rdx, %r14
	jb	.L52
	movq	%r12, %r14
	movq	%rbp, %rsi
	subq	%rax, %r14
	leaq	(%rbx,%r14), %rdi
	call	memcmp
	testl	%eax, %eax
	jne	.L52
	movl	$1, %r15d
	cmpq	%r12, %r13
	je	.L52
.L55:
	xorl	%r15d, %r15d
	cmpb	$47, -1(%rbx,%r14)
	sete	%r15b
.L52:
	addq	$8, %rsp
	movl	%r15d, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L53:
	xorl	%r15d, %r15d
	cmpb	$0, (%rsi)
	sete	%r15b
	jmp	.L52
	.size	rf_named, .-rf_named
	.p2align 4
	.type	rf_stream_end.constprop.0, @function
rf_stream_end.constprop.0:
	pushq	%r15
	movq	%rdi, %r8
	movq	%rsi, %r15
	movl	$21, %r9d
	pushq	%r14
	xorl	%eax, %eax
	pushq	%r13
	movl	$64, %r13d
	pushq	%r12
	movl	$rf_coded_runs, %r12d
	pushq	%rbp
	pushq	%rbx
	movq	%rdx, -8(%rsp)
.L70:
	movzbl	2(%r12), %r11d
	movzbl	%r9b, %ebx
	movl	%r9d, %ecx
	xorl	%r14d, %r14d
	movl	$1, %r10d
	movl	%ebx, -20(%rsp)
	movl	$1, %ebx
	movzbl	(%r12), %edx
	salq	%cl, %r10
	movl	%r11d, %ecx
	movzbl	3(%r12), %ebp
	salq	%cl, %rbx
	subq	$1, %r10
	movq	%rbx, %rcx
	movzbl	%dl, %ebx
	subq	$1, %rcx
	testb	%r11b, %r11b
	cmovne	%rcx, %r14
	testb	%dl, %dl
	je	.L63
	movq	%rax, %rdx
	shrq	$6, %rdx
	andl	$1023, %edx
	leaq	16(,%rdx,8), %rcx
	cmpq	%rcx, %r15
	jb	.L75
	addq	%r9, %r11
	movq	%r12, -16(%rsp)
	xorl	%esi, %esi
	addq	%r11, %rbp
	jmp	.L65
	.p2align 4,,10
	.p2align 3
.L89:
	addl	$1, %esi
	cmpl	%ebx, %esi
	je	.L88
	movq	%rax, %rdx
	shrq	$6, %rdx
.L65:
	leaq	0(,%rdx,8), %rdi
	movq	(%r8,%rdx,8), %rdx
	movl	%eax, %ecx
	movl	%eax, %r12d
	shrq	%cl, %rdx
	andl	$63, %r12d
	je	.L66
	movq	8(%r8,%rdi), %rdi
	movl	%r13d, %ecx
	subl	%r12d, %ecx
	salq	%cl, %rdi
	orq	%rdi, %rdx
.L66:
	movq	%rdx, %rdi
	movq	%r9, %rcx
	notq	%rdi
	testq	%r10, %rdi
	jne	.L67
	movzbl	-20(%rsp), %ecx
	shrq	%cl, %rdx
	movq	%r11, %rcx
	notq	%rdx
	testq	%r14, %rdx
	cmove	%rbp, %rcx
.L67:
	addq	%rcx, %rax
	cmpq	$3168, %rax
	jbe	.L89
.L75:
	xorl	%edx, %edx
.L61:
	popq	%rbx
	movl	%edx, %eax
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L88:
	movq	-16(%rsp), %r12
.L63:
	addq	$4, %r12
	cmpq	$rf_coded_runs+520, %r12
	je	.L69
	movzbl	1(%r12), %r9d
	jmp	.L70
.L69:
	movl	%eax, %ecx
	movq	-8(%rsp), %rsi
	andl	$7, %ecx
	je	.L71
	movq	%rax, %rdi
	xorl	%edx, %edx
	shrq	$3, %rdi
	cmpq	%r15, %rdi
	jnb	.L61
	movzbl	(%r8,%rdi), %edi
	sarl	%cl, %edi
	testl	%edi, %edi
	jne	.L61
.L71:
	addq	$7, %rax
	movl	$1, %edx
	shrq	$3, %rax
	addq	$55112, %rax
	movq	%rax, (%rsi)
	jmp	.L61
	.size	rf_stream_end.constprop.0, .-rf_stream_end.constprop.0
	.p2align 4
	.type	rf_prev_open, @function
rf_prev_open:
	pushq	%r13
	movslq	%edi, %rdi
	movl	$8, %edx
	xorl	%r10d, %r10d
	pushq	%r12
	pushq	%rbp
	movq	%rdi, %rbp
	pushq	%rbx
	movl	$17, %ebx
	subq	$456, %rsp
	movq	%fs:40, %rax
	movq	%rax, 440(%rsp)
	xorl	%eax, %eax
	leaq	8(%rsp), %rsi
	.p2align 4,,10
	.p2align 3
.L94:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L94
	testq	%rax, %rax
	jle	.L90
	addq	%rax, %rsi
	addq	%rax, %r10
	subq	%rax, %rdx
	jne	.L94
	movq	8(%rsp), %r12
	leaq	-76424(%r12), %rax
	cmpq	$69707, %rax
	jbe	.L116
.L90:
	movq	440(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L117
	addq	$456, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L116:
	leaq	16(%rsp), %rsi
	movl	$412, %edx
	movl	$55120, %r10d
	movl	$17, %ebx
	.p2align 4,,10
	.p2align 3
.L97:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L97
	testq	%rax, %rax
	jle	.L90
	addq	%rax, %rsi
	addq	%rax, %r10
	subq	%rax, %rdx
	jne	.L97
	movq	%rsp, %rdx
	movl	$412, %esi
	leaq	16(%rsp), %rdi
	movq	$0, (%rsp)
	call	rf_stream_end.constprop.0
	testl	%eax, %eax
	je	.L90
	movq	(%rsp), %rbx
	cmpq	$55508, %rbx
	ja	.L90
	movq	%r12, %r13
	subq	%rbx, %r13
	cmpq	$90624, %r13
	ja	.L90
	call	rf_lock
	movl	$rf_views, %edx
	xorl	%eax, %eax
.L100:
	movl	(%rdx), %ecx
	testl	%ecx, %ecx
	js	.L118
	addl	$1, %eax
	addq	$48, %rdx
	cmpl	$4, %eax
	jne	.L100
.L99:
	movl	$0, rf_lk(%rip)
	jmp	.L90
.L118:
	cltq
	movl	$146132, %ecx
	leaq	(%rax,%rax,2), %rdx
	subq	%r12, %rcx
	salq	$4, %rdx
	movq	%r12, rf_views+8(%rdx)
	movq	%rbx, rf_views+16(%rdx)
	movq	%r13, rf_views+24(%rdx)
	movq	%rcx, rf_views+32(%rdx)
	movq	$0, rf_views+40(%rdx)
	movl	%ebp, rf_views(%rdx)
	jmp	.L99
.L117:
	call	__stack_chk_fail
	.size	rf_prev_open, .-rf_prev_open
	.p2align 4
	.type	rf_proof_write, @function
rf_proof_write:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	subq	$776, %rsp
	movq	%rsi, (%rsp)
	movq	%rdx, 16(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 760(%rsp)
	xorl	%eax, %eax
	cmpq	$150923, %rdx
	jbe	.L121
	cmpq	$146132, (%rsi)
	jne	.L121
	movslq	%edi, %r13
	movl	$8, %ebp
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%esi, %esi
	movl	$1, %edx
	movq	%rbp, %rax
	movq	%r13, %rdi
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rsi
	testq	%rax, %rax
	jne	.L121
	movl	$2, %edx
	movq	%rbp, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L183
	movq	(%rsp), %rbx
	leaq	40(%rsp), %rdx
	movl	$91020, %esi
	movq	$0, 40(%rsp)
	leaq	55120(%rbx), %rdi
	call	rf_stream_end.constprop.0
	testl	%eax, %eax
	je	.L121
	movq	40(%rsp), %r8
	cmpq	$55508, %r8
	ja	.L121
	cmpq	$3217, 146140(%rbx)
	jne	.L121
	movq	16(%rsp), %rax
	movq	%r13, 24(%rsp)
	xorl	%r15d, %r15d
	xorl	%r11d, %r11d
	movl	$1, %r10d
	xorl	%edi, %edi
	movl	$8, %esi
	movq	%r8, %rdx
	leaq	-146140(%rax), %r12
	leaq	146140(%rbx), %rbp
	subq	$146148, %rax
	jmp	.L126
	.p2align 4,,10
	.p2align 3
.L128:
	leaq	-2062(%r10), %rcx
	cmpq	$6, %rcx
	jbe	.L184
	leaq	-2769(%r10), %rcx
	cmpq	$4, %rcx
	jbe	.L185
	addq	$40, %rsi
	cmpq	$3217, %r10
	je	.L186
	.p2align 4,,10
	.p2align 3
.L137:
	cmpq	%rsi, %r12
	jb	.L121
	movq	%r12, %rax
	addq	$1, %r10
	subq	%rsi, %rax
	cmpq	$7, %rax
	jbe	.L121
.L126:
	movq	0(%rbp,%rsi), %rcx
	cmpq	$1048576, %rcx
	ja	.L121
	subq	$8, %rax
	leaq	32(%rcx), %r8
	cmpq	%r8, %rax
	jb	.L121
	addq	%rcx, %rsi
	leaq	-825(%r10), %rcx
	leaq	8(%rbp,%rsi), %rax
	cmpq	$12, %rcx
	ja	.L128
	movl	$75, %r14d
	movl	$6, %ecx
	movq	(%rax), %r8
	movq	8(%rax), %r9
	subl	%edi, %r14d
	cmpl	%ecx, %r14d
	cmova	%ecx, %r14d
	cmpl	$75, %edi
	je	.L134
	movl	%r11d, 8(%rsp)
	xorl	%ecx, %ecx
	movq	%r10, %r11
	xorl	%ebx, %ebx
	movq	%rsi, %r10
	movq	%rdx, %rsi
	.p2align 4,,10
	.p2align 3
.L130:
	movq	%r9, %rdx
	movq	%r8, %rax
	leal	(%rbx,%rdi), %r13d
	shrdq	%rdx, %rax
	shrq	%cl, %rdx
	testb	$64, %cl
	je	.L193
	movq	%rdx, %rax
.L193:
	andl	$1048575, %eax
	addl	$1, %ebx
	addl	$20, %ecx
	movl	%eax, 432(%rsp,%r13,4)
	cmpl	%r14d, %ebx
	jb	.L130
	movq	%rsi, %rdx
	movq	%r10, %rsi
	movq	%r11, %r10
	movl	8(%rsp), %r11d
	addl	%r14d, %edi
.L134:
	addq	$40, %rsi
	jmp	.L137
	.p2align 4,,10
	.p2align 3
.L184:
	movl	$46, %r14d
	movl	$7, %ecx
	movq	(%rax), %r8
	movq	8(%rax), %r9
	subl	%r11d, %r14d
	cmpl	%ecx, %r14d
	cmova	%ecx, %r14d
	cmpl	$46, %r11d
	je	.L134
	movq	%r10, 8(%rsp)
	xorl	%ecx, %ecx
	movq	%rsi, %r10
	xorl	%ebx, %ebx
	movq	%rdx, %rsi
	.p2align 4,,10
	.p2align 3
.L133:
	movq	%r9, %rdx
	movq	%r8, %rax
	leal	(%rbx,%r11), %r13d
	shrdq	%rdx, %rax
	shrq	%cl, %rdx
	testb	$64, %cl
	je	.L192
	movq	%rdx, %rax
.L192:
	andl	$262143, %eax
	addl	$1, %ebx
	addl	$18, %ecx
	movl	%eax, 208(%rsp,%r13,4)
	cmpl	%r14d, %ebx
	jb	.L133
	movq	%rsi, %rdx
	addl	%r14d, %r11d
	movq	%r10, %rsi
	movq	8(%rsp), %r10
	jmp	.L134
	.p2align 4,,10
	.p2align 3
.L185:
	movl	$29, %r14d
	movl	$7, %ecx
	movq	(%rax), %r8
	movq	8(%rax), %r9
	subl	%r15d, %r14d
	cmpl	%ecx, %r14d
	cmova	%ecx, %r14d
	cmpl	$29, %r15d
	je	.L134
	movl	%r11d, 8(%rsp)
	xorl	%ecx, %ecx
	movq	%r10, %r11
	xorl	%ebx, %ebx
	movq	%rsi, %r10
	movq	%rdx, %rsi
	.p2align 4,,10
	.p2align 3
.L136:
	movq	%r9, %rdx
	movq	%r8, %rax
	leal	(%rbx,%r15), %r13d
	shrdq	%rdx, %rax
	shrq	%cl, %rdx
	testb	$64, %cl
	je	.L191
	movq	%rdx, %rax
.L191:
	andl	$131071, %eax
	addl	$1, %ebx
	addl	$17, %ecx
	movl	%eax, 48(%rsp,%r13,4)
	cmpl	%r14d, %ebx
	jb	.L136
	movq	%rsi, %rdx
	addl	%r14d, %r15d
	movq	%r10, %rsi
	movq	%r11, %r10
	movl	8(%rsp), %r11d
	jmp	.L134
.L186:
	movq	%r12, %rax
	movq	%rdx, 8(%rsp)
	movq	24(%rsp), %r13
	subq	%rsi, %rax
	cmpq	$4776, %rax
	jne	.L121
	cmpl	$75, %edi
	jne	.L121
	cmpl	$46, %r11d
	jne	.L121
	cmpl	$29, %r15d
	jne	.L121
	movl	$192, %ecx
	movl	$15, %edx
	movl	$75, %esi
	leaq	432(%rsp), %rdi
	call	rf_level_bytes
	movl	$256, %ecx
	movl	$14, %edx
	movl	$46, %esi
	leaq	208(%rsp), %rdi
	movq	%rax, %r14
	call	rf_level_bytes
	movl	$240, %ecx
	movl	$14, %edx
	movl	$29, %esi
	movq	%rax, %rbx
	leaq	48(%rsp), %rdi
	call	rf_level_bytes
	addq	%rbx, %r14
	addq	%rax, %r14
	cmpq	$90624, %r14
	ja	.L121
	movq	8(%rsp), %r8
	leaq	(%r8,%r14), %rdx
	leaq	-76424(%rdx), %rax
	cmpq	$69708, %rax
	ja	.L121
	cmpq	$55508, %r8
	je	.L139
	movq	(%rsp), %rcx
	movq	%r8, %rax
	jmp	.L140
	.p2align 4,,10
	.p2align 3
.L187:
	addq	$1, %rax
	cmpq	$55508, %rax
	je	.L139
.L140:
	cmpb	$0, 8(%rcx,%rax)
	je	.L187
.L121:
	movq	$-4096, %rax
	.p2align 4,,10
	.p2align 3
.L119:
	movq	760(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L188
	addq	$776, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L139:
	leaq	55508(%r14), %rax
	cmpq	$90624, %r14
	je	.L141
	movq	(%rsp), %rcx
	jmp	.L142
	.p2align 4,,10
	.p2align 3
.L189:
	addq	$1, %rax
	cmpq	$146132, %rax
	je	.L141
.L142:
	cmpb	$0, 8(%rcx,%rax)
	je	.L189
	jmp	.L121
	.p2align 4,,10
	.p2align 3
.L141:
	movq	(%rsp), %rdi
	leaq	752(%rsp), %rax
	movq	$8, 440(%rsp)
	leaq	432(%rsp), %rsi
	movq	%rax, 432(%rsp)
	leaq	8(%rdi), %rax
	movq	%r8, 456(%rsp)
	leaq	55516(%rdi), %rbx
	movq	%r13, %rdi
	movq	%rax, 448(%rsp)
	movq	%r14, 472(%rsp)
	movq	%r12, 488(%rsp)
	movq	%rdx, 752(%rsp)
	movl	$4, %edx
	movq	%rbx, 464(%rsp)
	movl	$4, %ebx
	movq	%rbp, 480(%rsp)
	movl	$20, %ebp
	.p2align 4,,10
	.p2align 3
.L150:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L150
	testq	%rax, %rax
	js	.L119
	jne	.L145
	jmp	.L190
	.p2align 4,,10
	.p2align 3
.L147:
	subq	%rdx, %rax
	addq	$16, %rsi
	subl	$1, %ebx
	je	.L146
.L145:
	movq	8(%rsi), %rdx
	cmpq	%rdx, %rax
	jnb	.L147
	testq	%rax, %rax
	je	.L182
	addq	%rax, (%rsi)
	subq	%rax, 8(%rsi)
.L182:
	movl	%ebx, %edx
	jmp	.L150
	.p2align 4,,10
	.p2align 3
.L146:
	movq	16(%rsp), %rax
	jmp	.L119
.L190:
	movq	$-5, %rax
	jmp	.L119
.L183:
	movq	%rbp, %rax
	movq	%rsi, %rdx
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L121
.L188:
	call	__stack_chk_fail
	.size	rf_proof_write, .-rf_proof_write
	.p2align 4
	.type	rf_drop, @function
rf_drop:
	testl	%edi, %edi
	js	.L204
	pushq	%rbp
	movl	%edi, %ebp
	pushq	%rbx
	movl	$rf_views, %ebx
.L198:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L197
	addq	$48, %rbx
	cmpq	$rf_views+192, %rbx
	jne	.L198
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L197:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L207
.L200:
	movl	$0, rf_lk(%rip)
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L207:
	movl	$-1, (%rbx)
	jmp	.L200
	.p2align 4,,10
	.p2align 3
.L204:
	ret
	.size	rf_drop, .-rf_drop
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"prev.bin"
.LC1:
	.string	"proof.bin"
	.text
	.p2align 4
	.type	rf_open, @function
rf_open:
	pushq	%r13
	movq	%rdx, %r10
	xorl	%r8d, %r8d
	movslq	%esi, %rdx
	pushq	%r12
	movq	%rdi, %r12
	xorl	%r9d, %r9d
	movl	$257, %eax
	pushq	%rbp
	movq	$-100, %rdi
	movl	%esi, %ebp
	movq	%r12, %rsi
	pushq	%rbx
	subq	$8, %rsp
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rbx
	testq	%rax, %rax
	jns	.L222
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L214
	movl	%ebx, %r13d
.L208:
	addq	$8, %rsp
	movl	%r13d, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L222:
	movl	%eax, %edi
	movl	%eax, %r13d
	andl	$3, %ebp
	call	rf_drop
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
	testl	%ebp, %ebp
	jne	.L210
	movl	$.LC0, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L208
	movl	%ebx, %edi
	call	rf_prev_open
	jmp	.L208
	.p2align 4,,10
	.p2align 3
.L210:
	cmpl	$3, %ebp
	je	.L208
	movl	$.LC1, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L208
	xchgl	rf_proof_fd(%rip), %ebx
	jmp	.L208
.L214:
	call	__errno_location
	negl	%ebx
	movl	$-1, %r13d
	movl	%ebx, (%rax)
	jmp	.L208
	.size	rf_open, .-rf_open
	.p2align 4
	.globl	open
	.type	open, @function
open:
	subq	$88, %rsp
	movq	%rdx, 48(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 24(%rsp)
	xorl	%eax, %eax
	testb	$64, %sil
	jne	.L224
	movl	%esi, %eax
	xorl	%edx, %edx
	notl	%eax
	testl	$4259840, %eax
	je	.L224
.L225:
	call	rf_open
	movq	24(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L231
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L224:
	leaq	96(%rsp), %rax
	movl	$16, (%rsp)
	movl	48(%rsp), %edx
	movq	%rax, 8(%rsp)
	leaq	32(%rsp), %rax
	movq	%rax, 16(%rsp)
	jmp	.L225
.L231:
	call	__stack_chk_fail
	.size	open, .-open
	.p2align 4
	.globl	open64
	.type	open64, @function
open64:
	subq	$88, %rsp
	movq	%rdx, 48(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 24(%rsp)
	xorl	%eax, %eax
	testb	$64, %sil
	jne	.L233
	movl	%esi, %eax
	xorl	%edx, %edx
	notl	%eax
	testl	$4259840, %eax
	je	.L233
.L234:
	call	rf_open
	movq	24(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L240
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L233:
	leaq	96(%rsp), %rax
	movl	$16, (%rsp)
	movl	48(%rsp), %edx
	movq	%rax, 8(%rsp)
	leaq	32(%rsp), %rax
	movq	%rax, 16(%rsp)
	jmp	.L234
.L240:
	call	__stack_chk_fail
	.size	open64, .-open64
	.p2align 4
	.globl	read
	.type	read, @function
read:
	pushq	%r15
	movl	%edi, %r15d
	pushq	%r14
	pushq	%r13
	pushq	%r12
	movq	%rdx, %r12
	pushq	%rbp
	pushq	%rbx
	subq	$72, %rsp
	movq	%rsi, 16(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 56(%rsp)
	xorl	%eax, %eax
	testl	%edi, %edi
	js	.L246
	movl	$rf_views, %r13d
	movl	$rf_views+192, %edx
.L244:
	movl	0(%r13), %eax
	cmpl	%eax, %r15d
	je	.L243
	addq	$48, %r13
	cmpq	%r13, %rdx
	jne	.L244
.L246:
	movq	16(%rsp), %rsi
	movslq	%r15d, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%eax, %eax
	movq	%r12, %rdx
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rcx
	cmpq	$-4095, %rax
	jnb	.L318
.L241:
	movq	56(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L319
	addq	$72, %rsp
	movq	%rcx, %rax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L243:
	call	rf_lock
	cmpl	%r15d, 0(%r13)
	je	.L245
	movl	$0, rf_lk(%rip)
	jmp	.L246
	.p2align 4,,10
	.p2align 3
.L245:
	movq	$146132, 48(%rsp)
	movq	16(%r13), %rax
	addq	$8, %rax
	movq	%rax, 8(%rsp)
	movq	24(%r13), %rax
	leaq	55516(%rax), %rsi
	testq	%r12, %r12
	je	.L247
	movq	%rsi, 24(%rsp)
	movq	16(%rsp), %rbx
	xorl	%r14d, %r14d
	movl	$17, %ebp
	movl	%r15d, 44(%rsp)
	jmp	.L268
	.p2align 4,,10
	.p2align 3
.L248:
	movq	8(%rsp), %rax
	cmpq	%rax, %r10
	jb	.L320
	movl	$55516, %eax
	cmpq	$55515, %r10
	jbe	.L311
	movq	24(%rsp), %rax
	cmpq	%rax, %r10
	jb	.L321
	cmpq	$146139, %r10
	ja	.L265
	movl	$146140, %eax
.L311:
	subq	%r10, %rax
	movq	%r15, %rdi
	cmpq	%rdx, %rax
	cmovbe	%rax, %rdx
	xorl	%esi, %esi
	movq	%rdx, 32(%rsp)
	call	memset
	movq	32(%rsp), %rdx
	movq	40(%r13), %rax
	addq	%rdx, %r14
	addq	%rdx, %rax
.L255:
	movq	%rax, 40(%r13)
	cmpq	%r12, %r14
	jnb	.L307
.L268:
	movq	40(%r13), %r10
	movq	%r12, %rdx
	leaq	(%rbx,%r14), %r15
	subq	%r14, %rdx
	cmpq	$7, %r10
	ja	.L248
	movl	$8, %eax
	leaq	48(%rsp,%r10), %rdi
	subq	%r10, %rax
	cmpq	%rdx, %rax
	cmova	%rdx, %rax
	cmpl	$8, %eax
	jnb	.L249
	testb	$4, %al
	jne	.L322
	testl	%eax, %eax
	je	.L250
	movzbl	(%rdi), %edx
	movb	%dl, (%r15)
	testb	$2, %al
	jne	.L303
.L309:
	movq	40(%r13), %r10
.L250:
	addq	%rax, %r14
	addq	%r10, %rax
	jmp	.L255
	.p2align 4,,10
	.p2align 3
.L320:
	subq	%r10, %rax
	movq	%r15, %rsi
	cmpq	%rdx, %rax
	cmovbe	%rax, %rdx
	.p2align 4,,10
	.p2align 3
.L257:
	movslq	0(%r13), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L257
.L316:
	testq	%rax, %rax
	js	.L323
	je	.L307
	addq	%rax, %r14
	addq	40(%r13), %rax
	jmp	.L255
	.p2align 4,,10
	.p2align 3
.L249:
	movq	(%rdi), %rdx
	movq	%r15, %r11
	movq	%rdx, (%r15)
	movl	%eax, %edx
	movq	-8(%rdi,%rdx), %rsi
	movq	%rsi, -8(%r15,%rdx)
	leaq	8(%r15), %rsi
	andq	$-8, %rsi
	subq	%rsi, %r11
	subq	%r11, %rdi
	addl	%eax, %r11d
	andl	$-8, %r11d
	cmpl	$8, %r11d
	jb	.L309
	andl	$-8, %r11d
	xorl	%edx, %edx
.L253:
	movl	%edx, %ecx
	addl	$8, %edx
	movq	(%rdi,%rcx), %r8
	movq	%r8, (%rsi,%rcx)
	cmpl	%r11d, %edx
	jb	.L253
	jmp	.L309
	.p2align 4,,10
	.p2align 3
.L265:
	subq	32(%r13), %r10
	movq	%r15, %rsi
	.p2align 4,,10
	.p2align 3
.L266:
	movslq	0(%r13), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L266
	jmp	.L316
	.p2align 4,,10
	.p2align 3
.L321:
	movq	16(%r13), %rax
	movq	%r15, %rsi
	addq	%r10, %rax
	leaq	-55508(%rax), %rcx
	movq	24(%rsp), %rax
	subq	%r10, %rax
	movq	%rcx, %r10
	cmpq	%rdx, %rax
	cmovbe	%rax, %rdx
	.p2align 4,,10
	.p2align 3
.L263:
	movslq	0(%r13), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L263
	jmp	.L316
	.p2align 4,,10
	.p2align 3
.L307:
	movl	44(%rsp), %r15d
	movq	%r14, %rcx
.L259:
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rcx
	je	.L246
	cmpq	$-4095, %rcx
	jb	.L241
	movq	%rcx, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %rcx
	negl	%ecx
	movl	%ecx, (%rax)
.L271:
	movq	$-1, %rcx
	jmp	.L241
	.p2align 4,,10
	.p2align 3
.L322:
	movl	(%rdi), %edx
	movl	%edx, (%r15)
	movl	%eax, %edx
	movl	-4(%rdi,%rdx), %esi
	movl	%esi, -4(%r15,%rdx)
	movq	40(%r13), %r10
	jmp	.L250
.L323:
	testq	%r14, %r14
	movq	%r14, %rcx
	movl	44(%rsp), %r15d
	cmove	%rax, %rcx
	jmp	.L259
.L303:
	movl	%eax, %edx
	movzwl	-2(%rdi,%rdx), %esi
	movw	%si, -2(%r15,%rdx)
	movq	40(%r13), %r10
	jmp	.L250
.L318:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L271
.L247:
	xorl	%ecx, %ecx
	movl	$0, rf_lk(%rip)
	jmp	.L241
.L319:
	call	__stack_chk_fail
	.size	read, .-read
	.p2align 4
	.globl	lseek64
	.type	lseek64, @function
lseek64:
	pushq	%r13
	movq	%rsi, %r13
	pushq	%r12
	movl	%edx, %r12d
	pushq	%rbp
	movl	%edi, %ebp
	pushq	%rbx
	subq	$184, %rsp
	movq	%fs:40, %rax
	movq	%rax, 168(%rsp)
	xorl	%eax, %eax
	testl	%edi, %edi
	js	.L329
	movl	$rf_views, %ebx
.L327:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L326
	addq	$48, %rbx
	cmpq	$rf_views+192, %rbx
	jne	.L327
.L329:
	movslq	%r12d, %rdx
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$8, %eax
	movq	%r13, %rsi
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4095, %rax
	jnb	.L351
.L324:
	movq	168(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L352
	addq	$184, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L326:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L328
	movl	$0, rf_lk(%rip)
	jmp	.L329
	.p2align 4,,10
	.p2align 3
.L328:
	testl	%r12d, %r12d
	jne	.L330
	testq	%r13, %r13
	js	.L332
.L331:
	movq	%r13, 40(%rbx)
	movq	%r13, %rax
	movl	$0, rf_lk(%rip)
	jmp	.L324
	.p2align 4,,10
	.p2align 3
.L330:
	cmpl	$1, %r12d
	je	.L333
	cmpl	$2, %r12d
	je	.L353
.L332:
	movl	$22, %ebx
	movl	$0, rf_lk(%rip)
.L338:
	call	__errno_location
	movl	%ebx, (%rax)
.L342:
	movq	$-1, %rax
	jmp	.L324
	.p2align 4,,10
	.p2align 3
.L353:
	leaq	16(%rsp), %rsi
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$5, %eax
	xorl	%edx, %edx
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L332
	movq	32(%rbx), %rax
	addq	64(%rsp), %rax
.L336:
	testq	%rax, %rax
	js	.L332
	testq	%r13, %r13
	js	.L354
	movabsq	$9223372036854775807, %rdx
	subq	%rax, %rdx
	cmpq	%r13, %rdx
	jl	.L332
	addq	%rax, %r13
	jmp	.L331
.L333:
	movq	40(%rbx), %rax
	jmp	.L336
.L354:
	movq	%rax, %rdx
	negq	%rdx
	cmpq	%r13, %rdx
	jg	.L332
	addq	%r13, %rax
	movq	%rax, 40(%rbx)
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rax
	je	.L329
	cmpq	$-4095, %rax
	jb	.L324
	movl	%eax, %ebx
	negl	%ebx
	jmp	.L338
	.p2align 4,,10
	.p2align 3
.L351:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L342
.L352:
	call	__stack_chk_fail
	.size	lseek64, .-lseek64
	.p2align 4
	.globl	lseek
	.type	lseek, @function
lseek:
	jmp	lseek64
	.size	lseek, .-lseek
	.p2align 4
	.globl	statx
	.type	statx, @function
statx:
	pushq	%rbp
	movslq	%edi, %rdi
	movslq	%edx, %rdx
	movl	%ecx, %r10d
	pushq	%rbx
	xorl	%r9d, %r9d
	movl	$332, %eax
	subq	$24, %rsp
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L357
	movq	%rdx, %rbp
	andl	$4096, %ebp
	je	.L362
	movq	%rdi, %rbx
	testq	%rsi, %rsi
	je	.L360
	cmpb	$0, (%rsi)
	jne	.L362
.L360:
	testl	%ebx, %ebx
	js	.L362
	movl	$rf_views, %ebp
	movl	$rf_views+192, %edx
.L364:
	movl	0(%rbp), %eax
	cmpl	%eax, %ebx
	je	.L363
	addq	$48, %rbp
	cmpq	%rbp, %rdx
	jne	.L364
.L362:
	xorl	%eax, %eax
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L357:
	movq	%rax, %r9
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L368
	movl	%r9d, %eax
.L356:
	addq	$24, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L363:
	movq	%r8, 8(%rsp)
	call	rf_lock
	cmpl	%ebx, 0(%rbp)
	movq	8(%rsp), %r8
	je	.L374
	xorl	%eax, %eax
	movl	$0, rf_lk(%rip)
	jmp	.L356
.L368:
	movq	%r9, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r9
	negl	%r9d
	movl	%r9d, (%rax)
	movl	$-1, %eax
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L374:
	movq	32(%rbp), %rax
	movl	$0, rf_lk(%rip)
	movq	40(%r8), %rdx
	testl	$512, (%r8)
	je	.L362
	addq	%rdx, %rax
	movq	%rax, 40(%r8)
	xorl	%eax, %eax
	jmp	.L356
	.size	statx, .-statx
	.p2align 4
	.globl	write
	.type	write, @function
write:
	pushq	%rbp
	pushq	%rbx
	movl	%edi, %ebx
	subq	$24, %rsp
	testl	%edi, %edi
	jns	.L386
.L376:
	movslq	%ebx, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$1, %eax
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rbp
	cmpq	$-4095, %rax
	jnb	.L387
.L375:
	addq	$24, %rsp
	movq	%rbp, %rax
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L386:
	movl	rf_proof_fd(%rip), %edi
	cmpl	%ebx, %edi
	jne	.L376
	movl	$-1, %ecx
	movl	%edi, %eax
	lock cmpxchgl	%ecx, rf_proof_fd(%rip)
	jne	.L376
	movq	%rdx, 8(%rsp)
	movq	%rsi, (%rsp)
	call	rf_proof_write
	movq	(%rsp), %rsi
	movq	8(%rsp), %rdx
	cmpq	$-4096, %rax
	movq	%rax, %rbp
	je	.L376
	cmpq	$-4095, %rax
	jb	.L375
	call	__errno_location
	negl	%ebp
	movl	%ebp, (%rax)
.L378:
	orq	$-1, %rbp
	jmp	.L375
	.p2align 4,,10
	.p2align 3
.L387:
	movq	%rax, (%rsp)
	call	__errno_location
	movq	(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L378
	.size	write, .-write
	.p2align 4
	.globl	close
	.type	close, @function
close:
	pushq	%rbx
	movl	%edi, %ebx
	subq	$16, %rsp
	call	rf_drop
	testl	%ebx, %ebx
	js	.L389
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
.L389:
	xorl	%edx, %edx
	movslq	%ebx, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$3, %eax
	movq	%rdx, %rsi
#APP
# 240 "wire/unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %r8
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L390
	movl	%r8d, %eax
.L388:
	addq	$16, %rsp
	popq	%rbx
	ret
.L390:
	movq	%r8, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	movl	$-1, %eax
	jmp	.L388
	.size	close, .-close
	.data
	.align 4
	.type	rf_proof_fd, @object
	.size	rf_proof_fd, 4
rf_proof_fd:
	.long	-1
	.align 32
	.type	rf_views, @object
	.size	rf_views, 192
rf_views:
	.long	-1
	.zero	4
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.long	-1
	.zero	4
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.long	-1
	.zero	4
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.long	-1
	.zero	4
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.local	rf_lk
	.comm	rf_lk,4,4
	.section	.rodata
	.align 32
	.type	rf_coded_runs, @object
	.size	rf_coded_runs, 520
rf_coded_runs:
	.byte	1
	.byte	21
	.byte	0
	.byte	32
	.byte	1
	.byte	7
	.byte	7
	.byte	16
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	1
	.byte	4
	.byte	5
	.byte	8
	.byte	32
	.byte	2
	.byte	3
	.byte	8
	.byte	1
	.byte	5
	.byte	6
	.byte	16
	.byte	17
	.byte	2
	.byte	3
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	12
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	2
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	9
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	3
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	8
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	4
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	7
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	5
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	6
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	10
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	3
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	8
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	3
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	2
	.byte	3
	.byte	8
	.byte	8
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	11
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	14
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	5
	.byte	3
	.byte	4
	.byte	8
	.byte	2
	.byte	2
	.byte	3
	.byte	8
	.byte	1
	.byte	8
	.byte	8
	.byte	16
	.byte	13
	.byte	3
	.byte	4
	.byte	8
	.byte	1
	.byte	17
	.byte	0
	.byte	32
	.byte	2
	.byte	13
	.byte	0
	.byte	32
	.byte	3
	.byte	11
	.byte	11
	.byte	16
	.byte	1
	.byte	20
	.byte	0
	.byte	32
	.byte	1
	.byte	21
	.byte	0
	.byte	32
	.byte	4
	.byte	11
	.byte	11
	.byte	16
	.byte	2
	.byte	20
	.byte	0
	.byte	32
	.byte	4
	.byte	11
	.byte	11
	.byte	16
	.byte	1
	.byte	20
	.byte	0
	.byte	32
	.byte	2
	.byte	3
	.byte	4
	.byte	8
	.byte	3
	.byte	3
	.byte	4
	.byte	16
	.byte	4
	.byte	3
	.byte	4
	.byte	8
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
