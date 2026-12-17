	.file	"iowrap.c"
	.text
	.p2align 4
	.type	rf_trace_ok, @function
rf_trace_ok:
	pushq	%r14
	movq	%rsi, %r10
	movl	%edx, %r11d
	xorl	%ecx, %ecx
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rdi, %rbx
	testl	%edx, %edx
	jne	.L2
	cmpq	$414350, %rsi
	jbe	.L1
	movq	(%rdi), %r13
	leaq	-949(%r13), %rax
	cmpq	$64587, %rax
	ja	.L1
	movl	$1, %r14d
	movl	$414343, %edx
	movl	$414351, %r10d
	jmp	.L4
	.p2align 4,,10
	.p2align 3
.L2:
	cmpq	$7, %rsi
	jbe	.L1
	movq	(%rdi), %r13
	leaq	-949(%r13), %rax
	cmpq	$64587, %rax
	ja	.L1
	leaq	-8(%rsi), %rdx
	cmpq	$7, %rdx
	jbe	.L1
	xorl	%r14d, %r14d
.L4:
	xorl	%r12d, %r12d
	xorl	%eax, %eax
	movl	$8, %edi
.L5:
	movq	(%rbx,%rdi), %rbp
	cmpq	$1048576, %rbp
	ja	.L25
	testl	%r11d, %r11d
	je	.L7
	subq	$8, %rdx
	leaq	32(%rbp), %rcx
	cmpq	%rcx, %rdx
	jb	.L25
.L7:
	cmpq	$948, %r12
	je	.L39
.L8:
	cmpl	$149, %eax
	ja	.L10
	movl	%eax, %edx
	leaq	0(%rbp,%rdi), %r8
	leaq	rf_der(,%rdx,8), %rsi
	leaq	32(%r8), %r9
	jmp	.L9
	.p2align 4,,10
	.p2align 3
.L11:
	cmpq	%rdi, %rdx
	jb	.L25
	leal	8(%rcx), %edx
	cmpq	%rdx, %r8
	jb	.L25
	addl	$1, %eax
	addq	$8, %rsi
	cmpl	$150, %eax
	je	.L10
.L9:
	movl	4(%rsi), %edx
	movq	%rdx, %rcx
	cmpq	%r9, %rdx
	jb	.L11
.L10:
	addq	$1, %r12
	leaq	40(%rbp,%rdi), %rdi
	cmpq	%r12, %r13
	je	.L40
	cmpq	$948, %r12
	seta	%dl
	testb	%r14b, %dl
	je	.L28
	cmpl	$150, %eax
	je	.L18
.L28:
	cmpq	%rdi, %r10
	jb	.L25
	movq	%r10, %rdx
	subq	%rdi, %rdx
	cmpq	$7, %rdx
	ja	.L5
	.p2align 4,,10
	.p2align 3
.L25:
	xorl	%ecx, %ecx
.L1:
	popq	%rbx
	movl	%ecx, %eax
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	ret
	.p2align 4,,10
	.p2align 3
.L39:
	leaq	0(%rbp,%rdi), %r8
	cmpq	$129231, %r8
	je	.L8
	xorl	%ecx, %ecx
	jmp	.L1
.L18:
	movl	$1, %ecx
	jmp	.L1
.L40:
	xorl	%ecx, %ecx
	cmpl	$150, %eax
	jne	.L1
	movl	$1, %ecx
	testl	%r11d, %r11d
	je	.L1
	subq	%rdi, %r10
	xorl	%ecx, %ecx
	cmpq	$4776, %r10
	sete	%cl
	jmp	.L1
	.size	rf_trace_ok, .-rf_trace_ok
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
.L42:
	movl	%ebp, %eax
	xchgl	rf_lk(%rip), %eax
	testl	%eax, %eax
	je	.L47
	addl	$1, %ebx
	testb	$63, %bl
	je	.L43
	rep nop
	jmp	.L42
	.p2align 4,,10
	.p2align 3
.L43:
	xorl	%edx, %edx
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r12, %rax
	movq	%rdx, %rdi
	movq	%rdx, %rsi
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L42
	.p2align 4,,10
	.p2align 3
.L47:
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
	je	.L49
	movq	%rdi, %rbx
	leaq	1(%rdi), %rdi
	call	strlen
	cmpb	$0, 0(%rbp)
	movq	%rax, %r12
	leaq	1(%rax), %r14
	je	.L51
	leaq	1(%rbp), %rdi
	xorl	%r15d, %r15d
	call	strlen
	leaq	1(%rax), %rdx
	movq	%rax, %r13
	cmpq	%rdx, %r14
	jb	.L48
	movq	%r12, %r14
	movq	%rbp, %rsi
	subq	%rax, %r14
	leaq	(%rbx,%r14), %rdi
	call	memcmp
	testl	%eax, %eax
	jne	.L48
	movl	$1, %r15d
	cmpq	%r12, %r13
	je	.L48
.L51:
	xorl	%r15d, %r15d
	cmpb	$47, -1(%rbx,%r14)
	sete	%r15b
.L48:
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
.L49:
	xorl	%r15d, %r15d
	cmpb	$0, (%rsi)
	sete	%r15b
	jmp	.L48
	.size	rf_named, .-rf_named
	.p2align 4
	.type	rf_y_expand, @function
rf_y_expand:
	pushq	%rbp
	movq	%rdi, %rbp
	pushq	%rbx
	movl	$rf_mv, %ebx
	subq	$8, %rsp
	movq	$148808, (%rdi)
	.p2align 4,,10
	.p2align 3
.L58:
	movl	4(%rbx), %esi
	movl	(%rbx), %edi
	addq	$12, %rbx
	movl	-4(%rbx), %edx
	addq	%rbp, %rsi
	addq	%rbp, %rdi
	call	memmove
	cmpq	$rf_mv+696, %rbx
	jne	.L58
	movq	$0, 2032(%rbp)
	movl	$rf_der, %eax
	movl	$rf_der+1200, %esi
	.p2align 4,,10
	.p2align 3
.L59:
	movl	4(%rax), %edx
	addq	$8, %rax
	movq	148824(%rbp,%rdx), %rcx
	movzwl	-8(%rax), %edx
	movq	%rcx, 8(%rbp,%rdx,8)
	cmpq	%rax, %rsi
	jne	.L59
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.size	rf_y_expand, .-rf_y_expand
	.p2align 4
	.type	rf_y_check.constprop.0, @function
rf_y_check.constprop.0:
	cmpq	$147632, (%rdi)
	movl	$1, %eax
	jne	.L71
	pushq	%rbx
	xorl	%edx, %edx
	movq	%rdi, %rbx
	movl	$414351, %esi
	leaq	147640(%rdi), %rdi
	call	rf_trace_ok
	testl	%eax, %eax
	je	.L68
	movq	62656(%rbx), %rdx
	movq	62664(%rbx), %rax
	xorq	276879(%rbx), %rdx
	xorq	276887(%rbx), %rax
	orq	%rdx, %rax
	jne	.L65
	movq	62672(%rbx), %rdx
	movq	62680(%rbx), %rax
	xorq	276895(%rbx), %rdx
	xorq	276903(%rbx), %rax
	orq	%rdx, %rax
	je	.L74
.L65:
	movl	$-4, %eax
	popq	%rbx
	ret
	.p2align 4,,10
	.p2align 3
.L71:
	ret
	.p2align 4,,10
	.p2align 3
.L74:
	xorl	%eax, %eax
	popq	%rbx
	ret
.L68:
	movl	$-1, %eax
	popq	%rbx
	ret
	.size	rf_y_check.constprop.0, .-rf_y_check.constprop.0
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC0:
	.string	"iowrap: prev.bin: the Y4 proof length, but not a Y4 file; read unchanged\n"
	.text
	.p2align 4
	.type	rf_view_fail, @function
rf_view_fail:
	movl	(%rdi), %eax
	movl	$-1, (%rdi)
	movq	8(%rdi), %rsi
	testq	%rsi, %rsi
	je	.L76
	movslq	%eax, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$8, %eax
	xorl	%edx, %edx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
.L76:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$.LC0, %esi
	movl	$1, %eax
	movl	$2, %edi
	movl	$73, %edx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	$-4096, %rax
	ret
	.size	rf_view_fail, .-rf_view_fail
	.p2align 4
	.type	rf_drop, @function
rf_drop:
	testl	%edi, %edi
	js	.L90
	pushq	%rbp
	movl	%edi, %ebp
	pushq	%rbx
	movl	$rf_view, %ebx
.L84:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L83
	addq	$16, %rbx
	cmpq	$rf_view+64, %rbx
	jne	.L84
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L83:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L93
.L86:
	movl	$0, rf_lk(%rip)
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L93:
	movl	$-1, (%rbx)
	jmp	.L86
	.p2align 4,,10
	.p2align 3
.L90:
	ret
	.size	rf_drop, .-rf_drop
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC1:
	.string	"prev.bin"
	.section	.rodata.str1.8
	.align 8
.LC2:
	.string	"iowrap: prev.bin: more than 4 Y4 files open at once; read unchanged\n"
	.section	.rodata.str1.1
.LC3:
	.string	"proof.bin"
	.text
	.p2align 4
	.type	rf_open, @function
rf_open:
	pushq	%r13
	movq	%rdx, %r10
	pushq	%r12
	movq	%rdi, %r12
	pushq	%rbp
	movl	%esi, %ebp
	pushq	%rbx
	subq	$40, %rsp
	movl	rf_warm(%rip), %ebx
	testl	%ebx, %ebx
	je	.L133
.L95:
	movslq	%ebp, %rdx
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$257, %eax
	movq	$-100, %rdi
	movq	%r12, %rsi
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rbx
	testq	%rax, %rax
	jns	.L134
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L112
	movl	%ebx, %r13d
.L94:
	addq	$40, %rsp
	movl	%r13d, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L134:
	movl	%eax, %edi
	movl	%eax, %r13d
	andl	$3, %ebp
	call	rf_drop
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
	testl	%ebp, %ebp
	jne	.L102
	movl	$.LC1, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L94
	movslq	%ebx, %rdi
	leaq	24(%rsp), %rsi
	movl	$8, %edx
	xorl	%r10d, %r10d
	movl	$17, %ebp
	.p2align 4,,10
	.p2align 3
.L107:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L107
	testq	%rax, %rax
	jle	.L94
	addq	%rax, %rsi
	addq	%rax, %r10
	subq	%rax, %rdx
	jne	.L107
	cmpq	$147632, 24(%rsp)
	jne	.L94
	movq	%rdx, 8(%rsp)
	call	rf_lock
	movq	8(%rsp), %rdx
.L111:
	movq	%rdx, %rax
	salq	$4, %rax
	movl	rf_view(%rax), %eax
	testl	%eax, %eax
	js	.L135
	addq	$1, %rdx
	cmpq	$4, %rdx
	jne	.L111
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$0, rf_lk(%rip)
	movl	$.LC2, %esi
	movl	$1, %eax
	movl	$2, %edi
	movl	$68, %edx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L94
	.p2align 4,,10
	.p2align 3
.L133:
	movq	%rdx, 8(%rsp)
	call	rf_lock
	movl	rf_warm(%rip), %edx
	movq	8(%rsp), %r10
	testl	%edx, %edx
	jne	.L96
	movl	$rf_der+4, %eax
	movl	$rf_der+1204, %ecx
	.p2align 4,,10
	.p2align 3
.L97:
	addl	(%rax), %ebx
	addq	$8, %rax
	cmpq	%rax, %rcx
	jne	.L97
	movl	$rf_run+2, %eax
	.p2align 4,,10
	.p2align 3
.L98:
	movzwl	(%rax), %ecx
	addq	$4, %rax
	addl	%ecx, %ebx
	cmpq	$rf_run+234, %rax
	jne	.L98
	addl	$1, %ebx
	movl	$rf_mv+8, %eax
	movl	$rf_mv+704, %ecx
	.p2align 4,,10
	.p2align 3
.L99:
	addl	(%rax), %ebx
	addq	$12, %rax
	cmpq	%rax, %rcx
	jne	.L99
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L100:
	movb	$0, rf_img(%rax)
	addq	$4096, %rax
	cmpq	$565248, %rax
	jne	.L100
	movl	$1, rf_warm(%rip)
.L96:
	movl	$0, rf_lk(%rip)
	jmp	.L95
	.p2align 4,,10
	.p2align 3
.L102:
	cmpl	$3, %ebp
	je	.L94
	movl	$.LC3, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L94
	xchgl	rf_proof_fd(%rip), %ebx
	jmp	.L94
.L112:
	call	__errno_location
	negl	%ebx
	movl	$-1, %r13d
	movl	%ebx, (%rax)
	jmp	.L94
.L135:
	movslq	%edx, %rax
	salq	$4, %rax
	movl	$0, rf_view+4(%rax)
	movq	$0, rf_view+8(%rax)
	movl	%ebx, rf_view(%rax)
	movl	$0, rf_lk(%rip)
	jmp	.L94
	.size	rf_open, .-rf_open
	.section	.rodata.str1.8
	.align 8
.LC4:
	.string	"iowrap: proof.bin: not at the start of an empty file; written unchanged (W)\n"
	.align 8
.LC5:
	.string	"iowrap: proof.bin: the W proof length, but the write is not one whole W file; written unchanged\n"
	.text
	.p2align 4
	.type	rf_proof_write, @function
rf_proof_write:
	cmpq	$7, %rdx
	jbe	.L175
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rsi, %rbx
	subq	$1008, %rsp
	cmpq	$148808, (%rsi)
	jne	.L137
	movq	%rdx, %rbp
	cmpq	$148823, %rdx
	jbe	.L156
	movl	%edi, %r12d
	leaq	-148816(%rdx), %rsi
	movl	$1, %edx
	leaq	148816(%rbx), %rdi
	call	rf_trace_ok
	testl	%eax, %eax
	je	.L156
	movl	$rf_der, %eax
	jmp	.L140
	.p2align 4,,10
	.p2align 3
.L180:
	addq	$8, %rax
	cmpq	$rf_der+1200, %rax
	je	.L179
.L140:
	movl	4(%rax), %edx
	movzwl	(%rax), %ecx
	movq	148824(%rbx,%rdx), %rdi
	cmpq	%rdi, 8(%rbx,%rcx,8)
	je	.L180
	movl	$-3, %eax
.L139:
	addl	$6, %eax
	movq	CSWTCH.63(,%rax,8), %rbx
	cmpb	$0, (%rbx)
	jne	.L138
	xorl	%edx, %edx
.L154:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$1, %eax
	movl	$2, %edi
	movq	%rbx, %rsi
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
.L137:
	movq	$-4096, %rax
.L136:
	addq	$1008, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L179:
	leaq	2032(%rbx), %rax
	leaq	2040(%rbx), %rdx
.L141:
	cmpb	$0, (%rax)
	jne	.L158
	addq	$1, %rax
	cmpq	%rax, %rdx
	jne	.L141
	movslq	%r12d, %rdi
	movl	$8, %r12d
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%esi, %esi
	movl	$1, %edx
	movq	%r12, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rsi
	testq	%rax, %rax
	je	.L181
.L144:
	movl	$.LC4, %ebx
.L138:
	leaq	1(%rbx), %rdi
	call	strlen
	leaq	1(%rax), %rdx
	jmp	.L154
	.p2align 4,,10
	.p2align 3
.L181:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$2, %edx
	movq	%r12, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L182
	movq	$147632, 8(%rsp)
	leaq	8(%rsp), %rax
	leaq	63864(%rbx), %rsi
	movq	$8, 24(%rsp)
	movq	%rax, 16(%rsp)
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L145:
	movzwl	rf_run+2(%rax), %edx
	movzwl	rf_run(%rax), %ecx
	salq	$3, %rdx
	leaq	8(%rbx,%rcx,8), %rcx
	movq	%rcx, 32(%rsp,%rax,4)
	movq	%rdx, 40(%rsp,%rax,4)
	addq	$4, %rax
	cmpq	$232, %rax
	jne	.L145
	leaq	278055(%rbx), %rax
	addq	$64344, %rbx
	movq	$32, 968(%rsp)
	movl	$62, %edx
	movq	%rax, 960(%rsp)
	leaq	-64344(%rbp), %rax
	movl	$20, %r12d
	movq	$480, 984(%rsp)
	movq	%rax, 1000(%rsp)
	movq	%rsi, 976(%rsp)
	leaq	16(%rsp), %rsi
	movq	%rbx, 992(%rsp)
	movl	$62, %ebx
	.p2align 4,,10
	.p2align 3
.L152:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r12, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L152
	testq	%rax, %rax
	js	.L136
	jne	.L149
	jmp	.L183
	.p2align 4,,10
	.p2align 3
.L151:
	subq	%rdx, %rax
	addq	$16, %rsi
	subl	$1, %ebx
	je	.L150
.L149:
	movq	8(%rsi), %rdx
	cmpq	%rdx, %rax
	jnb	.L151
	testq	%rax, %rax
	je	.L178
	testl	%ebx, %ebx
	je	.L178
	addq	%rax, (%rsi)
	subq	%rax, 8(%rsi)
.L178:
	movl	%ebx, %edx
	jmp	.L152
	.p2align 4,,10
	.p2align 3
.L150:
	addq	$1008, %rsp
	movq	%rbp, %rax
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
.L183:
	movq	$-5, %rax
	jmp	.L136
.L158:
	movl	$-6, %eax
	jmp	.L139
.L175:
	movq	$-4096, %rax
	ret
.L156:
	movl	$.LC5, %ebx
	jmp	.L138
.L182:
	movq	%r12, %rax
	movq	%rsi, %rdx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L144
	.size	rf_proof_write, .-rf_proof_write
	.p2align 4
	.globl	open
	.type	open, @function
open:
	subq	$88, %rsp
	movq	%rdx, 48(%rsp)
	testb	$64, %sil
	jne	.L185
	movl	%esi, %eax
	xorl	%edx, %edx
	andl	$4259840, %eax
	cmpl	$4259840, %eax
	je	.L185
	call	rf_open
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L185:
	leaq	96(%rsp), %rax
	movl	48(%rsp), %edx
	movl	$16, 8(%rsp)
	movq	%rax, 16(%rsp)
	leaq	32(%rsp), %rax
	movq	%rax, 24(%rsp)
	call	rf_open
	addq	$88, %rsp
	ret
	.size	open, .-open
	.p2align 4
	.globl	open64
	.type	open64, @function
open64:
	subq	$88, %rsp
	movq	%rdx, 48(%rsp)
	testb	$64, %sil
	jne	.L192
	movl	%esi, %eax
	xorl	%edx, %edx
	andl	$4259840, %eax
	cmpl	$4259840, %eax
	je	.L192
	call	rf_open
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L192:
	leaq	96(%rsp), %rax
	movl	48(%rsp), %edx
	movl	$16, 8(%rsp)
	movq	%rax, 16(%rsp)
	leaq	32(%rsp), %rax
	movq	%rax, 24(%rsp)
	call	rf_open
	addq	$88, %rsp
	ret
	.size	open64, .-open64
	.p2align 4
	.globl	read
	.type	read, @function
read:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	movq	%rsi, %r13
	pushq	%r12
	movq	%rdx, %r12
	pushq	%rbp
	movl	%edi, %ebp
	pushq	%rbx
	subq	$24, %rsp
	testl	%edi, %edi
	js	.L203
	movl	$rf_view, %ebx
	movl	$rf_view+64, %edx
.L201:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L200
	addq	$16, %rbx
	cmpq	%rbx, %rdx
	jne	.L201
.L203:
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%eax, %eax
	movq	%r13, %rsi
	movq	%r12, %rdx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rcx
	cmpq	$-4095, %rax
	jnb	.L246
.L198:
	addq	$24, %rsp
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
.L200:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L202
	movl	$0, rf_lk(%rip)
	jmp	.L203
	.p2align 4,,10
	.p2align 3
.L202:
	movq	8(%rbx), %r10
	cmpq	$148815, %r10
	ja	.L223
	movl	4(%rbx), %eax
	testq	%r10, %r10
	sete	%cl
	testl	%eax, %eax
	sete	%dl
	testb	%dl, %cl
	je	.L205
	cmpq	$563166, %r12
	ja	.L247
.L205:
	movq	%rbx, %r14
	subq	$rf_view, %r14
	sarq	$4, %r14
	imulq	$563167, %r14, %r14
	addq	$rf_img, %r14
	testl	%eax, %eax
	jne	.L212
	leaq	1176(%r14), %rax
	movslq	(%rbx), %rdi
	movl	$561991, %edx
	xorl	%r10d, %r10d
	movq	%rax, 8(%rsp)
	movq	%rax, %rsi
	movl	$17, %r15d
	.p2align 4,,10
	.p2align 3
.L216:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r15, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L216
	testq	%rax, %rax
	jle	.L214
	addq	%rax, %rsi
	addq	%rax, %r10
	subq	%rax, %rdx
	jne	.L216
	movq	8(%rsp), %rdi
	call	rf_y_check.constprop.0
	testl	%eax, %eax
	jne	.L214
	movq	%r14, %rdi
	call	rf_y_expand
	movl	$1, 4(%rbx)
.L212:
	movq	8(%rbx), %rax
	movl	$148816, %r8d
	movq	%r13, %rdi
	subq	%rax, %r8
	leaq	(%r14,%rax), %rsi
	cmpq	%r8, %r12
	movq	%r8, %r15
	movq	%r8, 8(%rsp)
	cmovbe	%r12, %r15
	movq	%r15, %rdx
	call	memcpy
	movq	8(%rbx), %r10
	movq	8(%rsp), %r8
	movq	%r15, %rcx
	addq	%r15, %r10
	movq	%r10, 8(%rbx)
	cmpq	%r12, %r8
	jnb	.L208
	movq	%r12, %rdx
	movl	(%rbx), %eax
	leaq	0(%r13,%r15), %rsi
	subq	%r15, %rdx
	jmp	.L204
	.p2align 4,,10
	.p2align 3
.L223:
	movl	%ebp, %eax
	movq	%r13, %rsi
	movq	%r12, %rdx
	xorl	%r15d, %r15d
.L204:
	movslq	%eax, %rdi
	subq	$1176, %r10
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$17, %eax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rcx
	cmpq	$-4, %rax
	jne	.L218
	movl	$17, %r14d
	.p2align 4,,10
	.p2align 3
.L219:
	movq	8(%rbx), %r10
	movslq	(%rbx), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r14, %rax
	subq	$1176, %r10
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L219
	movq	%rax, %rcx
.L218:
	testq	%rcx, %rcx
	js	.L248
	addq	%rcx, 8(%rbx)
	addq	%r15, %rcx
.L208:
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rcx
	je	.L203
	cmpq	$-4095, %rcx
	jb	.L198
	movq	%rcx, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %rcx
	negl	%ecx
	movl	%ecx, (%rax)
.L221:
	movq	$-1, %rcx
	jmp	.L198
	.p2align 4,,10
	.p2align 3
.L248:
	testq	%r15, %r15
	cmovne	%r15, %rcx
	jmp	.L208
.L214:
	movq	%rbx, %rdi
	call	rf_view_fail
	movq	%rax, %rcx
	jmp	.L208
.L247:
	leaq	1176(%r13), %rsi
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	leaq	-1176(%r12), %rdx
	xorl	%r9d, %r9d
	movl	$17, %eax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rcx
	cmpq	$-4, %rax
	jne	.L206
	movl	$17, %r14d
	.p2align 4,,10
	.p2align 3
.L207:
	movslq	(%rbx), %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r14, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L207
	movq	%rax, %rcx
.L206:
	testq	%rcx, %rcx
	js	.L208
	cmpq	$561990, %rcx
	jg	.L209
	movl	4(%rbx), %eax
	jmp	.L205
.L246:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L221
.L209:
	movq	%rsi, %rdi
	movq	%rcx, 8(%rsp)
	call	rf_y_check.constprop.0
	movq	8(%rsp), %rcx
	testl	%eax, %eax
	jne	.L214
	movq	%r13, %rdi
	movq	%rcx, 8(%rsp)
	call	rf_y_expand
	movq	8(%rsp), %rcx
	addq	$1176, %rcx
	movq	%rcx, 8(%rbx)
	movl	$0, rf_lk(%rip)
	jmp	.L198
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
	subq	$168, %rsp
	testl	%edi, %edi
	js	.L254
	movl	$rf_view, %ebx
	movl	$rf_view+64, %edx
.L252:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L251
	addq	$16, %rbx
	cmpq	%rbx, %rdx
	jne	.L252
.L254:
	movslq	%r12d, %rdx
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$8, %eax
	movq	%r13, %rsi
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4095, %rax
	jnb	.L275
.L249:
	addq	$168, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L251:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L253
	movl	$0, rf_lk(%rip)
	jmp	.L254
	.p2align 4,,10
	.p2align 3
.L253:
	testl	%r12d, %r12d
	jne	.L255
	testq	%r13, %r13
	js	.L257
.L256:
	movq	%r13, 8(%rbx)
	movq	%r13, %rax
	movl	$0, rf_lk(%rip)
	jmp	.L249
	.p2align 4,,10
	.p2align 3
.L255:
	cmpl	$1, %r12d
	je	.L258
	cmpl	$2, %r12d
	je	.L276
.L257:
	movl	$22, %ebx
	movl	$0, rf_lk(%rip)
.L263:
	call	__errno_location
	movl	%ebx, (%rax)
.L267:
	movq	$-1, %rax
	jmp	.L249
	.p2align 4,,10
	.p2align 3
.L276:
	leaq	16(%rsp), %rsi
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$5, %eax
	xorl	%edx, %edx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L257
	movq	64(%rsp), %rax
	addq	$1176, %rax
.L261:
	testq	%rax, %rax
	js	.L257
	testq	%r13, %r13
	js	.L277
	movabsq	$9223372036854775807, %rdx
	subq	%rax, %rdx
	cmpq	%r13, %rdx
	jl	.L257
	addq	%rax, %r13
	jmp	.L256
.L258:
	movq	8(%rbx), %rax
	jmp	.L261
.L277:
	movq	%rax, %rdx
	negq	%rdx
	cmpq	%r13, %rdx
	jg	.L257
	addq	%r13, %rax
	movq	%rax, 8(%rbx)
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rax
	je	.L254
	cmpq	$-4095, %rax
	jb	.L249
	movl	%eax, %ebx
	negl	%ebx
	jmp	.L263
	.p2align 4,,10
	.p2align 3
.L275:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L267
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
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L280
	movq	%rdx, %rbp
	andl	$4096, %ebp
	je	.L289
	movq	%rdi, %rbx
	testq	%rsi, %rsi
	je	.L283
	cmpb	$0, (%rsi)
	jne	.L289
.L283:
	movl	$rf_view, %eax
	movl	$rf_view+64, %ecx
	testl	%ebx, %ebx
	js	.L289
.L288:
	movl	(%rax), %edx
	cmpl	%edx, %ebx
	je	.L287
	addq	$16, %rax
	cmpq	%rax, %rcx
	jne	.L288
.L289:
	xorl	%eax, %eax
	jmp	.L279
	.p2align 4,,10
	.p2align 3
.L280:
	movq	%rax, %r9
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L290
	movl	%r9d, %eax
.L279:
	addq	$24, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L287:
	movq	40(%r8), %rax
	testl	$512, (%r8)
	je	.L289
	addq	$1176, %rax
	movq	%rax, 40(%r8)
	xorl	%eax, %eax
	jmp	.L279
.L290:
	movq	%r9, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r9
	negl	%r9d
	movl	%r9d, (%rax)
	movl	$-1, %eax
	jmp	.L279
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
	jns	.L311
.L301:
	movslq	%ebx, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$1, %eax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rbp
	cmpq	$-4095, %rax
	jnb	.L312
.L300:
	addq	$24, %rsp
	movq	%rbp, %rax
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L311:
	movl	rf_proof_fd(%rip), %edi
	cmpl	%ebx, %edi
	jne	.L301
	movl	$-1, %ecx
	movl	%edi, %eax
	lock cmpxchgl	%ecx, rf_proof_fd(%rip)
	jne	.L301
	movq	%rdx, 8(%rsp)
	movq	%rsi, (%rsp)
	call	rf_proof_write
	movq	(%rsp), %rsi
	movq	8(%rsp), %rdx
	cmpq	$-4096, %rax
	movq	%rax, %rbp
	je	.L301
	cmpq	$-4095, %rax
	jb	.L300
	call	__errno_location
	negl	%ebp
	movl	%ebp, (%rax)
.L303:
	orq	$-1, %rbp
	jmp	.L300
	.p2align 4,,10
	.p2align 3
.L312:
	movq	%rax, (%rsp)
	call	__errno_location
	movq	(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L303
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
	js	.L314
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
.L314:
	xorl	%edx, %edx
	movslq	%ebx, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$3, %eax
	movq	%rdx, %rsi
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %r8
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L315
	movl	%r8d, %eax
.L313:
	addq	$16, %rsp
	popq	%rbx
	ret
.L315:
	movq	%r8, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	movl	$-1, %eax
	jmp	.L313
	.size	close, .-close
	.section	.rodata.str1.8
	.align 8
.LC6:
	.string	"iowrap: proof.bin: a lane value outside the digest is not zero; written unchanged (W)\n"
	.align 8
.LC7:
	.string	"iowrap: proof.bin: a derived word differs from its trace bytes; written unchanged (W)\n"
	.align 8
.LC8:
	.string	"iowrap: proof.bin: the last 8 stream bytes are not zero; written unchanged (W)\n"
	.section	.rodata
	.align 32
	.type	CSWTCH.63, @object
	.size	CSWTCH.63, 40
CSWTCH.63:
	.quad	.LC6
	.quad	.LC4
	.quad	.LC4
	.quad	.LC7
	.quad	.LC8
	.data
	.align 4
	.type	rf_proof_fd, @object
	.size	rf_proof_fd, 4
rf_proof_fd:
	.long	-1
	.local	rf_warm
	.comm	rf_warm,4,4
	.local	rf_img
	.comm	rf_img,2252668,32
	.align 32
	.type	rf_view, @object
	.size	rf_view, 64
rf_view:
	.long	-1
	.long	0
	.quad	0
	.long	-1
	.long	0
	.quad	0
	.long	-1
	.long	0
	.quad	0
	.long	-1
	.long	0
	.quad	0
	.local	rf_lk
	.comm	rf_lk,4,4
	.section	.rodata
	.align 32
	.type	rf_mv, @object
	.size	rf_mv, 696
rf_mv:
	.long	8
	.long	1184
	.long	2024
	.long	2056
	.long	3208
	.long	1568
	.long	3640
	.long	4776
	.long	32
	.long	3688
	.long	4808
	.long	1712
	.long	5416
	.long	6520
	.long	32
	.long	5464
	.long	6552
	.long	1712
	.long	7192
	.long	8264
	.long	32
	.long	7240
	.long	8296
	.long	1712
	.long	8968
	.long	10008
	.long	32
	.long	9016
	.long	10040
	.long	1712
	.long	10744
	.long	11752
	.long	32
	.long	10792
	.long	11784
	.long	1712
	.long	12520
	.long	13496
	.long	32
	.long	12568
	.long	13528
	.long	1712
	.long	14296
	.long	15240
	.long	32
	.long	14344
	.long	15272
	.long	1712
	.long	16072
	.long	16984
	.long	32
	.long	16120
	.long	17016
	.long	1712
	.long	17848
	.long	18728
	.long	32
	.long	17896
	.long	18760
	.long	1712
	.long	19624
	.long	20472
	.long	32
	.long	19672
	.long	20504
	.long	1712
	.long	21400
	.long	22216
	.long	32
	.long	21448
	.long	22248
	.long	1712
	.long	23176
	.long	23960
	.long	32
	.long	23224
	.long	23992
	.long	1712
	.long	24952
	.long	25704
	.long	32
	.long	25000
	.long	25736
	.long	1712
	.long	26728
	.long	27448
	.long	32
	.long	26776
	.long	27480
	.long	1712
	.long	28504
	.long	29192
	.long	32
	.long	28552
	.long	29224
	.long	1712
	.long	30280
	.long	30936
	.long	32
	.long	30328
	.long	30968
	.long	1712
	.long	32056
	.long	32680
	.long	32
	.long	32104
	.long	32712
	.long	1712
	.long	33832
	.long	34424
	.long	32
	.long	33880
	.long	34456
	.long	1712
	.long	35608
	.long	36168
	.long	32
	.long	35656
	.long	36200
	.long	1712
	.long	37384
	.long	37912
	.long	32
	.long	37432
	.long	37944
	.long	1712
	.long	39160
	.long	39656
	.long	32
	.long	39208
	.long	39688
	.long	1712
	.long	40936
	.long	41400
	.long	32
	.long	40984
	.long	41432
	.long	1712
	.long	42712
	.long	43144
	.long	32
	.long	42760
	.long	43176
	.long	1712
	.long	44488
	.long	44888
	.long	288
	.long	44792
	.long	45176
	.long	2432
	.long	47240
	.long	47608
	.long	1040
	.long	48296
	.long	48648
	.long	1040
	.long	49352
	.long	49688
	.long	288
	.long	49656
	.long	49976
	.long	256
	.long	49928
	.long	50232
	.long	1392
	.long	51336
	.long	51624
	.long	672
	.long	52024
	.long	52296
	.long	832
	.long	52872
	.long	53128
	.long	10704
	.align 32
	.type	rf_run, @object
	.size	rf_run, 232
rf_run:
	.value	0
	.value	253
	.value	256
	.value	196
	.value	454
	.value	4
	.value	460
	.value	214
	.value	676
	.value	4
	.value	682
	.value	214
	.value	898
	.value	4
	.value	904
	.value	214
	.value	1120
	.value	4
	.value	1126
	.value	214
	.value	1342
	.value	4
	.value	1348
	.value	214
	.value	1564
	.value	4
	.value	1570
	.value	214
	.value	1786
	.value	4
	.value	1792
	.value	214
	.value	2008
	.value	4
	.value	2014
	.value	214
	.value	2230
	.value	4
	.value	2236
	.value	214
	.value	2452
	.value	4
	.value	2458
	.value	214
	.value	2674
	.value	4
	.value	2680
	.value	214
	.value	2896
	.value	4
	.value	2902
	.value	214
	.value	3118
	.value	4
	.value	3124
	.value	214
	.value	3340
	.value	4
	.value	3346
	.value	214
	.value	3562
	.value	4
	.value	3568
	.value	214
	.value	3784
	.value	4
	.value	3790
	.value	214
	.value	4006
	.value	4
	.value	4012
	.value	214
	.value	4228
	.value	4
	.value	4234
	.value	214
	.value	4450
	.value	4
	.value	4456
	.value	214
	.value	4672
	.value	4
	.value	4678
	.value	214
	.value	4894
	.value	4
	.value	4900
	.value	214
	.value	5116
	.value	4
	.value	5122
	.value	214
	.value	5338
	.value	4
	.value	5344
	.value	214
	.value	5560
	.value	36
	.value	5598
	.value	304
	.value	5904
	.value	130
	.value	6036
	.value	130
	.value	6168
	.value	36
	.value	6206
	.value	32
	.value	6240
	.value	174
	.value	6416
	.value	84
	.value	6502
	.value	104
	.value	6608
	.value	1338
	.align 32
	.type	rf_der, @object
	.size	rf_der, 1200
rf_der:
	.value	254
	.zero	2
	.long	5863
	.value	255
	.zero	2
	.long	5871
	.value	452
	.zero	2
	.long	9671
	.value	453
	.zero	2
	.long	9679
	.value	458
	.zero	2
	.long	9799
	.value	459
	.zero	2
	.long	9807
	.value	674
	.zero	2
	.long	13607
	.value	675
	.zero	2
	.long	13615
	.value	680
	.zero	2
	.long	13735
	.value	681
	.zero	2
	.long	13743
	.value	896
	.zero	2
	.long	17543
	.value	897
	.zero	2
	.long	17551
	.value	902
	.zero	2
	.long	17671
	.value	903
	.zero	2
	.long	17679
	.value	1118
	.zero	2
	.long	21479
	.value	1119
	.zero	2
	.long	21487
	.value	1124
	.zero	2
	.long	21607
	.value	1125
	.zero	2
	.long	21615
	.value	1340
	.zero	2
	.long	25415
	.value	1341
	.zero	2
	.long	25423
	.value	1346
	.zero	2
	.long	25543
	.value	1347
	.zero	2
	.long	25551
	.value	1562
	.zero	2
	.long	29351
	.value	1563
	.zero	2
	.long	29359
	.value	1568
	.zero	2
	.long	29479
	.value	1569
	.zero	2
	.long	29487
	.value	1784
	.zero	2
	.long	33287
	.value	1785
	.zero	2
	.long	33295
	.value	1790
	.zero	2
	.long	33415
	.value	1791
	.zero	2
	.long	33423
	.value	2006
	.zero	2
	.long	37223
	.value	2007
	.zero	2
	.long	37231
	.value	2012
	.zero	2
	.long	37351
	.value	2013
	.zero	2
	.long	37359
	.value	2228
	.zero	2
	.long	41159
	.value	2229
	.zero	2
	.long	41167
	.value	2234
	.zero	2
	.long	41287
	.value	2235
	.zero	2
	.long	41295
	.value	2450
	.zero	2
	.long	45095
	.value	2451
	.zero	2
	.long	45103
	.value	2456
	.zero	2
	.long	45223
	.value	2457
	.zero	2
	.long	45231
	.value	2672
	.zero	2
	.long	49031
	.value	2673
	.zero	2
	.long	49039
	.value	2678
	.zero	2
	.long	49159
	.value	2679
	.zero	2
	.long	49167
	.value	2894
	.zero	2
	.long	52967
	.value	2895
	.zero	2
	.long	52975
	.value	2900
	.zero	2
	.long	53095
	.value	2901
	.zero	2
	.long	53103
	.value	3116
	.zero	2
	.long	56903
	.value	3117
	.zero	2
	.long	56911
	.value	3122
	.zero	2
	.long	57031
	.value	3123
	.zero	2
	.long	57039
	.value	3338
	.zero	2
	.long	60839
	.value	3339
	.zero	2
	.long	60847
	.value	3344
	.zero	2
	.long	60967
	.value	3345
	.zero	2
	.long	60975
	.value	3560
	.zero	2
	.long	64775
	.value	3561
	.zero	2
	.long	64783
	.value	3566
	.zero	2
	.long	64903
	.value	3567
	.zero	2
	.long	64911
	.value	3782
	.zero	2
	.long	68711
	.value	3783
	.zero	2
	.long	68719
	.value	3788
	.zero	2
	.long	68839
	.value	3789
	.zero	2
	.long	68847
	.value	4004
	.zero	2
	.long	72647
	.value	4005
	.zero	2
	.long	72655
	.value	4010
	.zero	2
	.long	72775
	.value	4011
	.zero	2
	.long	72783
	.value	4226
	.zero	2
	.long	76583
	.value	4227
	.zero	2
	.long	76591
	.value	4232
	.zero	2
	.long	76711
	.value	4233
	.zero	2
	.long	76719
	.value	4448
	.zero	2
	.long	80519
	.value	4449
	.zero	2
	.long	80527
	.value	4454
	.zero	2
	.long	80647
	.value	4455
	.zero	2
	.long	80655
	.value	4670
	.zero	2
	.long	84455
	.value	4671
	.zero	2
	.long	84463
	.value	4676
	.zero	2
	.long	84583
	.value	4677
	.zero	2
	.long	84591
	.value	4892
	.zero	2
	.long	88391
	.value	4893
	.zero	2
	.long	88399
	.value	4898
	.zero	2
	.long	88519
	.value	4899
	.zero	2
	.long	88527
	.value	5114
	.zero	2
	.long	92327
	.value	5115
	.zero	2
	.long	92335
	.value	5120
	.zero	2
	.long	92455
	.value	5121
	.zero	2
	.long	92463
	.value	5336
	.zero	2
	.long	96263
	.value	5337
	.zero	2
	.long	96271
	.value	5342
	.zero	2
	.long	96391
	.value	5343
	.zero	2
	.long	96399
	.value	5558
	.zero	2
	.long	100199
	.value	5559
	.zero	2
	.long	100207
	.value	5596
	.zero	2
	.long	101223
	.value	5597
	.zero	2
	.long	101231
	.value	5902
	.zero	2
	.long	107295
	.value	5903
	.zero	2
	.long	107303
	.value	6034
	.zero	2
	.long	110511
	.value	6035
	.zero	2
	.long	110519
	.value	6166
	.zero	2
	.long	113727
	.value	6167
	.zero	2
	.long	113735
	.value	6204
	.zero	2
	.long	114751
	.value	6205
	.zero	2
	.long	114759
	.value	6238
	.zero	2
	.long	115663
	.value	6239
	.zero	2
	.long	115671
	.value	6414
	.zero	2
	.long	119391
	.value	6415
	.zero	2
	.long	119399
	.value	6500
	.zero	2
	.long	123295
	.value	6501
	.zero	2
	.long	123303
	.value	6606
	.zero	2
	.long	126079
	.value	6607
	.zero	2
	.long	126087
	.value	7946
	.zero	2
	.long	413415
	.value	7947
	.zero	2
	.long	413423
	.value	7948
	.zero	2
	.long	413431
	.value	7949
	.zero	2
	.long	413439
	.value	7950
	.zero	2
	.long	413527
	.value	7951
	.zero	2
	.long	413535
	.value	7952
	.zero	2
	.long	413543
	.value	7953
	.zero	2
	.long	413551
	.value	7954
	.zero	2
	.long	413639
	.value	7955
	.zero	2
	.long	413647
	.value	7956
	.zero	2
	.long	413655
	.value	7957
	.zero	2
	.long	413663
	.value	7958
	.zero	2
	.long	413751
	.value	7959
	.zero	2
	.long	413759
	.value	7960
	.zero	2
	.long	413767
	.value	7961
	.zero	2
	.long	413775
	.value	7962
	.zero	2
	.long	413863
	.value	7963
	.zero	2
	.long	413871
	.value	7964
	.zero	2
	.long	413879
	.value	7965
	.zero	2
	.long	413887
	.value	7966
	.zero	2
	.long	413975
	.value	7967
	.zero	2
	.long	413983
	.value	7968
	.zero	2
	.long	413991
	.value	7969
	.zero	2
	.long	413999
	.value	7970
	.zero	2
	.long	414087
	.value	7971
	.zero	2
	.long	414095
	.value	7972
	.zero	2
	.long	414103
	.value	7973
	.zero	2
	.long	414111
	.value	7974
	.zero	2
	.long	414199
	.value	7975
	.zero	2
	.long	414207
	.value	7976
	.zero	2
	.long	414215
	.value	7977
	.zero	2
	.long	414223
	.value	7978
	.zero	2
	.long	414311
	.value	7979
	.zero	2
	.long	414319
	.value	7980
	.zero	2
	.long	414327
	.value	7981
	.zero	2
	.long	414335
	.ident	"GCC: (Debian 12.2.0-14+deb12u1) 12.2.0"
	.section	.note.GNU-stack,"",@progbits
