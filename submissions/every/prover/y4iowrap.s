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
	movl	$414343, %edx
	movl	$1, %r14d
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
	ja	.L28
	testl	%r11d, %r11d
	je	.L7
	subq	$8, %rdx
	leaq	32(%rbp), %rcx
	cmpq	%rcx, %rdx
	jb	.L28
.L7:
	cmpq	$948, %r12
	je	.L42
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
	jb	.L28
	leal	8(%rcx), %edx
	cmpq	%rdx, %r8
	jb	.L28
	addl	$1, %eax
	addq	$8, %rsi
	cmpl	$150, %eax
	je	.L10
.L9:
	movl	4(%rsi), %edx
	movq	%rdx, %rcx
	cmpq	%r9, %rdx
	jb	.L11
	addq	$1, %r12
	leaq	40(%rbp,%rdi), %rdi
	cmpq	%r12, %r13
	je	.L15
.L14:
	cmpq	%rdi, %r10
	jb	.L28
	movq	%r10, %rdx
	subq	%rdi, %rdx
	cmpq	$7, %rdx
	ja	.L5
	.p2align 4,,10
	.p2align 3
.L28:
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
.L10:
	addq	$1, %r12
	leaq	40(%rbp,%rdi), %rdi
	cmpq	%r12, %r13
	je	.L15
	cmpq	$948, %r12
	seta	%dl
	testb	%r14b, %dl
	je	.L14
	cmpl	$150, %eax
	jne	.L14
	movl	$1, %ecx
	jmp	.L1
	.p2align 4,,10
	.p2align 3
.L42:
	leaq	0(%rbp,%rdi), %r8
	cmpq	$129231, %r8
	je	.L8
	xorl	%ecx, %ecx
	jmp	.L1
.L15:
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
.L44:
	movl	%ebp, %eax
	xchgl	rf_lk(%rip), %eax
	testl	%eax, %eax
	je	.L49
	addl	$1, %ebx
	testb	$63, %bl
	je	.L45
	rep nop
	jmp	.L44
	.p2align 4,,10
	.p2align 3
.L45:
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
	jmp	.L44
	.p2align 4,,10
	.p2align 3
.L49:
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
	je	.L51
	movq	%rdi, %rbx
	leaq	1(%rdi), %rdi
	call	strlen
	cmpb	$0, 0(%rbp)
	movq	%rax, %r12
	leaq	1(%rax), %r14
	je	.L53
	leaq	1(%rbp), %rdi
	xorl	%r15d, %r15d
	call	strlen
	leaq	1(%rax), %rdx
	movq	%rax, %r13
	cmpq	%rdx, %r14
	jb	.L50
	movq	%r12, %r14
	movq	%rbp, %rsi
	subq	%rax, %r14
	leaq	(%rbx,%r14), %rdi
	call	memcmp
	testl	%eax, %eax
	jne	.L50
	movl	$1, %r15d
	cmpq	%r12, %r13
	je	.L50
.L53:
	xorl	%r15d, %r15d
	cmpb	$47, -1(%rbx,%r14)
	sete	%r15b
.L50:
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
.L51:
	xorl	%r15d, %r15d
	cmpb	$0, (%rsi)
	sete	%r15b
	jmp	.L50
	.size	rf_named, .-rf_named
	.p2align 4
	.type	rf_y_expand, @function
rf_y_expand:
	pushq	%rbp
	movq	%rdi, %rbp
	pushq	%rbx
	movl	$rf_mv, %ebx
	subq	$8, %rsp
	movq	$150056, (%rdi)
	.p2align 4,,10
	.p2align 3
.L60:
	movl	4(%rbx), %esi
	movl	(%rbx), %edi
	addq	$12, %rbx
	movl	-4(%rbx), %edx
	addq	%rbp, %rsi
	addq	%rbp, %rdi
	call	memmove
	cmpq	$rf_mv+696, %rbx
	jne	.L60
	movq	$0, 2032(%rbp)
	movl	$rf_der, %eax
	movl	$rf_der+1200, %esi
	.p2align 4,,10
	.p2align 3
.L61:
	movl	4(%rax), %edx
	addq	$8, %rax
	movq	150072(%rbp,%rdx), %rcx
	movzwl	-8(%rax), %edx
	movq	%rcx, 8(%rbp,%rdx,8)
	cmpq	%rax, %rsi
	jne	.L61
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.size	rf_y_expand, .-rf_y_expand
	.p2align 4
	.type	rf_y_check.constprop.0, @function
rf_y_check.constprop.0:
	cmpq	$148880, (%rdi)
	movl	$1, %eax
	jne	.L73
	pushq	%rbx
	xorl	%edx, %edx
	movq	%rdi, %rbx
	movl	$414351, %esi
	leaq	148888(%rdi), %rdi
	call	rf_trace_ok
	testl	%eax, %eax
	je	.L70
	movq	62656(%rbx), %rax
	movq	62664(%rbx), %rdx
	xorq	278127(%rbx), %rax
	xorq	278135(%rbx), %rdx
	orq	%rdx, %rax
	je	.L76
.L67:
	movl	$-4, %eax
	popq	%rbx
	ret
	.p2align 4,,10
	.p2align 3
.L73:
	ret
	.p2align 4,,10
	.p2align 3
.L76:
	movq	62672(%rbx), %rax
	movq	62680(%rbx), %rdx
	xorq	278143(%rbx), %rax
	xorq	278151(%rbx), %rdx
	orq	%rdx, %rax
	jne	.L67
	xorl	%eax, %eax
	popq	%rbx
	ret
.L70:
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
	je	.L78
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
.L78:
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
	js	.L92
	pushq	%rbp
	movl	%edi, %ebp
	pushq	%rbx
	movl	$rf_view, %ebx
.L86:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L85
	addq	$16, %rbx
	cmpq	$rf_view+64, %rbx
	jne	.L86
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L85:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L95
.L88:
	movl	$0, rf_lk(%rip)
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L95:
	movl	$-1, (%rbx)
	jmp	.L88
	.p2align 4,,10
	.p2align 3
.L92:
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
	je	.L136
.L97:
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
	jns	.L137
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L114
	movl	%ebx, %r13d
.L96:
	addq	$40, %rsp
	movl	%r13d, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L137:
	movl	%eax, %edi
	movl	%eax, %r13d
	andl	$3, %ebp
	call	rf_drop
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
	testl	%ebp, %ebp
	jne	.L104
	movl	$.LC1, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L96
	movslq	%ebx, %rdi
	leaq	24(%rsp), %rsi
	movl	$8, %edx
	xorl	%r10d, %r10d
	movl	$17, %ebp
	.p2align 4,,10
	.p2align 3
.L109:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L109
	testq	%rax, %rax
	jle	.L96
	addq	%rax, %rsi
	addq	%rax, %r10
	subq	%rax, %rdx
	jne	.L109
	cmpq	$148880, 24(%rsp)
	jne	.L96
	movq	%rdx, 8(%rsp)
	call	rf_lock
	movq	8(%rsp), %rdx
.L113:
	movq	%rdx, %rax
	salq	$4, %rax
	movl	rf_view(%rax), %eax
	testl	%eax, %eax
	js	.L138
	addq	$1, %rdx
	cmpq	$4, %rdx
	jne	.L113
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
	jmp	.L96
	.p2align 4,,10
	.p2align 3
.L136:
	movq	%rdx, 8(%rsp)
	call	rf_lock
	movl	rf_warm(%rip), %edx
	movq	8(%rsp), %r10
	testl	%edx, %edx
	jne	.L98
	movl	$rf_der+4, %eax
	.p2align 4,,10
	.p2align 3
.L99:
	addl	(%rax), %ebx
	addq	$8, %rax
	cmpq	$rf_der+1204, %rax
	jne	.L99
	movl	$rf_run+2, %eax
	.p2align 4,,10
	.p2align 3
.L100:
	movzwl	(%rax), %ecx
	addq	$4, %rax
	addl	%ecx, %ebx
	cmpq	$rf_run+234, %rax
	jne	.L100
	addl	$1, %ebx
	movl	$rf_mv+8, %eax
	movl	$rf_mv+704, %ecx
	.p2align 4,,10
	.p2align 3
.L101:
	addl	(%rax), %ebx
	addq	$12, %rax
	cmpq	%rax, %rcx
	jne	.L101
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L102:
	movb	$0, rf_img(%rax)
	addq	$8192, %rax
	movb	$0, rf_img-4096(%rax)
	cmpq	$565248, %rax
	jne	.L102
	movl	$1, rf_warm(%rip)
.L98:
	movl	$0, rf_lk(%rip)
	jmp	.L97
	.p2align 4,,10
	.p2align 3
.L104:
	cmpl	$3, %ebp
	je	.L96
	movl	$.LC3, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L96
	xchgl	rf_proof_fd(%rip), %ebx
	jmp	.L96
.L114:
	call	__errno_location
	negl	%ebx
	movl	$-1, %r13d
	movl	%ebx, (%rax)
	jmp	.L96
.L138:
	movslq	%edx, %rax
	salq	$4, %rax
	movl	$0, rf_view+4(%rax)
	movq	$0, rf_view+8(%rax)
	movl	%ebx, rf_view(%rax)
	movl	$0, rf_lk(%rip)
	jmp	.L96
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
	jbe	.L174
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rsi, %rbx
	subq	$1008, %rsp
	cmpq	$150056, (%rsi)
	jne	.L140
	movq	%rdx, %rbp
	cmpq	$150071, %rdx
	jbe	.L161
	movl	%edi, %r12d
	leaq	-150064(%rdx), %rsi
	movl	$1, %edx
	leaq	150064(%rbx), %rdi
	call	rf_trace_ok
	testl	%eax, %eax
	je	.L161
	movl	$rf_der, %eax
	movl	$rf_der+1200, %esi
	jmp	.L143
	.p2align 4,,10
	.p2align 3
.L179:
	addq	$8, %rax
	cmpq	%rax, %rsi
	je	.L178
.L143:
	movl	4(%rax), %edx
	movzwl	(%rax), %ecx
	movq	150072(%rbx,%rdx), %rdi
	cmpq	%rdi, 8(%rbx,%rcx,8)
	je	.L179
	movl	$-3, %eax
.L142:
	addl	$6, %eax
	xorl	%edx, %edx
	movq	CSWTCH.68(,%rax,8), %rbx
	cmpb	$0, (%rbx)
	je	.L159
.L141:
	leaq	1(%rbx), %rdi
	call	strlen
	leaq	1(%rax), %rdx
.L159:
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
.L140:
	movq	$-4096, %rax
.L139:
	addq	$1008, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L178:
	leaq	2032(%rbx), %rax
	leaq	2040(%rbx), %rdx
.L144:
	cmpb	$0, (%rax)
	jne	.L163
	addq	$1, %rax
	cmpq	%rdx, %rax
	jne	.L144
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
	je	.L180
.L147:
	movl	$.LC4, %ebx
	jmp	.L141
.L180:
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
	jne	.L181
	movq	$148880, 8(%rsp)
	leaq	8(%rsp), %rax
	leaq	63864(%rbx), %rsi
	movq	$8, 24(%rsp)
	movq	%rax, 16(%rsp)
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L148:
	movzwl	rf_run+2(%rax), %edx
	movzwl	rf_run(%rax), %ecx
	salq	$3, %rdx
	leaq	8(%rbx,%rcx,8), %rcx
	movq	%rcx, 32(%rsp,%rax,4)
	movq	%rdx, 40(%rsp,%rax,4)
	addq	$4, %rax
	cmpq	$232, %rax
	jne	.L148
	leaq	279303(%rbx), %rax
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
.L157:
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
	je	.L157
	testq	%rax, %rax
	js	.L139
	jne	.L152
	jmp	.L182
	.p2align 4,,10
	.p2align 3
.L154:
	subq	%rdx, %rax
	addq	$16, %rsi
	subl	$1, %ebx
	je	.L153
.L152:
	movq	8(%rsi), %rdx
	cmpq	%rdx, %rax
	jnb	.L154
	testq	%rax, %rax
	je	.L177
	addq	%rax, (%rsi)
	subq	%rax, 8(%rsi)
.L177:
	movl	%ebx, %edx
	jmp	.L157
	.p2align 4,,10
	.p2align 3
.L153:
	addq	$1008, %rsp
	movq	%rbp, %rax
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
.L182:
	movq	$-5, %rax
	jmp	.L139
.L163:
	movl	$-6, %eax
	jmp	.L142
.L161:
	movl	$.LC5, %ebx
	jmp	.L141
.L174:
	movq	$-4096, %rax
	ret
.L181:
	movq	%r12, %rax
	movq	%rsi, %rdx
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L147
	.size	rf_proof_write, .-rf_proof_write
	.p2align 4
	.globl	open
	.type	open, @function
open:
	subq	$88, %rsp
	movq	%rdx, 48(%rsp)
	testb	$64, %sil
	jne	.L184
	movl	%esi, %eax
	xorl	%edx, %edx
	notl	%eax
	testl	$4259840, %eax
	je	.L184
	call	rf_open
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L184:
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
	jne	.L191
	movl	%esi, %eax
	xorl	%edx, %edx
	notl	%eax
	testl	$4259840, %eax
	je	.L191
	call	rf_open
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L191:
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
	js	.L202
	movl	$rf_view, %ebx
	movl	$rf_view+64, %edx
.L200:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L199
	addq	$16, %rbx
	cmpq	%rbx, %rdx
	jne	.L200
.L202:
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
	jnb	.L245
.L197:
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
.L199:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L201
	movl	$0, rf_lk(%rip)
	jmp	.L202
	.p2align 4,,10
	.p2align 3
.L201:
	movq	8(%rbx), %r10
	cmpq	$150063, %r10
	ja	.L222
	movl	4(%rbx), %eax
	testq	%r10, %r10
	sete	%cl
	testl	%eax, %eax
	sete	%dl
	testb	%dl, %cl
	je	.L204
	cmpq	$564414, %r12
	ja	.L246
.L204:
	movq	%rbx, %r14
	subq	$rf_view, %r14
	sarq	$4, %r14
	imulq	$564415, %r14, %r14
	addq	$rf_img, %r14
	testl	%eax, %eax
	jne	.L211
	leaq	1176(%r14), %rax
	movslq	(%rbx), %rdi
	movl	$563239, %edx
	xorl	%r10d, %r10d
	movq	%rax, 8(%rsp)
	movq	%rax, %rsi
	movl	$17, %r15d
	.p2align 4,,10
	.p2align 3
.L215:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%r15, %rax
#APP
# 58 "iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L215
	testq	%rax, %rax
	jle	.L213
	addq	%rax, %rsi
	addq	%rax, %r10
	subq	%rax, %rdx
	jne	.L215
	movq	8(%rsp), %rdi
	call	rf_y_check.constprop.0
	testl	%eax, %eax
	jne	.L213
	movq	%r14, %rdi
	call	rf_y_expand
	movl	$1, 4(%rbx)
.L211:
	movq	8(%rbx), %rax
	movl	$150064, %r8d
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
	jnb	.L207
	movq	%r12, %rdx
	movl	(%rbx), %eax
	leaq	0(%r13,%r15), %rsi
	subq	%r15, %rdx
	jmp	.L203
	.p2align 4,,10
	.p2align 3
.L222:
	movl	%ebp, %eax
	movq	%r13, %rsi
	movq	%r12, %rdx
	xorl	%r15d, %r15d
.L203:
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
	jne	.L217
	movl	$17, %r14d
	.p2align 4,,10
	.p2align 3
.L218:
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
	je	.L218
	movq	%rax, %rcx
.L217:
	testq	%rcx, %rcx
	js	.L247
	addq	%rcx, 8(%rbx)
	addq	%r15, %rcx
.L207:
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rcx
	je	.L202
	cmpq	$-4095, %rcx
	jb	.L197
	movq	%rcx, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %rcx
	negl	%ecx
	movl	%ecx, (%rax)
.L220:
	movq	$-1, %rcx
	jmp	.L197
	.p2align 4,,10
	.p2align 3
.L247:
	testq	%r15, %r15
	cmovne	%r15, %rcx
	jmp	.L207
.L213:
	movq	%rbx, %rdi
	call	rf_view_fail
	movq	%rax, %rcx
	jmp	.L207
.L246:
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
	jne	.L205
	movl	$17, %r14d
	.p2align 4,,10
	.p2align 3
.L206:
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
	je	.L206
	movq	%rax, %rcx
.L205:
	testq	%rcx, %rcx
	js	.L207
	cmpq	$563238, %rcx
	jg	.L208
	movl	4(%rbx), %eax
	jmp	.L204
.L245:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L220
.L208:
	movq	%rsi, %rdi
	movq	%rcx, 8(%rsp)
	call	rf_y_check.constprop.0
	movq	8(%rsp), %rcx
	testl	%eax, %eax
	jne	.L213
	movq	%r13, %rdi
	movq	%rcx, 8(%rsp)
	call	rf_y_expand
	movq	8(%rsp), %rcx
	addq	$1176, %rcx
	movq	%rcx, 8(%rbx)
	movl	$0, rf_lk(%rip)
	jmp	.L197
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
	js	.L253
	movl	$rf_view, %ebx
.L251:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L250
	addq	$16, %rbx
	cmpq	$rf_view+64, %rbx
	jne	.L251
.L253:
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
	jnb	.L274
.L248:
	addq	$168, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L250:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L252
	movl	$0, rf_lk(%rip)
	jmp	.L253
	.p2align 4,,10
	.p2align 3
.L252:
	testl	%r12d, %r12d
	jne	.L254
	testq	%r13, %r13
	js	.L256
.L255:
	movq	%r13, 8(%rbx)
	movq	%r13, %rax
	movl	$0, rf_lk(%rip)
	jmp	.L248
	.p2align 4,,10
	.p2align 3
.L254:
	cmpl	$1, %r12d
	je	.L257
	cmpl	$2, %r12d
	je	.L275
.L256:
	movl	$22, %ebx
	movl	$0, rf_lk(%rip)
.L262:
	call	__errno_location
	movl	%ebx, (%rax)
.L266:
	movq	$-1, %rax
	jmp	.L248
	.p2align 4,,10
	.p2align 3
.L275:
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
	jne	.L256
	movq	64(%rsp), %rax
	addq	$1176, %rax
.L260:
	testq	%rax, %rax
	js	.L256
	testq	%r13, %r13
	js	.L276
	movabsq	$9223372036854775807, %rdx
	subq	%rax, %rdx
	cmpq	%r13, %rdx
	jl	.L256
	addq	%rax, %r13
	jmp	.L255
.L257:
	movq	8(%rbx), %rax
	jmp	.L260
.L276:
	movq	%rax, %rdx
	negq	%rdx
	cmpq	%r13, %rdx
	jg	.L256
	addq	%r13, %rax
	movq	%rax, 8(%rbx)
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rax
	je	.L253
	cmpq	$-4095, %rax
	jb	.L248
	movl	%eax, %ebx
	negl	%ebx
	jmp	.L262
	.p2align 4,,10
	.p2align 3
.L274:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L266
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
	jne	.L279
	movq	%rdx, %rbp
	andl	$4096, %ebp
	je	.L284
	movq	%rdi, %rbx
	testq	%rsi, %rsi
	je	.L282
	cmpb	$0, (%rsi)
	jne	.L284
.L282:
	testl	%ebx, %ebx
	js	.L284
	movl	$rf_view, %eax
	movl	$rf_view+64, %ecx
.L286:
	movl	(%rax), %edx
	cmpl	%edx, %ebx
	je	.L285
	addq	$16, %rax
	cmpq	%rax, %rcx
	jne	.L286
.L284:
	xorl	%eax, %eax
	jmp	.L278
	.p2align 4,,10
	.p2align 3
.L279:
	movq	%rax, %r9
	leaq	4095(%rax), %rax
	cmpq	$4094, %rax
	jbe	.L288
	movl	%r9d, %eax
.L278:
	addq	$24, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L285:
	movq	40(%r8), %rax
	testl	$512, (%r8)
	je	.L284
	addq	$1176, %rax
	movq	%rax, 40(%r8)
	xorl	%eax, %eax
	jmp	.L278
.L288:
	movq	%r9, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r9
	negl	%r9d
	movl	%r9d, (%rax)
	movl	$-1, %eax
	jmp	.L278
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
	jns	.L308
.L298:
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
	jnb	.L309
.L297:
	addq	$24, %rsp
	movq	%rbp, %rax
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L308:
	movl	rf_proof_fd(%rip), %edi
	cmpl	%ebx, %edi
	jne	.L298
	movl	$-1, %ecx
	movl	%edi, %eax
	lock cmpxchgl	%ecx, rf_proof_fd(%rip)
	jne	.L298
	movq	%rdx, 8(%rsp)
	movq	%rsi, (%rsp)
	call	rf_proof_write
	movq	(%rsp), %rsi
	movq	8(%rsp), %rdx
	cmpq	$-4096, %rax
	movq	%rax, %rbp
	je	.L298
	cmpq	$-4095, %rax
	jb	.L297
	call	__errno_location
	negl	%ebp
	movl	%ebp, (%rax)
.L300:
	orq	$-1, %rbp
	jmp	.L297
	.p2align 4,,10
	.p2align 3
.L309:
	movq	%rax, (%rsp)
	call	__errno_location
	movq	(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L300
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
	js	.L311
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
.L311:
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
	jbe	.L312
	movl	%r8d, %eax
.L310:
	addq	$16, %rsp
	popq	%rbx
	ret
.L312:
	movq	%r8, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	movl	$-1, %eax
	jmp	.L310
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
	.type	CSWTCH.68, @object
	.size	CSWTCH.68, 48
CSWTCH.68:
	.quad	.LC6
	.quad	.LC4
	.quad	.LC4
	.quad	.LC7
	.quad	.LC8
	.quad	.LC5
	.data
	.align 4
	.type	rf_proof_fd, @object
	.size	rf_proof_fd, 4
rf_proof_fd:
	.long	-1
	.local	rf_warm
	.comm	rf_warm,4,4
	.local	rf_img
	.comm	rf_img,2257660,32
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
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
