	.file	"unpad_iowrap.c"
	.text
	.p2align 4
	.type	rf_level_bytes, @function
rf_level_bytes:
	pushq	%r13
	movl	%esi, %esi
	movq	%rdi, %r10
	pushq	%r12
	leaq	(%rdi,%rsi,4), %r8
	movq	%rdi, %rsi
	xorl	%edi, %edi
	pushq	%rbp
	movl	%ecx, %ebp
	pushq	%rbx
	movl	%edx, %ebx
	subq	$912, %rsp
	leaq	-120(%rsp), %r9
.L5:
	movl	(%rsi), %edx
	xorl	%r11d, %r11d
	testl	%edi, %edi
	je	.L2
	movl	%edi, %r11d
	leaq	(%r9,%r11,4), %rcx
.L21:
	movq	%r9, %rax
	jmp	.L4
	.p2align 4
	.p2align 4,,10
	.p2align 3
.L41:
	addq	$4, %rax
	cmpq	%rcx, %rax
	je	.L2
.L4:
	cmpl	%edx, (%rax)
	jne	.L41
	addq	$4, %rsi
	cmpq	%r8, %rsi
	je	.L20
	movl	(%rsi), %edx
	jmp	.L21
.L2:
	addq	$4, %rsi
	movl	%edx, -120(%rsp,%r11,4)
	cmpq	%r8, %rsi
	je	.L42
	addl	$1, %edi
	jmp	.L5
.L42:
	leal	1(%rdi), %r11d
.L20:
	imulq	%rbp, %r11
	xorl	%ecx, %ecx
	leaq	-120(%rsp), %rdi
	xorl	%r9d, %r9d
	.p2align 4
	.p2align 3
.L6:
	movq	%r10, %r12
	xorl	%ebp, %ebp
.L10:
	movl	(%r12), %edx
	xorl	%r13d, %r13d
	shrl	%cl, %edx
	testl	%ebp, %ebp
	je	.L7
	movl	%ebp, %r13d
	leaq	(%rdi,%r13,4), %rsi
.L19:
	movq	%rdi, %rax
	jmp	.L9
	.p2align 4
	.p2align 4,,10
	.p2align 3
.L43:
	addq	$4, %rax
	cmpq	%rsi, %rax
	je	.L7
.L9:
	cmpl	%edx, (%rax)
	jne	.L43
	addq	$4, %r12
	cmpq	%r8, %r12
	je	.L18
	movl	(%r12), %edx
	shrl	%cl, %edx
	jmp	.L19
	.p2align 4,,10
	.p2align 3
.L7:
	addq	$4, %r12
	movl	%edx, -120(%rsp,%r13,4)
	addl	$1, %ebp
	cmpq	%r8, %r12
	jne	.L10
.L18:
	movq	%r10, %r12
.L14:
	movl	(%r12), %edx
	xorl	%r13d, %r13d
	shrl	%cl, %edx
	xorl	$1, %edx
	testl	%ebp, %ebp
	je	.L11
	movl	%ebp, %r13d
	leaq	(%rdi,%r13,4), %rsi
.L17:
	movq	%rdi, %rax
	jmp	.L13
	.p2align 4
	.p2align 4,,10
	.p2align 3
.L44:
	addq	$4, %rax
	cmpq	%rsi, %rax
	je	.L11
.L13:
	cmpl	%edx, (%rax)
	jne	.L44
	addq	$4, %r12
	cmpq	%r8, %r12
	je	.L16
	movl	(%r12), %edx
	shrl	%cl, %edx
	xorl	$1, %edx
	jmp	.L17
	.p2align 4,,10
	.p2align 3
.L11:
	addq	$4, %r12
	movl	%edx, -120(%rsp,%r13,4)
	addq	$1, %r9
	cmpq	%r8, %r12
	je	.L16
	addl	$1, %ebp
	jmp	.L14
	.p2align 4,,10
	.p2align 3
.L16:
	addl	$1, %ecx
	cmpl	%ecx, %ebx
	jne	.L6
	movq	%r9, %rax
	addq	$912, %rsp
	salq	$6, %rax
	popq	%rbx
	popq	%rbp
	subq	%r9, %rax
	popq	%r12
	popq	%r13
	addq	$1, %rax
	shrq	%rax
	addq	%r11, %rax
	ret
	.size	rf_level_bytes, .-rf_level_bytes
	.p2align 4
	.type	rf_lock, @function
rf_lock:
	pushq	%r12
	pushq	%rbp
	movl	$1, %ebp
	pushq	%rbx
	xorl	%ebx, %ebx
	.p2align 4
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
	xorl	%edi, %edi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$24, %eax
	movq	%rdi, %rsi
	movq	%rdi, %rdx
#APP
# 240 "unpad_iowrap.c" 1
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
	cmpb	$0, (%rdi)
	je	.L53
	pushq	%r13
	pushq	%r12
	movq	%rsi, %r12
	pushq	%rbp
	movq	%rdi, %rbp
	leaq	1(%rdi), %rdi
	pushq	%rbx
	subq	$24, %rsp
	call	strlen
	movq	%rax, %r13
	leaq	1(%rax), %rbx
	cmpb	$0, (%r12)
	je	.L55
	leaq	1(%r12), %rdi
	call	strlen
	xorl	%ecx, %ecx
	leaq	1(%rax), %rdx
	cmpq	%rdx, %rbx
	jb	.L52
	movq	%r13, %rbx
	movq	%r12, %rsi
	movl	%ecx, 4(%rsp)
	subq	%rax, %rbx
	movq	%rax, 8(%rsp)
	leaq	0(%rbp,%rbx), %rdi
	call	memcmp
	xorl	%ecx, %ecx
	testl	%eax, %eax
	jne	.L52
	movl	$1, %ecx
	cmpq	%r13, 8(%rsp)
	je	.L52
.L55:
	xorl	%ecx, %ecx
	cmpb	$47, -1(%rbp,%rbx)
	sete	%cl
.L52:
	addq	$24, %rsp
	movl	%ecx, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L53:
	xorl	%ecx, %ecx
	cmpb	$0, (%rsi)
	sete	%cl
	movl	%ecx, %eax
	ret
	.size	rf_named, .-rf_named
	.p2align 4
	.type	rf_stream_end.constprop.0, @function
rf_stream_end.constprop.0:
	pushq	%r15
	movq	%rdi, %r9
	xorl	%eax, %eax
	pushq	%r14
	pushq	%r13
	movl	$rf_coded_runs, %r13d
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rsi, -16(%rsp)
	movq	%rdx, -8(%rsp)
.L71:
	movzbl	2(%r13), %r12d
	movl	$1, %edx
	movzbl	0(%r13), %ebp
	movl	$0, %ebx
	movl	%r12d, %ecx
	salq	%cl, %rdx
	testb	%r12b, %r12b
	leaq	-1(%rdx), %rdx
	cmove	%rbx, %rdx
	testb	%bpl, %bpl
	je	.L66
	movq	%rax, %rcx
	shrq	$6, %rcx
	andl	$1023, %ecx
	leaq	16(,%rcx,8), %rdi
	cmpq	%rdi, -16(%rsp)
	jb	.L75
	movzbl	1(%r13), %r11d
	movl	$1, %ebx
	movzbl	3(%r13), %r14d
	xorl	%esi, %esi
	movl	%r11d, %ecx
	movq	%r11, %r15
	salq	%cl, %rbx
	subq	$1, %rbx
	jmp	.L70
	.p2align 4,,10
	.p2align 3
.L90:
	addl	$1, %esi
	cmpl	%ebp, %esi
	je	.L66
	movq	%rax, %rcx
	shrq	$6, %rcx
	leaq	16(,%rcx,8), %rdi
.L70:
	movq	-16(%r9,%rdi), %r10
	movl	%eax, %ecx
	shrq	%cl, %r10
	andl	$63, %ecx
	je	.L68
	movq	-8(%r9,%rdi), %rdi
	negl	%ecx
	salq	%cl, %rdi
	orq	%rdi, %r10
.L68:
	movq	%r10, %rcx
	movq	%r11, %rdi
	notq	%rcx
	testq	%rbx, %rcx
	jne	.L69
	movl	%r15d, %ecx
	leaq	(%r11,%r12), %rdi
	shrq	%cl, %r10
	leaq	(%rdi,%r14), %rcx
	notq	%r10
	testq	%rdx, %r10
	cmove	%rcx, %rdi
.L69:
	addq	%rdi, %rax
	cmpq	$3168, %rax
	jbe	.L90
.L75:
	xorl	%esi, %esi
.L64:
	popq	%rbx
	movl	%esi, %eax
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L66:
	addq	$4, %r13
	cmpq	$rf_coded_runs+520, %r13
	jne	.L71
	movl	%eax, %ecx
	movq	-8(%rsp), %rdx
	andl	$7, %ecx
	je	.L72
	movq	%rax, %rdi
	xorl	%esi, %esi
	shrq	$3, %rdi
	cmpq	-16(%rsp), %rdi
	jnb	.L64
	movzbl	(%r9,%rdi), %edi
	sarl	%cl, %edi
	testl	%edi, %edi
	jne	.L64
.L72:
	addq	$7, %rax
	movl	$1, %esi
	shrq	$3, %rax
	addq	$55112, %rax
	movq	%rax, (%rdx)
	jmp	.L64
	.size	rf_stream_end.constprop.0, .-rf_stream_end.constprop.0
	.p2align 4
	.type	rf_proof_write, @function
rf_proof_write:
	cmpq	$150923, %rdx
	jbe	.L156
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rsi, %rbx
	subq	$760, %rsp
	cmpq	$146132, (%rsi)
	jne	.L93
	movslq	%edi, %r13
	movq	%rdx, %rbp
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%esi, %esi
	movl	$1, %edx
	movl	$8, %eax
	movq	%r13, %rdi
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rsi
	testq	%rax, %rax
	jne	.L93
	movl	$8, %eax
	movl	$2, %edx
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L160
	leaq	40(%rsp), %rdx
	leaq	55120(%rbx), %rdi
	movl	$91020, %esi
	movq	%rbp, (%rsp)
	movq	$0, 40(%rsp)
	call	rf_stream_end.constprop.0
	testl	%eax, %eax
	je	.L93
	movq	40(%rsp), %r8
	cmpq	$55508, %r8
	ja	.L93
	cmpq	$3217, 146140(%rbx)
	jne	.L93
	movq	%r13, 8(%rsp)
	movl	$1, %r10d
	xorl	%r15d, %r15d
	xorl	%edi, %edi
	leaq	-146140(%rbp), %r12
	movq	%r8, 16(%rsp)
	xorl	%r11d, %r11d
	movl	$8, %esi
	movq	%rbx, 24(%rsp)
	leaq	146140(%rbx), %rbp
	jmp	.L98
	.p2align 4,,10
	.p2align 3
.L100:
	leaq	-2062(%r10), %rcx
	cmpq	$6, %rcx
	jbe	.L161
	leaq	-2769(%r10), %rcx
	cmpq	$4, %rcx
	jbe	.L162
	addq	$40, %rsi
	cmpq	$3217, %r10
	je	.L163
	.p2align 4
	.p2align 3
.L109:
	addq	$1, %r10
	cmpq	%rsi, %r12
	jb	.L93
.L98:
	movq	%r12, %rax
	subq	%rsi, %rax
	cmpq	$7, %rax
	jbe	.L93
	movq	0(%rbp,%rsi), %rcx
	cmpq	$1048576, %rcx
	ja	.L93
	subq	$8, %rax
	leaq	32(%rcx), %r8
	cmpq	%r8, %rax
	jb	.L93
	addq	%rcx, %rsi
	leaq	-825(%r10), %rcx
	leaq	8(%rbp,%rsi), %rax
	cmpq	$12, %rcx
	ja	.L100
	cmpl	$75, %edi
	je	.L106
	movl	$75, %r14d
	movl	$6, %ecx
	movq	(%rax), %r8
	movq	8(%rax), %r9
	subl	%edi, %r14d
	cmpl	%ecx, %r14d
	cmova	%ecx, %r14d
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	.p2align 6
	.p2align 4
	.p2align 3
.L102:
	movq	%r9, %rdx
	leal	(%rbx,%rdi), %r13d
	movq	%r8, %rax
	shrdq	%cl, %rdx, %rax
	shrq	%cl, %rdx
	testb	$64, %cl
	je	.L170
	movq	%rdx, %rax
.L170:
	andl	$1048575, %eax
	addl	$1, %ebx
	addl	$20, %ecx
	movl	%eax, 432(%rsp,%r13,4)
	cmpl	%r14d, %ebx
	jb	.L102
	addl	%r14d, %edi
.L106:
	addq	$40, %rsi
	jmp	.L109
.L163:
	movq	%r12, %rax
	movq	8(%rsp), %r13
	movq	16(%rsp), %r8
	subq	%rsi, %rax
	movq	24(%rsp), %rbx
	cmpq	$4776, %rax
	jne	.L93
	cmpl	$75, %edi
	jne	.L93
	cmpl	$46, %r11d
	jne	.L93
	cmpl	$29, %r15d
	jne	.L93
	movl	$192, %ecx
	movl	$15, %edx
	movl	$75, %esi
	movq	%r8, 8(%rsp)
	leaq	432(%rsp), %rdi
	call	rf_level_bytes
	movl	$256, %ecx
	movl	$14, %edx
	movl	$46, %esi
	leaq	208(%rsp), %rdi
	movq	%rax, %r14
	call	rf_level_bytes
	leaq	48(%rsp), %rdi
	movl	$240, %ecx
	movl	$14, %edx
	movl	$29, %esi
	addq	%rax, %r14
	call	rf_level_bytes
	addq	%rax, %r14
	cmpq	$90624, %r14
	ja	.L93
	movq	8(%rsp), %r8
	leaq	(%r8,%r14), %rdx
	leaq	-76424(%rdx), %rax
	cmpq	$69708, %rax
	ja	.L93
	cmpq	$55508, %r8
	je	.L111
	movq	%r8, %rax
	jmp	.L112
	.p2align 5
	.p2align 4,,10
	.p2align 3
.L164:
	addq	$1, %rax
	cmpq	$55508, %rax
	je	.L111
.L112:
	cmpb	$0, 8(%rbx,%rax)
	je	.L164
.L93:
	movq	$-4096, %rax
.L91:
	addq	$760, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L161:
	cmpl	$46, %r11d
	je	.L106
	movl	$46, %r14d
	movl	$7, %ecx
	movq	(%rax), %r8
	movq	8(%rax), %r9
	subl	%r11d, %r14d
	cmpl	%ecx, %r14d
	cmova	%ecx, %r14d
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	.p2align 6
	.p2align 4
	.p2align 3
.L105:
	movq	%r9, %rdx
	leal	(%rbx,%r11), %r13d
	movq	%r8, %rax
	shrdq	%cl, %rdx, %rax
	shrq	%cl, %rdx
	testb	$64, %cl
	je	.L169
	movq	%rdx, %rax
.L169:
	andl	$262143, %eax
	addl	$1, %ebx
	addl	$18, %ecx
	movl	%eax, 208(%rsp,%r13,4)
	cmpl	%r14d, %ebx
	jb	.L105
	addl	%r14d, %r11d
	jmp	.L106
	.p2align 4,,10
	.p2align 3
.L162:
	cmpl	$29, %r15d
	je	.L106
	movl	$29, %r14d
	movl	$7, %ecx
	movq	(%rax), %r8
	movq	8(%rax), %r9
	subl	%r15d, %r14d
	cmpl	%ecx, %r14d
	cmova	%ecx, %r14d
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	.p2align 6
	.p2align 4
	.p2align 3
.L108:
	movq	%r9, %rdx
	leal	(%rbx,%r15), %r13d
	movq	%r8, %rax
	shrdq	%cl, %rdx, %rax
	shrq	%cl, %rdx
	testb	$64, %cl
	je	.L168
	movq	%rdx, %rax
.L168:
	andl	$131071, %eax
	addl	$1, %ebx
	addl	$17, %ecx
	movl	%eax, 48(%rsp,%r13,4)
	cmpl	%r14d, %ebx
	jb	.L108
	addl	%r14d, %r15d
	jmp	.L106
	.p2align 4,,10
	.p2align 3
.L111:
	leaq	55508(%r14), %rax
	cmpq	$90624, %r14
	jne	.L114
	jmp	.L113
	.p2align 5
	.p2align 4,,10
	.p2align 3
.L165:
	addq	$1, %rax
	cmpq	$146132, %rax
	je	.L113
.L114:
	cmpb	$0, 8(%rbx,%rax)
	je	.L165
	jmp	.L93
	.p2align 4,,10
	.p2align 3
.L113:
	leaq	208(%rsp), %rax
	movq	%r8, 456(%rsp)
	leaq	432(%rsp), %rsi
	movq	%r13, %rdi
	movq	%rax, 432(%rsp)
	leaq	8(%rbx), %rax
	addq	$55516, %rbx
	movq	$8, 440(%rsp)
	movq	%rax, 448(%rsp)
	movq	%r14, 472(%rsp)
	movq	%r12, 488(%rsp)
	movq	%rdx, 208(%rsp)
	movl	$4, %edx
	movq	%rbx, 464(%rsp)
	movl	$4, %ebx
	movq	%rbp, 480(%rsp)
	movl	$20, %ebp
	.p2align 4
	.p2align 3
.L122:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L115
	.p2align 4
	.p2align 3
.L123:
	testq	%rax, %rax
	js	.L91
	je	.L166
	.p2align 5
	.p2align 4
	.p2align 3
.L117:
	movq	8(%rsi), %rdx
	cmpq	%rdx, %rax
	jb	.L167
	subq	%rdx, %rax
	addq	$16, %rsi
	subl	$1, %ebx
	jne	.L117
	movq	(%rsp), %rax
	jmp	.L91
	.p2align 4,,10
	.p2align 3
.L167:
	testq	%rax, %rax
	je	.L159
	addq	%rax, (%rsi)
	subq	%rax, 8(%rsi)
.L159:
	movl	%ebx, %edx
.L115:
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbp, %rax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	jne	.L123
	jmp	.L122
.L166:
	movq	$-5, %rax
	jmp	.L91
.L160:
	movl	$8, %eax
	movq	%rsi, %rdx
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L93
.L156:
	movq	$-4096, %rax
	ret
	.size	rf_proof_write, .-rf_proof_write
	.p2align 4
	.type	rf_prev_open, @function
rf_prev_open:
	pushq	%r12
	movslq	%edi, %rdi
	movl	$8, %edx
	xorl	%r10d, %r10d
	pushq	%rbp
	movq	%rdi, %rbp
	pushq	%rbx
	movl	$17, %ebx
	subq	$448, %rsp
	leaq	24(%rsp), %rsi
.L175:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, %rax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	jne	.L176
	jmp	.L172
	.p2align 4,,10
	.p2align 3
.L202:
	addq	%rax, %rsi
	addq	%rax, %r10
.L172:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, %rax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L175
.L176:
	testq	%rax, %rax
	jle	.L171
	subq	%rax, %rdx
	jne	.L202
	movq	24(%rsp), %r12
	leaq	-76424(%r12), %rax
	cmpq	$69707, %rax
	jbe	.L203
.L171:
	addq	$448, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L203:
	leaq	32(%rsp), %rsi
	movl	$412, %edx
	movl	$55120, %r10d
	movl	$17, %ebx
.L179:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, %rax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	jne	.L180
	jmp	.L177
	.p2align 4,,10
	.p2align 3
.L204:
	addq	%rax, %rsi
	addq	%rax, %r10
.L177:
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, %rax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L179
.L180:
	testq	%rax, %rax
	jle	.L171
	subq	%rax, %rdx
	jne	.L204
	leaq	16(%rsp), %rdx
	movl	$412, %esi
	leaq	32(%rsp), %rdi
	movq	$0, 16(%rsp)
	call	rf_stream_end.constprop.0
	testl	%eax, %eax
	je	.L171
	movq	16(%rsp), %rbx
	cmpq	$55508, %rbx
	ja	.L171
	movq	%r12, %rcx
	subq	%rbx, %rcx
	cmpq	$90624, %rcx
	ja	.L171
	movq	%rcx, 8(%rsp)
	call	rf_lock
	movq	8(%rsp), %rcx
	movl	$rf_views, %edx
	xorl	%eax, %eax
.L183:
	movl	(%rdx), %esi
	testl	%esi, %esi
	js	.L205
	addl	$1, %eax
	addq	$48, %rdx
	cmpl	$4, %eax
	jne	.L183
.L182:
	movl	$0, rf_lk(%rip)
	jmp	.L171
.L205:
	cltq
	movq	%r12, %xmm0
	movq	%rbx, %xmm1
	movl	$146132, %edx
	leaq	(%rax,%rax,2), %rax
	punpcklqdq	%xmm1, %xmm0
	subq	%r12, %rdx
	salq	$4, %rax
	movq	%rdx, %xmm2
	movups	%xmm0, rf_views+8(%rax)
	movq	%rcx, %xmm0
	movq	$0, rf_views+40(%rax)
	punpcklqdq	%xmm2, %xmm0
	movups	%xmm0, rf_views+24(%rax)
	movl	%ebp, rf_views(%rax)
	jmp	.L182
	.size	rf_prev_open, .-rf_prev_open
	.p2align 4
	.type	rf_drop, @function
rf_drop:
	testl	%edi, %edi
	js	.L217
	pushq	%rbx
	movl	$rf_views, %ebx
	subq	$8, %rsp
.L210:
	movl	(%rbx), %eax
	cmpl	%eax, %edi
	je	.L209
	addq	$48, %rbx
	cmpq	$rf_views+192, %rbx
	jne	.L210
	addq	$8, %rsp
	popq	%rbx
	ret
	.p2align 4,,10
	.p2align 3
.L209:
	movl	%edi, 4(%rsp)
	call	rf_lock
	movl	4(%rsp), %edi
	cmpl	%edi, (%rbx)
	je	.L220
.L213:
	movl	$0, rf_lk(%rip)
	addq	$8, %rsp
	popq	%rbx
	ret
	.p2align 4,,10
	.p2align 3
.L220:
	movl	$-1, (%rbx)
	jmp	.L213
	.p2align 4,,10
	.p2align 3
.L217:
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
	pushq	%r12
	movq	%rdi, %r12
	movq	%rdx, %r10
	xorl	%r8d, %r8d
	pushq	%rbp
	movslq	%esi, %rdx
	xorl	%r9d, %r9d
	movl	$257, %eax
	pushq	%rbx
	movq	$-100, %rdi
	movl	%esi, %ebx
	movq	%r12, %rsi
	subq	$16, %rsp
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jns	.L235
	cmpq	$-4096, %rax
	ja	.L227
	movl	%eax, %ebp
.L221:
	addq	$16, %rsp
	movl	%ebp, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L235:
	movl	%eax, %ebp
	movl	%eax, %edi
	movq	%rax, 8(%rsp)
	andl	$3, %ebx
	call	rf_drop
	movl	$-1, %edx
	movl	%ebp, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
	movq	8(%rsp), %r8
	testl	%ebx, %ebx
	jne	.L223
	movl	$.LC0, %esi
	movq	%r12, %rdi
	call	rf_named
	testl	%eax, %eax
	je	.L221
	movl	%ebp, %edi
	call	rf_prev_open
	jmp	.L221
	.p2align 4,,10
	.p2align 3
.L223:
	cmpl	$3, %ebx
	je	.L221
	movl	$.LC1, %esi
	movq	%r12, %rdi
	movq	%r8, 8(%rsp)
	call	rf_named
	movq	8(%rsp), %r8
	testl	%eax, %eax
	je	.L221
	xchgl	rf_proof_fd(%rip), %r8d
	jmp	.L221
.L227:
	movq	%rax, 8(%rsp)
	movl	$-1, %ebp
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L221
	.size	rf_open, .-rf_open
	.p2align 4
	.globl	open
	.type	open, @function
open:
	subq	$88, %rsp
	movq	%rdx, 48(%rsp)
	testb	$64, %sil
	jne	.L237
	movl	%esi, %eax
	xorl	%edx, %edx
	notl	%eax
	testl	$4259840, %eax
	je	.L237
	call	rf_open
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L237:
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
	jne	.L244
	movl	%esi, %eax
	xorl	%edx, %edx
	notl	%eax
	testl	$4259840, %eax
	je	.L244
	call	rf_open
	addq	$88, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L244:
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
	movl	%edi, %r15d
	pushq	%r14
	pushq	%r13
	pushq	%r12
	movq	%rsi, %r12
	pushq	%rbp
	movq	%rdx, %rbp
	pushq	%rbx
	subq	$56, %rsp
	testl	%edi, %edi
	js	.L254
	movl	$rf_views, %r14d
	movl	$rf_views+192, %edx
.L253:
	movl	(%r14), %eax
	cmpl	%eax, %r15d
	je	.L252
	addq	$48, %r14
	cmpq	%r14, %rdx
	jne	.L253
.L254:
	movslq	%r15d, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%eax, %eax
	movq	%r12, %rsi
	movq	%rbp, %rdx
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rcx
	cmpq	$-4096, %rax
	ja	.L328
.L250:
	addq	$56, %rsp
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
.L252:
	call	rf_lock
	cmpl	%r15d, (%r14)
	je	.L329
	movl	$0, rf_lk(%rip)
	jmp	.L254
	.p2align 4,,10
	.p2align 3
.L329:
	testq	%rbp, %rbp
	je	.L255
	movq	16(%r14), %rax
	movl	%r15d, 28(%rsp)
	xorl	%r13d, %r13d
	movq	$146132, 40(%rsp)
	addq	$8, %rax
	movq	%rax, (%rsp)
	movq	24(%r14), %rax
	addq	$55516, %rax
	movq	%rax, 8(%rsp)
	jmp	.L276
	.p2align 4,,10
	.p2align 3
.L256:
	movq	(%rsp), %rax
	cmpq	%rax, %r10
	jb	.L330
	movl	$55516, %eax
	cmpq	$55515, %r10
	jbe	.L321
	cmpq	8(%rsp), %r10
	jb	.L331
	cmpq	$146139, %r10
	ja	.L273
	movl	$146140, %eax
.L321:
	subq	%r10, %rax
	movq	%r15, %rdi
	cmpq	%rdx, %rax
	cmovbe	%rax, %rdx
	xorl	%esi, %esi
	movq	%rdx, 16(%rsp)
	call	memset
	movq	16(%rsp), %rdx
	movq	40(%r14), %rax
	addq	%rdx, %r13
	addq	%rdx, %rax
.L263:
	movq	%rax, 40(%r14)
	cmpq	%rbp, %r13
	jnb	.L317
.L276:
	movq	40(%r14), %r10
	movq	%rbp, %rdx
	leaq	(%r12,%r13), %r15
	subq	%r13, %rdx
	cmpq	$7, %r10
	ja	.L256
	movl	$8, %eax
	subq	%r10, %rax
	cmpq	%rdx, %rax
	cmova	%rdx, %rax
	leaq	40(%rsp,%r10), %rdx
	cmpl	$8, %eax
	jnb	.L257
	testb	$4, %al
	jne	.L332
	testl	%eax, %eax
	je	.L258
	movzbl	(%rdx), %esi
	movb	%sil, (%r15)
	testb	$2, %al
	jne	.L312
.L319:
	movq	40(%r14), %r10
.L258:
	addq	%rax, %r13
	addq	%r10, %rax
	jmp	.L263
	.p2align 4,,10
	.p2align 3
.L330:
	subq	%r10, %rax
	movq	%r15, %rsi
	cmpq	%rdx, %rax
	cmovbe	%rax, %rdx
	.p2align 4
	.p2align 3
.L265:
	movslq	(%r14), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$17, %eax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L265
.L326:
	testq	%rax, %rax
	js	.L333
	je	.L317
	addq	%rax, %r13
	addq	40(%r14), %rax
	jmp	.L263
	.p2align 4,,10
	.p2align 3
.L257:
	movq	(%rdx), %rsi
	movq	%r15, %r11
	movq	%rsi, (%r15)
	movl	%eax, %esi
	movq	-8(%rdx,%rsi), %rdi
	movq	%rdi, -8(%r15,%rsi)
	leaq	8(%r15), %rsi
	andq	$-8, %rsi
	subq	%rsi, %r11
	subq	%r11, %rdx
	addl	%eax, %r11d
	andl	$-8, %r11d
	cmpl	$8, %r11d
	jb	.L319
	andl	$-8, %r11d
	xorl	%edi, %edi
.L261:
	movl	%edi, %ecx
	addl	$8, %edi
	movq	(%rdx,%rcx), %r8
	movq	%r8, (%rsi,%rcx)
	cmpl	%r11d, %edi
	jb	.L261
	jmp	.L319
	.p2align 4,,10
	.p2align 3
.L273:
	subq	32(%r14), %r10
	movq	%r15, %rsi
	.p2align 4
	.p2align 3
.L274:
	movslq	(%r14), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$17, %eax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L274
	jmp	.L326
	.p2align 4,,10
	.p2align 3
.L331:
	movq	16(%r14), %rax
	movq	%r15, %rsi
	addq	%r10, %rax
	leaq	-55508(%rax), %rcx
	movq	8(%rsp), %rax
	subq	%r10, %rax
	movq	%rcx, %r10
	cmpq	%rdx, %rax
	cmovbe	%rax, %rdx
	.p2align 4
	.p2align 3
.L271:
	movslq	(%r14), %rdi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$17, %eax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L271
	jmp	.L326
	.p2align 4,,10
	.p2align 3
.L317:
	movl	28(%rsp), %r15d
	movq	%r13, %rcx
.L267:
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rcx
	je	.L254
	jbe	.L250
	movq	%rcx, (%rsp)
	call	__errno_location
	movq	(%rsp), %rcx
	negl	%ecx
	movl	%ecx, (%rax)
.L279:
	movq	$-1, %rcx
	jmp	.L250
	.p2align 4,,10
	.p2align 3
.L332:
	movl	(%rdx), %esi
	movl	%esi, (%r15)
	movl	%eax, %esi
	movl	-4(%rdx,%rsi), %edx
	movl	%edx, -4(%r15,%rsi)
	movq	40(%r14), %r10
	jmp	.L258
.L333:
	testq	%r13, %r13
	movq	%r13, %rcx
	movl	28(%rsp), %r15d
	cmove	%rax, %rcx
	jmp	.L267
.L312:
	movl	%eax, %esi
	movzwl	-2(%rdx,%rsi), %edx
	movw	%dx, -2(%r15,%rsi)
	movq	40(%r14), %r10
	jmp	.L258
.L328:
	movq	%rax, (%rsp)
	call	__errno_location
	movq	(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L279
.L255:
	xorl	%ecx, %ecx
	movl	$0, rf_lk(%rip)
	jmp	.L250
	.size	read, .-read
	.p2align 4
	.globl	lseek64
	.type	lseek64, @function
lseek64:
	pushq	%r13
	movl	%edx, %r13d
	pushq	%r12
	movq	%rsi, %r12
	pushq	%rbp
	movl	%edi, %ebp
	pushq	%rbx
	subq	$168, %rsp
	testl	%edi, %edi
	js	.L338
	movl	$rf_views, %ebx
	movl	$rf_views+192, %ecx
.L337:
	movl	(%rbx), %eax
	cmpl	%eax, %ebp
	je	.L336
	addq	$48, %rbx
	cmpq	%rbx, %rcx
	jne	.L337
.L338:
	movslq	%r13d, %rdx
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$8, %eax
	movq	%r12, %rsi
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4096, %rax
	ja	.L363
.L334:
	addq	$168, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.p2align 4,,10
	.p2align 3
.L336:
	call	rf_lock
	cmpl	%ebp, (%rbx)
	je	.L364
	movl	$0, rf_lk(%rip)
	jmp	.L338
	.p2align 4,,10
	.p2align 3
.L364:
	testl	%r13d, %r13d
	jne	.L339
	testq	%r12, %r12
	js	.L341
	movq	%r12, 40(%rbx)
	movq	%r12, %rax
	movl	$0, rf_lk(%rip)
	jmp	.L334
	.p2align 4,,10
	.p2align 3
.L339:
	cmpl	$1, %r13d
	je	.L365
	cmpl	$2, %r13d
	je	.L366
.L341:
	movl	$22, %ebx
	movl	$0, rf_lk(%rip)
.L346:
	call	__errno_location
	movl	%ebx, (%rax)
.L351:
	movq	$-1, %rax
	jmp	.L334
.L366:
	leaq	16(%rsp), %rsi
	movslq	%ebp, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$5, %eax
	xorl	%edx, %edx
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L341
	movq	32(%rbx), %rax
	addq	64(%rsp), %rax
.L343:
	testq	%rax, %rax
	js	.L341
	testq	%r12, %r12
	js	.L367
	movabsq	$9223372036854775807, %rdx
	subq	%rax, %rdx
	cmpq	%r12, %rdx
	jl	.L341
	addq	%r12, %rax
	movq	%rax, 40(%rbx)
	movl	$0, rf_lk(%rip)
	jmp	.L334
	.p2align 4,,10
	.p2align 3
.L365:
	movq	40(%rbx), %rax
	jmp	.L343
.L367:
	movq	%rax, %rdx
	negq	%rdx
	cmpq	%r12, %rdx
	jg	.L341
	addq	%r12, %rax
	movq	%rax, 40(%rbx)
	movl	$0, rf_lk(%rip)
	cmpq	$-4096, %rax
	je	.L338
	jbe	.L334
	movl	%eax, %ebx
	negl	%ebx
	jmp	.L346
	.p2align 4,,10
	.p2align 3
.L363:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L351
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
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	testq	%rax, %rax
	jne	.L370
	movq	%rdx, %rbp
	andl	$4096, %ebp
	je	.L376
	movq	%rdi, %rbx
	testq	%rsi, %rsi
	je	.L387
	cmpb	$0, (%rsi)
	jne	.L376
.L387:
	testl	%ebx, %ebx
	js	.L376
	movl	$rf_views, %ebp
	movl	$rf_views+192, %edx
.L378:
	movl	0(%rbp), %eax
	cmpl	%eax, %ebx
	je	.L377
	addq	$48, %rbp
	cmpq	%rbp, %rdx
	jne	.L378
.L376:
	xorl	%eax, %eax
.L369:
	addq	$24, %rsp
	popq	%rbx
	popq	%rbp
	ret
	.p2align 4,,10
	.p2align 3
.L370:
	cmpq	$-4096, %rax
	jbe	.L369
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r9
	negl	%r9d
	movl	%r9d, (%rax)
	movl	$-1, %eax
	jmp	.L369
	.p2align 4,,10
	.p2align 3
.L377:
	movq	%r8, 8(%rsp)
	call	rf_lock
	cmpl	%ebx, 0(%rbp)
	movq	8(%rsp), %r8
	je	.L388
	xorl	%eax, %eax
	movl	$0, rf_lk(%rip)
	jmp	.L369
	.p2align 4,,10
	.p2align 3
.L388:
	movq	32(%rbp), %rax
	movl	$0, rf_lk(%rip)
	testb	$2, 1(%r8)
	je	.L376
	addq	%rax, 40(%r8)
	xorl	%eax, %eax
	jmp	.L369
	.size	statx, .-statx
	.p2align 4
	.globl	write
	.type	write, @function
write:
	subq	$40, %rsp
	movl	%edi, %ecx
	testl	%edi, %edi
	jns	.L400
.L390:
	movslq	%ecx, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$1, %eax
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	movq	%rax, %rdi
	cmpq	$-4096, %rax
	ja	.L401
.L389:
	movq	%rdi, %rax
	addq	$40, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L400:
	movl	rf_proof_fd(%rip), %edi
	cmpl	%ecx, %edi
	jne	.L390
	movl	$-1, %r8d
	movl	%edi, %eax
	lock cmpxchgl	%r8d, rf_proof_fd(%rip)
	jne	.L390
	movl	%ecx, 28(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%rsi, 8(%rsp)
	call	rf_proof_write
	movq	8(%rsp), %rsi
	movq	16(%rsp), %rdx
	cmpq	$-4096, %rax
	movl	28(%rsp), %ecx
	movq	%rax, %rdi
	je	.L390
	jbe	.L389
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %rdi
	negl	%edi
	movl	%edi, (%rax)
.L392:
	movq	$-1, %rdi
	jmp	.L389
.L401:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	jmp	.L392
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
	js	.L403
	movl	$-1, %edx
	movl	%ebx, %eax
	lock cmpxchgl	%edx, rf_proof_fd(%rip)
.L403:
	xorl	%esi, %esi
	movslq	%ebx, %rdi
	xorl	%r10d, %r10d
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movl	$3, %eax
	movq	%rsi, %rdx
#APP
# 240 "unpad_iowrap.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4096, %rax
	ja	.L407
.L402:
	addq	$16, %rsp
	popq	%rbx
	ret
.L407:
	movq	%rax, 8(%rsp)
	call	__errno_location
	movq	8(%rsp), %r8
	negl	%r8d
	movl	%r8d, (%rax)
	movl	$-1, %eax
	jmp	.L402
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
	.ident	"GCC: (Ubuntu 15.2.0-16ubuntu1) 15.2.0"
	.section	.note.GNU-stack,"",@progbits
