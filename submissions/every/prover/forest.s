	.file	"forest.c"
	.text
	.p2align 4
	.type	scan, @function
scan:
	pushq	%r15
	movq	%rdi, %r15
	pushq	%r14
	movq	%rsi, %r14
	pushq	%r13
	pushq	%r12
	xorl	%r12d, %r12d
	pushq	%rbp
	movq	%r8, %rbp
	pushq	%rbx
	movl	$64, %ebx
	subl	%r9d, %ebx
	subq	$32792, %rsp
	movq	%rcx, 8(%rsp)
	movq	%rdx, (%rsp)
	movq	%rcx, %rdx
.L5:
	leaq	(%r12,%rbp), %r13
	movq	(%rsp), %rsi
	leaq	16(%rsp), %r8
	movq	%r14, %rdi
	movl	$1024, %r9d
	movq	%r13, %rcx
	call	*32848(%rsp)
	leaq	32(%rsp), %rsi
	xorl	%edx, %edx
.L3:
	movq	(%rsi), %rax
	movl	%ebx, %ecx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.L27
.L2:
	movq	%rdx, %rbx
	addq	%r13, %rdx
	movq	$1, (%r15)
	salq	$5, %rbx
	movq	%rdx, 40(%r15)
	leaq	1024(%r12), %rdx
	movdqa	16(%rsp,%rbx), %xmm0
	movdqa	32(%rsp,%rbx), %xmm1
	movq	%rdx, 48(%r15)
	movups	%xmm0, 8(%r15)
	movups	%xmm1, 24(%r15)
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
	leal	1(%rdx), %edi
	movl	%edi, %edx
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.L2
	movq	64(%rsi), %r10
	addl	$1, %edx
	shrq	%cl, %r10
	testq	%r10, %r10
	je	.L2
	movq	96(%rsi), %rax
	leal	2(%rdi), %edx
	shrq	%cl, %rax
	testq	%rax, %rax
	je	.L2
	movq	128(%rsi), %r8
	leal	3(%rdi), %edx
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.L2
	movq	160(%rsi), %r10
	leal	4(%rdi), %edx
	shrq	%cl, %r10
	testq	%r10, %r10
	je	.L2
	movq	192(%rsi), %rax
	leal	5(%rdi), %edx
	shrq	%cl, %rax
	testq	%rax, %rax
	je	.L2
	movq	224(%rsi), %r8
	leal	6(%rdi), %edx
	shrq	%cl, %r8
	testq	%r8, %r8
	je	.L2
	leal	7(%rdi), %edx
	addq	$256, %rsi
	cmpl	$1017, %edi
	jne	.L3
	movq	8(%rsp), %rdx
	addq	$1024, %r12
	jmp	.L5
	.size	scan, .-scan
	.p2align 4
	.type	savings, @function
savings:
	pushq	%r15
	movq	%rdi, %rax
	movl	$11, %r8d
	pushq	%r14
	movl	$-1, %r14d
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movl	%ecx, %ebx
	leal	(%rbx,%rbx), %edi
	subl	%edi, %r8d
	subq	$1096, %rsp
	movdqu	(%rax), %xmm2
	movdqu	16(%rax), %xmm3
	movl	$128, %eax
	movq	%rdx, 24(%rsp)
	movq	.LC0(%rip), %rdx
	movq	%rsi, 16(%rsp)
	movl	%ebx, %esi
	movq	%rdx, 48(%rsp)
	xorl	%edx, %edx
	movl	$13, 56(%rsp)
	movl	48(%rsp,%rsi,4), %r9d
	movl	%ecx, 44(%rsp)
	movq	.LC1(%rip), %rcx
	divl	%r9d
	movl	$43, 72(%rsp)
	movq	%rcx, 64(%rsp)
	movl	64(%rsp,%rsi,4), %ebp
	movaps	%xmm2, 80(%rsp)
	movq	80(%rsp), %r12
	movq	88(%rsp), %r13
	movl	%r8d, 40(%rsp)
	movaps	%xmm3, 96(%rsp)
	movl	%r9d, %ecx
	sall	%cl, %r14d
	cmpl	$128, %r9d
	notl	%r14d
	setbe	39(%rsp)
	xorl	%r10d, %r10d
	movl	%r14d, %r8d
	movl	%r9d, %r14d
	movl	%eax, %r15d
	cmpl	%ebp, %r10d
	jnb	.L29
.L153:
	cmpb	$0, 39(%rsp)
	je	.L29
	movl	%r8d, %edi
	leal	-1(%r10), %r9d
	leal	1(%r10), %ebx
	andl	%r12d, %edi
	testl	%r10d, %r10d
	je	.L44
	movl	%r10d, %edx
	.p2align 4,,10
	.p2align 3
.L35:
	movl	%edx, %r11d
	movl	%r9d, %esi
	movl	%edx, %ecx
	leaq	144(%rsp,%r11,4), %rax
	subq	%r11, %rsi
	leal	-1(%rdx), %r11d
	andl	$7, %ecx
	je	.L143
	cmpl	$1, %ecx
	je	.L109
	cmpl	$2, %ecx
	je	.L110
	cmpl	$3, %ecx
	je	.L111
	cmpl	$4, %ecx
	je	.L112
	cmpl	$5, %ecx
	je	.L113
	cmpl	$6, %ecx
	je	.L114
	movl	%edx, %ecx
	movl	%r11d, %edx
	movl	(%rax,%rsi,4), %r11d
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L114:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L113:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L112:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L111:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L110:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L109:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
	testl	%edx, %edx
	je	.L30
.L143:
	movq	%r12, (%rsp)
	movq	%r13, 8(%rsp)
.L31:
	movl	(%rax,%rsi,4), %r12d
	movl	%edx, %ecx
	leal	-1(%rdx), %r13d
	cmpl	%r12d, %edi
	jnb	.L149
	movl	%r12d, (%rax)
	movl	-4(%rax,%rsi,4), %r11d
	movl	%r13d, %ecx
	leal	-2(%rdx), %r13d
	cmpl	%r11d, %edi
	jnb	.L149
	movl	%r11d, -4(%rax)
	movl	%r13d, %ecx
	movl	-8(%rax,%rsi,4), %r13d
	leal	-3(%rdx), %r12d
	cmpl	%r13d, %edi
	jnb	.L149
	movl	%r13d, -8(%rax)
	movl	-12(%rax,%rsi,4), %r11d
	movl	%r12d, %ecx
	leal	-4(%rdx), %r12d
	cmpl	%r11d, %edi
	jnb	.L149
	movl	%r11d, -12(%rax)
	movl	%r12d, %ecx
	movl	-16(%rax,%rsi,4), %r12d
	leal	-5(%rdx), %r13d
	cmpl	%r12d, %edi
	jnb	.L149
	movl	%r12d, -16(%rax)
	movl	-20(%rax,%rsi,4), %r11d
	movl	%r13d, %ecx
	leal	-6(%rdx), %r13d
	cmpl	%r11d, %edi
	jnb	.L149
	movl	%r11d, -20(%rax)
	movl	%r13d, %ecx
	movl	-24(%rax,%rsi,4), %r13d
	leal	-7(%rdx), %r12d
	cmpl	%r13d, %edi
	jnb	.L149
	movl	%r13d, -24(%rax)
	movl	-28(%rax,%rsi,4), %r11d
	movl	%r12d, %ecx
	subl	$8, %edx
	cmpl	%r11d, %edi
	jnb	.L149
	movl	%r11d, -28(%rax)
	subq	$32, %rax
	testl	%edx, %edx
	jne	.L31
	movq	(%rsp), %r12
	movq	8(%rsp), %r13
.L30:
	xorl	%ecx, %ecx
.L32:
	movl	%edi, 144(%rsp,%rcx,4)
	movl	%r14d, %ecx
	xorl	%edi, %edi
	movl	%r9d, %eax
	shrdq	%r13, %r12
	shrq	%cl, %r13
	testb	$64, %r14b
	cmovne	%r13, %r12
	cmovne	%rdi, %r13
	subl	%r10d, %eax
	addl	$2, %eax
	cmpl	%r15d, %eax
	setb	%sil
	cmpl	%ebp, %ebx
	setb	%dl
	addl	$1, %r9d
	testb	%dl, %sil
	je	.L34
	movl	%r8d, %edi
	movl	%ebx, %edx
	addl	$1, %ebx
	andl	%r12d, %edi
	jmp	.L35
	.p2align 4,,10
	.p2align 3
.L149:
	movq	(%rsp), %r12
	movq	8(%rsp), %r13
	jmp	.L32
	.p2align 4,,10
	.p2align 3
.L34:
	cmpl	%ebx, %ebp
	je	.L152
	movl	%r8d, (%rsp)
	movq	24(%rsp), %r10
	movl	$32, %ecx
	leaq	80(%rsp), %rdx
	movq	16(%rsp), %rsi
	leaq	112(%rsp), %rdi
	call	*%r10
	movdqa	112(%rsp), %xmm0
	movl	%ebx, %r10d
	movl	(%rsp), %r8d
	movdqa	128(%rsp), %xmm1
	movaps	%xmm0, 80(%rsp)
	movq	80(%rsp), %r12
	movq	88(%rsp), %r13
	movaps	%xmm1, 96(%rsp)
	cmpl	%ebp, %r10d
	jb	.L153
.L29:
	movl	40(%rsp), %r12d
	cmpl	%ebp, %r10d
	je	.L45
.L151:
	movq	16(%rsp), %rsi
	movq	24(%rsp), %r9
	movl	$32, %ecx
	leaq	80(%rsp), %rdx
	leaq	112(%rsp), %rdi
	call	*%r9
	movdqa	112(%rsp), %xmm4
	movdqa	128(%rsp), %xmm5
	movaps	%xmm4, 80(%rsp)
	movaps	%xmm5, 96(%rsp)
	jmp	.L151
.L152:
	movl	40(%rsp), %r12d
.L36:
	cmpl	$1, %ebx
	jbe	.L46
	leal	-2(%rbx), %ebx
	movl	%r12d, %r11d
	leaq	148(%rsp), %rcx
	movl	144(%rsp), %edx
	leaq	152(%rsp,%rbx,4), %rbp
	sall	$5, %r11d
	cmpl	$1, 44(%rsp)
	movl	$32, %r14d
	movq	%rbp, %r15
	sbbl	%r13d, %r13d
	xorl	%eax, %eax
	subq	%rcx, %r15
	andl	$-288, %r13d
	subq	$4, %r15
	leal	511(%r11,%r13), %esi
	shrq	$2, %r15
	addq	$1, %r15
	andl	$3, %r15d
	je	.L41
	cmpq	$1, %r15
	je	.L115
	cmpq	$2, %r15
	je	.L116
	movl	%edx, %r10d
	movl	(%rcx), %edx
	cmpl	%r10d, %edx
	je	.L154
	xorl	%edx, %r10d
	movl	%r14d, %edi
	bsrl	%r10d, %r8d
	xorl	$31, %r8d
	subl	%r8d, %edi
	cmpl	%r12d, %edi
	jb	.L155
.L55:
	addq	$4, %rcx
.L116:
	movl	%edx, %r9d
	movl	(%rcx), %edx
	cmpl	%r9d, %edx
	je	.L156
	xorl	%edx, %r9d
	movl	%r14d, %r11d
	bsrl	%r9d, %r13d
	xorl	$31, %r13d
	subl	%r13d, %r11d
	cmpl	%r12d, %r11d
	jb	.L157
.L59:
	addq	$4, %rcx
.L115:
	movl	%edx, %r15d
	movl	(%rcx), %edx
	cmpl	%r15d, %edx
	je	.L158
	xorl	%edx, %r15d
	movl	%r14d, %r8d
	bsrl	%r15d, %r10d
	xorl	$31, %r10d
	subl	%r10d, %r8d
	cmpl	%r12d, %r8d
	jb	.L159
.L63:
	addq	$4, %rcx
	cmpq	%rbp, %rcx
	jne	.L41
.L28:
	addq	$1096, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
.L167:
	xorl	%r13d, %edx
	movl	%r14d, %r9d
	bsrl	%edx, %edx
	xorl	$31, %edx
	subl	%edx, %r9d
	cmpl	%r12d, %r9d
	jb	.L160
.L40:
	movl	4(%rcx), %r15d
	leaq	4(%rcx), %rbx
	cmpl	%r13d, %r15d
	je	.L161
.L133:
	xorl	%r15d, %r13d
	movl	%r14d, %r10d
	bsrl	%r13d, %ecx
	xorl	$31, %ecx
	subl	%ecx, %r10d
	cmpl	%r12d, %r10d
	jb	.L162
.L67:
	movl	4(%rbx), %edi
	cmpl	%r15d, %edi
	je	.L163
.L138:
	xorl	%edi, %r15d
	movl	%r14d, %r9d
	bsrl	%r15d, %r13d
	xorl	$31, %r13d
	subl	%r13d, %r9d
	cmpl	%r12d, %r9d
	jb	.L164
.L70:
	movl	8(%rbx), %edx
	cmpl	%edi, %edx
	je	.L165
.L139:
	xorl	%edx, %edi
	movl	%r14d, %r11d
	bsrl	%edi, %r15d
	xorl	$31, %r15d
	subl	%r15d, %r11d
	cmpl	%r12d, %r11d
	jb	.L166
.L73:
	leaq	12(%rbx), %rcx
	cmpq	%rbp, %rcx
	je	.L28
.L41:
	movl	(%rcx), %r13d
	cmpl	%edx, %r13d
	jne	.L167
	movl	4(%rcx), %r15d
	addl	%esi, %eax
	leaq	4(%rcx), %rbx
	cmpl	%r13d, %r15d
	jne	.L133
.L161:
	movl	4(%rbx), %edi
	addl	%esi, %eax
	cmpl	%r15d, %edi
	jne	.L138
.L163:
	movl	8(%rbx), %edx
	addl	%esi, %eax
	cmpl	%edi, %edx
	jne	.L139
.L165:
	addl	%esi, %eax
	jmp	.L73
.L44:
	movl	$-1, %r9d
	movl	$1, %ebx
	jmp	.L30
.L158:
	addl	%esi, %eax
	jmp	.L63
.L166:
	movl	%r12d, %ecx
	subl	%r11d, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
	jmp	.L73
.L164:
	movl	%r12d, %edx
	subl	%r9d, %edx
	sall	$5, %edx
	leal	-1(%rax,%rdx), %eax
	jmp	.L70
.L162:
	movl	%r12d, %r8d
	subl	%r10d, %r8d
	sall	$5, %r8d
	leal	-1(%rax,%r8), %eax
	jmp	.L67
.L160:
	movl	%r12d, %r11d
	subl	%r9d, %r11d
	sall	$5, %r11d
	leal	-1(%rax,%r11), %eax
	jmp	.L40
.L154:
	movl	%esi, %eax
	jmp	.L55
.L156:
	addl	%esi, %eax
	jmp	.L59
.L46:
	xorl	%eax, %eax
	jmp	.L28
.L157:
	movl	%r12d, %ebx
	subl	%r11d, %ebx
	sall	$5, %ebx
	leal	-1(%rax,%rbx), %eax
	jmp	.L59
.L159:
	movl	%r12d, %edi
	subl	%r8d, %edi
	sall	$5, %edi
	leal	-1(%rax,%rdi), %eax
	jmp	.L63
.L155:
	movl	%r12d, %eax
	subl	%edi, %eax
	sall	$5, %eax
	subl	$1, %eax
	jmp	.L55
.L45:
	movl	%r10d, %ebx
	jmp	.L36
	.size	savings, .-savings
	.p2align 4
	.globl	rf_select
	.type	rf_select, @function
rf_select:
	pushq	%r15
	movq	%rcx, %r15
	pushq	%r14
	movq	%rdx, %r14
	pushq	%r13
	pushq	%r12
	movq	%rdi, %r12
	pushq	%rbp
	movq	%rsi, %rbp
	pushq	%rbx
	leal	-12(%r9), %ebx
	subq	$152, %rsp
	movq	24(%r8), %rax
	movq	40(%r8), %rdx
	movq	136(%r8), %rcx
	movl	%r9d, 4(%rsp)
	movq	%rax, 24(%rsp)
	movq	%rdx, 56(%rsp)
	movq	%rcx, 16(%rsp)
	cmpl	$2, %ebx
	ja	.L210
	movl	$14, %edi
	subl	%r9d, %edi
	movl	%edi, 48(%rsp)
	jne	.L170
	movl	$0, %fs:credit@tpoff
.L170:
	movl	48(%rsp), %eax
	movl	$128, %r9d
	movq	%r14, %rdx
	movq	%rbp, %rsi
	movq	.LC2(%rip), %r8
	movq	16(%rsp), %r11
	leaq	80(%rsp), %rdi
	movl	$10083, 72(%rsp)
	movl	%eax, %ecx
	movl	%eax, %r10d
	sall	%cl, %r9d
	movq	%r8, 64(%rsp)
	movq	%r15, %rcx
	xorl	%r8d, %r8d
	movl	%r9d, 52(%rsp)
	subl	$1, %r9d
	andl	$1, %r9d
	movq	%r10, 40(%rsp)
	movl	%r9d, 8(%rsp)
	movl	4(%rsp), %r9d
	call	*%r11
	cmpq	$0, 80(%rsp)
	je	.L211
.L181:
	movq	24(%rsp), %rdx
	movl	48(%rsp), %ecx
	movq	%rbp, %rsi
	leaq	88(%rsp), %rdi
	movq	128(%rsp), %r13
	call	savings
	movdqa	80(%rsp), %xmm6
	movdqa	96(%rsp), %xmm7
	movdqa	112(%rsp), %xmm0
	movq	128(%rsp), %rdx
	movups	%xmm6, (%r12)
	movq	40(%rsp), %rbx
	movq	%rdx, 48(%r12)
	movups	%xmm7, 16(%r12)
	movups	%xmm0, 32(%r12)
	movl	%fs:credit@tpoff, %r9d
	addl	%eax, %r9d
	cmpl	64(%rsp,%rbx,4), %r9d
	jnb	.L176
	movq	120(%rsp), %rsi
	movl	52(%rsp), %edi
	movl	$1, %ebx
	movl	%eax, 32(%rsp)
	leaq	1(%rsi), %r8
	cmpl	%edi, %ebx
	jnb	.L202
	movl	8(%rsp), %r9d
	testl	%r9d, %r9d
	jne	.L212
.L207:
	movq	%r14, 8(%rsp)
	movl	32(%rsp), %r14d
	jmp	.L175
	.p2align 4,,10
	.p2align 3
.L171:
	movl	48(%rsp), %ecx
	movq	24(%rsp), %rdx
	movq	%rbp, %rsi
	leaq	88(%rsp), %rdi
	addq	128(%rsp), %r13
	call	savings
	testl	%ebx, %ebx
	je	.L177
	cmpl	%eax, %r14d
	jb	.L177
.L172:
	movq	120(%rsp), %rdx
	movl	4(%rsp), %r9d
	addl	$1, %ebx
	movq	%r15, %rcx
	movq	16(%rsp), %r10
	movq	%rbp, %rsi
	leaq	80(%rsp), %rdi
	leaq	1(%rdx), %r8
	movq	8(%rsp), %rdx
	movq	%r8, 32(%rsp)
	call	*%r10
	cmpq	$0, 80(%rsp)
	movq	32(%rsp), %r8
	je	.L213
.L190:
	movl	48(%rsp), %ecx
	movq	24(%rsp), %rdx
	movq	%rbp, %rsi
	leaq	88(%rsp), %rdi
	addq	128(%rsp), %r13
	call	savings
	testl	%ebx, %ebx
	je	.L191
	cmpl	%eax, %r14d
	jb	.L191
.L192:
	movq	120(%rsp), %rcx
	movl	52(%rsp), %r11d
	addl	$1, %ebx
	leaq	1(%rcx), %r8
	cmpl	%r11d, %ebx
	jnb	.L214
.L175:
	movq	%r8, 32(%rsp)
	movl	4(%rsp), %r9d
	movq	%r15, %rcx
	movq	%rbp, %rsi
	movq	8(%rsp), %rdx
	movq	16(%rsp), %rax
	leaq	80(%rsp), %rdi
	call	*%rax
	cmpq	$0, 80(%rsp)
	movq	32(%rsp), %r8
	jne	.L171
	subq	$8, %rsp
	movq	%r15, %rcx
	movq	%rbp, %rsi
	pushq	64(%rsp)
	movl	20(%rsp), %r9d
	movq	24(%rsp), %rdx
	leaq	96(%rsp), %rdi
	call	scan
	popq	%r10
	popq	%r11
	jmp	.L171
	.p2align 4,,10
	.p2align 3
.L177:
	movdqa	80(%rsp), %xmm4
	movdqa	96(%rsp), %xmm5
	movdqa	112(%rsp), %xmm8
	movq	128(%rsp), %r14
	movups	%xmm4, (%r12)
	movq	40(%rsp), %rsi
	movq	%r14, 48(%r12)
	movups	%xmm5, 16(%r12)
	movups	%xmm8, 32(%r12)
	movl	%fs:credit@tpoff, %r9d
	addl	%eax, %r9d
	cmpl	64(%rsp,%rsi,4), %r9d
	jnb	.L176
	movl	%eax, %r14d
	jmp	.L172
	.p2align 4,,10
	.p2align 3
.L191:
	movdqa	80(%rsp), %xmm9
	movdqa	96(%rsp), %xmm10
	movdqa	112(%rsp), %xmm11
	movq	128(%rsp), %rdi
	movups	%xmm9, (%r12)
	movq	40(%rsp), %r8
	movq	%rdi, 48(%r12)
	movups	%xmm10, 16(%r12)
	movups	%xmm11, 32(%r12)
	movl	%fs:credit@tpoff, %r9d
	addl	%eax, %r9d
	cmpl	64(%rsp,%r8,4), %r9d
	jnb	.L176
	movl	%eax, %r14d
	jmp	.L192
	.p2align 4,,10
	.p2align 3
.L213:
	subq	$8, %rsp
	movq	%r15, %rcx
	movq	%rbp, %rsi
	pushq	64(%rsp)
	movl	20(%rsp), %r9d
	movq	24(%rsp), %rdx
	leaq	96(%rsp), %rdi
	call	scan
	popq	%rax
	popq	%rdx
	jmp	.L190
	.p2align 4,,10
	.p2align 3
.L214:
	movl	%r14d, 32(%rsp)
.L202:
	movl	32(%rsp), %r9d
	addl	%fs:credit@tpoff, %r9d
.L176:
	movl	%r9d, %fs:credit@tpoff
	movq	%r13, 48(%r12)
	addq	$152, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L212:
	movq	%r8, 8(%rsp)
	movl	4(%rsp), %r9d
	movq	%r15, %rcx
	movq	%r14, %rdx
	movq	16(%rsp), %rax
	movq	%rbp, %rsi
	leaq	80(%rsp), %rdi
	call	*%rax
	cmpq	$0, 80(%rsp)
	movq	8(%rsp), %r8
	je	.L215
.L185:
	movl	48(%rsp), %ecx
	movq	24(%rsp), %rdx
	movq	%rbp, %rsi
	leaq	88(%rsp), %rdi
	addq	128(%rsp), %r13
	call	savings
	testl	%ebx, %ebx
	je	.L186
	cmpl	%eax, 32(%rsp)
	jb	.L186
.L187:
	movq	120(%rsp), %r10
	movl	52(%rsp), %r11d
	addl	$1, %ebx
	leaq	1(%r10), %r8
	cmpl	%r11d, %ebx
	jb	.L207
	jmp	.L202
	.p2align 4,,10
	.p2align 3
.L211:
	subq	$8, %rsp
	xorl	%r8d, %r8d
	movq	%r15, %rcx
	movq	%r14, %rdx
	pushq	64(%rsp)
	movl	20(%rsp), %r9d
	movq	%rbp, %rsi
	leaq	96(%rsp), %rdi
	call	scan
	popq	%r8
	popq	%r9
	jmp	.L181
	.p2align 4,,10
	.p2align 3
.L210:
	movq	16(%rsp), %rax
	movq	%r15, %rcx
	movq	%r14, %rdx
	xorl	%r8d, %r8d
	addq	$152, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	jmp	*%rax
	.p2align 4,,10
	.p2align 3
.L215:
	subq	$8, %rsp
	movq	%r15, %rcx
	movq	%rbp, %rsi
	movq	%r14, %rdx
	pushq	64(%rsp)
	movl	20(%rsp), %r9d
	leaq	96(%rsp), %rdi
	call	scan
	popq	%rcx
	popq	%rsi
	jmp	.L185
	.p2align 4,,10
	.p2align 3
.L186:
	movdqa	80(%rsp), %xmm1
	movdqa	96(%rsp), %xmm2
	movdqa	112(%rsp), %xmm3
	movq	128(%rsp), %r8
	movups	%xmm1, (%r12)
	movq	40(%rsp), %rcx
	movq	%r8, 48(%r12)
	movups	%xmm2, 16(%r12)
	movups	%xmm3, 32(%r12)
	movl	%fs:credit@tpoff, %r9d
	addl	%eax, %r9d
	cmpl	64(%rsp,%rcx,4), %r9d
	jnb	.L176
	movl	%eax, 32(%rsp)
	jmp	.L187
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
	.ident	"GCC: (Debian 12.2.0-14+deb12u1) 12.2.0"
	.section	.note.GNU-stack,"",@progbits
