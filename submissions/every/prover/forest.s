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
	movl	%ecx, %edi
	movl	$-1, %r15d
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	movl	$11, %ebp
	pushq	%rbx
	subq	$1112, %rsp
	movdqu	(%rax), %xmm2
	movq	.LC1(%rip), %rbx
	movq	%rdx, 56(%rsp)
	movq	.LC0(%rip), %rdx
	movq	%rbx, 80(%rsp)
	movdqu	16(%rax), %xmm3
	movl	$128, %eax
	movq	%rdx, 64(%rsp)
	xorl	%edx, %edx
	movl	$13, 72(%rsp)
	movl	64(%rsp,%rdi,4), %ebx
	movq	%rsi, 48(%rsp)
	movl	%ecx, %esi
	leal	(%rcx,%rcx), %ecx
	divl	%ebx
	movl	$43, 88(%rsp)
	movl	80(%rsp,%rdi,4), %r14d
	movl	%r8d, 36(%rsp)
	movl	%ebx, 28(%rsp)
	movaps	%xmm2, 96(%rsp)
	movaps	%xmm3, 112(%rsp)
	subl	%ecx, %ebp
	movl	%ebx, %ecx
	sall	%cl, %r15d
	movl	%ebp, 32(%rsp)
	sall	$5, %ebp
	cmpl	$1, %esi
	sbbl	%r10d, %r10d
	notl	%r15d
	andl	$-288, %r10d
	cmpl	$128, %ebx
	movl	%r15d, %r8d
	movl	$2, %ebx
	leal	511(%rbp,%r10), %r11d
	setbe	47(%rsp)
	xorl	%r10d, %r10d
	movl	%r11d, 40(%rsp)
	movl	%eax, %r15d
	.p2align 4,,10
	.p2align 3
.L42:
	cmpl	%r14d, %r10d
	movq	96(%rsp), %r12
	movq	104(%rsp), %r13
	setb	%sil
	andb	47(%rsp), %sil
	movb	%sil, 46(%rsp)
	je	.L55
	movl	%r8d, %edi
	leal	-1(%r10), %r9d
	leal	1(%r10), %ebp
	andl	%r12d, %edi
	testl	%r10d, %r10d
	je	.L56
	movl	%r10d, %edx
	.p2align 4,,10
	.p2align 3
.L34:
	movl	%edx, %ecx
	movl	%r9d, %esi
	leal	-1(%rdx), %r11d
	leaq	160(%rsp,%rcx,4), %rax
	subq	%rcx, %rsi
	movl	%edx, %ecx
	andl	$7, %ecx
	je	.L227
	cmpl	$1, %ecx
	je	.L167
	cmpl	$2, %ecx
	je	.L168
	cmpl	$3, %ecx
	je	.L169
	cmpl	$4, %ecx
	je	.L170
	cmpl	$5, %ecx
	je	.L171
	cmpl	$6, %ecx
	je	.L172
	movl	%edx, %ecx
	movl	%r11d, %edx
	movl	(%rax,%rsi,4), %r11d
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L172:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L171:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L170:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L169:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L168:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
.L167:
	movl	(%rax,%rsi,4), %r11d
	movl	%edx, %ecx
	subl	$1, %edx
	cmpl	%r11d, %edi
	jnb	.L32
	movl	%r11d, (%rax)
	subq	$4, %rax
	testl	%edx, %edx
	je	.L30
.L227:
	movq	%r12, (%rsp)
	movq	%r13, 8(%rsp)
.L31:
	movl	(%rax,%rsi,4), %r12d
	movl	%edx, %ecx
	leal	-1(%rdx), %r13d
	cmpl	%r12d, %edi
	jnb	.L233
	movl	%r12d, (%rax)
	movl	-4(%rax,%rsi,4), %r11d
	movl	%r13d, %ecx
	leal	-2(%rdx), %r13d
	cmpl	%r11d, %edi
	jnb	.L233
	movl	%r11d, -4(%rax)
	movl	%r13d, %ecx
	movl	-8(%rax,%rsi,4), %r13d
	leal	-3(%rdx), %r12d
	cmpl	%r13d, %edi
	jnb	.L233
	movl	%r13d, -8(%rax)
	movl	-12(%rax,%rsi,4), %r11d
	movl	%r12d, %ecx
	leal	-4(%rdx), %r12d
	cmpl	%r11d, %edi
	jnb	.L233
	movl	%r11d, -12(%rax)
	movl	%r12d, %ecx
	movl	-16(%rax,%rsi,4), %r12d
	leal	-5(%rdx), %r13d
	cmpl	%r12d, %edi
	jnb	.L233
	movl	%r12d, -16(%rax)
	movl	-20(%rax,%rsi,4), %r11d
	movl	%r13d, %ecx
	leal	-6(%rdx), %r13d
	cmpl	%r11d, %edi
	jnb	.L233
	movl	%r11d, -20(%rax)
	movl	%r13d, %ecx
	movl	-24(%rax,%rsi,4), %r13d
	leal	-7(%rdx), %r12d
	cmpl	%r13d, %edi
	jnb	.L233
	movl	%r13d, -24(%rax)
	movl	-28(%rax,%rsi,4), %r11d
	movl	%r12d, %ecx
	subl	$8, %edx
	cmpl	%r11d, %edi
	jnb	.L233
	movl	%r11d, -28(%rax)
	subq	$32, %rax
	testl	%edx, %edx
	jne	.L31
	movq	(%rsp), %r12
	movq	8(%rsp), %r13
.L30:
	xorl	%ecx, %ecx
.L32:
	movl	%edi, 160(%rsp,%rcx,4)
	movzbl	28(%rsp), %ecx
	xorl	%edi, %edi
	movl	%ebx, %eax
	shrdq	%r13, %r12
	shrq	%cl, %r13
	testb	$64, %cl
	cmovne	%r13, %r12
	cmovne	%rdi, %r13
	subl	%r10d, %eax
	addl	%r9d, %eax
	cmpl	%r15d, %eax
	setb	%sil
	cmpl	%r14d, %ebp
	setb	%dl
	addl	$1, %r9d
	testb	%dl, %sil
	je	.L29
	movl	%r8d, %edi
	movl	%ebp, %edx
	addl	$1, %ebp
	andl	%r12d, %edi
	jmp	.L34
	.p2align 4,,10
	.p2align 3
.L233:
	movq	(%rsp), %r12
	movq	8(%rsp), %r13
	jmp	.L32
.L55:
	movl	%r10d, %ebp
	.p2align 4,,10
	.p2align 3
.L29:
	cmpl	%ebp, %r14d
	je	.L35
	movl	36(%rsp), %r10d
	testl	%r10d, %r10d
	je	.L36
	movl	%r14d, %esi
	subl	%ebp, %esi
	cmpl	$30, %esi
	jbe	.L236
.L36:
	movl	%r8d, (%rsp)
	movq	48(%rsp), %rsi
	movl	$32, %ecx
	leaq	96(%rsp), %rdx
	movq	56(%rsp), %r8
	leaq	128(%rsp), %rdi
	call	*%r8
	cmpb	$0, 46(%rsp)
	movl	(%rsp), %r8d
	movdqa	128(%rsp), %xmm0
	movdqa	144(%rsp), %xmm1
	movaps	%xmm0, 96(%rsp)
	movaps	%xmm1, 112(%rsp)
	je	.L237
	movl	%ebp, %r10d
	jmp	.L42
.L56:
	movl	$1, %ebp
	movl	$-1, %r9d
	jmp	.L30
.L236:
	cmpl	$1, %ebp
	jbe	.L57
	leal	-2(%rbp), %r9d
	leaq	164(%rsp), %r11
	movl	160(%rsp), %edx
	xorl	%eax, %eax
	leaq	168(%rsp,%r9,4), %r10
	movq	%r10, %rcx
	subq	%r11, %rcx
	subq	$4, %rcx
	shrq	$2, %rcx
	addq	$1, %rcx
	andl	$3, %ecx
	je	.L226
	cmpq	$1, %rcx
	je	.L173
	cmpq	$2, %rcx
	je	.L174
	movl	%edx, %edi
	movl	164(%rsp), %edx
	cmpl	%edx, %edi
	je	.L238
	xorl	%edx, %edi
	movl	$32, %r9d
	bsrl	%edi, %ecx
	movl	32(%rsp), %edi
	xorl	$31, %ecx
	subl	%ecx, %r9d
	cmpl	%edi, %r9d
	jb	.L239
.L113:
	addq	$4, %r11
.L174:
	movl	%edx, %ecx
	movl	(%r11), %edx
	cmpl	%edx, %ecx
	je	.L240
	xorl	%edx, %ecx
	movl	32(%rsp), %r9d
	bsrl	%ecx, %edi
	movl	$32, %ecx
	xorl	$31, %edi
	subl	%edi, %ecx
	cmpl	%r9d, %ecx
	jb	.L241
.L117:
	addq	$4, %r11
.L173:
	movl	%edx, %edi
	movl	(%r11), %edx
	cmpl	%edx, %edi
	je	.L242
	xorl	%edx, %edi
	movl	$32, %r9d
	movl	32(%rsp), %ecx
	bsrl	%edi, %edi
	xorl	$31, %edi
	subl	%edi, %r9d
	cmpl	%ecx, %r9d
	jb	.L243
.L121:
	addq	$4, %r11
	cmpq	%r10, %r11
	je	.L37
.L226:
	movq	%r12, (%rsp)
	movl	32(%rsp), %r12d
	movq	%r13, 8(%rsp)
	movq	%r11, %r13
	movl	40(%rsp), %r11d
	jmp	.L40
.L251:
	xorl	%edi, %edx
	movl	$32, %r9d
	bsrl	%edx, %edx
	xorl	$31, %edx
	subl	%edx, %r9d
	cmpl	%r12d, %r9d
	jb	.L244
.L39:
	movl	4(%r13), %edx
	leaq	4(%r13), %r9
	cmpl	%edx, %edi
	je	.L245
.L202:
	xorl	%edx, %edi
	movl	$32, %r13d
	bsrl	%edi, %edi
	xorl	$31, %edi
	subl	%edi, %r13d
	cmpl	%r12d, %r13d
	jb	.L246
.L125:
	movl	4(%r9), %edi
	cmpl	%edi, %edx
	je	.L247
.L220:
	xorl	%edi, %edx
	movl	$32, %r13d
	bsrl	%edx, %edx
	xorl	$31, %edx
	subl	%edx, %r13d
	cmpl	%r12d, %r13d
	jb	.L248
.L128:
	movl	8(%r9), %edx
	cmpl	%edx, %edi
	je	.L249
.L221:
	xorl	%edx, %edi
	movl	$32, %r13d
	bsrl	%edi, %edi
	xorl	$31, %edi
	subl	%edi, %r13d
	cmpl	%r12d, %r13d
	jb	.L250
.L131:
	leaq	12(%r9), %r13
	cmpq	%r10, %r13
	je	.L37
.L40:
	movl	0(%r13), %edi
	cmpl	%edi, %edx
	jne	.L251
	movl	4(%r13), %edx
	addl	%r11d, %eax
	leaq	4(%r13), %r9
	cmpl	%edx, %edi
	jne	.L202
.L245:
	movl	4(%r9), %edi
	addl	%r11d, %eax
	cmpl	%edi, %edx
	jne	.L220
.L247:
	movl	8(%r9), %edx
	addl	%r11d, %eax
	cmpl	%edx, %edi
	jne	.L221
.L249:
	leaq	12(%r9), %r13
	addl	%r11d, %eax
	cmpq	%r10, %r13
	jne	.L40
.L37:
	movl	40(%rsp), %r10d
	imull	%r10d, %esi
	addl	%esi, %eax
	movl	36(%rsp), %esi
	cmpl	%esi, %eax
	jnb	.L36
.L41:
	xorl	%eax, %eax
.L28:
	addq	$1112, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
.L35:
	cmpl	$1, %r14d
	jbe	.L41
	leal	-2(%r14), %r12d
	movl	160(%rsp), %edx
	xorl	%eax, %eax
	movl	$32, %ebp
	leaq	168(%rsp,%r12,4), %r13
	leaq	164(%rsp), %rcx
	movq	%r13, %r9
	subq	%rcx, %r9
	subq	$4, %r9
	shrq	$2, %r9
	addq	$1, %r9
	andl	$3, %r9d
	je	.L225
	cmpq	$1, %r9
	je	.L177
	cmpq	$2, %r9
	je	.L178
	movl	%edx, %r11d
	movl	(%rcx), %edx
	cmpl	%r11d, %edx
	je	.L252
	xorl	%edx, %r11d
	movl	%ebp, %esi
	movl	32(%rsp), %r8d
	bsrl	%r11d, %edi
	xorl	$31, %edi
	subl	%edi, %esi
	cmpl	%r8d, %esi
	jnb	.L71
	movl	%r8d, %eax
	subl	%esi, %eax
	sall	$5, %eax
	subl	$1, %eax
.L71:
	addq	$4, %rcx
.L178:
	movl	%edx, %ebx
	movl	(%rcx), %edx
	cmpl	%ebx, %edx
	je	.L253
	xorl	%edx, %ebx
	movl	%ebp, %r10d
	movl	32(%rsp), %r12d
	bsrl	%ebx, %r15d
	xorl	$31, %r15d
	subl	%r15d, %r10d
	cmpl	%r12d, %r10d
	jnb	.L75
	subl	%r10d, %r12d
	movl	%r12d, %ebx
	sall	$5, %ebx
	leal	-1(%rax,%rbx), %eax
.L75:
	addq	$4, %rcx
.L177:
	movl	%edx, %r9d
	movl	(%rcx), %edx
	cmpl	%r9d, %edx
	je	.L254
	xorl	%edx, %r9d
	movl	%ebp, %esi
	movl	32(%rsp), %r8d
	bsrl	%r9d, %edi
	xorl	$31, %edi
	subl	%edi, %esi
	cmpl	%r8d, %esi
	jnb	.L79
	subl	%esi, %r8d
	movl	%r8d, %ebx
	sall	$5, %ebx
	leal	-1(%rax,%rbx), %eax
.L79:
	addq	$4, %rcx
	cmpq	%rcx, %r13
	je	.L28
.L225:
	movl	(%rcx), %r12d
	movl	32(%rsp), %r14d
	movl	40(%rsp), %r15d
	cmpl	%edx, %r12d
	je	.L51
.L258:
	xorl	%r12d, %edx
	movl	%ebp, %r10d
	bsrl	%edx, %edx
	xorl	$31, %edx
	subl	%edx, %r10d
	cmpl	%r14d, %r10d
	jnb	.L52
	movl	%r14d, %r9d
	subl	%r10d, %r9d
	sall	$5, %r9d
	leal	-1(%rax,%r9), %eax
.L52:
	movl	4(%rcx), %esi
	leaq	4(%rcx), %rdi
	cmpl	%r12d, %esi
	je	.L255
.L206:
	xorl	%esi, %r12d
	movl	%ebp, %r11d
	bsrl	%r12d, %ecx
	xorl	$31, %ecx
	subl	%ecx, %r11d
	cmpl	%r14d, %r11d
	jnb	.L83
	movl	%r14d, %r8d
	subl	%r11d, %r8d
	sall	$5, %r8d
	leal	-1(%rax,%r8), %eax
.L83:
	movl	4(%rdi), %ebx
	cmpl	%esi, %ebx
	je	.L256
.L210:
	xorl	%ebx, %esi
	movl	%ebp, %r10d
	bsrl	%esi, %r12d
	xorl	$31, %r12d
	subl	%r12d, %r10d
	cmpl	%r14d, %r10d
	jnb	.L86
	movl	%r14d, %edx
	subl	%r10d, %edx
	sall	$5, %edx
	leal	-1(%rax,%rdx), %eax
.L86:
	movl	8(%rdi), %edx
	cmpl	%ebx, %edx
	je	.L257
.L211:
	xorl	%edx, %ebx
	movl	%ebp, %esi
	bsrl	%ebx, %r9d
	xorl	$31, %r9d
	subl	%r9d, %esi
	cmpl	%r14d, %esi
	jnb	.L89
	movl	%r14d, %ecx
	subl	%esi, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
.L89:
	leaq	12(%rdi), %rcx
	cmpq	%rcx, %r13
	je	.L28
.L235:
	movl	(%rcx), %r12d
	cmpl	%edx, %r12d
	jne	.L258
.L51:
	movl	4(%rcx), %esi
	addl	%r15d, %eax
	leaq	4(%rcx), %rdi
	cmpl	%r12d, %esi
	jne	.L206
.L255:
	movl	4(%rdi), %ebx
	addl	%r15d, %eax
	cmpl	%esi, %ebx
	jne	.L210
.L256:
	movl	8(%rdi), %edx
	addl	%r15d, %eax
	cmpl	%ebx, %edx
	jne	.L211
.L257:
	leaq	12(%rdi), %rcx
	addl	%r15d, %eax
	cmpq	%rcx, %r13
	jne	.L235
	jmp	.L28
.L254:
	movl	40(%rsp), %r11d
	addq	$4, %rcx
	addl	%r11d, %eax
	cmpq	%rcx, %r13
	jne	.L225
	jmp	.L28
	.p2align 4,,10
	.p2align 3
.L242:
	movl	40(%rsp), %ecx
	addl	%ecx, %eax
	jmp	.L121
.L250:
	movl	%r12d, %ecx
	subl	%r13d, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
	jmp	.L131
.L248:
	movl	%r12d, %ecx
	subl	%r13d, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
	jmp	.L128
.L246:
	movl	%r12d, %ecx
	subl	%r13d, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
	jmp	.L125
.L244:
	movl	%r12d, %ecx
	subl	%r9d, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
	jmp	.L39
.L240:
	movl	40(%rsp), %r9d
	addl	%r9d, %eax
	jmp	.L117
.L57:
	xorl	%eax, %eax
	jmp	.L37
.L241:
	subl	%ecx, %r9d
	sall	$5, %r9d
	leal	-1(%rax,%r9), %eax
	jmp	.L117
.L238:
	movl	40(%rsp), %eax
	jmp	.L113
.L253:
	movl	40(%rsp), %r14d
	addq	$4, %rcx
	addl	%r14d, %eax
	jmp	.L177
.L252:
	movl	40(%rsp), %eax
	jmp	.L71
.L237:
	movl	40(%rsp), %r11d
	subl	%ebp, %r14d
	leal	-2(%rbp), %ebx
	movl	32(%rsp), %r15d
	leaq	168(%rsp,%rbx,4), %r12
	movl	%r14d, %r8d
	movl	$32, %ebx
	movl	%r11d, %r13d
	imull	%r14d, %r13d
	movl	%ebp, %r14d
	movl	%r11d, %ebp
	jmp	.L50
	.p2align 4,,10
	.p2align 3
.L43:
	movl	%r8d, (%rsp)
	movq	48(%rsp), %rsi
	movl	$32, %ecx
	leaq	96(%rsp), %rdx
	movq	56(%rsp), %r8
	leaq	128(%rsp), %rdi
	call	*%r8
	movl	(%rsp), %r8d
	movdqa	128(%rsp), %xmm4
	movdqa	144(%rsp), %xmm5
	movaps	%xmm4, 96(%rsp)
	movaps	%xmm5, 112(%rsp)
.L50:
	movl	36(%rsp), %r9d
	testl	%r9d, %r9d
	je	.L43
	cmpl	$30, %r8d
	ja	.L43
	cmpl	$1, %r14d
	jbe	.L259
	leaq	164(%rsp), %rcx
	movq	%r12, %rdi
	movl	160(%rsp), %edx
	xorl	%eax, %eax
	subq	%rcx, %rdi
	subq	$4, %rdi
	shrq	$2, %rdi
	addq	$1, %rdi
	andl	$3, %edi
	je	.L48
	cmpq	$1, %rdi
	je	.L175
	cmpq	$2, %rdi
	jne	.L260
.L176:
	movl	%edx, %r9d
	movl	(%rcx), %edx
	cmpl	%edx, %r9d
	je	.L261
	xorl	%edx, %r9d
	movl	%ebx, %edi
	bsrl	%r9d, %r10d
	xorl	$31, %r10d
	subl	%r10d, %edi
	cmpl	%r15d, %edi
	jb	.L262
.L96:
	addq	$4, %rcx
.L175:
	movl	%edx, %r11d
	movl	(%rcx), %edx
	cmpl	%edx, %r11d
	je	.L263
	xorl	%edx, %r11d
	movl	%ebx, %r10d
	bsrl	%r11d, %r9d
	xorl	$31, %r9d
	subl	%r9d, %r10d
	cmpl	%r15d, %r10d
	jb	.L264
.L100:
	addq	$4, %rcx
	cmpq	%r12, %rcx
	jne	.L48
.L49:
	movl	36(%rsp), %r10d
	addl	%r13d, %eax
	cmpl	%r10d, %eax
	jnb	.L43
	xorl	%eax, %eax
	jmp	.L28
	.p2align 4,,10
	.p2align 3
.L272:
	xorl	%r11d, %edx
	movl	%ebx, %esi
	bsrl	%edx, %edx
	xorl	$31, %edx
	subl	%edx, %esi
	cmpl	%r15d, %esi
	jb	.L265
.L47:
	movl	4(%rcx), %edx
	leaq	4(%rcx), %r10
	cmpl	%edx, %r11d
	je	.L266
.L204:
	xorl	%edx, %r11d
	movl	%ebx, %edi
	bsrl	%r11d, %ecx
	xorl	$31, %ecx
	subl	%ecx, %edi
	cmpl	%r15d, %edi
	jb	.L267
.L104:
	movl	4(%r10), %esi
	cmpl	%esi, %edx
	je	.L268
.L215:
	xorl	%esi, %edx
	movl	%ebx, %ecx
	bsrl	%edx, %r9d
	xorl	$31, %r9d
	subl	%r9d, %ecx
	cmpl	%r15d, %ecx
	jb	.L269
.L107:
	movl	8(%r10), %edx
	cmpl	%edx, %esi
	je	.L270
.L216:
	xorl	%edx, %esi
	movl	%ebx, %edi
	bsrl	%esi, %r11d
	xorl	$31, %r11d
	subl	%r11d, %edi
	cmpl	%r15d, %edi
	jb	.L271
.L110:
	leaq	12(%r10), %rcx
	cmpq	%r12, %rcx
	je	.L49
.L48:
	movl	(%rcx), %r11d
	cmpl	%r11d, %edx
	jne	.L272
	movl	4(%rcx), %edx
	addl	%ebp, %eax
	leaq	4(%rcx), %r10
	cmpl	%edx, %r11d
	jne	.L204
.L266:
	movl	4(%r10), %esi
	addl	%ebp, %eax
	cmpl	%esi, %edx
	jne	.L215
.L268:
	movl	8(%r10), %edx
	addl	%ebp, %eax
	cmpl	%edx, %esi
	jne	.L216
.L270:
	addl	%ebp, %eax
	jmp	.L110
.L243:
	subl	%r9d, %ecx
	sall	$5, %ecx
	leal	-1(%rax,%rcx), %eax
	jmp	.L121
.L265:
	movl	%r15d, %r9d
	subl	%esi, %r9d
	sall	$5, %r9d
	leal	-1(%rax,%r9), %eax
	jmp	.L47
.L271:
	movl	%r15d, %esi
	subl	%edi, %esi
	sall	$5, %esi
	leal	-1(%rax,%rsi), %eax
	jmp	.L110
.L269:
	movl	%r15d, %edx
	subl	%ecx, %edx
	sall	$5, %edx
	leal	-1(%rax,%rdx), %eax
	jmp	.L107
.L239:
	movl	%edi, %eax
	subl	%r9d, %eax
	sall	$5, %eax
	subl	$1, %eax
	jmp	.L113
.L267:
	movl	%r15d, %r11d
	subl	%edi, %r11d
	sall	$5, %r11d
	leal	-1(%rax,%r11), %eax
	jmp	.L104
.L259:
	xorl	%eax, %eax
	jmp	.L49
.L264:
	movl	%r15d, %edi
	subl	%r10d, %edi
	sall	$5, %edi
	leal	-1(%rax,%rdi), %eax
	jmp	.L100
.L263:
	addl	%ebp, %eax
	jmp	.L100
.L262:
	movl	%r15d, %esi
	subl	%edi, %esi
	sall	$5, %esi
	leal	-1(%rax,%rsi), %eax
	jmp	.L96
.L261:
	addl	%ebp, %eax
	jmp	.L96
.L260:
	movl	%edx, %r10d
	movl	164(%rsp), %edx
	cmpl	%edx, %r10d
	je	.L273
	xorl	%edx, %r10d
	movl	%ebx, %r11d
	bsrl	%r10d, %esi
	xorl	$31, %esi
	subl	%esi, %r11d
	cmpl	%r15d, %r11d
	jb	.L274
.L92:
	addq	$4, %rcx
	jmp	.L176
.L273:
	movl	%ebp, %eax
	jmp	.L92
.L274:
	movl	%r15d, %eax
	subl	%r11d, %eax
	sall	$5, %eax
	subl	$1, %eax
	jmp	.L92
	.size	savings, .-savings
	.p2align 4
	.globl	rf_select
	.type	rf_select, @function
rf_select:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	movq	%rdi, %r13
	leal	-12(%r9), %edi
	pushq	%r12
	movq	%rsi, %r12
	pushq	%rbp
	pushq	%rbx
	subq	$168, %rsp
	movq	24(%r8), %rax
	movq	40(%r8), %rbx
	movq	136(%r8), %rsi
	movq	%rdx, 16(%rsp)
	movq	%rcx, 24(%rsp)
	movl	%r9d, 12(%rsp)
	movq	%rax, 40(%rsp)
	movq	%rbx, 72(%rsp)
	movq	%rsi, 32(%rsp)
	cmpl	$2, %edi
	ja	.L290
	movl	$14, %ecx
	subl	%r9d, %ecx
	movl	%ecx, 56(%rsp)
	je	.L291
.L277:
	movl	56(%rsp), %eax
	movl	$128, %r8d
	xorl	%r14d, %r14d
	xorl	%r15d, %r15d
	movq	.LC2(%rip), %rbp
	movl	$10083, 88(%rsp)
	xorl	%ebx, %ebx
	movl	%eax, %ecx
	movl	%eax, %r9d
	sall	%cl, %r8d
	movq	%r9, 64(%rsp)
	movl	%r8d, 60(%rsp)
	movq	%rbp, 80(%rsp)
	xorl	%ebp, %ebp
	.p2align 4,,10
	.p2align 3
.L283:
	movl	12(%rsp), %r9d
	movq	24(%rsp), %rcx
	movq	%r15, %r8
	movq	%r12, %rsi
	movq	16(%rsp), %rdx
	movq	32(%rsp), %r10
	leaq	96(%rsp), %rdi
	call	*%r10
	cmpq	$0, 96(%rsp)
	je	.L292
.L278:
	addq	144(%rsp), %r14
	movq	%r14, 48(%rsp)
	testl	%ebp, %ebp
	je	.L279
	movl	56(%rsp), %ecx
	movq	40(%rsp), %rdx
	leal	1(%rbx), %r8d
	movq	%r12, %rsi
	leaq	104(%rsp), %rdi
	call	savings
	cmpl	%eax, %ebx
	jb	.L293
.L280:
	movq	136(%rsp), %rax
	movl	60(%rsp), %r9d
	addl	$1, %ebp
	leaq	1(%rax), %r15
	cmpl	%r9d, %ebp
	jb	.L283
	addl	%fs:credit@tpoff, %ebx
	movq	48(%rsp), %r12
	movl	%ebx, %esi
.L284:
	movl	%esi, %fs:credit@tpoff
	movq	%r12, 48(%r13)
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
.L279:
	movl	56(%rsp), %ecx
	movq	40(%rsp), %rdx
	movq	%r12, %rsi
	xorl	%r8d, %r8d
	leaq	104(%rsp), %rdi
	call	savings
	movdqa	96(%rsp), %xmm0
	movdqa	112(%rsp), %xmm1
	movdqa	128(%rsp), %xmm2
	movq	144(%rsp), %r11
	movl	%eax, %ebx
	movups	%xmm0, 0(%r13)
	movq	64(%rsp), %rdi
	movq	%r11, 48(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm2, 32(%r13)
	movl	%fs:credit@tpoff, %esi
	addl	%eax, %esi
	cmpl	80(%rsp,%rdi,4), %esi
	jnb	.L288
	movq	136(%rsp), %rdx
	movl	$1, %ebp
	leaq	1(%rdx), %r15
	jmp	.L283
	.p2align 4,,10
	.p2align 3
.L292:
	subq	$8, %rsp
	movq	%r15, %r8
	movq	%r12, %rsi
	pushq	80(%rsp)
	movl	28(%rsp), %r9d
	movq	40(%rsp), %rcx
	movq	32(%rsp), %rdx
	leaq	112(%rsp), %rdi
	call	scan
	popq	%rax
	popq	%rdx
	jmp	.L278
	.p2align 4,,10
	.p2align 3
.L291:
	movl	$0, %fs:credit@tpoff
	jmp	.L277
	.p2align 4,,10
	.p2align 3
.L290:
	movq	32(%rsp), %r10
	movq	%r12, %rsi
	movq	%r13, %rdi
	xorl	%r8d, %r8d
	addq	$168, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	jmp	*%r10
	.p2align 4,,10
	.p2align 3
.L288:
	movq	48(%rsp), %r12
	jmp	.L284
.L293:
	movl	$14, %ecx
	movq	%r13, %rdi
	leaq	96(%rsp), %rsi
	movl	56(%rsp), %r8d
	rep movsl
	movl	%fs:credit@tpoff, %esi
	addl	%eax, %esi
	cmpl	80(%rsp,%r8,4), %esi
	jnb	.L288
	movl	%eax, %ebx
	jmp	.L280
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
