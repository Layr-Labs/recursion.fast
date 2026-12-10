	.file	"adaptive_pos.c"
	.text
	.p2align 4
	.type	rf_cost_predicate, @function
rf_cost_predicate:
	endbr64
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	movq	%rdi, %r12
	pushq	%rbp
	pushq	%rbx
	subq	$1288, %rsp
	movdqu	(%rsi), %xmm0
	movdqu	16(%rsi), %xmm3
	movq	16(%rdi), %rax
	movaps	%xmm0, 32(%rsp)
	movq	%rax, 8(%rsp)
	movaps	%xmm3, 48(%rsp)
	movaps	%xmm0, 64(%rsp)
	cmpq	$1, %rax
	jbe	.L2
	movl	$1, %ebx
	leaq	960(%rsp), %r15
	.p2align 4,,10
	.p2align 3
.L3:
	movq	(%r12), %rsi
	movl	$32, %ecx
	leaq	32(%rsp), %rdx
	movq	%r15, %rdi
	call	*8(%r12)
	movq	%rbx, %rdi
	movl	$256, %ecx
	movdqa	960(%rsp), %xmm1
	salq	$4, %rdi
	leaq	64(%rsp), %rax
	movl	$16, %edx
	movdqa	976(%rsp), %xmm2
	cmpq	%rcx, %rdi
	leaq	32(%rsp), %rsi
	movaps	%xmm1, 32(%rsp)
	cmovnb	%rdi, %rcx
	movaps	%xmm2, 48(%rsp)
	addq	$1, %rbx
	subq	%rdi, %rcx
	addq	%rax, %rdi
	call	__memcpy_chk
	movq	16(%r12), %rax
	cmpq	%rax, %rbx
	jb	.L3
	movq	%rax, 8(%rsp)
.L2:
	movl	32(%r12), %ebp
	xorl	%edx, %edx
	movl	$128, %eax
	movq	24(%r12), %rbx
	divl	%ebp
	movl	%ebp, %ecx
	movl	$1, %edx
	salq	%cl, %rdx
	cmpq	$0, 8(%rsp)
	leaq	-1(%rdx), %r11
	je	.L47
	testq	%rbx, %rbx
	je	.L47
	movq	%r12, 24(%rsp)
	cmpl	$128, %ebp
	leaq	64(%rsp), %r15
	leaq	320(%rsp), %r13
	setbe	23(%rsp)
	xorl	%esi, %esi
	xorl	%r14d, %r14d
	.p2align 4,,10
	.p2align 3
.L14:
	cmpq	%rbx, %rsi
	movq	(%r15), %r10
	movq	8(%r15), %r12
	setb	%cl
	jnb	.L8
	cmpb	$0, 23(%rsp)
	je	.L8
	movq	%r14, (%rsp)
	movq	%r10, %rdx
	movl	$64, %r9d
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	.p2align 4,,10
	.p2align 3
.L9:
	addq	$1, %rsi
	andl	%r11d, %edx
	addl	$1, %r8d
	cmpq	%rbx, %rsi
	movl	%edx, -4(%r13,%rsi,4)
	setb	%dl
	addl	%ebp, %edi
	subl	%ebp, %r9d
	movl	%edx, %ecx
	cmpl	%eax, %r8d
	jnb	.L79
	testb	%dl, %dl
	je	.L79
	movq	%r10, %rdx
	testl	%edi, %edi
	je	.L9
	cmpl	$63, %edi
	ja	.L11
	movl	%r9d, %ecx
	movq	%r12, %rdx
	movq	%r10, %r14
	salq	%cl, %rdx
	movl	%edi, %ecx
	shrq	%cl, %r14
	orq	%r14, %rdx
	jmp	.L9
	.p2align 4,,10
	.p2align 3
.L11:
	leal	-64(%rdi), %ecx
	movq	%r12, %rdx
	shrq	%cl, %rdx
	jmp	.L9
	.p2align 4,,10
	.p2align 3
.L79:
	movq	(%rsp), %r14
.L8:
	movq	8(%rsp), %rdi
	addq	$1, %r14
	addq	$16, %r15
	cmpq	%rdi, %r14
	jnb	.L80
	testb	%cl, %cl
	jne	.L14
.L80:
	movq	24(%rsp), %r12
	movl	40(%r12), %r14d
	movl	36(%r12), %r15d
.L6:
	leaq	0(,%rbx,4), %rdx
	leaq	640(%rsp), %rdi
	movq	%r13, %rsi
	movq	%rdx, (%rsp)
	call	memcpy
	cmpq	$1, %rbx
	movq	(%rsp), %rdx
	movq	%rax, %rdi
	je	.L17
	leaq	644(%rsp), %r8
	movl	$1, %r9d
	.p2align 4,,10
	.p2align 3
.L21:
	movl	(%r8), %r10d
	movq	%r8, %rax
	jmp	.L18
	.p2align 4,,10
	.p2align 3
.L20:
	movl	%ecx, (%rax)
	leaq	-4(%rsi), %rax
	cmpq	%rdi, %rax
	je	.L41
.L18:
	movl	-4(%rax), %ecx
	movq	%rax, %rsi
	cmpl	%ecx, %r10d
	jb	.L20
	addq	$1, %r9
	movl	%r10d, (%rsi)
	addq	$4, %r8
	cmpq	%r9, %rbx
	jne	.L21
.L17:
	addq	%rdi, %rdx
	xorl	%ebx, %ebx
	jmp	.L25
	.p2align 4,,10
	.p2align 3
.L22:
	addq	$4, %rdi
	movl	%ecx, 640(%rsp,%rax,4)
	leaq	1(%rax), %rbx
	cmpq	%rdx, %rdi
	je	.L23
.L25:
	movl	(%rdi), %ecx
	xorl	%eax, %eax
	testq	%rbx, %rbx
	je	.L22
	leaq	-1(%rbx), %rax
.L24:
	cmpl	%ecx, 640(%rsp,%rax,4)
	je	.L84
	movq	%rbx, %rax
	jmp	.L22
	.p2align 4,,10
	.p2align 3
.L41:
	movq	%rdi, %rsi
	addq	$1, %r9
	addq	$4, %r8
	movl	%r10d, (%rsi)
	cmpq	%r9, %rbx
	jne	.L21
	jmp	.L17
	.p2align 4,,10
	.p2align 3
.L84:
	addq	$4, %rdi
	cmpq	%rdi, %rdx
	je	.L23
	movl	(%rdi), %ecx
	jmp	.L24
	.p2align 4,,10
	.p2align 3
.L23:
	imull	%ebx, %r14d
	subl	%r15d, %ebp
	movl	%ebp, %ecx
	je	.L26
.L38:
	movq	%rbx, %rdi
	xorl	%ebp, %ebp
	leaq	960(%rsp), %r15
	movl	%ecx, %ebx
	.p2align 4,,10
	.p2align 3
.L27:
	xorl	%r13d, %r13d
	xorl	%edx, %edx
	testq	%rdi, %rdi
	je	.L35
	.p2align 4,,10
	.p2align 3
.L34:
	movl	640(%rsp,%rdx,4), %eax
	leaq	1(%rdx), %rcx
	addq	$1, %r13
	movl	%eax, %esi
	shrl	%esi
	testb	$1, %al
	jne	.L28
	cmpq	%rdi, %rcx
	jnb	.L29
	addl	$1, %eax
	cmpl	%eax, 640(%rsp,%rcx,4)
	je	.L30
	movl	%esi, -4(%r15,%r13,4)
	addl	$29, %r14d
	movq	%rcx, %rdx
	jmp	.L34
	.p2align 4,,10
	.p2align 3
.L28:
	addl	$29, %r14d
	movq	%rcx, %rdx
.L32:
	movl	%esi, -4(%r15,%r13,4)
	cmpq	%rdi, %rdx
	jb	.L34
	.p2align 4,,10
	.p2align 3
.L33:
	leaq	640(%rsp), %rdi
	leaq	0(,%r13,4), %rdx
	movq	%r15, %rsi
	call	memcpy
	movq	%r13, %rdi
.L35:
	addl	$1, %ebp
	cmpl	%ebx, %ebp
	jb	.L27
.L26:
	movl	52(%r12), %eax
	addl	$1, %eax
	movl	%eax, 52(%r12)
	cmpl	%r14d, 44(%r12)
	jnb	.L36
	xorl	%edx, %edx
	cmpl	48(%r12), %eax
	jnb	.L36
.L1:
	addq	$1288, %rsp
	movl	%edx, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
.L47:
	movl	40(%r12), %r14d
	movl	36(%r12), %r15d
	testq	%rbx, %rbx
	jne	.L85
	xorl	%r14d, %r14d
	subl	%r15d, %ebp
	movl	52(%r12), %eax
	movl	%ebp, %ecx
	jne	.L38
	addl	$1, %eax
	movl	%eax, 52(%r12)
.L36:
	movl	%r14d, 56(%r12)
	movl	$1, %edx
	jmp	.L1
	.p2align 4,,10
	.p2align 3
.L29:
	movl	%esi, -4(%r15,%r13,4)
	addl	$29, %r14d
	jmp	.L33
	.p2align 4,,10
	.p2align 3
.L30:
	addq	$2, %rdx
	jmp	.L32
.L85:
	leaq	320(%rsp), %r13
	jmp	.L6
	.size	rf_cost_predicate, .-rf_cost_predicate
	.section	.text.unlikely,"ax",@progbits
.LCOLDB0:
	.text
.LHOTB0:
	.p2align 4
	.type	rf_adaptive_ground_impl, @function
rf_adaptive_ground_impl:
	pushq	%r15
	movq	%r8, %r15
	pushq	%r14
	pushq	%r13
	movq	%rsi, %r13
	pushq	%r12
	pushq	%rbp
	movq	%rdi, %rbp
	pushq	%rbx
	movl	%edx, %ebx
	subq	$264, %rsp
	movl	32(%rcx), %r14d
	movq	8(%rcx), %r12
	cmpl	$21, %r14d
	je	.L128
	cmpl	$19, %r14d
	je	.L129
	cmpl	$17, %r14d
	sete	%dl
	cmpq	$29, %r12
	sete	%al
	testb	%al, %dl
	je	.L88
	cmpl	$16, %ebx
	jne	.L88
	movl	g_l1_cost(%rip), %edx
	movl	$108432, %eax
	addl	g_l0_cost(%rip), %edx
	movl	$2, 80(%rsp)
	subl	%edx, %eax
	movl	$0, %edx
	movl	$4096, 84(%rsp)
	cmovs	%edx, %eax
	movl	$512, %edx
	movd	%edx, %xmm0
	movl	$2, %edx
	movd	%edx, %xmm2
.L89:
	movq	96(%r13), %rdx
	movd	%eax, %xmm4
	movq	8(%r13), %rax
	movd	%r14d, %xmm1
	punpckldq	%xmm2, %xmm1
	punpckldq	%xmm4, %xmm0
	movq	%rdx, 32(%rsp)
	movq	104(%r13), %rdx
	movdqa	%xmm1, %xmm3
	movq	%rax, 88(%rsp)
	movq	16(%r13), %rax
	punpcklqdq	%xmm0, %xmm3
	movq	%rdx, 64(%rsp)
	movq	24(%rdx), %rdx
	movq	%rax, 8(%rsp)
	movq	%rdx, 40(%rsp)
	leaq	32(%rax), %rdx
	addq	$40, %rax
	movq	%rdx, 24(%rsp)
	movq	%rax, %rdi
	movq	%rax, 72(%rsp)
	movaps	%xmm3, 48(%rsp)
	call	*(%r15)
	movq	%rax, 16(%rsp)
	testq	%rax, %rax
	je	.L96
	movq	16(%rsp), %rax
	movdqu	112(%r13), %xmm5
	cmpq	$0, 8(%rsp)
	movups	%xmm5, (%rax)
	movdqu	128(%r13), %xmm6
	movups	%xmm6, 16(%rax)
	jne	.L130
.L92:
	movq	40(%rsp), %rax
	xorl	%edx, %edx
	movq	%r12, %xmm7
	movl	48(%r15), %r8d
	movq	32(%rsp), %rsi
	movdqa	48(%rsp), %xmm2
	movq	$0, 244(%rsp)
	movq	%rax, 200(%rsp)
	movl	$128, %eax
	divl	%r14d
	movq	%rsi, 192(%rsp)
	movaps	%xmm2, 224(%rsp)
	xorl	%edx, %edx
	movl	%eax, %ecx
	leaq	-1(%rcx,%r12), %rax
	divq	%rcx
	movq	%rax, %xmm0
	movl	84(%rsp), %eax
	punpcklqdq	%xmm7, %xmm0
	movl	%eax, 240(%rsp)
	movaps	%xmm0, 208(%rsp)
	testl	%r8d, %r8d
	je	.L93
	movq	64(%rsp), %rax
	leaq	128(%rsp), %r14
	movl	%ebx, %r8d
	subq	$8, %rsp
	movq	%r14, %rdi
	movq	64(%rax), %rax
	movq	$0, 136(%rsp)
	pushq	$g_pred_vtable
	movq	40(%rsp), %rcx
	movq	32(%rsp), %rdx
	leaq	208(%rsp), %r9
	call	*%rax
	popq	%rsi
	popq	%rdi
	cmpq	$1, 128(%rsp)
	je	.L131
.L93:
	movl	$0, 244(%rsp)
	movl	$2097152, %edi
	call	*(%r15)
	movq	%rax, 48(%rsp)
	testq	%rax, %rax
	je	.L96
	movq	$0, 40(%rsp)
	negl	%ebx
	andl	$63, %ebx
.L99:
	subq	$8, %rsp
	xorl	%r12d, %r12d
	pushq	$65536
	movq	64(%rsp), %r14
	movq	56(%rsp), %r8
	movq	40(%rsp), %rcx
	movq	32(%rsp), %rdx
	movq	80(%rsp), %rsi
	movq	%r14, %r9
	movq	48(%rsp), %rdi
	call	*24(%r15)
	popq	%rdx
	popq	%rcx
	jmp	.L98
	.p2align 4,,10
	.p2align 3
.L97:
	addq	$1, %r12
	addq	$32, %r14
	cmpq	$65536, %r12
	je	.L132
.L98:
	movq	16(%r14), %rax
	movl	%ebx, %ecx
	shrq	%cl, %rax
	testq	%rax, %rax
	jne	.L97
	movq	%r14, %rsi
	leaq	192(%rsp), %rdi
	call	rf_cost_predicate
	testb	%al, %al
	je	.L97
	movdqu	(%r14), %xmm4
	movq	40(%rsp), %rax
	movq	48(%rsp), %rdi
	movaps	%xmm4, 96(%rsp)
	movdqu	16(%r14), %xmm5
	leaq	(%rax,%r12), %rbx
	leaq	128(%rsp), %r14
	leaq	65536(%rax), %r12
	movaps	%xmm5, 112(%rsp)
	call	*8(%r15)
.L95:
	movl	80(%rsp), %eax
	testl	%eax, %eax
	jne	.L100
	movl	248(%rsp), %edx
	movl	%edx, g_l0_cost(%rip)
.L101:
	movq	40(%r13), %rsi
	movq	24(%r13), %rax
	addq	%r12, 168(%r13)
	subq	%rsi, %rax
	cmpq	$7, %rax
	ja	.L102
	leaq	24(%r13), %rdi
	movl	$1, %r8d
	movl	$1, %ecx
	movl	$8, %edx
	call	*16(%r15)
	movq	16(%r13), %rax
	movq	40(%r13), %rsi
	movq	%rax, 8(%rsp)
.L102:
	movq	32(%r13), %rax
	movq	%rbx, (%rax,%rsi)
	addq	$8, %rsi
	movq	0(%r13), %rax
	movq	%rsi, 40(%r13)
	movq	8(%rsp), %rsi
	subq	%rsi, %rax
	cmpq	$7, %rax
	ja	.L103
	movl	$1, %r8d
	movl	$1, %ecx
	movl	$8, %edx
	movq	%r13, %rdi
	call	*16(%r15)
	movq	16(%r13), %rax
	movq	%rax, 8(%rsp)
.L103:
	movq	8(%r13), %rax
	movq	8(%rsp), %rdx
	leaq	96(%rsp), %rcx
	movq	%rbp, %rdi
	movq	72(%rsp), %rsi
	movq	%rbx, (%rax,%rdx)
	leaq	8(%rdx), %r12
	movq	16(%rsp), %rax
	movq	24(%rsp), %rdx
	movq	%r12, 16(%r13)
	movq	%rbx, (%rax,%rdx)
	movq	%r14, %rdx
	movq	%rsi, 128(%rsp)
	movq	%rsi, 144(%rsp)
	movq	%r13, %rsi
	addq	$1, 144(%r13)
	movb	$1, 176(%r13)
	movq	%rax, 136(%rsp)
	call	*32(%r15)
	addq	$264, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	ret
	.p2align 4,,10
	.p2align 3
.L129:
	cmpq	$45, %r12
	jne	.L88
	cmpl	$18, %edx
	je	.L133
.L88:
	movq	40(%r15), %rax
	addq	$264, %rsp
	movl	%ebx, %edx
	movq	%r13, %rsi
	popq	%rbx
	movq	%rbp, %rdi
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	jmp	*%rax
	.p2align 4,,10
	.p2align 3
.L128:
	cmpq	$75, %r12
	jne	.L88
	cmpl	$17, %edx
	jne	.L88
	movl	$344, %edx
	movl	$0, 80(%rsp)
	movl	$56196, %eax
	movd	%edx, %xmm0
	movl	$2, %edx
	movl	$512, 84(%rsp)
	movd	%edx, %xmm2
	jmp	.L89
	.p2align 4,,10
	.p2align 3
.L100:
	cmpl	$1, 80(%rsp)
	jne	.L101
	movl	248(%rsp), %edx
	movl	%edx, g_l1_cost(%rip)
	jmp	.L101
	.p2align 4,,10
	.p2align 3
.L130:
	movq	8(%rsp), %rdx
	movq	88(%rsp), %rsi
	leaq	32(%rax), %rdi
	call	memcpy
	jmp	.L92
.L133:
	movl	$0, %edx
	movl	$84336, %eax
	subl	g_l0_cost(%rip), %eax
	movl	$1, 80(%rsp)
	cmovs	%edx, %eax
	movl	$256, %edx
	movl	$512, 84(%rsp)
	movd	%edx, %xmm0
	movl	$1, %edx
	movd	%edx, %xmm2
	jmp	.L89
.L132:
	addq	$65536, 40(%rsp)
	jmp	.L99
.L131:
	movq	168(%rsp), %rbx
	movq	176(%rsp), %r12
	movdqu	136(%rsp), %xmm6
	movdqu	152(%rsp), %xmm7
	movaps	%xmm6, 96(%rsp)
	movaps	%xmm7, 112(%rsp)
	jmp	.L95
	.section	.text.unlikely
	.type	rf_adaptive_ground_impl.cold, @function
rf_adaptive_ground_impl.cold:
.L96:
	call	abort
	.text
	.size	rf_adaptive_ground_impl, .-rf_adaptive_ground_impl
	.section	.text.unlikely
	.size	rf_adaptive_ground_impl.cold, .-rf_adaptive_ground_impl.cold
.LCOLDE0:
	.text
.LHOTE0:
	.p2align 4
	.globl	rf_adaptive_ground_v4
	.type	rf_adaptive_ground_v4, @function
rf_adaptive_ground_v4:
	endbr64
	movl	$ops.2, %r8d
	jmp	rf_adaptive_ground_impl
	.size	rf_adaptive_ground_v4, .-rf_adaptive_ground_v4
	.p2align 4
	.globl	rf_adaptive_ground_v4p
	.type	rf_adaptive_ground_v4p, @function
rf_adaptive_ground_v4p:
	endbr64
	movl	$ops.1, %r8d
	jmp	rf_adaptive_ground_impl
	.size	rf_adaptive_ground_v4p, .-rf_adaptive_ground_v4p
	.p2align 4
	.globl	rf_adaptive_ground_v2
	.type	rf_adaptive_ground_v2, @function
rf_adaptive_ground_v2:
	endbr64
	movl	$ops.0, %r8d
	jmp	rf_adaptive_ground_impl
	.size	rf_adaptive_ground_v2, .-rf_adaptive_ground_v2
	.section	.rodata
	.align 32
	.type	ops.0, @object
	.size	ops.0, 56
ops.0:
	.quad	malloc
	.quad	free
	.quad	_RINvNvMs2_NtCs1C1lLj4PWSY_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc9sbX505ujl_3fs6_lvm_v2
	.quad	_RNvNtCsc9sbX505ujl_3fs66oracle12batch_nonces_lvm_v2
	.quad	_RNvMNtCsc9sbX505ujl_3fs610transcriptNtB2_10Transcript10chain_step_lvm_v2
	.quad	_RNvMNtCsc9sbX505ujl_3fs610transcriptNtB2_10Transcript6ground_lvm_v2
	.long	0
	.zero	4
	.align 32
	.type	ops.1, @object
	.size	ops.1, 56
ops.1:
	.quad	malloc
	.quad	free
	.quad	_RINvNvMs2_NtCs1C1lLj4PWSY_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc9sbX505ujl_3fs6_lvm_v4p
	.quad	_RNvNtCsc9sbX505ujl_3fs66oracle12batch_nonces_lvm_v4p
	.quad	_RNvMNtCsc9sbX505ujl_3fs610transcriptNtB2_10Transcript10chain_step_lvm_v4p
	.quad	_RNvMNtCsc9sbX505ujl_3fs610transcriptNtB2_10Transcript6ground_lvm_v4p
	.long	1
	.zero	4
	.align 32
	.type	ops.2, @object
	.size	ops.2, 56
ops.2:
	.quad	rf_malloc
	.quad	rf_free
	.quad	_RINvNvMs2_NtCs1C1lLj4PWSY_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc9sbX505ujl_3fs6_lvm_v4
	.quad	_RNvNtCsc9sbX505ujl_3fs66oracle12batch_nonces_lvm_v4
	.quad	_RNvMNtCsc9sbX505ujl_3fs610transcriptNtB2_10Transcript10chain_step_lvm_v4
	.quad	_RNvMNtCsc9sbX505ujl_3fs610transcriptNtB2_10Transcript6ground_lvm_v4
	.long	1
	.zero	4
	.local	g_l1_cost
	.comm	g_l1_cost,4,4
	.local	g_l0_cost
	.comm	g_l0_cost,4,4
	.align 32
	.type	g_pred_vtable, @object
	.size	g_pred_vtable, 48
g_pred_vtable:
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	rf_cost_predicate
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0"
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
