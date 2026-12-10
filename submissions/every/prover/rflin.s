	.file	"rflin.c"
	.text
	.p2align 4
	.globl	rf_linear_w8
	.type	rf_linear_w8, @function
rf_linear_w8:
.LFB6433:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	andq	$-64, %rsp
	leaq	-16384(%rsp), %r11
.LPSRL0:
	subq	$4096, %rsp
	orq	$0, (%rsp)
	cmpq	%r11, %rsp
	jne	.LPSRL0
	subq	$3976, %rsp
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	leaq	-120(%rsp), %r9
	movq	%rsi, %r8
	leaq	4096(%rdi), %rcx
	xorl	%esi, %esi
	movq	%r9, %r10
.L2:
	leaq	-4096(%rcx), %rax
	movq	%r10, %rdx
	.p2align 4
	.p2align 3
.L3:
	vmovdqu64	(%rax), %zmm0
	vmovdqu64	20480(%rax), %zmm2
	addq	$64, %rax
	addq	$64, %rdx
	vmovdqu64	61376(%rax), %zmm3
	vpternlogq	$150, 40896(%rax), %zmm2, %zmm0
	vpternlogq	$150, 81856(%rax), %zmm3, %zmm0
	vmovdqa64	%zmm0, -64(%rdx)
	cmpq	%rax, %rcx
	jne	.L3
	addq	$64, %rsi
	addq	$4096, %r10
	addq	$4096, %rcx
	cmpq	$320, %rsi
	jne	.L2
	xorl	%r10d, %r10d
	leaq	PI(%rip), %r15
	leaq	RHO(%rip), %r14
	movl	$3435973837, %r13d
	.p2align 4
	.p2align 3
.L4:
	movl	%r10d, %eax
	movzbl	(%r15,%r10), %ebx
	movzbl	(%r14,%r10), %r12d
	xorl	%ecx, %ecx
	imulq	%r13, %rax
	shrq	$34, %rax
	leal	(%rax,%rax,4), %edx
	movl	%r10d, %eax
	subl	$63, %r12d
	subl	%edx, %eax
	leal	1(%rax), %edx
	movq	%rdx, %r11
	imulq	%r13, %rdx
	sall	$6, %ebx
	shrq	$34, %rdx
	leal	(%rdx,%rdx,4), %edx
	movslq	%ebx, %rbx
	subl	%edx, %r11d
	leal	4(%rax), %edx
	movq	%rdx, %rax
	imulq	%r13, %rdx
	sall	$6, %r11d
	shrq	$34, %rdx
	leal	(%rdx,%rdx,4), %edx
	movslq	%r11d, %r11
	subl	%edx, %eax
	movl	$63, %edx
	movslq	%eax, %rsi
	salq	$12, %rsi
	addq	%r9, %rsi
	.p2align 4
	.p2align 3
.L5:
	movl	%edx, %eax
	vmovdqu32	(%rdi,%rcx), %zmm0
	andl	$63, %eax
	addq	%r11, %rax
	salq	$6, %rax
	vmovdqa32	-120(%rsp,%rax), %zmm1
	leal	(%r12,%rdx), %eax
	incl	%edx
	andl	$63, %eax
	addq	%rbx, %rax
	salq	$6, %rax
	vpternlogd	$150, (%rsi,%rcx), %zmm1, %zmm0
	addq	$64, %rcx
	vmovdqu64	%zmm0, (%r8,%rax)
	cmpl	$127, %edx
	jne	.L5
	incq	%r10
	addq	$4096, %rdi
	cmpq	$25, %r10
	jne	.L4
	vzeroupper
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE6433:
	.size	rf_linear_w8, .-rf_linear_w8
	.section	.rodata
	.align 16
	.type	PI, @object
	.size	PI, 25
PI:
	.string	""
	.ascii	"\n\024\005\017\020\001\013\025\006\007\021\002\f\026\027\b\022"
	.ascii	"\003\r\016\030\t\023\004"
	.align 16
	.type	RHO, @object
	.size	RHO, 25
RHO:
	.string	""
	.ascii	"\001>\034\033$,\0067\024\003\n+\031')-\017\025\b\022\002=8\016"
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
