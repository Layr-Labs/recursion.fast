	.file	"rfround.c"
	.text
	.p2align 4
	.type	round_body, @function
round_body:
	pushq	%rbp
	movq	%rdx, %r10
	leaq	24576(%rdi), %rcx
	leaq	45056(%rdi), %r9
	movq	%rsp, %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movq	%rsi, %r13
	movq	%rdi, %r12
	andq	$-64, %rsp
	movq	%rdi, %rsi
	xorl	%r8d, %r8d
	subq	$64, %rsp
.L3:
	leaq	-4096(%rcx), %rax
	movq	%r10, %rdi
	leaq	(%r8,%r10), %rdx
	.p2align 4
	.p2align 3
.L2:
	vmovdqu64	(%rax), %zmm3
	vmovdqu64	-20480(%rax), %zmm0
	addq	$64, %rax
	addq	$64, %rdx
	vpternlogq	$150, 20416(%rax), %zmm3, %zmm0
	vmovdqu64	40896(%rax), %zmm3
	vpternlogq	$150, 61376(%rax), %zmm3, %zmm0
	vmovdqa64	%zmm0, -64(%rdx)
	cmpq	%rcx, %rax
	jne	.L2
	leaq	4096(%rax), %rcx
	addq	$4096, %r8
	cmpq	%r9, %rcx
	jne	.L3
	vmovdqa64	4032(%r10), %zmm9
	vmovdqa64	8128(%r10), %zmm8
	leaq	4096(%r10), %rdx
	movq	%r10, %rax
	vmovdqa64	12224(%r10), %zmm7
	vmovdqa64	16320(%r10), %zmm6
	vmovdqa64	20416(%r10), %zmm5
	.p2align 4
	.p2align 3
.L4:
	vmovdqa64	%zmm9, %zmm0
	addq	$64, %rax
	vmovdqa64	-64(%rax), %zmm9
	vmovdqa64	%zmm8, %zmm4
	vmovdqa64	4032(%rax), %zmm8
	vmovdqa64	%zmm7, %zmm3
	vmovdqa64	8128(%rax), %zmm7
	vmovdqa64	%zmm6, %zmm2
	vmovdqa64	12224(%rax), %zmm6
	vmovdqa64	%zmm5, %zmm1
	vmovdqa64	16320(%rax), %zmm5
	vpxord	%zmm3, %zmm9, %zmm3
	vmovdqa32	%zmm3, 4032(%rax)
	vpxord	%zmm2, %zmm8, %zmm2
	vmovdqa32	%zmm2, 8128(%rax)
	vpxord	%zmm1, %zmm7, %zmm1
	vmovdqa32	%zmm1, 12224(%rax)
	vpxord	%zmm0, %zmm6, %zmm0
	vmovdqa32	%zmm0, 16320(%rax)
	vpxord	%zmm4, %zmm5, %zmm4
	vmovdqa32	%zmm4, -64(%rax)
	cmpq	%rdx, %rax
	jne	.L4
	movq	%r13, %rcx
	leaq	896(%r10), %r14
	movq	%r10, %rax
	.p2align 4
	.p2align 3
.L5:
	vmovdqu32	25856(%rsi), %zmm5
	vmovdqu32	(%rsi), %zmm3
	addq	$64, %rax
	addq	$64, %rsi
	addq	$64, %rcx
	vpxord	5312(%rax), %zmm5, %zmm4
	vmovdqu32	50432(%rsi), %zmm5
	vpxord	-64(%rax), %zmm3, %zmm3
	vpxord	9472(%rax), %zmm5, %zmm2
	vmovdqu32	76416(%rsi), %zmm5
	vpxord	14976(%rax), %zmm5, %zmm1
	vmovdqu32	101440(%rsi), %zmm5
	vpxord	19520(%rax), %zmm5, %zmm0
	vmovdqa64	%zmm3, %zmm5
	vpternlogq	$210, %zmm2, %zmm4, %zmm5
	vmovdqu64	%zmm5, -64(%rcx)
	vmovdqa64	%zmm4, %zmm5
	vpternlogq	$210, %zmm1, %zmm2, %zmm5
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm3, %zmm0, %zmm1
	vpternlogq	$210, %zmm4, %zmm3, %zmm0
	vmovdqu64	%zmm5, 4032(%rcx)
	vmovdqu64	%zmm2, 8128(%rcx)
	vmovdqu64	%zmm1, 12224(%rcx)
	vmovdqu64	%zmm0, 16320(%rcx)
	cmpq	%r14, %rax
	jne	.L5
	movq	%r14, %r8
	leaq	896(%r12), %rsi
	leaq	896(%r13), %rcx
	leaq	1344(%r10), %r15
	movq	%r14, %rax
	.p2align 4
	.p2align 3
.L6:
	vmovdqu32	25856(%rsi), %zmm5
	vmovdqu32	(%rsi), %zmm3
	addq	$64, %rax
	addq	$64, %rsi
	addq	$64, %rcx
	vpxord	5312(%rax), %zmm5, %zmm4
	vmovdqu32	50432(%rsi), %zmm5
	vpxord	-64(%rax), %zmm3, %zmm3
	vpxord	9472(%rax), %zmm5, %zmm2
	vmovdqu32	76416(%rsi), %zmm5
	vpxord	14976(%rax), %zmm5, %zmm1
	vmovdqu32	97344(%rsi), %zmm5
	vpxord	15424(%rax), %zmm5, %zmm0
	vmovdqa64	%zmm3, %zmm5
	vpternlogq	$210, %zmm2, %zmm4, %zmm5
	vmovdqu64	%zmm5, -64(%rcx)
	vmovdqa64	%zmm4, %zmm5
	vpternlogq	$210, %zmm1, %zmm2, %zmm5
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm3, %zmm0, %zmm1
	vpternlogq	$210, %zmm4, %zmm3, %zmm0
	vmovdqu64	%zmm5, 4032(%rcx)
	vmovdqu64	%zmm2, 8128(%rcx)
	vmovdqu64	%zmm1, 12224(%rcx)
	vmovdqu64	%zmm0, 16320(%rcx)
	cmpq	%r15, %rax
	jne	.L6
	movq	%r15, %rcx
	leaq	1344(%r12), %r9
	leaq	1344(%r13), %rsi
	leaq	2752(%r10), %rax
	.p2align 4
	.p2align 3
.L7:
	vmovdqu32	25856(%r9), %zmm5
	vmovdqu32	(%r9), %zmm3
	addq	$64, %rcx
	addq	$64, %r9
	addq	$64, %rsi
	vpxord	5312(%rcx), %zmm5, %zmm4
	vmovdqu32	50432(%r9), %zmm5
	vpxord	-64(%rcx), %zmm3, %zmm3
	vpxord	9472(%rcx), %zmm5, %zmm2
	vmovdqu32	72320(%r9), %zmm5
	vpxord	10880(%rcx), %zmm5, %zmm1
	vmovdqu32	97344(%r9), %zmm5
	vpxord	15424(%rcx), %zmm5, %zmm0
	vmovdqa64	%zmm3, %zmm5
	vpternlogq	$210, %zmm2, %zmm4, %zmm5
	vmovdqu64	%zmm5, -64(%rsi)
	vmovdqa64	%zmm4, %zmm5
	vpternlogq	$210, %zmm1, %zmm2, %zmm5
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm3, %zmm0, %zmm1
	vpternlogq	$210, %zmm4, %zmm3, %zmm0
	vmovdqu64	%zmm5, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rax, %rcx
	jne	.L7
	vmovdqu32	2752(%r12), %zmm3
	vmovdqu32	75136(%r12), %zmm7
	leaq	2816(%r10), %rcx
	leaq	2816(%r12), %r9
	leaq	2816(%r13), %rsi
	vmovdqa32	8128(%r10), %zmm5
	vpxord	2752(%r10), %zmm3, %zmm2
	vmovdqa32	8192(%r10), %zmm3
	vpxord	13696(%r10), %zmm7, %zmm1
	vmovdqu32	100160(%r12), %zmm7
	vpxord	28608(%r12), %zmm5, %zmm6
	vpxord	49152(%r12), %zmm3, %zmm4
	vpxord	18240(%r10), %zmm7, %zmm0
	vmovdqa64	%zmm2, %zmm7
	vpternlogq	$210, %zmm4, %zmm6, %zmm7
	vmovdqu64	%zmm7, 2752(%r13)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm4, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm4
	vpternlogq	$210, %zmm2, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm2, %zmm0
	vmovdqu64	%zmm7, 6848(%r13)
	vmovdqu64	%zmm4, 10944(%r13)
	vmovdqu64	%zmm1, 15040(%r13)
	vmovdqu64	%zmm0, 19136(%r13)
	.p2align 4
	.p2align 3
.L8:
	vmovdqu32	21760(%r9), %zmm7
	vmovdqu32	(%r9), %zmm4
	addq	$64, %rcx
	addq	$64, %r9
	addq	$64, %rsi
	vpxord	1216(%rcx), %zmm7, %zmm6
	vmovdqu32	46336(%r9), %zmm7
	vpxord	-64(%rcx), %zmm4, %zmm4
	vpxord	5376(%rcx), %zmm7, %zmm2
	vmovdqu32	72320(%r9), %zmm7
	vpxord	10880(%rcx), %zmm7, %zmm1
	vmovdqu32	97344(%r9), %zmm7
	vpxord	15424(%rcx), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rsi)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rdx, %rcx
	jne	.L8
	leaq	3904(%r10), %rbx
	leaq	14592(%r12), %r9
	leaq	20480(%r13), %rsi
	movq	%rbx, %rcx
	movq	%rbx, 56(%rsp)
	.p2align 4
	.p2align 3
.L9:
	vmovdqu32	(%r9), %zmm4
	vmovdqu32	30272(%r9), %zmm7
	addq	$64, %rcx
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	25024(%r9), %zmm6
	vpxord	10624(%rcx), %zmm4, %zmm4
	vpxord	-64(%rcx), %zmm7, %zmm2
	vmovdqu32	52096(%r9), %zmm7
	vpxord	15232(%rcx), %zmm6, %zmm6
	vpxord	1344(%rcx), %zmm7, %zmm1
	vmovdqu32	75648(%r9), %zmm7
	vpxord	4416(%rcx), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rsi)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rdx, %rcx
	jne	.L9
	leaq	14784(%r12), %r9
	leaq	20672(%r13), %rsi
	leaq	1088(%r10), %r11
	movq	%r10, %rcx
	.p2align 4
	.p2align 3
.L10:
	vmovdqu32	(%r9), %zmm4
	vmovdqu32	26176(%r9), %zmm7
	addq	$64, %rcx
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	25024(%r9), %zmm6
	vpxord	14720(%rcx), %zmm4, %zmm4
	vpxord	-64(%rcx), %zmm7, %zmm2
	vmovdqu32	52096(%r9), %zmm7
	vpxord	19328(%rcx), %zmm6, %zmm6
	vpxord	5440(%rcx), %zmm7, %zmm1
	vmovdqu32	75648(%r9), %zmm7
	vpxord	8512(%rcx), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rsi)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%r11, %rcx
	jne	.L10
	leaq	15872(%r12), %r9
	leaq	21760(%r13), %rsi
	leaq	1600(%r10), %r11
	.p2align 4
	.p2align 3
.L11:
	vmovdqu32	(%r9), %zmm4
	vmovdqu32	26176(%r9), %zmm7
	addq	$64, %rcx
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	20928(%r9), %zmm6
	vpxord	14720(%rcx), %zmm4, %zmm4
	vpxord	-64(%rcx), %zmm7, %zmm2
	vmovdqu32	52096(%r9), %zmm7
	vpxord	15232(%rcx), %zmm6, %zmm6
	vpxord	5440(%rcx), %zmm7, %zmm1
	vmovdqu32	75648(%r9), %zmm7
	vpxord	8512(%rcx), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rsi)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rcx, %r11
	jne	.L11
	movq	%r11, %rcx
	leaq	12288(%r12), %rbx
	leaq	22272(%r13), %r11
	leaq	2688(%r10), %rsi
	movq	%rcx, %r9
	.p2align 4
	.p2align 3
.L12:
	vmovdqu32	(%rbx), %zmm4
	vmovdqu32	30272(%rbx), %zmm7
	addq	$64, %r9
	addq	$64, %rbx
	addq	$64, %r11
	vmovdqu32	25024(%rbx), %zmm6
	vpxord	10624(%r9), %zmm4, %zmm4
	vpxord	-64(%r9), %zmm7, %zmm2
	vmovdqu32	56192(%rbx), %zmm7
	vpxord	15232(%r9), %zmm6, %zmm6
	vpxord	5440(%r9), %zmm7, %zmm1
	vmovdqu32	79744(%rbx), %zmm7
	vpxord	8512(%r9), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%r11)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%r11)
	vmovdqu64	%zmm2, 8128(%r11)
	vmovdqu64	%zmm1, 12224(%r11)
	vmovdqu64	%zmm0, 16320(%r11)
	cmpq	%r9, %rsi
	jne	.L12
	leaq	13376(%r12), %r11
	leaq	23360(%r13), %r9
	leaq	3712(%r10), %rbx
	.p2align 4
	.p2align 3
.L13:
	vmovdqu32	(%r11), %zmm4
	vmovdqu32	30272(%r11), %zmm7
	addq	$64, %rsi
	addq	$64, %r11
	addq	$64, %r9
	vmovdqu32	25024(%r11), %zmm6
	vpxord	10624(%rsi), %zmm4, %zmm4
	vpxord	-64(%rsi), %zmm7, %zmm2
	vmovdqu32	52096(%r11), %zmm7
	vpxord	15232(%rsi), %zmm6, %zmm6
	vpxord	1344(%rsi), %zmm7, %zmm1
	vmovdqu32	79744(%r11), %zmm7
	vpxord	8512(%rsi), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%r9)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%r9)
	vmovdqu64	%zmm2, 8128(%r9)
	vmovdqu64	%zmm1, 12224(%r9)
	vmovdqu64	%zmm0, 16320(%r9)
	cmpq	%rsi, %rbx
	jne	.L13
	leaq	14400(%r12), %r9
	leaq	24384(%r13), %rsi
	.p2align 4
	.p2align 3
.L14:
	vmovdqu32	(%r9), %zmm4
	vmovdqu32	30272(%r9), %zmm7
	addq	$64, %rbx
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	25024(%r9), %zmm6
	vpxord	10624(%rbx), %zmm4, %zmm4
	vpxord	-64(%rbx), %zmm7, %zmm2
	vmovdqu32	52096(%r9), %zmm7
	vpxord	15232(%rbx), %zmm6, %zmm6
	vpxord	1344(%rbx), %zmm7, %zmm1
	vmovdqu32	75648(%r9), %zmm7
	vpxord	4416(%rbx), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rsi)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rbx, 56(%rsp)
	jne	.L14
	vpxord	8128(%r12), %zmm5, %zmm6
	vmovdqu32	81408(%r12), %zmm7
	vmovdqu32	32384(%r12), %zmm4
	leaq	3008(%r10), %rsi
	leaq	4096(%r12), %r11
	leaq	41024(%r13), %r9
	leaq	3328(%r10), %rbx
	vmovdqu32	55744(%r12), %zmm2
	vpxord	19968(%r10), %zmm7, %zmm1
	vmovdqu32	84864(%r12), %zmm7
	vpxord	11904(%r10), %zmm4, %zmm4
	vpxord	14784(%r10), %zmm2, %zmm2
	vpxord	2944(%r10), %zmm7, %zmm0
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm2, %zmm4, %zmm7
	vmovdqu64	%zmm7, 40960(%r13)
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm4, %zmm6, %zmm0
	vmovdqu64	%zmm7, 45056(%r13)
	vmovdqu64	%zmm2, 49152(%r13)
	vmovdqu64	%zmm1, 53248(%r13)
	vmovdqu64	%zmm0, 57344(%r13)
	.p2align 4
	.p2align 3
.L15:
	vmovdqu32	(%r11), %zmm4
	vmovdqu32	51712(%r11), %zmm7
	addq	$64, %rsi
	addq	$64, %r11
	addq	$64, %r9
	vmovdqu32	28288(%r11), %zmm6
	vpxord	1024(%rsi), %zmm4, %zmm4
	vpxord	11776(%rsi), %zmm7, %zmm2
	vmovdqu32	77312(%r11), %zmm7
	vpxord	8896(%rsi), %zmm6, %zmm6
	vpxord	16960(%rsi), %zmm7, %zmm1
	vmovdqu32	80768(%r11), %zmm7
	vpxord	-64(%rsi), %zmm7, %zmm0
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%r9)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu64	%zmm7, 4032(%r9)
	vmovdqu64	%zmm2, 8128(%r9)
	vmovdqu64	%zmm1, 12224(%r9)
	vmovdqu64	%zmm0, 16320(%r9)
	cmpq	%rsi, %rbx
	jne	.L15
	vmovdqu32	4416(%r12), %zmm4
	vmovdqu32	56128(%r12), %zmm2
	vpxord	28672(%r12), %zmm3, %zmm6
	leaq	3456(%r10), %rsi
	leaq	4544(%r12), %r11
	leaq	41472(%r13), %r9
	vmovdqu32	85248(%r12), %zmm7
	vmovdqu32	81792(%r12), %zmm1
	vpxord	4416(%r10), %zmm4, %zmm4
	vpxord	15168(%r10), %zmm2, %zmm2
	vpxord	3328(%r10), %zmm7, %zmm0
	vpxord	20352(%r10), %zmm1, %zmm1
	vmovdqa64	%zmm4, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, 41344(%r13)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm4, %zmm0
	vmovdqu32	4480(%r12), %zmm4
	vmovdqu64	%zmm2, 49536(%r13)
	vmovdqu32	56192(%r12), %zmm2
	vpxord	4480(%r10), %zmm4, %zmm6
	vmovdqa32	8256(%r10), %zmm4
	vpxord	15232(%r10), %zmm2, %zmm2
	vmovdqu64	%zmm7, 45440(%r13)
	vpxord	28736(%r12), %zmm4, %zmm7
	vmovdqu64	%zmm1, 53632(%r13)
	vmovdqu32	81856(%r12), %zmm1
	vmovdqu64	%zmm0, 57728(%r13)
	vmovdqu32	85312(%r12), %zmm0
	vpxord	20416(%r10), %zmm1, %zmm1
	vmovdqa64	%zmm6, %zmm8
	vpxord	3392(%r10), %zmm0, %zmm0
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, 41408(%r13)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 45504(%r13)
	vmovdqu64	%zmm2, 49600(%r13)
	vmovdqu64	%zmm1, 53696(%r13)
	vmovdqu64	%zmm0, 57792(%r13)
	.p2align 4
	.p2align 3
.L16:
	vmovdqu32	(%r11), %zmm6
	vmovdqu32	24256(%r11), %zmm7
	addq	$64, %rsi
	addq	$64, %r11
	addq	$64, %r9
	vmovdqu32	51648(%r11), %zmm2
	vmovdqu32	73216(%r11), %zmm1
	vpxord	1024(%rsi), %zmm6, %zmm6
	vpxord	4800(%rsi), %zmm7, %zmm7
	vmovdqu32	80768(%r11), %zmm0
	vpxord	11776(%rsi), %zmm2, %zmm2
	vpxord	12864(%rsi), %zmm1, %zmm1
	vpxord	-64(%rsi), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%r9)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%r9)
	vmovdqu64	%zmm2, 8128(%r9)
	vmovdqu64	%zmm1, 12224(%r9)
	vmovdqu64	%zmm0, 16320(%r9)
	cmpq	%rsi, %rdx
	jne	.L16
	leaq	5184(%r12), %rbx
	leaq	42112(%r13), %r11
	leaq	448(%r10), %rsi
	movq	%r10, %r9
	.p2align 4
	.p2align 3
.L17:
	vmovdqu32	(%rbx), %zmm6
	vmovdqu32	24256(%rbx), %zmm7
	addq	$64, %r9
	addq	$64, %rbx
	addq	$64, %r11
	vmovdqu32	51648(%rbx), %zmm2
	vmovdqu32	73216(%rbx), %zmm1
	vpxord	5120(%r9), %zmm6, %zmm6
	vpxord	8896(%r9), %zmm7, %zmm7
	vmovdqu32	76672(%rbx), %zmm0
	vpxord	15872(%r9), %zmm2, %zmm2
	vpxord	16960(%r9), %zmm1, %zmm1
	vpxord	-64(%r9), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%r11)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%r11)
	vmovdqu64	%zmm2, 8128(%r11)
	vmovdqu64	%zmm1, 12224(%r11)
	vmovdqu64	%zmm0, 16320(%r11)
	cmpq	%r9, %rsi
	jne	.L17
	leaq	5632(%r12), %r11
	leaq	42560(%r13), %r9
	leaq	2944(%r10), %rbx
	.p2align 4
	.p2align 3
.L18:
	vmovdqu32	(%r11), %zmm6
	vmovdqu32	24256(%r11), %zmm7
	addq	$64, %rsi
	addq	$64, %r11
	addq	$64, %r9
	vmovdqu32	47552(%r11), %zmm2
	vmovdqu32	73216(%r11), %zmm1
	vpxord	5120(%rsi), %zmm6, %zmm6
	vpxord	8896(%rsi), %zmm7, %zmm7
	vmovdqu32	76672(%r11), %zmm0
	vpxord	11776(%rsi), %zmm2, %zmm2
	vpxord	16960(%rsi), %zmm1, %zmm1
	vpxord	-64(%rsi), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%r9)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%r9)
	vmovdqu64	%zmm2, 8128(%r9)
	vmovdqu64	%zmm1, 12224(%r9)
	vmovdqu64	%zmm0, 16320(%r9)
	cmpq	%rbx, %rsi
	jne	.L18
	leaq	1792(%r10), %rbx
	leaq	61440(%r13), %r11
	leaq	2432(%r10), %rsi
	movq	%rbx, %r9
	movq	%rbx, 56(%rsp)
	leaq	18752(%r12), %rbx
	.p2align 4
	.p2align 3
.L19:
	vmovdqu32	(%rbx), %zmm6
	vmovdqu32	3520(%rbx), %zmm7
	addq	$64, %r9
	addq	$64, %rbx
	addq	$64, %r11
	vmovdqu32	29696(%rbx), %zmm2
	vmovdqu32	53952(%rbx), %zmm1
	vpxord	16896(%r9), %zmm6, %zmm6
	vpxord	-64(%r9), %zmm7, %zmm7
	vmovdqu32	75904(%rbx), %zmm0
	vpxord	5696(%r9), %zmm2, %zmm2
	vpxord	9472(%r9), %zmm1, %zmm1
	vpxord	10944(%r9), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%r11)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%r11)
	vmovdqu64	%zmm2, 8128(%r11)
	vmovdqu64	%zmm1, 12224(%r11)
	vmovdqu64	%zmm0, 16320(%r11)
	cmpq	%r9, %rsi
	jne	.L19
	leaq	19392(%r12), %r11
	leaq	62080(%r13), %r9
	.p2align 4
	.p2align 3
.L20:
	vmovdqu32	(%r11), %zmm6
	vmovdqu32	3520(%r11), %zmm7
	addq	$64, %rsi
	addq	$64, %r11
	addq	$64, %r9
	vmovdqu32	25600(%r11), %zmm2
	vmovdqu32	53952(%r11), %zmm1
	vpxord	16896(%rsi), %zmm6, %zmm6
	vpxord	-64(%rsi), %zmm7, %zmm7
	vmovdqu32	75904(%r11), %zmm0
	vpxord	1600(%rsi), %zmm2, %zmm2
	vpxord	9472(%rsi), %zmm1, %zmm1
	vpxord	10944(%rsi), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%r9)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%r9)
	vmovdqu64	%zmm2, 8128(%r9)
	vmovdqu64	%zmm1, 12224(%r9)
	vmovdqu64	%zmm0, 16320(%r9)
	cmpq	%rsi, %rax
	jne	.L20
	leaq	19712(%r12), %r9
	leaq	62400(%r13), %rsi
	leaq	3520(%r10), %r11
	.p2align 4
	.p2align 3
.L21:
	vmovdqu32	(%r9), %zmm6
	vmovdqu32	3520(%r9), %zmm7
	addq	$64, %rax
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	25600(%r9), %zmm2
	vmovdqu32	49856(%r9), %zmm1
	vpxord	16896(%rax), %zmm6, %zmm6
	vpxord	-64(%rax), %zmm7, %zmm7
	vmovdqu32	75904(%r9), %zmm0
	vpxord	1600(%rax), %zmm2, %zmm2
	vpxord	5376(%rax), %zmm1, %zmm1
	vpxord	10944(%rax), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%rsi)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%r11, %rax
	jne	.L21
	leaq	16384(%r12), %r9
	leaq	63168(%r13), %rsi
	.p2align 4
	.p2align 3
.L22:
	vmovdqu32	(%r9), %zmm6
	vmovdqu32	7616(%r9), %zmm7
	addq	$64, %rax
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	29696(%r9), %zmm2
	vmovdqu32	53952(%r9), %zmm1
	vpxord	12800(%rax), %zmm6, %zmm6
	vpxord	-64(%rax), %zmm7, %zmm7
	vmovdqu32	80000(%r9), %zmm0
	vpxord	1600(%rax), %zmm2, %zmm2
	vpxord	5376(%rax), %zmm1, %zmm1
	vpxord	10944(%rax), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%rsi)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rax, %rdx
	jne	.L22
	leaq	16960(%r12), %r9
	leaq	63744(%r13), %rsi
	leaq	1280(%r10), %rax
	movq	%r10, %rdx
	.p2align 4
	.p2align 3
.L23:
	vmovdqu32	(%r9), %zmm6
	vmovdqu32	3520(%r9), %zmm7
	addq	$64, %rdx
	addq	$64, %r9
	addq	$64, %rsi
	vmovdqu32	29696(%r9), %zmm2
	vmovdqu32	53952(%r9), %zmm1
	vpxord	16896(%rdx), %zmm6, %zmm6
	vpxord	-64(%rdx), %zmm7, %zmm7
	vmovdqu32	80000(%r9), %zmm0
	vpxord	5696(%rdx), %zmm2, %zmm2
	vpxord	9472(%rdx), %zmm1, %zmm1
	vpxord	15040(%rdx), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%rsi)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%rsi)
	vmovdqu64	%zmm2, 8128(%rsi)
	vmovdqu64	%zmm1, 12224(%rsi)
	vmovdqu64	%zmm0, 16320(%rsi)
	cmpq	%rdx, %rax
	jne	.L23
	leaq	18240(%r12), %rsi
	leaq	65024(%r13), %rdx
	.p2align 4
	.p2align 3
.L24:
	vmovdqu32	(%rsi), %zmm6
	vmovdqu32	3520(%rsi), %zmm7
	addq	$64, %rax
	addq	$64, %rsi
	addq	$64, %rdx
	vmovdqu32	29696(%rsi), %zmm2
	vmovdqu32	53952(%rsi), %zmm1
	vpxord	16896(%rax), %zmm6, %zmm6
	vpxord	-64(%rax), %zmm7, %zmm7
	vmovdqu32	75904(%rsi), %zmm0
	vpxord	5696(%rax), %zmm2, %zmm2
	vpxord	9472(%rax), %zmm1, %zmm1
	vpxord	10944(%rax), %zmm0, %zmm0
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, -64(%rdx)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu64	%zmm8, 4032(%rdx)
	vmovdqu64	%zmm2, 8128(%rdx)
	vmovdqu64	%zmm1, 12224(%rdx)
	vmovdqu64	%zmm0, 16320(%rdx)
	cmpq	%rax, 56(%rsp)
	jne	.L24
	vmovdqu32	8320(%r12), %zmm6
	vmovdqu32	33344(%r12), %zmm2
	vpxord	90048(%r12), %zmm5, %zmm5
	leaq	8448(%r12), %rdx
	leaq	82048(%r13), %rax
	leaq	3968(%r10), %rsi
	vmovdqu32	58944(%r12), %zmm1
	vmovdqu32	89984(%r12), %zmm0
	vpxord	8320(%r10), %zmm6, %zmm6
	vpxord	12864(%r10), %zmm2, %zmm7
	vpxord	17984(%r10), %zmm1, %zmm2
	vmovdqu32	62912(%r12), %zmm1
	vpxord	8064(%r10), %zmm0, %zmm0
	vpxord	1472(%r10), %zmm1, %zmm1
	vmovdqa64	%zmm6, %zmm8
	vpternlogq	$210, %zmm2, %zmm7, %zmm8
	vmovdqu64	%zmm8, 81920(%r13)
	vmovdqa64	%zmm7, %zmm8
	vpternlogq	$210, %zmm1, %zmm2, %zmm8
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm6, %zmm0, %zmm1
	vpternlogq	$210, %zmm7, %zmm6, %zmm0
	vmovdqu32	8384(%r12), %zmm6
	vmovdqu32	59008(%r12), %zmm7
	vmovdqu64	%zmm2, 90112(%r13)
	vpxord	8384(%r10), %zmm6, %zmm2
	vmovdqu32	33408(%r12), %zmm6
	vmovdqu64	%zmm1, 94208(%r13)
	vpxord	18048(%r10), %zmm7, %zmm1
	vmovdqu32	62976(%r12), %zmm7
	vpxord	12928(%r10), %zmm6, %zmm6
	vmovdqu64	%zmm0, 98304(%r13)
	vpxord	1536(%r10), %zmm7, %zmm0
	vmovdqu64	%zmm8, 86016(%r13)
	vmovdqa64	%zmm2, %zmm7
	vpternlogq	$210, %zmm1, %zmm6, %zmm7
	vmovdqu64	%zmm7, 81984(%r13)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm7
	vpternlogq	$210, %zmm5, %zmm0, %zmm1
	vpternlogq	$210, %zmm2, %zmm5, %zmm0
	vpternlogq	$210, %zmm6, %zmm2, %zmm5
	vmovdqu64	%zmm7, 86080(%r13)
	vmovdqu64	%zmm1, 90176(%r13)
	vmovdqu64	%zmm0, 94272(%r13)
	vmovdqu64	%zmm5, 98368(%r13)
	.p2align 4
	.p2align 3
.L25:
	vmovdqu32	(%rdx), %zmm5
	vmovdqu32	50624(%rdx), %zmm7
	addq	$64, %rcx
	addq	$64, %rdx
	addq	$64, %rax
	vmovdqu32	24960(%rdx), %zmm6
	vpxord	6784(%rcx), %zmm5, %zmm5
	vpxord	16448(%rcx), %zmm7, %zmm2
	vmovdqu32	54528(%rdx), %zmm7
	vpxord	11328(%rcx), %zmm6, %zmm6
	vpxord	-64(%rcx), %zmm7, %zmm1
	vmovdqu32	77504(%rdx), %zmm7
	vpxord	2432(%rcx), %zmm7, %zmm0
	vmovdqa64	%zmm5, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rax)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm5, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm5, %zmm0
	vmovdqu64	%zmm7, 4032(%rax)
	vmovdqu64	%zmm2, 8128(%rax)
	vmovdqu64	%zmm1, 12224(%rax)
	vmovdqu64	%zmm0, 16320(%rax)
	cmpq	%rcx, %rsi
	jne	.L25
	vmovdqu32	10816(%r12), %zmm5
	vmovdqu32	65408(%r12), %zmm7
	leaq	10944(%r12), %rdx
	leaq	84544(%r13), %rax
	vmovdqu32	35840(%r12), %zmm6
	vmovdqu32	57344(%r12), %zmm2
	vpxord	10816(%r10), %zmm5, %zmm5
	vpxord	3968(%r10), %zmm7, %zmm1
	vmovdqu32	88384(%r12), %zmm7
	vpxord	15360(%r10), %zmm6, %zmm6
	vpxord	16384(%r10), %zmm2, %zmm2
	vpxord	6464(%r10), %zmm7, %zmm0
	vmovdqa64	%zmm5, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, 84416(%r13)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm5, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm5, %zmm0
	vmovdqu32	10880(%r12), %zmm5
	vmovdqu32	35904(%r12), %zmm6
	vpxord	10880(%r10), %zmm5, %zmm5
	vmovdqu64	%zmm2, 92608(%r13)
	vmovdqu32	57408(%r12), %zmm2
	vpxord	15424(%r10), %zmm6, %zmm6
	vmovdqu64	%zmm7, 88512(%r13)
	vmovdqu32	88448(%r12), %zmm7
	vpxord	16448(%r10), %zmm2, %zmm2
	vmovdqu64	%zmm1, 96704(%r13)
	vmovdqu32	65472(%r12), %zmm1
	vmovdqu64	%zmm0, 100800(%r13)
	vpxord	6528(%r10), %zmm7, %zmm0
	vmovdqa64	%zmm5, %zmm7
	vpxord	4032(%r10), %zmm1, %zmm1
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, 84480(%r13)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm5, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm5, %zmm0
	vmovdqu64	%zmm7, 88576(%r13)
	vmovdqu64	%zmm2, 92672(%r13)
	vmovdqu64	%zmm1, 96768(%r13)
	vmovdqu64	%zmm0, 100864(%r13)
	.p2align 4
	.p2align 3
.L26:
	vmovdqu32	(%rdx), %zmm5
	vmovdqu32	46528(%rdx), %zmm7
	addq	$64, %rdi
	addq	$64, %rdx
	addq	$64, %rax
	vmovdqu32	24960(%rdx), %zmm6
	vpxord	10880(%rdi), %zmm5, %zmm5
	vpxord	16448(%rdi), %zmm7, %zmm2
	vmovdqu32	50432(%rdx), %zmm7
	vpxord	15424(%rdi), %zmm6, %zmm6
	vpxord	-64(%rdi), %zmm7, %zmm1
	vmovdqu32	77504(%rdx), %zmm7
	vpxord	6528(%rdi), %zmm7, %zmm0
	vmovdqa64	%zmm5, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rax)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm5, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm5, %zmm0
	vmovdqu64	%zmm7, 4032(%rax)
	vmovdqu64	%zmm2, 8128(%rax)
	vmovdqu64	%zmm1, 12224(%rax)
	vmovdqu64	%zmm0, 16320(%rax)
	cmpq	%rdi, %r14
	jne	.L26
	leaq	11840(%r12), %rdx
	leaq	85440(%r13), %rax
	.p2align 4
	.p2align 3
.L27:
	vmovdqu32	(%rdx), %zmm5
	vmovdqu32	46528(%rdx), %zmm7
	addq	$64, %r8
	addq	$64, %rdx
	addq	$64, %rax
	vmovdqu32	20864(%rdx), %zmm6
	vpxord	10880(%r8), %zmm5, %zmm5
	vpxord	16448(%r8), %zmm7, %zmm2
	vmovdqu32	50432(%rdx), %zmm7
	vpxord	11328(%r8), %zmm6, %zmm6
	vpxord	-64(%r8), %zmm7, %zmm1
	vmovdqu32	77504(%rdx), %zmm7
	vpxord	6528(%r8), %zmm7, %zmm0
	vmovdqa64	%zmm5, %zmm7
	vpternlogq	$210, %zmm2, %zmm6, %zmm7
	vmovdqu64	%zmm7, -64(%rax)
	vmovdqa64	%zmm6, %zmm7
	vpternlogq	$210, %zmm1, %zmm2, %zmm7
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm5, %zmm0, %zmm1
	vpternlogq	$210, %zmm6, %zmm5, %zmm0
	vmovdqu64	%zmm7, 4032(%rax)
	vmovdqu64	%zmm2, 8128(%rax)
	vmovdqu64	%zmm1, 12224(%rax)
	vmovdqu64	%zmm0, 16320(%rax)
	cmpq	%r8, %r15
	jne	.L27
	vmovdqu32	58816(%r12), %zmm6
	vpxord	8192(%r12), %zmm3, %zmm3
	vmovdqu32	33216(%r12), %zmm5
	vpxord	8256(%r12), %zmm4, %zmm4
	vpxord	17856(%r10), %zmm6, %zmm2
	vmovdqu32	62784(%r12), %zmm6
	vpxord	12736(%r10), %zmm5, %zmm5
	vpxord	1344(%r10), %zmm6, %zmm1
	vmovdqu32	89856(%r12), %zmm6
	vpxord	7936(%r10), %zmm6, %zmm0
	vmovdqa64	%zmm3, %zmm6
	vpternlogq	$210, %zmm2, %zmm5, %zmm6
	vmovdqu64	%zmm6, 85888(%r13)
	vmovdqa64	%zmm5, %zmm6
	vpternlogq	$210, %zmm1, %zmm2, %zmm6
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm3, %zmm0, %zmm1
	vpternlogq	$210, %zmm5, %zmm3, %zmm0
	vmovdqu32	58880(%r12), %zmm5
	vmovdqu32	33280(%r12), %zmm3
	vmovdqu64	%zmm2, 94080(%r13)
	vpxord	12800(%r10), %zmm3, %zmm3
	vpxord	17920(%r10), %zmm5, %zmm2
	vmovdqu32	62848(%r12), %zmm5
	vmovdqu64	%zmm0, 102272(%r13)
	vmovdqu64	89920(%r12), %zmm0
	vmovdqu64	%zmm1, 98176(%r13)
	vpxord	1408(%r10), %zmm5, %zmm1
	vmovdqa64	%zmm4, %zmm5
	vpxord	8000(%r10), %zmm0, %zmm0
	vmovdqu64	%zmm6, 89984(%r13)
	vpternlogq	$210, %zmm2, %zmm3, %zmm5
	vmovdqu64	%zmm5, 85952(%r13)
	vmovdqa64	%zmm3, %zmm5
	vpternlogq	$210, %zmm1, %zmm2, %zmm5
	vpternlogq	$210, %zmm0, %zmm1, %zmm2
	vpternlogq	$210, %zmm4, %zmm0, %zmm1
	vpternlogq	$210, %zmm3, %zmm4, %zmm0
	vmovdqu64	%zmm5, 90048(%r13)
	vmovdqu64	%zmm2, 94144(%r13)
	vmovdqu64	%zmm1, 98240(%r13)
	vmovdqu64	%zmm0, 102336(%r13)
	vzeroupper
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	ret
	.size	round_body, .-round_body
	.p2align 4
	.globl	rf_round_skip_w8
	.type	rf_round_skip_w8, @function
rf_round_skip_w8:
	pushq	%rbp
	movq	%rsp, %rbp
	andq	$-64, %rsp
	leaq	-20480(%rsp), %r11
.LPSRL0:
	subq	$4096, %rsp
	orq	$0, (%rsp)
	cmpq	%r11, %rsp
	jne	.LPSRL0
	movq	%rsp, %rdx
	call	round_body
	leave
	ret
	.size	rf_round_skip_w8, .-rf_round_skip_w8
	.p2align 4
	.globl	rf_rounds_12_w8
	.type	rf_rounds_12_w8, @function
rf_rounds_12_w8:
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	andq	$-64, %rsp
	leaq	-20480(%rsp), %r11
.LPSRL1:
	subq	$4096, %rsp
	orq	$0, (%rsp)
	cmpq	%r11, %rsp
	jne	.LPSRL1
	movq	%rdi, %r13
	movq	%rsi, %r12
	movq	%rdx, %r14
	leaq	96(%rdx), %rbx
	movq	%rsp, %r15
	.p2align 4
	.p2align 3
.L63:
	movq	%r15, %rdx
	movq	%r12, %rsi
	movq	%r13, %rdi
	call	round_body
	movq	(%r14), %rdx
	testq	%rdx, %rdx
	je	.L59
	.p2align 4
	.p2align 3
.L60:
	tzcntq	%rdx, %rax
	salq	$6, %rax
	addq	%r12, %rax
	blsr	%rdx, %rdx
	vmovdqu64	(%rax), %zmm0
	vpternlogq	$85, %zmm0, %zmm0, %zmm0
	vmovdqu64	%zmm0, (%rax)
	jne	.L60
	vzeroupper
.L59:
	movq	%r15, %rdx
	movq	%r13, %rsi
	movq	%r12, %rdi
	call	round_body
	movq	8(%r14), %rdx
	testq	%rdx, %rdx
	je	.L61
	.p2align 4
	.p2align 3
.L62:
	tzcntq	%rdx, %rax
	salq	$6, %rax
	addq	%r13, %rax
	blsr	%rdx, %rdx
	vmovdqu64	(%rax), %zmm0
	vpternlogq	$85, %zmm0, %zmm0, %zmm0
	vmovdqu64	%zmm0, (%rax)
	jne	.L62
	vzeroupper
.L61:
	addq	$16, %r14
	cmpq	%r14, %rbx
	jne	.L63
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	ret
	.size	rf_rounds_12_w8, .-rf_rounds_12_w8
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
