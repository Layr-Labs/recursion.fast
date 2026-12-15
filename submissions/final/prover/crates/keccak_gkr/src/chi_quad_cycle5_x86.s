	.section	.text.rf_chi_quad_cycle5,"ax",@progbits
	.p2align	6
	.globl	rf_chi_quad_cycle5
	.hidden	rf_chi_quad_cycle5
	.type	rf_chi_quad_cycle5,@function
rf_chi_quad_cycle5:
	.cfi_startproc
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%rbx
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	andq	$-64, %rsp
	subq	$2816, %rsp
	movq	%r9, %rbx
	movq	%r8, %r13
	movq	0(%rdx), %r8
	movq	8(%rdx), %r9
	movq	16(%rdx), %r10
	movq	24(%rdx), %r12
	vpbroadcastq	0(%rcx), %zmm17
	vpxord	%xmm20, %xmm20, %xmm20
	vpxord	%xmm21, %xmm21, %xmm21
	vpxord	%xmm22, %xmm22, %xmm22
	vpxord	%xmm23, %xmm23, %xmm23
	vpxord	%xmm24, %xmm24, %xmm24
	vpxord	%xmm25, %xmm25, %xmm25
	vpxord	%xmm26, %xmm26, %xmm26
	vpxord	%xmm27, %xmm27, %xmm27
	vpxord	%xmm28, %xmm28, %xmm28
	vpxord	%xmm29, %xmm29, %xmm29
	vpxord	%xmm30, %xmm30, %xmm30
	vpxord	%xmm31, %xmm31, %xmm31
	vmovdqa64	%zmm20, 0(%rsp)
	vmovdqa64	%zmm20, 64(%rsp)
	vmovdqa64	%zmm20, 128(%rsp)
	vmovdqa64	%zmm20, 192(%rsp)
	vmovdqa64	%zmm20, 256(%rsp)
	vmovdqa64	%zmm20, 320(%rsp)
	vmovdqa64	%zmm20, 384(%rsp)
	vmovdqa64	%zmm20, 448(%rsp)
	vmovdqa64	%zmm20, 512(%rsp)
	vmovdqa64	%zmm20, 576(%rsp)
	vmovdqa64	%zmm20, 640(%rsp)
	vmovdqa64	%zmm20, 704(%rsp)
	vmovdqa64	%zmm20, 768(%rsp)
	vmovdqa64	%zmm20, 832(%rsp)
	vmovdqa64	%zmm20, 896(%rsp)
	vmovdqa64	%zmm20, 960(%rsp)
	vmovdqa64	%zmm20, 1024(%rsp)
	vmovdqa64	%zmm20, 1088(%rsp)
	vmovdqa64	%zmm20, 1152(%rsp)
	vmovdqa64	%zmm20, 1216(%rsp)
	movl	$5, %r14d
	.p2align	4
.Lc5c_outer:
	xorl	%r11d, %r11d
	.p2align	4
.Lc5c_inner:
	movq	%r11, %rax
	call	.Lc5c_split4
	vmovdqa64	%zmm0, 1280(%rsp)
	vpxorq	768(%rsp), %zmm0, %zmm8
	vmovdqa64	%zmm8, 768(%rsp)
	vmovdqa64	%zmm1, 1344(%rsp)
	vpxorq	832(%rsp), %zmm1, %zmm8
	vmovdqa64	%zmm8, 832(%rsp)
	vmovdqa64	%zmm2, 1408(%rsp)
	vpxorq	896(%rsp), %zmm2, %zmm8
	vmovdqa64	%zmm8, 896(%rsp)
	vmovdqa64	%zmm3, 1472(%rsp)
	vpxorq	960(%rsp), %zmm3, %zmm8
	vmovdqa64	%zmm8, 960(%rsp)
	vmovdqa64	%zmm4, 1536(%rsp)
	vpxorq	1024(%rsp), %zmm4, %zmm8
	vmovdqa64	%zmm8, 1024(%rsp)
	vmovdqa64	%zmm5, 1600(%rsp)
	vpxorq	1088(%rsp), %zmm5, %zmm8
	vmovdqa64	%zmm8, 1088(%rsp)
	vmovdqa64	%zmm6, 1664(%rsp)
	vpxorq	1152(%rsp), %zmm6, %zmm8
	vmovdqa64	%zmm8, 1152(%rsp)
	vmovdqa64	%zmm7, 1728(%rsp)
	vpxorq	1216(%rsp), %zmm7, %zmm8
	vmovdqa64	%zmm8, 1216(%rsp)
	vmovdqu64	0(%rsi), %zmm8
	vmovdqu64	64(%rsi), %zmm9
	vpclmulqdq	$0, %zmm8, %zmm0, %zmm12
	vpclmulqdq	$17, %zmm8, %zmm0, %zmm13
	vpxorq	%zmm0, %zmm1, %zmm14
	vpxorq	%zmm8, %zmm9, %zmm15
	vpternlogq	$150, %zmm12, %zmm13, %zmm20
	vpclmulqdq	$0, %zmm9, %zmm1, %zmm12
	vpclmulqdq	$17, %zmm9, %zmm1, %zmm13
	vpternlogq	$150, %zmm12, %zmm13, %zmm22
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, %zmm12, %zmm13, %zmm21
	vpclmulqdq	$0, %zmm8, %zmm2, %zmm12
	vpclmulqdq	$17, %zmm8, %zmm2, %zmm13
	vpxorq	%zmm2, %zmm3, %zmm14
	vpxorq	%zmm8, %zmm9, %zmm15
	vpternlogq	$150, 0(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 0(%rsp)
	vpclmulqdq	$0, %zmm9, %zmm3, %zmm12
	vpclmulqdq	$17, %zmm9, %zmm3, %zmm13
	vpternlogq	$150, 128(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 128(%rsp)
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, 64(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 64(%rsp)
	vpclmulqdq	$0, %zmm8, %zmm4, %zmm12
	vpclmulqdq	$17, %zmm8, %zmm4, %zmm13
	vpxorq	%zmm4, %zmm5, %zmm14
	vpxorq	%zmm8, %zmm9, %zmm15
	vpternlogq	$150, %zmm12, %zmm13, %zmm26
	vpclmulqdq	$0, %zmm9, %zmm5, %zmm12
	vpclmulqdq	$17, %zmm9, %zmm5, %zmm13
	vpternlogq	$150, %zmm12, %zmm13, %zmm28
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, %zmm12, %zmm13, %zmm27
	leaq	512(%r11), %rax
	call	.Lc5c_split4
	vmovdqa64	%zmm0, 1792(%rsp)
	vmovdqa64	%zmm1, 1856(%rsp)
	vmovdqa64	%zmm2, 1920(%rsp)
	vmovdqa64	%zmm3, 1984(%rsp)
	vmovdqa64	%zmm4, 2048(%rsp)
	vmovdqa64	%zmm5, 2112(%rsp)
	vmovdqa64	%zmm6, 2176(%rsp)
	vmovdqa64	%zmm7, 2240(%rsp)
	leaq	1024(%r11), %rax
	call	.Lc5c_split4
	vpxorq	1280(%rsp), %zmm0, %zmm0
	vmovdqa64	%zmm0, 2304(%rsp)
	vpxorq	1344(%rsp), %zmm1, %zmm1
	vmovdqa64	%zmm1, 2368(%rsp)
	vpxorq	1408(%rsp), %zmm2, %zmm2
	vmovdqa64	%zmm2, 2432(%rsp)
	vpxorq	1472(%rsp), %zmm3, %zmm3
	vmovdqa64	%zmm3, 2496(%rsp)
	vpxorq	1536(%rsp), %zmm4, %zmm4
	vmovdqa64	%zmm4, 2560(%rsp)
	vpxorq	1600(%rsp), %zmm5, %zmm5
	vmovdqa64	%zmm5, 2624(%rsp)
	vpxorq	1664(%rsp), %zmm6, %zmm6
	vmovdqa64	%zmm6, 2688(%rsp)
	vpxorq	1728(%rsp), %zmm7, %zmm7
	vmovdqa64	%zmm7, 2752(%rsp)
	leaq	1536(%r11), %rax
	call	.Lc5c_split4
	vmovdqa64	1792(%rsp), %zmm8
	vpxorq	1280(%rsp), %zmm0, %zmm9
	vmovdqa64	%zmm9, 1792(%rsp)
	vpxorq	%zmm8, %zmm0, %zmm0
	vmovdqa64	1856(%rsp), %zmm8
	vpxorq	1344(%rsp), %zmm1, %zmm9
	vmovdqa64	%zmm9, 1856(%rsp)
	vpxorq	%zmm8, %zmm1, %zmm1
	vmovdqa64	1920(%rsp), %zmm8
	vpxorq	1408(%rsp), %zmm2, %zmm9
	vmovdqa64	%zmm9, 1920(%rsp)
	vpxorq	%zmm8, %zmm2, %zmm2
	vmovdqa64	1984(%rsp), %zmm8
	vpxorq	1472(%rsp), %zmm3, %zmm9
	vmovdqa64	%zmm9, 1984(%rsp)
	vpxorq	%zmm8, %zmm3, %zmm3
	vmovdqa64	2048(%rsp), %zmm8
	vpxorq	1536(%rsp), %zmm4, %zmm9
	vmovdqa64	%zmm9, 2048(%rsp)
	vpxorq	%zmm8, %zmm4, %zmm4
	vmovdqa64	2112(%rsp), %zmm8
	vpxorq	1600(%rsp), %zmm5, %zmm9
	vmovdqa64	%zmm9, 2112(%rsp)
	vpxorq	%zmm8, %zmm5, %zmm5
	vmovdqa64	2176(%rsp), %zmm8
	vpxorq	1664(%rsp), %zmm6, %zmm9
	vmovdqa64	%zmm9, 2176(%rsp)
	vpxorq	%zmm8, %zmm6, %zmm6
	vmovdqa64	2240(%rsp), %zmm8
	vpxorq	1728(%rsp), %zmm7, %zmm9
	vmovdqa64	%zmm9, 2240(%rsp)
	vpxorq	%zmm8, %zmm7, %zmm7
	leaq	2304(%rsp), %rdx
	leaq	128(%rsi), %rcx
	leaq	256(%rsi), %r15
	call	.Lc5c_quad8
	leaq	2048(%r11), %rax
	call	.Lc5c_split4
	vpxorq	1280(%rsp), %zmm0, %zmm0
	vpxorq	1344(%rsp), %zmm1, %zmm1
	vpxorq	1408(%rsp), %zmm2, %zmm2
	vpxorq	1472(%rsp), %zmm3, %zmm3
	vpxorq	1536(%rsp), %zmm4, %zmm4
	vpxorq	1600(%rsp), %zmm5, %zmm5
	vpxorq	1664(%rsp), %zmm6, %zmm6
	vpxorq	1728(%rsp), %zmm7, %zmm7
	leaq	1792(%rsp), %rdx
	leaq	512(%rsi), %rcx
	leaq	384(%rsi), %r15
	call	.Lc5c_quad8
	addq	$640, %rsi
	addq	$64, %r11
	cmpq	$512, %r11
	jne	.Lc5c_inner
	addq	$2560, %r8
	addq	$2560, %r9
	addq	$2560, %r10
	addq	$2560, %r12
	decl	%r14d
	jne	.Lc5c_outer
	vpternlogq	$150, %zmm20, %zmm22, %zmm21
	vextracti64x4	$1, %zmm20, %ymm0
	vpxorq	%ymm0, %ymm20, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm21, %ymm2
	vpxorq	%ymm2, %ymm21, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm22, %ymm4
	vpxorq	%ymm4, %ymm22, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 0(%rbx)
	vmovdqu	%xmm4, 16(%rbx)
	vpternlogq	$150, %zmm23, %zmm25, %zmm24
	vextracti64x4	$1, %zmm23, %ymm0
	vpxorq	%ymm0, %ymm23, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm24, %ymm2
	vpxorq	%ymm2, %ymm24, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm25, %ymm4
	vpxorq	%ymm4, %ymm25, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 32(%rbx)
	vmovdqu	%xmm4, 48(%rbx)
	vpternlogq	$150, %zmm26, %zmm28, %zmm27
	vextracti64x4	$1, %zmm26, %ymm0
	vpxorq	%ymm0, %ymm26, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm27, %ymm2
	vpxorq	%ymm2, %ymm27, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm28, %ymm4
	vpxorq	%ymm4, %ymm28, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 64(%rbx)
	vmovdqu	%xmm4, 80(%rbx)
	vpternlogq	$150, %zmm29, %zmm31, %zmm30
	vextracti64x4	$1, %zmm29, %ymm0
	vpxorq	%ymm0, %ymm29, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm30, %ymm2
	vpxorq	%ymm2, %ymm30, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm31, %ymm4
	vpxorq	%ymm4, %ymm31, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 96(%rbx)
	vmovdqu	%xmm4, 112(%rbx)
	vmovdqa64	0(%rsp), %zmm10
	vmovdqa64	64(%rsp), %zmm11
	vmovdqa64	128(%rsp), %zmm12
	vpternlogq	$150, %zmm10, %zmm12, %zmm11
	vextracti64x4	$1, %zmm10, %ymm0
	vpxorq	%ymm0, %ymm10, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm11, %ymm2
	vpxorq	%ymm2, %ymm11, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm12, %ymm4
	vpxorq	%ymm4, %ymm12, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 128(%rbx)
	vmovdqu	%xmm4, 144(%rbx)
	vmovdqa64	192(%rsp), %zmm10
	vmovdqa64	256(%rsp), %zmm11
	vmovdqa64	320(%rsp), %zmm12
	vpternlogq	$150, %zmm10, %zmm12, %zmm11
	vextracti64x4	$1, %zmm10, %ymm0
	vpxorq	%ymm0, %ymm10, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm11, %ymm2
	vpxorq	%ymm2, %ymm11, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm12, %ymm4
	vpxorq	%ymm4, %ymm12, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 160(%rbx)
	vmovdqu	%xmm4, 176(%rbx)
	vmovdqa64	384(%rsp), %zmm10
	vmovdqa64	448(%rsp), %zmm11
	vmovdqa64	512(%rsp), %zmm12
	vpternlogq	$150, %zmm10, %zmm12, %zmm11
	vextracti64x4	$1, %zmm10, %ymm0
	vpxorq	%ymm0, %ymm10, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm11, %ymm2
	vpxorq	%ymm2, %ymm11, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm12, %ymm4
	vpxorq	%ymm4, %ymm12, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 192(%rbx)
	vmovdqu	%xmm4, 208(%rbx)
	vmovdqa64	576(%rsp), %zmm10
	vmovdqa64	640(%rsp), %zmm11
	vmovdqa64	704(%rsp), %zmm12
	vpternlogq	$150, %zmm10, %zmm12, %zmm11
	vextracti64x4	$1, %zmm10, %ymm0
	vpxorq	%ymm0, %ymm10, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vextracti64x4	$1, %zmm11, %ymm2
	vpxorq	%ymm2, %ymm11, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vextracti64x4	$1, %zmm12, %ymm4
	vpxorq	%ymm4, %ymm12, %ymm4
	vextracti128	$1, %ymm4, %xmm5
	vpxor	%xmm5, %xmm4, %xmm4
	vpslldq	$8, %xmm2, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm0, 224(%rbx)
	vmovdqu	%xmm4, 240(%rbx)
	vmovdqa64	768(%rsp), %zmm0
	vextracti64x4	$1, %zmm0, %ymm1
	vpxorq	%ymm1, %ymm0, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vmovdqa64	832(%rsp), %zmm2
	vextracti64x4	$1, %zmm2, %ymm3
	vpxorq	%ymm3, %ymm2, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpunpcklqdq	%xmm2, %xmm0, %xmm0
	vpclmulqdq	$0, %xmm0, %xmm0, %xmm8
	vpclmulqdq	$17, %xmm0, %xmm0, %xmm9
	vmovdqa64	896(%rsp), %zmm0
	vextracti64x4	$1, %zmm0, %ymm1
	vpxorq	%ymm1, %ymm0, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vmovdqa64	960(%rsp), %zmm2
	vextracti64x4	$1, %zmm2, %ymm3
	vpxorq	%ymm3, %ymm2, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpunpcklqdq	%xmm2, %xmm0, %xmm0
	vpclmulqdq	$0, %xmm0, %xmm0, %xmm10
	vpclmulqdq	$17, %xmm0, %xmm0, %xmm11
	vmovdqa64	1024(%rsp), %zmm0
	vextracti64x4	$1, %zmm0, %ymm1
	vpxorq	%ymm1, %ymm0, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vmovdqa64	1088(%rsp), %zmm2
	vextracti64x4	$1, %zmm2, %ymm3
	vpxorq	%ymm3, %ymm2, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpunpcklqdq	%xmm2, %xmm0, %xmm0
	vpclmulqdq	$0, %xmm0, %xmm0, %xmm12
	vpclmulqdq	$17, %xmm0, %xmm0, %xmm13
	vmovdqa64	1152(%rsp), %zmm0
	vextracti64x4	$1, %zmm0, %ymm1
	vpxorq	%ymm1, %ymm0, %ymm0
	vextracti128	$1, %ymm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpxor	%xmm1, %xmm0, %xmm0
	vmovdqa64	1216(%rsp), %zmm2
	vextracti64x4	$1, %zmm2, %ymm3
	vpxorq	%ymm3, %ymm2, %ymm2
	vextracti128	$1, %ymm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpsrldq	$8, %xmm2, %xmm3
	vpxor	%xmm3, %xmm2, %xmm2
	vpunpcklqdq	%xmm2, %xmm0, %xmm0
	vpclmulqdq	$0, %xmm0, %xmm0, %xmm14
	vpclmulqdq	$17, %xmm0, %xmm0, %xmm15
	vmovdqu	0(%r13), %xmm6
	vpxor	%xmm6, %xmm8, %xmm0
	vpxor	0(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 0(%rbx)
	vpxor	16(%rbx), %xmm9, %xmm1
	vmovdqu	%xmm1, 16(%rbx)
	vpxor	%xmm6, %xmm12, %xmm0
	vpxor	64(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 64(%rbx)
	vpxor	80(%rbx), %xmm13, %xmm1
	vmovdqu	%xmm1, 80(%rbx)
	vpxor	%xmm6, %xmm10, %xmm0
	vpxor	128(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 128(%rbx)
	vpxor	144(%rbx), %xmm11, %xmm1
	vmovdqu	%xmm1, 144(%rbx)
	vpxor	%xmm8, %xmm10, %xmm0
	vpxor	32(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 32(%rbx)
	vpxor	%xmm9, %xmm11, %xmm1
	vpxor	48(%rbx), %xmm1, %xmm1
	vmovdqu	%xmm1, 48(%rbx)
	vpxor	%xmm12, %xmm14, %xmm0
	vpxor	96(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 96(%rbx)
	vpxor	%xmm13, %xmm15, %xmm1
	vpxor	112(%rbx), %xmm1, %xmm1
	vmovdqu	%xmm1, 112(%rbx)
	vpxor	%xmm8, %xmm12, %xmm0
	vpxor	160(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 160(%rbx)
	vpxor	%xmm9, %xmm13, %xmm1
	vpxor	176(%rbx), %xmm1, %xmm1
	vmovdqu	%xmm1, 176(%rbx)
	vpxor	%xmm10, %xmm14, %xmm0
	vpxor	192(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 192(%rbx)
	vpxor	%xmm11, %xmm15, %xmm1
	vpxor	208(%rbx), %xmm1, %xmm1
	vmovdqu	%xmm1, 208(%rbx)
	vpxor	%xmm8, %xmm10, %xmm0
	vpxor	%xmm12, %xmm14, %xmm2
	vpxor	%xmm2, %xmm0, %xmm0
	vpxor	224(%rbx), %xmm0, %xmm0
	vmovdqu	%xmm0, 224(%rbx)
	vpxor	%xmm9, %xmm11, %xmm1
	vpxor	%xmm13, %xmm15, %xmm3
	vpxor	%xmm3, %xmm1, %xmm1
	vpxor	240(%rbx), %xmm1, %xmm1
	vmovdqu	%xmm1, 240(%rbx)
	leaq	-40(%rbp), %rsp
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbx
	popq	%rbp
	vzeroupper
	retq
	.p2align	4
.Lc5c_split4:
	vmovdqu64	0(%rdi), %zmm13
	vmovdqu64	64(%rdi), %zmm14
	vmovdqu64	128(%rdi), %zmm15
	vmovdqu64	192(%rdi), %zmm16
	addq	$256, %rdi
	vmovdqu64	(%r8,%rax), %zmm8
	vmovdqu64	12800(%r8,%rax), %zmm9
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm0
	vpxorq	%zmm10, %zmm0, %zmm0
	vpsrldq	$8, %zmm0, %zmm1
	vpxorq	%zmm11, %zmm1, %zmm1
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm8
	vpxorq	%zmm10, %zmm8, %zmm8
	vpsrldq	$8, %zmm8, %zmm9
	vpxorq	%zmm11, %zmm9, %zmm9
	vpunpcklqdq	%zmm8, %zmm0, %zmm0
	vpunpcklqdq	%zmm9, %zmm1, %zmm1
	vmovdqu64	(%r9,%rax), %zmm8
	vmovdqu64	12800(%r9,%rax), %zmm9
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm2
	vpxorq	%zmm10, %zmm2, %zmm2
	vpsrldq	$8, %zmm2, %zmm3
	vpxorq	%zmm11, %zmm3, %zmm3
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm8
	vpxorq	%zmm10, %zmm8, %zmm8
	vpsrldq	$8, %zmm8, %zmm9
	vpxorq	%zmm11, %zmm9, %zmm9
	vpunpcklqdq	%zmm8, %zmm2, %zmm2
	vpunpcklqdq	%zmm9, %zmm3, %zmm3
	vmovdqu64	(%r10,%rax), %zmm8
	vmovdqu64	12800(%r10,%rax), %zmm9
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm4
	vpxorq	%zmm10, %zmm4, %zmm4
	vpsrldq	$8, %zmm4, %zmm5
	vpxorq	%zmm11, %zmm5, %zmm5
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm8
	vpxorq	%zmm10, %zmm8, %zmm8
	vpsrldq	$8, %zmm8, %zmm9
	vpxorq	%zmm11, %zmm9, %zmm9
	vpunpcklqdq	%zmm8, %zmm4, %zmm4
	vpunpcklqdq	%zmm9, %zmm5, %zmm5
	vmovdqu64	(%r12,%rax), %zmm8
	vmovdqu64	12800(%r12,%rax), %zmm9
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm6
	vpxorq	%zmm10, %zmm6, %zmm6
	vpsrldq	$8, %zmm6, %zmm7
	vpxorq	%zmm11, %zmm7, %zmm7
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm10, %zmm10
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm11
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm12
	vpxorq	%zmm12, %zmm11, %zmm11
	vpclmulqdq	$1, %zmm17, %zmm11, %zmm8
	vpxorq	%zmm10, %zmm8, %zmm8
	vpsrldq	$8, %zmm8, %zmm9
	vpxorq	%zmm11, %zmm9, %zmm9
	vpunpcklqdq	%zmm8, %zmm6, %zmm6
	vpunpcklqdq	%zmm9, %zmm7, %zmm7
	retq
	.p2align	4
.Lc5c_quad8:
	vmovdqa64	0(%rdx), %zmm8
	vmovdqa64	64(%rdx), %zmm9
	vmovdqa64	128(%rdx), %zmm10
	vmovdqa64	192(%rdx), %zmm11
	vpxorq	0(%rcx), %zmm0, %zmm12
	vpxorq	64(%rcx), %zmm1, %zmm13
	vpxorq	0(%r15), %zmm8, %zmm14
	vpxorq	64(%r15), %zmm9, %zmm15
	vpclmulqdq	$0, %zmm14, %zmm12, %zmm16
	vpclmulqdq	$17, %zmm14, %zmm12, %zmm18
	vpxorq	%zmm12, %zmm13, %zmm19
	vpxorq	%zmm14, %zmm15, %zmm12
	vpternlogq	$150, %zmm16, %zmm18, %zmm20
	vpclmulqdq	$0, %zmm15, %zmm13, %zmm16
	vpclmulqdq	$17, %zmm15, %zmm13, %zmm18
	vpternlogq	$150, %zmm16, %zmm18, %zmm22
	vpclmulqdq	$0, %zmm12, %zmm19, %zmm16
	vpclmulqdq	$17, %zmm12, %zmm19, %zmm18
	vpternlogq	$150, %zmm16, %zmm18, %zmm21
	vpxorq	0(%rcx), %zmm2, %zmm12
	vpxorq	64(%rcx), %zmm3, %zmm13
	vpxorq	0(%r15), %zmm10, %zmm14
	vpxorq	64(%r15), %zmm11, %zmm15
	vpclmulqdq	$0, %zmm14, %zmm12, %zmm16
	vpclmulqdq	$17, %zmm14, %zmm12, %zmm18
	vpxorq	%zmm12, %zmm13, %zmm19
	vpxorq	%zmm14, %zmm15, %zmm12
	vpternlogq	$150, 8(%rsp), %zmm18, %zmm16
	vmovdqa64	%zmm16, 8(%rsp)
	vpclmulqdq	$0, %zmm15, %zmm13, %zmm16
	vpclmulqdq	$17, %zmm15, %zmm13, %zmm18
	vpternlogq	$150, 136(%rsp), %zmm18, %zmm16
	vmovdqa64	%zmm16, 136(%rsp)
	vpclmulqdq	$0, %zmm12, %zmm19, %zmm16
	vpclmulqdq	$17, %zmm12, %zmm19, %zmm18
	vpternlogq	$150, 72(%rsp), %zmm18, %zmm16
	vmovdqa64	%zmm16, 72(%rsp)
	vpxorq	%zmm0, %zmm2, %zmm12
	vpxorq	%zmm1, %zmm3, %zmm13
	vpxorq	%zmm8, %zmm10, %zmm14
	vpxorq	%zmm9, %zmm11, %zmm15
	vpclmulqdq	$0, %zmm14, %zmm12, %zmm16
	vpclmulqdq	$17, %zmm14, %zmm12, %zmm18
	vpxorq	%zmm12, %zmm13, %zmm19
	vpxorq	%zmm14, %zmm15, %zmm12
	vpternlogq	$150, %zmm16, %zmm18, %zmm23
	vpclmulqdq	$0, %zmm15, %zmm13, %zmm16
	vpclmulqdq	$17, %zmm15, %zmm13, %zmm18
	vpternlogq	$150, %zmm16, %zmm18, %zmm25
	vpclmulqdq	$0, %zmm12, %zmm19, %zmm16
	vpclmulqdq	$17, %zmm12, %zmm19, %zmm18
	vpternlogq	$150, %zmm16, %zmm18, %zmm24
	vpxorq	%zmm4, %zmm0, %zmm0
	vpxorq	%zmm5, %zmm1, %zmm1
	vpxorq	256(%rdx), %zmm8, %zmm8
	vpxorq	320(%rdx), %zmm9, %zmm9
	vpclmulqdq	$0, %zmm8, %zmm0, %zmm12
	vpclmulqdq	$17, %zmm8, %zmm0, %zmm13
	vpxorq	%zmm0, %zmm1, %zmm14
	vpxorq	%zmm8, %zmm9, %zmm15
	vpternlogq	$150, 200(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 200(%rsp)
	vpclmulqdq	$0, %zmm9, %zmm1, %zmm12
	vpclmulqdq	$17, %zmm9, %zmm1, %zmm13
	vpternlogq	$150, 328(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 328(%rsp)
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, 264(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 264(%rsp)
	vpxorq	%zmm6, %zmm2, %zmm2
	vpxorq	%zmm7, %zmm3, %zmm3
	vpxorq	384(%rdx), %zmm10, %zmm10
	vpxorq	448(%rdx), %zmm11, %zmm11
	vpclmulqdq	$0, %zmm10, %zmm2, %zmm12
	vpclmulqdq	$17, %zmm10, %zmm2, %zmm13
	vpxorq	%zmm2, %zmm3, %zmm14
	vpxorq	%zmm10, %zmm11, %zmm15
	vpternlogq	$150, 392(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 392(%rsp)
	vpclmulqdq	$0, %zmm11, %zmm3, %zmm12
	vpclmulqdq	$17, %zmm11, %zmm3, %zmm13
	vpternlogq	$150, 520(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 520(%rsp)
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, 456(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 456(%rsp)
	vpxorq	%zmm2, %zmm0, %zmm0
	vpxorq	%zmm3, %zmm1, %zmm1
	vpxorq	%zmm10, %zmm8, %zmm8
	vpxorq	%zmm11, %zmm9, %zmm9
	vpclmulqdq	$0, %zmm8, %zmm0, %zmm12
	vpclmulqdq	$17, %zmm8, %zmm0, %zmm13
	vpxorq	%zmm0, %zmm1, %zmm14
	vpxorq	%zmm8, %zmm9, %zmm15
	vpternlogq	$150, 584(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 584(%rsp)
	vpclmulqdq	$0, %zmm9, %zmm1, %zmm12
	vpclmulqdq	$17, %zmm9, %zmm1, %zmm13
	vpternlogq	$150, 712(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 712(%rsp)
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, 648(%rsp), %zmm13, %zmm12
	vmovdqa64	%zmm12, 648(%rsp)
	vmovdqa64	256(%rdx), %zmm0
	vmovdqa64	320(%rdx), %zmm1
	vmovdqa64	384(%rdx), %zmm2
	vmovdqa64	448(%rdx), %zmm3
	vpxorq	0(%rcx), %zmm4, %zmm12
	vpxorq	64(%rcx), %zmm5, %zmm13
	vpxorq	0(%r15), %zmm0, %zmm14
	vpxorq	64(%r15), %zmm1, %zmm15
	vpclmulqdq	$0, %zmm14, %zmm12, %zmm16
	vpclmulqdq	$17, %zmm14, %zmm12, %zmm18
	vpxorq	%zmm12, %zmm13, %zmm19
	vpxorq	%zmm14, %zmm15, %zmm12
	vpternlogq	$150, %zmm16, %zmm18, %zmm26
	vpclmulqdq	$0, %zmm15, %zmm13, %zmm16
	vpclmulqdq	$17, %zmm15, %zmm13, %zmm18
	vpternlogq	$150, %zmm16, %zmm18, %zmm28
	vpclmulqdq	$0, %zmm12, %zmm19, %zmm16
	vpclmulqdq	$17, %zmm12, %zmm19, %zmm18
	vpternlogq	$150, %zmm16, %zmm18, %zmm27
	vpxorq	%zmm6, %zmm4, %zmm4
	vpxorq	%zmm7, %zmm5, %zmm5
	vpxorq	%zmm2, %zmm0, %zmm0
	vpxorq	%zmm3, %zmm1, %zmm1
	vpclmulqdq	$0, %zmm0, %zmm4, %zmm12
	vpclmulqdq	$17, %zmm0, %zmm4, %zmm13
	vpxorq	%zmm4, %zmm5, %zmm14
	vpxorq	%zmm0, %zmm1, %zmm15
	vpternlogq	$150, %zmm12, %zmm13, %zmm29
	vpclmulqdq	$0, %zmm1, %zmm5, %zmm12
	vpclmulqdq	$17, %zmm1, %zmm5, %zmm13
	vpternlogq	$150, %zmm12, %zmm13, %zmm31
	vpclmulqdq	$0, %zmm15, %zmm14, %zmm12
	vpclmulqdq	$17, %zmm15, %zmm14, %zmm13
	vpternlogq	$150, %zmm12, %zmm13, %zmm30
	retq
.Lc5c_end:
	.size	rf_chi_quad_cycle5, .Lc5c_end-rf_chi_quad_cycle5
	.cfi_endproc
	.section	.note.GNU-stack,"",@progbits
