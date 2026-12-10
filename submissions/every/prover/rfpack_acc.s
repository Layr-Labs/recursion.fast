	.text
	# Zero-spill Zen 4 AVX-512 replacement for pack_products_gfni .LBB400_63/.LBB400_64.
	# Eliminates 29 ZMM spills + 26 ZMM reloads (55 stack ops/iter x 24 iters = 1320 stack ops/block).
	# Signature: void rf_pack_acc_v4(const void *src, void *dst_plus_1984, const void *w16)
	.p2align 5
	.globl rf_pack_acc_v4
	.hidden rf_pack_acc_v4
	.type rf_pack_acc_v4, @function
rf_pack_acc_v4:
	vbroadcasti32x4	(%rdx), %zmm0
	vpshufd	$238, %zmm0, %zmm1
	vpxorq	%zmm0, %zmm1, %zmm1
	xorl	%eax, %eax
	.p2align 4
.Lrf_pack_acc_loop:
	vmovdqu64	(%rdi,%rax), %zmm2
	vpunpcklbw	64(%rdi,%rax), %zmm2, %zmm2
	vmovdqu64	512(%rdi,%rax), %zmm3
	vpunpcklbw	576(%rdi,%rax), %zmm3, %zmm3
	vmovdqu64	256(%rdi,%rax), %zmm4
	vpunpcklbw	320(%rdi,%rax), %zmm4, %zmm4
	vmovdqu64	768(%rdi,%rax), %zmm5
	vpunpcklbw	832(%rdi,%rax), %zmm5, %zmm5
	vmovdqu64	128(%rdi,%rax), %zmm6
	vpunpcklbw	192(%rdi,%rax), %zmm6, %zmm6
	vmovdqu64	640(%rdi,%rax), %zmm7
	vpunpcklbw	704(%rdi,%rax), %zmm7, %zmm7
	vmovdqu64	384(%rdi,%rax), %zmm8
	vpunpcklbw	448(%rdi,%rax), %zmm8, %zmm8
	vmovdqu64	896(%rdi,%rax), %zmm9
	vpunpcklbw	960(%rdi,%rax), %zmm9, %zmm9
	vpunpcklwd	%zmm6, %zmm2, %zmm10
	vpunpcklwd	%zmm7, %zmm3, %zmm11
	vpunpcklwd	%zmm8, %zmm4, %zmm12
	vpunpcklwd	%zmm9, %zmm5, %zmm13
	vpunpckldq	%zmm12, %zmm10, %zmm14
	vpunpckldq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-1984(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-1856(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -1984(%rsi,%rax,2)
	vmovdqu64	%zmm29, -1856(%rsi,%rax,2)
	vpternlogq	$150, -1920(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -1792(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -1920(%rsi,%rax,2)
	vmovdqu64	%zmm27, -1792(%rsi,%rax,2)
	vpunpckhdq	%zmm12, %zmm10, %zmm14
	vpunpckhdq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-1728(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-1600(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -1728(%rsi,%rax,2)
	vmovdqu64	%zmm29, -1600(%rsi,%rax,2)
	vpternlogq	$150, -1664(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -1536(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -1664(%rsi,%rax,2)
	vmovdqu64	%zmm27, -1536(%rsi,%rax,2)
	vpunpckhwd	%zmm6, %zmm2, %zmm10
	vpunpckhwd	%zmm7, %zmm3, %zmm11
	vpunpckhwd	%zmm8, %zmm4, %zmm12
	vpunpckhwd	%zmm9, %zmm5, %zmm13
	vpunpckldq	%zmm12, %zmm10, %zmm14
	vpunpckldq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-1472(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-1344(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -1472(%rsi,%rax,2)
	vmovdqu64	%zmm29, -1344(%rsi,%rax,2)
	vpternlogq	$150, -1408(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -1280(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -1408(%rsi,%rax,2)
	vmovdqu64	%zmm27, -1280(%rsi,%rax,2)
	vpunpckhdq	%zmm12, %zmm10, %zmm14
	vpunpckhdq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-1216(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-1088(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -1216(%rsi,%rax,2)
	vmovdqu64	%zmm29, -1088(%rsi,%rax,2)
	vpternlogq	$150, -1152(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -1024(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -1152(%rsi,%rax,2)
	vmovdqu64	%zmm27, -1024(%rsi,%rax,2)
	vmovdqu64	(%rdi,%rax), %zmm2
	vpunpckhbw	64(%rdi,%rax), %zmm2, %zmm2
	vmovdqu64	512(%rdi,%rax), %zmm3
	vpunpckhbw	576(%rdi,%rax), %zmm3, %zmm3
	vmovdqu64	256(%rdi,%rax), %zmm4
	vpunpckhbw	320(%rdi,%rax), %zmm4, %zmm4
	vmovdqu64	768(%rdi,%rax), %zmm5
	vpunpckhbw	832(%rdi,%rax), %zmm5, %zmm5
	vmovdqu64	128(%rdi,%rax), %zmm6
	vpunpckhbw	192(%rdi,%rax), %zmm6, %zmm6
	vmovdqu64	640(%rdi,%rax), %zmm7
	vpunpckhbw	704(%rdi,%rax), %zmm7, %zmm7
	vmovdqu64	384(%rdi,%rax), %zmm8
	vpunpckhbw	448(%rdi,%rax), %zmm8, %zmm8
	vmovdqu64	896(%rdi,%rax), %zmm9
	vpunpckhbw	960(%rdi,%rax), %zmm9, %zmm9
	vpunpcklwd	%zmm6, %zmm2, %zmm10
	vpunpcklwd	%zmm7, %zmm3, %zmm11
	vpunpcklwd	%zmm8, %zmm4, %zmm12
	vpunpcklwd	%zmm9, %zmm5, %zmm13
	vpunpckldq	%zmm12, %zmm10, %zmm14
	vpunpckldq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-960(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-832(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -960(%rsi,%rax,2)
	vmovdqu64	%zmm29, -832(%rsi,%rax,2)
	vpternlogq	$150, -896(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -768(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -896(%rsi,%rax,2)
	vmovdqu64	%zmm27, -768(%rsi,%rax,2)
	vpunpckhdq	%zmm12, %zmm10, %zmm14
	vpunpckhdq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-704(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-576(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -704(%rsi,%rax,2)
	vmovdqu64	%zmm29, -576(%rsi,%rax,2)
	vpternlogq	$150, -640(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -512(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -640(%rsi,%rax,2)
	vmovdqu64	%zmm27, -512(%rsi,%rax,2)
	vpunpckhwd	%zmm6, %zmm2, %zmm10
	vpunpckhwd	%zmm7, %zmm3, %zmm11
	vpunpckhwd	%zmm8, %zmm4, %zmm12
	vpunpckhwd	%zmm9, %zmm5, %zmm13
	vpunpckldq	%zmm12, %zmm10, %zmm14
	vpunpckldq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-448(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-320(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -448(%rsi,%rax,2)
	vmovdqu64	%zmm29, -320(%rsi,%rax,2)
	vpternlogq	$150, -384(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, -256(%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -384(%rsi,%rax,2)
	vmovdqu64	%zmm27, -256(%rsi,%rax,2)
	vpunpckhdq	%zmm12, %zmm10, %zmm14
	vpunpckhdq	%zmm13, %zmm11, %zmm15
	vpunpcklqdq	%zmm15, %zmm14, %zmm16
	vpunpckhqdq	%zmm15, %zmm14, %zmm17
	vpshufd	$238, %zmm16, %zmm18
	vpshufd	$238, %zmm17, %zmm19
	vpxorq	%zmm14, %zmm18, %zmm18
	vpxorq	%zmm17, %zmm19, %zmm19
	vpclmulqdq	$17, %zmm0, %zmm16, %zmm20
	vpclmulqdq	$0, %zmm1, %zmm18, %zmm21
	vpclmulqdq	$0, %zmm0, %zmm14, %zmm22
	vpclmulqdq	$17, %zmm0, %zmm17, %zmm23
	vpclmulqdq	$0, %zmm1, %zmm19, %zmm24
	vpclmulqdq	$0, %zmm0, %zmm17, %zmm25
	vpsrlq	$63, %zmm20, %zmm26
	vpsrlq	$63, %zmm23, %zmm27
	vpslldq	$8, %zmm26, %zmm26
	vpslldq	$8, %zmm27, %zmm27
	vpaddq	%zmm20, %zmm20, %zmm28
	vpaddq	%zmm23, %zmm23, %zmm29
	vpxorq	%zmm20, %zmm22, %zmm22
	vpxorq	%zmm23, %zmm25, %zmm25
	vpternlogq	$54, %zmm28, %zmm21, %zmm26
	vpternlogq	$54, %zmm29, %zmm24, %zmm27
	vpxorq	-192(%rsi,%rax,2), %zmm22, %zmm28
	vpxorq	-64(%rsi,%rax,2), %zmm25, %zmm29
	vmovdqu64	%zmm28, -192(%rsi,%rax,2)
	vmovdqu64	%zmm29, -64(%rsi,%rax,2)
	vpternlogq	$150, -128(%rsi,%rax,2), %zmm22, %zmm26
	vpternlogq	$150, (%rsi,%rax,2), %zmm25, %zmm27
	vmovdqu64	%zmm26, -128(%rsi,%rax,2)
	vmovdqu64	%zmm27, (%rsi,%rax,2)
	addq	$1024, %rax
	cmpq	$24576, %rax
	jne	.Lrf_pack_acc_loop
	vzeroupper
	ret
	.size rf_pack_acc_v4, .-rf_pack_acc_v4
	.section	".note.GNU-stack","",@progbits
