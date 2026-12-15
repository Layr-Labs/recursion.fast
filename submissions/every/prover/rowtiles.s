	.text
	.p2align 6
	.globl rf_tile_v4p
	.hidden rf_tile_v4p
	.type rf_tile_v4p,@function
rf_tile_v4p:
	.cfi_startproc
	movl $50, %r9d
	movl $12800, %r11d
	pushq %rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq %rsp, %rbp
	.cfi_def_cfa_register %rbp
	andq $-64, %rsp
	subq $2048, %rsp
	.p2align 5
.Lrf_tile_v4p_block:
	vmovdqu64 0(%rsi), %zmm0
	vmovdqu64 64(%rsi), %zmm1
	vmovdqu64 128(%rsi), %zmm2
	vmovdqu64 192(%rsi), %zmm3
	vmovdqu64 256(%rsi), %zmm4
	vmovdqu64 320(%rsi), %zmm5
	vmovdqu64 384(%rsi), %zmm6
	vmovdqu64 448(%rsi), %zmm7
	vmovdqu64 512(%rsi), %zmm8
	vmovdqu64 576(%rsi), %zmm9
	vmovdqu64 640(%rsi), %zmm10
	vmovdqu64 704(%rsi), %zmm11
	vmovdqu64 768(%rsi), %zmm12
	vmovdqu64 832(%rsi), %zmm13
	vmovdqu64 896(%rsi), %zmm14
	vmovdqu64 960(%rsi), %zmm15
	vpunpcklbw %zmm1, %zmm0, %zmm16
	vpunpckhbw %zmm1, %zmm0, %zmm17
	vpunpcklbw %zmm3, %zmm2, %zmm18
	vpunpckhbw %zmm3, %zmm2, %zmm19
	vpunpcklbw %zmm5, %zmm4, %zmm20
	vpunpckhbw %zmm5, %zmm4, %zmm21
	vpunpcklbw %zmm7, %zmm6, %zmm22
	vpunpckhbw %zmm7, %zmm6, %zmm23
	vpunpcklbw %zmm9, %zmm8, %zmm24
	vpunpckhbw %zmm9, %zmm8, %zmm25
	vpunpcklbw %zmm11, %zmm10, %zmm26
	vpunpckhbw %zmm11, %zmm10, %zmm27
	vpunpcklbw %zmm13, %zmm12, %zmm28
	vpunpckhbw %zmm13, %zmm12, %zmm29
	vpunpcklbw %zmm15, %zmm14, %zmm30
	vpunpckhbw %zmm15, %zmm14, %zmm31
	vpunpcklwd %zmm18, %zmm16, %zmm0
	vpunpckhwd %zmm18, %zmm16, %zmm2
	vpunpcklwd %zmm19, %zmm17, %zmm1
	vpunpckhwd %zmm19, %zmm17, %zmm3
	vpunpcklwd %zmm22, %zmm20, %zmm4
	vpunpckhwd %zmm22, %zmm20, %zmm6
	vpunpcklwd %zmm23, %zmm21, %zmm5
	vpunpckhwd %zmm23, %zmm21, %zmm7
	vpunpcklwd %zmm26, %zmm24, %zmm8
	vpunpckhwd %zmm26, %zmm24, %zmm10
	vpunpcklwd %zmm27, %zmm25, %zmm9
	vpunpckhwd %zmm27, %zmm25, %zmm11
	vpunpcklwd %zmm30, %zmm28, %zmm12
	vpunpckhwd %zmm30, %zmm28, %zmm14
	vpunpcklwd %zmm31, %zmm29, %zmm13
	vpunpckhwd %zmm31, %zmm29, %zmm15
	vpunpckldq %zmm4, %zmm0, %zmm16
	vpunpckhdq %zmm4, %zmm0, %zmm20
	vpunpckldq %zmm5, %zmm1, %zmm17
	vpunpckhdq %zmm5, %zmm1, %zmm21
	vpunpckldq %zmm6, %zmm2, %zmm18
	vpunpckhdq %zmm6, %zmm2, %zmm22
	vpunpckldq %zmm7, %zmm3, %zmm19
	vpunpckhdq %zmm7, %zmm3, %zmm23
	vpunpckldq %zmm12, %zmm8, %zmm24
	vpunpckhdq %zmm12, %zmm8, %zmm28
	vpunpckldq %zmm13, %zmm9, %zmm25
	vpunpckhdq %zmm13, %zmm9, %zmm29
	vpunpckldq %zmm14, %zmm10, %zmm26
	vpunpckhdq %zmm14, %zmm10, %zmm30
	vpunpckldq %zmm15, %zmm11, %zmm27
	vpunpckhdq %zmm15, %zmm11, %zmm31
	vpunpcklqdq %zmm24, %zmm16, %zmm0
	vpunpckhqdq %zmm24, %zmm16, %zmm8
	vpunpcklqdq %zmm25, %zmm17, %zmm1
	vpunpckhqdq %zmm25, %zmm17, %zmm9
	vpunpcklqdq %zmm26, %zmm18, %zmm2
	vpunpckhqdq %zmm26, %zmm18, %zmm10
	vpunpcklqdq %zmm27, %zmm19, %zmm3
	vpunpckhqdq %zmm27, %zmm19, %zmm11
	vpunpcklqdq %zmm28, %zmm20, %zmm4
	vpunpckhqdq %zmm28, %zmm20, %zmm12
	vpunpcklqdq %zmm29, %zmm21, %zmm5
	vpunpckhqdq %zmm29, %zmm21, %zmm13
	vpunpcklqdq %zmm30, %zmm22, %zmm6
	vpunpckhqdq %zmm30, %zmm22, %zmm14
	vpunpcklqdq %zmm31, %zmm23, %zmm7
	vpunpckhqdq %zmm31, %zmm23, %zmm15
	vmovdqa64 %zmm0, 0(%rsp)
	vmovdqa64 %zmm8, 64(%rsp)
	vmovdqa64 %zmm4, 128(%rsp)
	vmovdqa64 %zmm12, 192(%rsp)
	vmovdqa64 %zmm2, 256(%rsp)
	vmovdqa64 %zmm10, 320(%rsp)
	vmovdqa64 %zmm6, 384(%rsp)
	vmovdqa64 %zmm14, 448(%rsp)
	vmovdqa64 %zmm1, 512(%rsp)
	vmovdqa64 %zmm9, 576(%rsp)
	vmovdqa64 %zmm5, 640(%rsp)
	vmovdqa64 %zmm13, 704(%rsp)
	vmovdqa64 %zmm3, 768(%rsp)
	vmovdqa64 %zmm11, 832(%rsp)
	vmovdqa64 %zmm7, 896(%rsp)
	vmovdqa64 %zmm15, 960(%rsp)
	vmovdqu64 1024(%rsi), %zmm0
	vmovdqu64 1088(%rsi), %zmm1
	vmovdqu64 1152(%rsi), %zmm2
	vmovdqu64 1216(%rsi), %zmm3
	vmovdqu64 1280(%rsi), %zmm4
	vmovdqu64 1344(%rsi), %zmm5
	vmovdqu64 1408(%rsi), %zmm6
	vmovdqu64 1472(%rsi), %zmm7
	vmovdqu64 1536(%rsi), %zmm8
	vmovdqu64 1600(%rsi), %zmm9
	vmovdqu64 1664(%rsi), %zmm10
	vmovdqu64 1728(%rsi), %zmm11
	vmovdqu64 1792(%rsi), %zmm12
	vmovdqu64 1856(%rsi), %zmm13
	vmovdqu64 1920(%rsi), %zmm14
	vmovdqu64 1984(%rsi), %zmm15
	vpunpcklbw %zmm1, %zmm0, %zmm16
	vpunpckhbw %zmm1, %zmm0, %zmm17
	vpunpcklbw %zmm3, %zmm2, %zmm18
	vpunpckhbw %zmm3, %zmm2, %zmm19
	vpunpcklbw %zmm5, %zmm4, %zmm20
	vpunpckhbw %zmm5, %zmm4, %zmm21
	vpunpcklbw %zmm7, %zmm6, %zmm22
	vpunpckhbw %zmm7, %zmm6, %zmm23
	vpunpcklbw %zmm9, %zmm8, %zmm24
	vpunpckhbw %zmm9, %zmm8, %zmm25
	vpunpcklbw %zmm11, %zmm10, %zmm26
	vpunpckhbw %zmm11, %zmm10, %zmm27
	vpunpcklbw %zmm13, %zmm12, %zmm28
	vpunpckhbw %zmm13, %zmm12, %zmm29
	vpunpcklbw %zmm15, %zmm14, %zmm30
	vpunpckhbw %zmm15, %zmm14, %zmm31
	vpunpcklwd %zmm18, %zmm16, %zmm0
	vpunpckhwd %zmm18, %zmm16, %zmm2
	vpunpcklwd %zmm19, %zmm17, %zmm1
	vpunpckhwd %zmm19, %zmm17, %zmm3
	vpunpcklwd %zmm22, %zmm20, %zmm4
	vpunpckhwd %zmm22, %zmm20, %zmm6
	vpunpcklwd %zmm23, %zmm21, %zmm5
	vpunpckhwd %zmm23, %zmm21, %zmm7
	vpunpcklwd %zmm26, %zmm24, %zmm8
	vpunpckhwd %zmm26, %zmm24, %zmm10
	vpunpcklwd %zmm27, %zmm25, %zmm9
	vpunpckhwd %zmm27, %zmm25, %zmm11
	vpunpcklwd %zmm30, %zmm28, %zmm12
	vpunpckhwd %zmm30, %zmm28, %zmm14
	vpunpcklwd %zmm31, %zmm29, %zmm13
	vpunpckhwd %zmm31, %zmm29, %zmm15
	vpunpckldq %zmm4, %zmm0, %zmm16
	vpunpckhdq %zmm4, %zmm0, %zmm20
	vpunpckldq %zmm5, %zmm1, %zmm17
	vpunpckhdq %zmm5, %zmm1, %zmm21
	vpunpckldq %zmm6, %zmm2, %zmm18
	vpunpckhdq %zmm6, %zmm2, %zmm22
	vpunpckldq %zmm7, %zmm3, %zmm19
	vpunpckhdq %zmm7, %zmm3, %zmm23
	vpunpckldq %zmm12, %zmm8, %zmm24
	vpunpckhdq %zmm12, %zmm8, %zmm28
	vpunpckldq %zmm13, %zmm9, %zmm25
	vpunpckhdq %zmm13, %zmm9, %zmm29
	vpunpckldq %zmm14, %zmm10, %zmm26
	vpunpckhdq %zmm14, %zmm10, %zmm30
	vpunpckldq %zmm15, %zmm11, %zmm27
	vpunpckhdq %zmm15, %zmm11, %zmm31
	vpunpcklqdq %zmm24, %zmm16, %zmm0
	vpunpckhqdq %zmm24, %zmm16, %zmm8
	vpunpcklqdq %zmm25, %zmm17, %zmm1
	vpunpckhqdq %zmm25, %zmm17, %zmm9
	vpunpcklqdq %zmm26, %zmm18, %zmm2
	vpunpckhqdq %zmm26, %zmm18, %zmm10
	vpunpcklqdq %zmm27, %zmm19, %zmm3
	vpunpckhqdq %zmm27, %zmm19, %zmm11
	vpunpcklqdq %zmm28, %zmm20, %zmm4
	vpunpckhqdq %zmm28, %zmm20, %zmm12
	vpunpcklqdq %zmm29, %zmm21, %zmm5
	vpunpckhqdq %zmm29, %zmm21, %zmm13
	vpunpcklqdq %zmm30, %zmm22, %zmm6
	vpunpckhqdq %zmm30, %zmm22, %zmm14
	vpunpcklqdq %zmm31, %zmm23, %zmm7
	vpunpckhqdq %zmm31, %zmm23, %zmm15
	vmovdqa64 0(%rsp), %zmm16
	vshufi64x2 $136, %zmm0, %zmm16, %zmm17
	vshufi64x2 $221, %zmm0, %zmm16, %zmm18
	vmovdqa64 %zmm17, 0(%rsp)
	vmovdqa64 %zmm18, 1024(%rsp)
	vmovdqa64 64(%rsp), %zmm16
	vshufi64x2 $136, %zmm8, %zmm16, %zmm17
	vshufi64x2 $221, %zmm8, %zmm16, %zmm18
	vmovdqa64 %zmm17, 64(%rsp)
	vmovdqa64 %zmm18, 1088(%rsp)
	vmovdqa64 128(%rsp), %zmm16
	vshufi64x2 $136, %zmm4, %zmm16, %zmm17
	vshufi64x2 $221, %zmm4, %zmm16, %zmm18
	vmovdqa64 %zmm17, 128(%rsp)
	vmovdqa64 %zmm18, 1152(%rsp)
	vmovdqa64 192(%rsp), %zmm16
	vshufi64x2 $136, %zmm12, %zmm16, %zmm17
	vshufi64x2 $221, %zmm12, %zmm16, %zmm18
	vmovdqa64 %zmm17, 192(%rsp)
	vmovdqa64 %zmm18, 1216(%rsp)
	vmovdqa64 256(%rsp), %zmm16
	vshufi64x2 $136, %zmm2, %zmm16, %zmm17
	vshufi64x2 $221, %zmm2, %zmm16, %zmm18
	vmovdqa64 %zmm17, 256(%rsp)
	vmovdqa64 %zmm18, 1280(%rsp)
	vmovdqa64 320(%rsp), %zmm16
	vshufi64x2 $136, %zmm10, %zmm16, %zmm17
	vshufi64x2 $221, %zmm10, %zmm16, %zmm18
	vmovdqa64 %zmm17, 320(%rsp)
	vmovdqa64 %zmm18, 1344(%rsp)
	vmovdqa64 384(%rsp), %zmm16
	vshufi64x2 $136, %zmm6, %zmm16, %zmm17
	vshufi64x2 $221, %zmm6, %zmm16, %zmm18
	vmovdqa64 %zmm17, 384(%rsp)
	vmovdqa64 %zmm18, 1408(%rsp)
	vmovdqa64 448(%rsp), %zmm16
	vshufi64x2 $136, %zmm14, %zmm16, %zmm17
	vshufi64x2 $221, %zmm14, %zmm16, %zmm18
	vmovdqa64 %zmm17, 448(%rsp)
	vmovdqa64 %zmm18, 1472(%rsp)
	vmovdqa64 512(%rsp), %zmm16
	vshufi64x2 $136, %zmm1, %zmm16, %zmm17
	vshufi64x2 $221, %zmm1, %zmm16, %zmm18
	vmovdqa64 %zmm17, 512(%rsp)
	vmovdqa64 %zmm18, 1536(%rsp)
	vmovdqa64 576(%rsp), %zmm16
	vshufi64x2 $136, %zmm9, %zmm16, %zmm17
	vshufi64x2 $221, %zmm9, %zmm16, %zmm18
	vmovdqa64 %zmm17, 576(%rsp)
	vmovdqa64 %zmm18, 1600(%rsp)
	vmovdqa64 640(%rsp), %zmm16
	vshufi64x2 $136, %zmm5, %zmm16, %zmm17
	vshufi64x2 $221, %zmm5, %zmm16, %zmm18
	vmovdqa64 %zmm17, 640(%rsp)
	vmovdqa64 %zmm18, 1664(%rsp)
	vmovdqa64 704(%rsp), %zmm16
	vshufi64x2 $136, %zmm13, %zmm16, %zmm17
	vshufi64x2 $221, %zmm13, %zmm16, %zmm18
	vmovdqa64 %zmm17, 704(%rsp)
	vmovdqa64 %zmm18, 1728(%rsp)
	vmovdqa64 768(%rsp), %zmm16
	vshufi64x2 $136, %zmm3, %zmm16, %zmm17
	vshufi64x2 $221, %zmm3, %zmm16, %zmm18
	vmovdqa64 %zmm17, 768(%rsp)
	vmovdqa64 %zmm18, 1792(%rsp)
	vmovdqa64 832(%rsp), %zmm16
	vshufi64x2 $136, %zmm11, %zmm16, %zmm17
	vshufi64x2 $221, %zmm11, %zmm16, %zmm18
	vmovdqa64 %zmm17, 832(%rsp)
	vmovdqa64 %zmm18, 1856(%rsp)
	vmovdqa64 896(%rsp), %zmm16
	vshufi64x2 $136, %zmm7, %zmm16, %zmm17
	vshufi64x2 $221, %zmm7, %zmm16, %zmm18
	vmovdqa64 %zmm17, 896(%rsp)
	vmovdqa64 %zmm18, 1920(%rsp)
	vmovdqa64 960(%rsp), %zmm16
	vshufi64x2 $136, %zmm15, %zmm16, %zmm17
	vshufi64x2 $221, %zmm15, %zmm16, %zmm18
	vmovdqa64 %zmm17, 960(%rsp)
	vmovdqa64 %zmm18, 1984(%rsp)
	vpxord %xmm0, %xmm0, %xmm0
	vpxord %xmm1, %xmm1, %xmm1
	vpxord %xmm2, %xmm2, %xmm2
	vpxord %xmm3, %xmm3, %xmm3
	vpxord %xmm4, %xmm4, %xmm4
	vpxord %xmm5, %xmm5, %xmm5
	vpxord %xmm6, %xmm6, %xmm6
	vpxord %xmm7, %xmm7, %xmm7
	vpxord %xmm8, %xmm8, %xmm8
	vpxord %xmm9, %xmm9, %xmm9
	vpxord %xmm10, %xmm10, %xmm10
	vpxord %xmm11, %xmm11, %xmm11
	vpxord %xmm12, %xmm12, %xmm12
	vpxord %xmm13, %xmm13, %xmm13
	vpxord %xmm14, %xmm14, %xmm14
	vpxord %xmm15, %xmm15, %xmm15
	movq %rdi, %rax
	movq %rsp, %r8
	leaq 2048(%rsp), %rcx
	movl $15, %r10d
	vpbroadcastb %r10d, %zmm31
	.p2align 5
.Lrf_tile_v4p_sum:
	vmovdqa64 (%r8), %zmm16
	vpsrlw $4, %zmm16, %zmm17
	vpandq %zmm31, %zmm16, %zmm16
	vpandq %zmm31, %zmm17, %zmm17
	vbroadcasti32x4 0(%rax), %zmm18
	vbroadcasti32x4 16(%rax), %zmm19
	vbroadcasti32x4 32(%rax), %zmm20
	vbroadcasti32x4 48(%rax), %zmm21
	vbroadcasti32x4 64(%rax), %zmm22
	vbroadcasti32x4 80(%rax), %zmm23
	vbroadcasti32x4 96(%rax), %zmm24
	vbroadcasti32x4 112(%rax), %zmm25
	vpshufb %zmm16, %zmm18, %zmm18
	vpshufb %zmm17, %zmm19, %zmm19
	vpshufb %zmm16, %zmm20, %zmm20
	vpshufb %zmm17, %zmm21, %zmm21
	vpshufb %zmm16, %zmm22, %zmm22
	vpshufb %zmm17, %zmm23, %zmm23
	vpshufb %zmm16, %zmm24, %zmm24
	vpshufb %zmm17, %zmm25, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm0
	vpternlogq $150, %zmm20, %zmm21, %zmm1
	vpternlogq $150, %zmm22, %zmm23, %zmm2
	vpternlogq $150, %zmm24, %zmm25, %zmm3
	vbroadcasti32x4 128(%rax), %zmm18
	vbroadcasti32x4 144(%rax), %zmm19
	vbroadcasti32x4 160(%rax), %zmm20
	vbroadcasti32x4 176(%rax), %zmm21
	vbroadcasti32x4 192(%rax), %zmm22
	vbroadcasti32x4 208(%rax), %zmm23
	vbroadcasti32x4 224(%rax), %zmm24
	vbroadcasti32x4 240(%rax), %zmm25
	vpshufb %zmm16, %zmm18, %zmm18
	vpshufb %zmm17, %zmm19, %zmm19
	vpshufb %zmm16, %zmm20, %zmm20
	vpshufb %zmm17, %zmm21, %zmm21
	vpshufb %zmm16, %zmm22, %zmm22
	vpshufb %zmm17, %zmm23, %zmm23
	vpshufb %zmm16, %zmm24, %zmm24
	vpshufb %zmm17, %zmm25, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm4
	vpternlogq $150, %zmm20, %zmm21, %zmm5
	vpternlogq $150, %zmm22, %zmm23, %zmm6
	vpternlogq $150, %zmm24, %zmm25, %zmm7
	vbroadcasti32x4 256(%rax), %zmm18
	vbroadcasti32x4 272(%rax), %zmm19
	vbroadcasti32x4 288(%rax), %zmm20
	vbroadcasti32x4 304(%rax), %zmm21
	vbroadcasti32x4 320(%rax), %zmm22
	vbroadcasti32x4 336(%rax), %zmm23
	vbroadcasti32x4 352(%rax), %zmm24
	vbroadcasti32x4 368(%rax), %zmm25
	vpshufb %zmm16, %zmm18, %zmm18
	vpshufb %zmm17, %zmm19, %zmm19
	vpshufb %zmm16, %zmm20, %zmm20
	vpshufb %zmm17, %zmm21, %zmm21
	vpshufb %zmm16, %zmm22, %zmm22
	vpshufb %zmm17, %zmm23, %zmm23
	vpshufb %zmm16, %zmm24, %zmm24
	vpshufb %zmm17, %zmm25, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm8
	vpternlogq $150, %zmm20, %zmm21, %zmm9
	vpternlogq $150, %zmm22, %zmm23, %zmm10
	vpternlogq $150, %zmm24, %zmm25, %zmm11
	vbroadcasti32x4 384(%rax), %zmm18
	vbroadcasti32x4 400(%rax), %zmm19
	vbroadcasti32x4 416(%rax), %zmm20
	vbroadcasti32x4 432(%rax), %zmm21
	vbroadcasti32x4 448(%rax), %zmm22
	vbroadcasti32x4 464(%rax), %zmm23
	vbroadcasti32x4 480(%rax), %zmm24
	vbroadcasti32x4 496(%rax), %zmm25
	vpshufb %zmm16, %zmm18, %zmm18
	vpshufb %zmm17, %zmm19, %zmm19
	vpshufb %zmm16, %zmm20, %zmm20
	vpshufb %zmm17, %zmm21, %zmm21
	vpshufb %zmm16, %zmm22, %zmm22
	vpshufb %zmm17, %zmm23, %zmm23
	vpshufb %zmm16, %zmm24, %zmm24
	vpshufb %zmm17, %zmm25, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm12
	vpternlogq $150, %zmm20, %zmm21, %zmm13
	vpternlogq $150, %zmm22, %zmm23, %zmm14
	vpternlogq $150, %zmm24, %zmm25, %zmm15
	addq $512, %rax
	addq $64, %r8
	cmpq %rcx, %r8
	jne .Lrf_tile_v4p_sum
	vpunpcklbw %zmm1, %zmm0, %zmm16
	vpunpckhbw %zmm1, %zmm0, %zmm17
	vpunpcklbw %zmm3, %zmm2, %zmm18
	vpunpckhbw %zmm3, %zmm2, %zmm19
	vpunpcklbw %zmm5, %zmm4, %zmm20
	vpunpckhbw %zmm5, %zmm4, %zmm21
	vpunpcklbw %zmm7, %zmm6, %zmm22
	vpunpckhbw %zmm7, %zmm6, %zmm23
	vpunpcklbw %zmm9, %zmm8, %zmm24
	vpunpckhbw %zmm9, %zmm8, %zmm25
	vpunpcklbw %zmm11, %zmm10, %zmm26
	vpunpckhbw %zmm11, %zmm10, %zmm27
	vpunpcklbw %zmm13, %zmm12, %zmm28
	vpunpckhbw %zmm13, %zmm12, %zmm29
	vpunpcklbw %zmm15, %zmm14, %zmm30
	vpunpckhbw %zmm15, %zmm14, %zmm31
	vpunpcklwd %zmm18, %zmm16, %zmm0
	vpunpckhwd %zmm18, %zmm16, %zmm2
	vpunpcklwd %zmm19, %zmm17, %zmm1
	vpunpckhwd %zmm19, %zmm17, %zmm3
	vpunpcklwd %zmm22, %zmm20, %zmm4
	vpunpckhwd %zmm22, %zmm20, %zmm6
	vpunpcklwd %zmm23, %zmm21, %zmm5
	vpunpckhwd %zmm23, %zmm21, %zmm7
	vpunpcklwd %zmm26, %zmm24, %zmm8
	vpunpckhwd %zmm26, %zmm24, %zmm10
	vpunpcklwd %zmm27, %zmm25, %zmm9
	vpunpckhwd %zmm27, %zmm25, %zmm11
	vpunpcklwd %zmm30, %zmm28, %zmm12
	vpunpckhwd %zmm30, %zmm28, %zmm14
	vpunpcklwd %zmm31, %zmm29, %zmm13
	vpunpckhwd %zmm31, %zmm29, %zmm15
	vpunpckldq %zmm4, %zmm0, %zmm16
	vpunpckhdq %zmm4, %zmm0, %zmm20
	vpunpckldq %zmm5, %zmm1, %zmm17
	vpunpckhdq %zmm5, %zmm1, %zmm21
	vpunpckldq %zmm6, %zmm2, %zmm18
	vpunpckhdq %zmm6, %zmm2, %zmm22
	vpunpckldq %zmm7, %zmm3, %zmm19
	vpunpckhdq %zmm7, %zmm3, %zmm23
	vpunpckldq %zmm12, %zmm8, %zmm24
	vpunpckhdq %zmm12, %zmm8, %zmm28
	vpunpckldq %zmm13, %zmm9, %zmm25
	vpunpckhdq %zmm13, %zmm9, %zmm29
	vpunpckldq %zmm14, %zmm10, %zmm26
	vpunpckhdq %zmm14, %zmm10, %zmm30
	vpunpckldq %zmm15, %zmm11, %zmm27
	vpunpckhdq %zmm15, %zmm11, %zmm31
	leaq (%rdx,%r11,2), %r10
	vshufi64x2 $68, %zmm20, %zmm16, %zmm0
	vshufi64x2 $68, %zmm22, %zmm18, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%r10)
	vshufi64x2 $238, %zmm20, %zmm16, %zmm0
	vshufi64x2 $238, %zmm22, %zmm18, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%r10)
	vshufi64x2 $68, %zmm21, %zmm17, %zmm0
	vshufi64x2 $68, %zmm23, %zmm19, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%r10)
	vshufi64x2 $238, %zmm21, %zmm17, %zmm0
	vshufi64x2 $238, %zmm23, %zmm19, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%r10)
	vshufi64x2 $68, %zmm28, %zmm24, %zmm0
	vshufi64x2 $68, %zmm30, %zmm26, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%r10,%r11)
	vshufi64x2 $238, %zmm28, %zmm24, %zmm0
	vshufi64x2 $238, %zmm30, %zmm26, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%r10,%r11)
	vshufi64x2 $68, %zmm29, %zmm25, %zmm0
	vshufi64x2 $68, %zmm31, %zmm27, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%r10,%r11)
	vshufi64x2 $238, %zmm29, %zmm25, %zmm0
	vshufi64x2 $238, %zmm31, %zmm27, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%r10,%r11)
	addq $2048, %rsi
	addq $256, %rdx
	decl %r9d
	jne .Lrf_tile_v4p_block
	movq %rbp, %rsp
	popq %rbp
	.cfi_def_cfa %rsp, 8
	vzeroupper
	retq
	.cfi_endproc
	.size rf_tile_v4p, .-rf_tile_v4p
	.text
	.p2align 5
	.globl rf_tile_y_v4
	.hidden rf_tile_y_v4
	.type rf_tile_y_v4,@function
rf_tile_y_v4:
	.cfi_startproc
	imulq $20480, %rdx, %rdx
	addq %rdx, %rsi
	movq %rcx, %rdx
	movl $10, %r9d
	movl $2560, %r11d
	jmp .Lrf_tile_start
	.cfi_endproc
	.size rf_tile_y_v4, .-rf_tile_y_v4
	.p2align 6
	.globl rf_tile_v4
	.hidden rf_tile_v4
	.type rf_tile_v4,@function
rf_tile_v4:
	.cfi_startproc
	movl $50, %r9d
	movl $12800, %r11d
.Lrf_tile_start:
	addq $4096, %rdi
	pushq %rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq %rsp, %rbp
	.cfi_def_cfa_register %rbp
	andq $-64, %rsp
	subq $2048, %rsp
	.p2align 5
.Lrf_tile_v4_block:
	vmovdqu64 0(%rsi), %zmm0
	vmovdqu64 64(%rsi), %zmm1
	vmovdqu64 128(%rsi), %zmm2
	vmovdqu64 192(%rsi), %zmm3
	vmovdqu64 256(%rsi), %zmm4
	vmovdqu64 320(%rsi), %zmm5
	vmovdqu64 384(%rsi), %zmm6
	vmovdqu64 448(%rsi), %zmm7
	vmovdqu64 512(%rsi), %zmm8
	vmovdqu64 576(%rsi), %zmm9
	vmovdqu64 640(%rsi), %zmm10
	vmovdqu64 704(%rsi), %zmm11
	vmovdqu64 768(%rsi), %zmm12
	vmovdqu64 832(%rsi), %zmm13
	vmovdqu64 896(%rsi), %zmm14
	vmovdqu64 960(%rsi), %zmm15
	vpunpcklbw %zmm1, %zmm0, %zmm16
	vpunpckhbw %zmm1, %zmm0, %zmm17
	vpunpcklbw %zmm3, %zmm2, %zmm18
	vpunpckhbw %zmm3, %zmm2, %zmm19
	vpunpcklbw %zmm5, %zmm4, %zmm20
	vpunpckhbw %zmm5, %zmm4, %zmm21
	vpunpcklbw %zmm7, %zmm6, %zmm22
	vpunpckhbw %zmm7, %zmm6, %zmm23
	vpunpcklbw %zmm9, %zmm8, %zmm24
	vpunpckhbw %zmm9, %zmm8, %zmm25
	vpunpcklbw %zmm11, %zmm10, %zmm26
	vpunpckhbw %zmm11, %zmm10, %zmm27
	vpunpcklbw %zmm13, %zmm12, %zmm28
	vpunpckhbw %zmm13, %zmm12, %zmm29
	vpunpcklbw %zmm15, %zmm14, %zmm30
	vpunpckhbw %zmm15, %zmm14, %zmm31
	vpunpcklwd %zmm18, %zmm16, %zmm0
	vpunpckhwd %zmm18, %zmm16, %zmm2
	vpunpcklwd %zmm19, %zmm17, %zmm1
	vpunpckhwd %zmm19, %zmm17, %zmm3
	vpunpcklwd %zmm22, %zmm20, %zmm4
	vpunpckhwd %zmm22, %zmm20, %zmm6
	vpunpcklwd %zmm23, %zmm21, %zmm5
	vpunpckhwd %zmm23, %zmm21, %zmm7
	vpunpcklwd %zmm26, %zmm24, %zmm8
	vpunpckhwd %zmm26, %zmm24, %zmm10
	vpunpcklwd %zmm27, %zmm25, %zmm9
	vpunpckhwd %zmm27, %zmm25, %zmm11
	vpunpcklwd %zmm30, %zmm28, %zmm12
	vpunpckhwd %zmm30, %zmm28, %zmm14
	vpunpcklwd %zmm31, %zmm29, %zmm13
	vpunpckhwd %zmm31, %zmm29, %zmm15
	vpunpckldq %zmm4, %zmm0, %zmm16
	vpunpckhdq %zmm4, %zmm0, %zmm20
	vpunpckldq %zmm5, %zmm1, %zmm17
	vpunpckhdq %zmm5, %zmm1, %zmm21
	vpunpckldq %zmm6, %zmm2, %zmm18
	vpunpckhdq %zmm6, %zmm2, %zmm22
	vpunpckldq %zmm7, %zmm3, %zmm19
	vpunpckhdq %zmm7, %zmm3, %zmm23
	vpunpckldq %zmm12, %zmm8, %zmm24
	vpunpckhdq %zmm12, %zmm8, %zmm28
	vpunpckldq %zmm13, %zmm9, %zmm25
	vpunpckhdq %zmm13, %zmm9, %zmm29
	vpunpckldq %zmm14, %zmm10, %zmm26
	vpunpckhdq %zmm14, %zmm10, %zmm30
	vpunpckldq %zmm15, %zmm11, %zmm27
	vpunpckhdq %zmm15, %zmm11, %zmm31
	vpunpcklqdq %zmm24, %zmm16, %zmm0
	vpunpckhqdq %zmm24, %zmm16, %zmm8
	vpunpcklqdq %zmm25, %zmm17, %zmm1
	vpunpckhqdq %zmm25, %zmm17, %zmm9
	vpunpcklqdq %zmm26, %zmm18, %zmm2
	vpunpckhqdq %zmm26, %zmm18, %zmm10
	vpunpcklqdq %zmm27, %zmm19, %zmm3
	vpunpckhqdq %zmm27, %zmm19, %zmm11
	vpunpcklqdq %zmm28, %zmm20, %zmm4
	vpunpckhqdq %zmm28, %zmm20, %zmm12
	vpunpcklqdq %zmm29, %zmm21, %zmm5
	vpunpckhqdq %zmm29, %zmm21, %zmm13
	vpunpcklqdq %zmm30, %zmm22, %zmm6
	vpunpckhqdq %zmm30, %zmm22, %zmm14
	vpunpcklqdq %zmm31, %zmm23, %zmm7
	vpunpckhqdq %zmm31, %zmm23, %zmm15
	vmovdqa64 %zmm0, 0(%rsp)
	vmovdqa64 %zmm8, 64(%rsp)
	vmovdqa64 %zmm4, 128(%rsp)
	vmovdqa64 %zmm12, 192(%rsp)
	vmovdqa64 %zmm2, 256(%rsp)
	vmovdqa64 %zmm10, 320(%rsp)
	vmovdqa64 %zmm6, 384(%rsp)
	vmovdqa64 %zmm14, 448(%rsp)
	vmovdqa64 %zmm1, 512(%rsp)
	vmovdqa64 %zmm9, 576(%rsp)
	vmovdqa64 %zmm5, 640(%rsp)
	vmovdqa64 %zmm13, 704(%rsp)
	vmovdqa64 %zmm3, 768(%rsp)
	vmovdqa64 %zmm11, 832(%rsp)
	vmovdqa64 %zmm7, 896(%rsp)
	vmovdqa64 %zmm15, 960(%rsp)
	vmovdqu64 1024(%rsi), %zmm0
	vmovdqu64 1088(%rsi), %zmm1
	vmovdqu64 1152(%rsi), %zmm2
	vmovdqu64 1216(%rsi), %zmm3
	vmovdqu64 1280(%rsi), %zmm4
	vmovdqu64 1344(%rsi), %zmm5
	vmovdqu64 1408(%rsi), %zmm6
	vmovdqu64 1472(%rsi), %zmm7
	vmovdqu64 1536(%rsi), %zmm8
	vmovdqu64 1600(%rsi), %zmm9
	vmovdqu64 1664(%rsi), %zmm10
	vmovdqu64 1728(%rsi), %zmm11
	vmovdqu64 1792(%rsi), %zmm12
	vmovdqu64 1856(%rsi), %zmm13
	vmovdqu64 1920(%rsi), %zmm14
	vmovdqu64 1984(%rsi), %zmm15
	vpunpcklbw %zmm1, %zmm0, %zmm16
	vpunpckhbw %zmm1, %zmm0, %zmm17
	vpunpcklbw %zmm3, %zmm2, %zmm18
	vpunpckhbw %zmm3, %zmm2, %zmm19
	vpunpcklbw %zmm5, %zmm4, %zmm20
	vpunpckhbw %zmm5, %zmm4, %zmm21
	vpunpcklbw %zmm7, %zmm6, %zmm22
	vpunpckhbw %zmm7, %zmm6, %zmm23
	vpunpcklbw %zmm9, %zmm8, %zmm24
	vpunpckhbw %zmm9, %zmm8, %zmm25
	vpunpcklbw %zmm11, %zmm10, %zmm26
	vpunpckhbw %zmm11, %zmm10, %zmm27
	vpunpcklbw %zmm13, %zmm12, %zmm28
	vpunpckhbw %zmm13, %zmm12, %zmm29
	vpunpcklbw %zmm15, %zmm14, %zmm30
	vpunpckhbw %zmm15, %zmm14, %zmm31
	vpunpcklwd %zmm18, %zmm16, %zmm0
	vpunpckhwd %zmm18, %zmm16, %zmm2
	vpunpcklwd %zmm19, %zmm17, %zmm1
	vpunpckhwd %zmm19, %zmm17, %zmm3
	vpunpcklwd %zmm22, %zmm20, %zmm4
	vpunpckhwd %zmm22, %zmm20, %zmm6
	vpunpcklwd %zmm23, %zmm21, %zmm5
	vpunpckhwd %zmm23, %zmm21, %zmm7
	vpunpcklwd %zmm26, %zmm24, %zmm8
	vpunpckhwd %zmm26, %zmm24, %zmm10
	vpunpcklwd %zmm27, %zmm25, %zmm9
	vpunpckhwd %zmm27, %zmm25, %zmm11
	vpunpcklwd %zmm30, %zmm28, %zmm12
	vpunpckhwd %zmm30, %zmm28, %zmm14
	vpunpcklwd %zmm31, %zmm29, %zmm13
	vpunpckhwd %zmm31, %zmm29, %zmm15
	vpunpckldq %zmm4, %zmm0, %zmm16
	vpunpckhdq %zmm4, %zmm0, %zmm20
	vpunpckldq %zmm5, %zmm1, %zmm17
	vpunpckhdq %zmm5, %zmm1, %zmm21
	vpunpckldq %zmm6, %zmm2, %zmm18
	vpunpckhdq %zmm6, %zmm2, %zmm22
	vpunpckldq %zmm7, %zmm3, %zmm19
	vpunpckhdq %zmm7, %zmm3, %zmm23
	vpunpckldq %zmm12, %zmm8, %zmm24
	vpunpckhdq %zmm12, %zmm8, %zmm28
	vpunpckldq %zmm13, %zmm9, %zmm25
	vpunpckhdq %zmm13, %zmm9, %zmm29
	vpunpckldq %zmm14, %zmm10, %zmm26
	vpunpckhdq %zmm14, %zmm10, %zmm30
	vpunpckldq %zmm15, %zmm11, %zmm27
	vpunpckhdq %zmm15, %zmm11, %zmm31
	vpunpcklqdq %zmm24, %zmm16, %zmm0
	vpunpckhqdq %zmm24, %zmm16, %zmm8
	vpunpcklqdq %zmm25, %zmm17, %zmm1
	vpunpckhqdq %zmm25, %zmm17, %zmm9
	vpunpcklqdq %zmm26, %zmm18, %zmm2
	vpunpckhqdq %zmm26, %zmm18, %zmm10
	vpunpcklqdq %zmm27, %zmm19, %zmm3
	vpunpckhqdq %zmm27, %zmm19, %zmm11
	vpunpcklqdq %zmm28, %zmm20, %zmm4
	vpunpckhqdq %zmm28, %zmm20, %zmm12
	vpunpcklqdq %zmm29, %zmm21, %zmm5
	vpunpckhqdq %zmm29, %zmm21, %zmm13
	vpunpcklqdq %zmm30, %zmm22, %zmm6
	vpunpckhqdq %zmm30, %zmm22, %zmm14
	vpunpcklqdq %zmm31, %zmm23, %zmm7
	vpunpckhqdq %zmm31, %zmm23, %zmm15
	vmovdqa64 0(%rsp), %zmm16
	vshufi64x2 $136, %zmm0, %zmm16, %zmm17
	vshufi64x2 $221, %zmm0, %zmm16, %zmm18
	vmovdqa64 %zmm17, 0(%rsp)
	vmovdqa64 %zmm18, 1024(%rsp)
	vmovdqa64 64(%rsp), %zmm16
	vshufi64x2 $136, %zmm8, %zmm16, %zmm17
	vshufi64x2 $221, %zmm8, %zmm16, %zmm18
	vmovdqa64 %zmm17, 64(%rsp)
	vmovdqa64 %zmm18, 1088(%rsp)
	vmovdqa64 128(%rsp), %zmm16
	vshufi64x2 $136, %zmm4, %zmm16, %zmm17
	vshufi64x2 $221, %zmm4, %zmm16, %zmm18
	vmovdqa64 %zmm17, 128(%rsp)
	vmovdqa64 %zmm18, 1152(%rsp)
	vmovdqa64 192(%rsp), %zmm16
	vshufi64x2 $136, %zmm12, %zmm16, %zmm17
	vshufi64x2 $221, %zmm12, %zmm16, %zmm18
	vmovdqa64 %zmm17, 192(%rsp)
	vmovdqa64 %zmm18, 1216(%rsp)
	vmovdqa64 256(%rsp), %zmm16
	vshufi64x2 $136, %zmm2, %zmm16, %zmm17
	vshufi64x2 $221, %zmm2, %zmm16, %zmm18
	vmovdqa64 %zmm17, 256(%rsp)
	vmovdqa64 %zmm18, 1280(%rsp)
	vmovdqa64 320(%rsp), %zmm16
	vshufi64x2 $136, %zmm10, %zmm16, %zmm17
	vshufi64x2 $221, %zmm10, %zmm16, %zmm18
	vmovdqa64 %zmm17, 320(%rsp)
	vmovdqa64 %zmm18, 1344(%rsp)
	vmovdqa64 384(%rsp), %zmm16
	vshufi64x2 $136, %zmm6, %zmm16, %zmm17
	vshufi64x2 $221, %zmm6, %zmm16, %zmm18
	vmovdqa64 %zmm17, 384(%rsp)
	vmovdqa64 %zmm18, 1408(%rsp)
	vmovdqa64 448(%rsp), %zmm16
	vshufi64x2 $136, %zmm14, %zmm16, %zmm17
	vshufi64x2 $221, %zmm14, %zmm16, %zmm18
	vmovdqa64 %zmm17, 448(%rsp)
	vmovdqa64 %zmm18, 1472(%rsp)
	vmovdqa64 512(%rsp), %zmm16
	vshufi64x2 $136, %zmm1, %zmm16, %zmm17
	vshufi64x2 $221, %zmm1, %zmm16, %zmm18
	vmovdqa64 %zmm17, 512(%rsp)
	vmovdqa64 %zmm18, 1536(%rsp)
	vmovdqa64 576(%rsp), %zmm16
	vshufi64x2 $136, %zmm9, %zmm16, %zmm17
	vshufi64x2 $221, %zmm9, %zmm16, %zmm18
	vmovdqa64 %zmm17, 576(%rsp)
	vmovdqa64 %zmm18, 1600(%rsp)
	vmovdqa64 640(%rsp), %zmm16
	vshufi64x2 $136, %zmm5, %zmm16, %zmm17
	vshufi64x2 $221, %zmm5, %zmm16, %zmm18
	vmovdqa64 %zmm17, 640(%rsp)
	vmovdqa64 %zmm18, 1664(%rsp)
	vmovdqa64 704(%rsp), %zmm16
	vshufi64x2 $136, %zmm13, %zmm16, %zmm17
	vshufi64x2 $221, %zmm13, %zmm16, %zmm18
	vmovdqa64 %zmm17, 704(%rsp)
	vmovdqa64 %zmm18, 1728(%rsp)
	vmovdqa64 768(%rsp), %zmm16
	vshufi64x2 $136, %zmm3, %zmm16, %zmm17
	vshufi64x2 $221, %zmm3, %zmm16, %zmm18
	vmovdqa64 %zmm17, 768(%rsp)
	vmovdqa64 %zmm18, 1792(%rsp)
	vmovdqa64 832(%rsp), %zmm16
	vshufi64x2 $136, %zmm11, %zmm16, %zmm17
	vshufi64x2 $221, %zmm11, %zmm16, %zmm18
	vmovdqa64 %zmm17, 832(%rsp)
	vmovdqa64 %zmm18, 1856(%rsp)
	vmovdqa64 896(%rsp), %zmm16
	vshufi64x2 $136, %zmm7, %zmm16, %zmm17
	vshufi64x2 $221, %zmm7, %zmm16, %zmm18
	vmovdqa64 %zmm17, 896(%rsp)
	vmovdqa64 %zmm18, 1920(%rsp)
	vmovdqa64 960(%rsp), %zmm16
	vshufi64x2 $136, %zmm15, %zmm16, %zmm17
	vshufi64x2 $221, %zmm15, %zmm16, %zmm18
	vmovdqa64 %zmm17, 960(%rsp)
	vmovdqa64 %zmm18, 1984(%rsp)
	vpxord %xmm0, %xmm0, %xmm0
	vpxord %xmm1, %xmm1, %xmm1
	vpxord %xmm2, %xmm2, %xmm2
	vpxord %xmm3, %xmm3, %xmm3
	vpxord %xmm4, %xmm4, %xmm4
	vpxord %xmm5, %xmm5, %xmm5
	vpxord %xmm6, %xmm6, %xmm6
	vpxord %xmm7, %xmm7, %xmm7
	vpxord %xmm8, %xmm8, %xmm8
	vpxord %xmm9, %xmm9, %xmm9
	vpxord %xmm10, %xmm10, %xmm10
	vpxord %xmm11, %xmm11, %xmm11
	vpxord %xmm12, %xmm12, %xmm12
	vpxord %xmm13, %xmm13, %xmm13
	vpxord %xmm14, %xmm14, %xmm14
	vpxord %xmm15, %xmm15, %xmm15
	movq %rdi, %rax
	movq %rsp, %r8
	leaq 2048(%rsp), %rcx
	.p2align 5
.Lrf_tile_v4_sum:
	vmovdqa64 (%r8), %zmm16
	vmovdqa64 64(%r8), %zmm17
	vgf2p8affineqb $0, 0(%rax){1to8}, %zmm16, %zmm18
	vgf2p8affineqb $0, 128(%rax){1to8}, %zmm17, %zmm19
	vgf2p8affineqb $0, 8(%rax){1to8}, %zmm16, %zmm20
	vgf2p8affineqb $0, 136(%rax){1to8}, %zmm17, %zmm21
	vgf2p8affineqb $0, 16(%rax){1to8}, %zmm16, %zmm22
	vgf2p8affineqb $0, 144(%rax){1to8}, %zmm17, %zmm23
	vgf2p8affineqb $0, 24(%rax){1to8}, %zmm16, %zmm24
	vgf2p8affineqb $0, 152(%rax){1to8}, %zmm17, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm0
	vpternlogq $150, %zmm20, %zmm21, %zmm1
	vpternlogq $150, %zmm22, %zmm23, %zmm2
	vpternlogq $150, %zmm24, %zmm25, %zmm3
	vgf2p8affineqb $0, 32(%rax){1to8}, %zmm16, %zmm18
	vgf2p8affineqb $0, 160(%rax){1to8}, %zmm17, %zmm19
	vgf2p8affineqb $0, 40(%rax){1to8}, %zmm16, %zmm20
	vgf2p8affineqb $0, 168(%rax){1to8}, %zmm17, %zmm21
	vgf2p8affineqb $0, 48(%rax){1to8}, %zmm16, %zmm22
	vgf2p8affineqb $0, 176(%rax){1to8}, %zmm17, %zmm23
	vgf2p8affineqb $0, 56(%rax){1to8}, %zmm16, %zmm24
	vgf2p8affineqb $0, 184(%rax){1to8}, %zmm17, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm4
	vpternlogq $150, %zmm20, %zmm21, %zmm5
	vpternlogq $150, %zmm22, %zmm23, %zmm6
	vpternlogq $150, %zmm24, %zmm25, %zmm7
	vgf2p8affineqb $0, 64(%rax){1to8}, %zmm16, %zmm18
	vgf2p8affineqb $0, 192(%rax){1to8}, %zmm17, %zmm19
	vgf2p8affineqb $0, 72(%rax){1to8}, %zmm16, %zmm20
	vgf2p8affineqb $0, 200(%rax){1to8}, %zmm17, %zmm21
	vgf2p8affineqb $0, 80(%rax){1to8}, %zmm16, %zmm22
	vgf2p8affineqb $0, 208(%rax){1to8}, %zmm17, %zmm23
	vgf2p8affineqb $0, 88(%rax){1to8}, %zmm16, %zmm24
	vgf2p8affineqb $0, 216(%rax){1to8}, %zmm17, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm8
	vpternlogq $150, %zmm20, %zmm21, %zmm9
	vpternlogq $150, %zmm22, %zmm23, %zmm10
	vpternlogq $150, %zmm24, %zmm25, %zmm11
	vgf2p8affineqb $0, 96(%rax){1to8}, %zmm16, %zmm18
	vgf2p8affineqb $0, 224(%rax){1to8}, %zmm17, %zmm19
	vgf2p8affineqb $0, 104(%rax){1to8}, %zmm16, %zmm20
	vgf2p8affineqb $0, 232(%rax){1to8}, %zmm17, %zmm21
	vgf2p8affineqb $0, 112(%rax){1to8}, %zmm16, %zmm22
	vgf2p8affineqb $0, 240(%rax){1to8}, %zmm17, %zmm23
	vgf2p8affineqb $0, 120(%rax){1to8}, %zmm16, %zmm24
	vgf2p8affineqb $0, 248(%rax){1to8}, %zmm17, %zmm25
	vpternlogq $150, %zmm18, %zmm19, %zmm12
	vpternlogq $150, %zmm20, %zmm21, %zmm13
	vpternlogq $150, %zmm22, %zmm23, %zmm14
	vpternlogq $150, %zmm24, %zmm25, %zmm15
	addq $256, %rax
	addq $128, %r8
	cmpq %rcx, %r8
	jne .Lrf_tile_v4_sum
	vpunpcklbw %zmm1, %zmm0, %zmm16
	vpunpckhbw %zmm1, %zmm0, %zmm17
	vpunpcklbw %zmm3, %zmm2, %zmm18
	vpunpckhbw %zmm3, %zmm2, %zmm19
	vpunpcklbw %zmm5, %zmm4, %zmm20
	vpunpckhbw %zmm5, %zmm4, %zmm21
	vpunpcklbw %zmm7, %zmm6, %zmm22
	vpunpckhbw %zmm7, %zmm6, %zmm23
	vpunpcklbw %zmm9, %zmm8, %zmm24
	vpunpckhbw %zmm9, %zmm8, %zmm25
	vpunpcklbw %zmm11, %zmm10, %zmm26
	vpunpckhbw %zmm11, %zmm10, %zmm27
	vpunpcklbw %zmm13, %zmm12, %zmm28
	vpunpckhbw %zmm13, %zmm12, %zmm29
	vpunpcklbw %zmm15, %zmm14, %zmm30
	vpunpckhbw %zmm15, %zmm14, %zmm31
	vpunpcklwd %zmm18, %zmm16, %zmm0
	vpunpckhwd %zmm18, %zmm16, %zmm2
	vpunpcklwd %zmm19, %zmm17, %zmm1
	vpunpckhwd %zmm19, %zmm17, %zmm3
	vpunpcklwd %zmm22, %zmm20, %zmm4
	vpunpckhwd %zmm22, %zmm20, %zmm6
	vpunpcklwd %zmm23, %zmm21, %zmm5
	vpunpckhwd %zmm23, %zmm21, %zmm7
	vpunpcklwd %zmm26, %zmm24, %zmm8
	vpunpckhwd %zmm26, %zmm24, %zmm10
	vpunpcklwd %zmm27, %zmm25, %zmm9
	vpunpckhwd %zmm27, %zmm25, %zmm11
	vpunpcklwd %zmm30, %zmm28, %zmm12
	vpunpckhwd %zmm30, %zmm28, %zmm14
	vpunpcklwd %zmm31, %zmm29, %zmm13
	vpunpckhwd %zmm31, %zmm29, %zmm15
	vpunpckldq %zmm4, %zmm0, %zmm16
	vpunpckhdq %zmm4, %zmm0, %zmm20
	vpunpckldq %zmm5, %zmm1, %zmm17
	vpunpckhdq %zmm5, %zmm1, %zmm21
	vpunpckldq %zmm6, %zmm2, %zmm18
	vpunpckhdq %zmm6, %zmm2, %zmm22
	vpunpckldq %zmm7, %zmm3, %zmm19
	vpunpckhdq %zmm7, %zmm3, %zmm23
	vpunpckldq %zmm12, %zmm8, %zmm24
	vpunpckhdq %zmm12, %zmm8, %zmm28
	vpunpckldq %zmm13, %zmm9, %zmm25
	vpunpckhdq %zmm13, %zmm9, %zmm29
	vpunpckldq %zmm14, %zmm10, %zmm26
	vpunpckhdq %zmm14, %zmm10, %zmm30
	vpunpckldq %zmm15, %zmm11, %zmm27
	vpunpckhdq %zmm15, %zmm11, %zmm31
	leaq (%rdx,%r11,2), %r10
	vshufi64x2 $68, %zmm20, %zmm16, %zmm0
	vshufi64x2 $68, %zmm22, %zmm18, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%r10)
	vshufi64x2 $238, %zmm20, %zmm16, %zmm0
	vshufi64x2 $238, %zmm22, %zmm18, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%r10)
	vshufi64x2 $68, %zmm21, %zmm17, %zmm0
	vshufi64x2 $68, %zmm23, %zmm19, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%r10)
	vshufi64x2 $238, %zmm21, %zmm17, %zmm0
	vshufi64x2 $238, %zmm23, %zmm19, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%rdx)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%r10)
	vshufi64x2 $68, %zmm28, %zmm24, %zmm0
	vshufi64x2 $68, %zmm30, %zmm26, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 0(%r10,%r11)
	vshufi64x2 $238, %zmm28, %zmm24, %zmm0
	vshufi64x2 $238, %zmm30, %zmm26, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 128(%r10,%r11)
	vshufi64x2 $68, %zmm29, %zmm25, %zmm0
	vshufi64x2 $68, %zmm31, %zmm27, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 64(%r10,%r11)
	vshufi64x2 $238, %zmm29, %zmm25, %zmm0
	vshufi64x2 $238, %zmm31, %zmm27, %zmm1
	vshufi64x2 $136, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%rdx,%r11)
	vshufi64x2 $221, %zmm1, %zmm0, %zmm2
	vmovdqu64 %zmm2, 192(%r10,%r11)
	addq $2048, %rsi
	addq $256, %rdx
	decl %r9d
	jne .Lrf_tile_v4_block
	movq %rbp, %rsp
	popq %rbp
	.cfi_def_cfa %rsp, 8
	vzeroupper
	retq
	.cfi_endproc
	.size rf_tile_v4, .-rf_tile_v4
	.section .note.GNU-stack,"",@progbits
