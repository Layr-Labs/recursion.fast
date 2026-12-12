	vmovdqu64	(%rdi,%r11), %zmm13
	vmovdqu64	12800(%rdi,%r11), %zmm14
	vmovdqu64	25600(%rdi,%r11), %zmm15
	vmovdqu64	38400(%rdi,%r11), %zmm16
	vmovdqu64	(%rdx,%r11), %zmm8
	vmovdqu64	12800(%rdx,%r11), %zmm9
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm11
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm12
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm19
	vpxorq	%zmm10, %zmm11, %zmm10
	vpxorq	%zmm12, %zmm19, %zmm12
	vpunpckhqdq	%zmm12, %zmm10, %zmm0
	vpunpcklqdq	%zmm12, %zmm10, %zmm1
	vgf2p8affineqb	$0, %zmm18, %zmm0, %zmm11
	vgf2p8affineqb	$0, %zmm17, %zmm0, %zmm0
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm8
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm9
	vpxorq	%zmm10, %zmm12, %zmm10
	vpxorq	%zmm8, %zmm9, %zmm8
	vpsllq	$8, %zmm11, %zmm9
	vpsrlq	$56, %zmm11, %zmm11
	vpunpckhqdq	%zmm8, %zmm10, %zmm12
	vpunpcklqdq	%zmm8, %zmm10, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm1
	vpternlogq	$150, %zmm9, %zmm10, %zmm0
	vmovdqu64	(%r8,%r11), %zmm8
	vmovdqu64	12800(%r8,%r11), %zmm9
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm11
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm12
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm19
	vpxorq	%zmm10, %zmm11, %zmm10
	vpxorq	%zmm12, %zmm19, %zmm12
	vpunpckhqdq	%zmm12, %zmm10, %zmm2
	vpunpcklqdq	%zmm12, %zmm10, %zmm3
	vgf2p8affineqb	$0, %zmm18, %zmm2, %zmm11
	vgf2p8affineqb	$0, %zmm17, %zmm2, %zmm2
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm8
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm9
	vpxorq	%zmm10, %zmm12, %zmm10
	vpxorq	%zmm8, %zmm9, %zmm8
	vpsllq	$8, %zmm11, %zmm9
	vpsrlq	$56, %zmm11, %zmm11
	vpunpckhqdq	%zmm8, %zmm10, %zmm12
	vpunpcklqdq	%zmm8, %zmm10, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm3
	vpternlogq	$150, %zmm9, %zmm10, %zmm2
	vmovdqu64	(%rcx,%r11), %zmm8
	vmovdqu64	12800(%rcx,%r11), %zmm9
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm11
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm12
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm19
	vpxorq	%zmm10, %zmm11, %zmm10
	vpxorq	%zmm12, %zmm19, %zmm12
	vpunpckhqdq	%zmm12, %zmm10, %zmm4
	vpunpcklqdq	%zmm12, %zmm10, %zmm5
	vgf2p8affineqb	$0, %zmm18, %zmm4, %zmm11
	vgf2p8affineqb	$0, %zmm17, %zmm4, %zmm4
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm8
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm9
	vpxorq	%zmm10, %zmm12, %zmm10
	vpxorq	%zmm8, %zmm9, %zmm8
	vpsllq	$8, %zmm11, %zmm9
	vpsrlq	$56, %zmm11, %zmm11
	vpunpckhqdq	%zmm8, %zmm10, %zmm12
	vpunpcklqdq	%zmm8, %zmm10, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm5
	vpternlogq	$150, %zmm9, %zmm10, %zmm4
	vmovdqu64	(%rax,%r11), %zmm8
	vmovdqu64	12800(%rax,%r11), %zmm9
	vpclmulqdq	$0, %zmm14, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm16, %zmm9, %zmm11
	vpclmulqdq	$17, %zmm14, %zmm8, %zmm12
	vpclmulqdq	$17, %zmm16, %zmm9, %zmm19
	vpxorq	%zmm10, %zmm11, %zmm10
	vpxorq	%zmm12, %zmm19, %zmm12
	vpunpckhqdq	%zmm12, %zmm10, %zmm6
	vpunpcklqdq	%zmm12, %zmm10, %zmm7
	vgf2p8affineqb	$0, %zmm18, %zmm6, %zmm11
	vgf2p8affineqb	$0, %zmm17, %zmm6, %zmm6
	vpclmulqdq	$0, %zmm13, %zmm8, %zmm10
	vpclmulqdq	$0, %zmm15, %zmm9, %zmm12
	vpclmulqdq	$17, %zmm13, %zmm8, %zmm8
	vpclmulqdq	$17, %zmm15, %zmm9, %zmm9
	vpxorq	%zmm10, %zmm12, %zmm10
	vpxorq	%zmm8, %zmm9, %zmm8
	vpsllq	$8, %zmm11, %zmm9
	vpsrlq	$56, %zmm11, %zmm11
	vpunpckhqdq	%zmm8, %zmm10, %zmm12
	vpunpcklqdq	%zmm8, %zmm10, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm9, %zmm10, %zmm6
