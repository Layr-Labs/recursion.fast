	vmovdqu64	(%r12,%rcx), %zmm13
	vmovdqu64	12800(%r12,%rcx), %zmm14
	vpxorq	(%rbp,%rcx), %zmm13, %zmm15
	vpxorq	12800(%rbp,%rcx), %zmm14, %zmm16
	vpxorq	%zmm15, %zmm16, %zmm17
	vpclmulqdq	$0, %zmm2, %zmm15, %zmm18
	vpclmulqdq	$17, %zmm2, %zmm15, %zmm19
	vpclmulqdq	$0, %zmm1, %zmm16, %zmm20
	vpclmulqdq	$17, %zmm1, %zmm16, %zmm21
	vpclmulqdq	$0, %zmm3, %zmm17, %zmm22
	vpclmulqdq	$17, %zmm3, %zmm17, %zmm23
	vpxorq	(%r13,%rcx), %zmm13, %zmm15
	vpxorq	12800(%r13,%rcx), %zmm14, %zmm16
	vpxorq	%zmm15, %zmm16, %zmm17
	vpclmulqdq	$0, %zmm6, %zmm15, %zmm24
	vpclmulqdq	$17, %zmm6, %zmm15, %zmm25
	vpclmulqdq	$0, %zmm5, %zmm16, %zmm26
	vpclmulqdq	$17, %zmm5, %zmm16, %zmm27
	vpclmulqdq	$0, %zmm7, %zmm17, %zmm28
	vpclmulqdq	$17, %zmm7, %zmm17, %zmm29
	vpxorq	(%rax,%rcx), %zmm13, %zmm15
	vpxorq	12800(%rax,%rcx), %zmm14, %zmm16
	vpxorq	%zmm15, %zmm16, %zmm17
	vpclmulqdq	$0, %zmm10, %zmm15, %zmm30
	vpternlogq	$150, %zmm30, %zmm24, %zmm18
	vpclmulqdq	$17, %zmm10, %zmm15, %zmm30
	vpternlogq	$150, %zmm30, %zmm25, %zmm19
	vpclmulqdq	$0, %zmm9, %zmm16, %zmm30
	vpternlogq	$150, %zmm30, %zmm26, %zmm20
	vpclmulqdq	$17, %zmm9, %zmm16, %zmm30
	vpternlogq	$150, %zmm30, %zmm27, %zmm21
	vpclmulqdq	$0, %zmm11, %zmm17, %zmm30
	vpternlogq	$150, %zmm30, %zmm28, %zmm22
	vpclmulqdq	$17, %zmm11, %zmm17, %zmm30
	vpternlogq	$150, %zmm30, %zmm29, %zmm23
	vpternlogq	$150, %zmm18, %zmm20, %zmm22
	vpclmulqdq	$1, %zmm0, %zmm20, %zmm25
	vpunpcklqdq	%zmm20, %zmm31, %zmm26
	vpternlogq	$150, %zmm25, %zmm26, %zmm22
	vpclmulqdq	$1, %zmm0, %zmm22, %zmm26
	vpunpcklqdq	%zmm22, %zmm31, %zmm24
	vpternlogq	$150, %zmm26, %zmm24, %zmm18
	vpternlogq	$150, %zmm19, %zmm21, %zmm23
	vpclmulqdq	$1, %zmm0, %zmm21, %zmm25
	vpunpcklqdq	%zmm21, %zmm31, %zmm26
	vpternlogq	$150, %zmm25, %zmm26, %zmm23
	vpclmulqdq	$1, %zmm0, %zmm23, %zmm26
	vpunpcklqdq	%zmm23, %zmm31, %zmm24
	vpternlogq	$150, %zmm26, %zmm24, %zmm19
	vpunpcklqdq	%zmm19, %zmm18, %zmm24
	vpunpckhqdq	%zmm19, %zmm18, %zmm25
	vpxorq	%zmm24, %zmm13, %zmm13
	vpxorq	%zmm25, %zmm14, %zmm16
	vmovdqu64	%zmm13, (%r14,%rcx)
	vmovdqu64	%zmm16, 12800(%r14,%rcx)
