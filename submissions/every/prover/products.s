	.text
	.p2align 6
	.globl rf_products_v4p
	.hidden rf_products_v4p
	.type rf_products_v4p,@function
rf_products_v4p:
	.cfi_startproc
	vbroadcasti32x4 .Lfive_lookup+0(%rip), %zmm16
	vbroadcasti32x4 .Lfive_lookup+16(%rip), %zmm17
	vbroadcasti32x4 .Lfive_lookup+32(%rip), %zmm18
	vbroadcasti32x4 .Lfive_lookup+48(%rip), %zmm19
	vbroadcasti32x4 .Lfive_lookup+64(%rip), %zmm20
	vbroadcasti32x4 .Lfive_lookup+80(%rip), %zmm21
	vbroadcasti32x4 .Lfive_lookup+96(%rip), %zmm22
	vbroadcasti32x4 .Lfive_lookup+112(%rip), %zmm23
	vbroadcasti32x4 .Lfive_lookup+128(%rip), %zmm24
	vbroadcasti32x4 .Lfive_lookup+144(%rip), %zmm25
	vbroadcasti32x4 .Lfive_lookup+160(%rip), %zmm26
	vbroadcasti32x4 .Lfive_lookup+176(%rip), %zmm27
	vpbroadcastd .Lfive_masks(%rip), %zmm28
	vpbroadcastd .Lfive_masks+4(%rip), %zmm29
	vpbroadcastd .Lfive_masks+8(%rip), %zmm30
	vpbroadcastq .Lfive_ones(%rip), %xmm15
	movl $5, %r8d
.Lfive_y:
	movl $64, %r9d
	.p2align 5
.Lfive_z:
	vmovdqa64 .Lfive_low(%rip), %zmm13
	vmovdqa64 .Lfive_high(%rip), %zmm14
	vmovdqu64 0(%rdi), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm0, %zmm2
	vpermt2q %zmm1, %zmm13, %zmm0
	vpermt2q %zmm1, %zmm14, %zmm2
	vmovdqa64 %zmm0, 0(%rdx)
	vmovdqa64 %zmm2, 64(%rdx)
	vmovdqu64 4096(%rdi), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm0, %zmm2
	vpermt2q %zmm1, %zmm13, %zmm0
	vpermt2q %zmm1, %zmm14, %zmm2
	vmovdqa64 %zmm0, 128(%rdx)
	vmovdqa64 %zmm2, 192(%rdx)
	vmovdqu64 8192(%rdi), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm0, %zmm2
	vpermt2q %zmm1, %zmm13, %zmm0
	vpermt2q %zmm1, %zmm14, %zmm2
	vmovdqa64 %zmm0, 256(%rdx)
	vmovdqa64 %zmm2, 320(%rdx)
	vmovdqu64 12288(%rdi), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm0, %zmm2
	vpermt2q %zmm1, %zmm13, %zmm0
	vpermt2q %zmm1, %zmm14, %zmm2
	vmovdqa64 %zmm0, 384(%rdx)
	vmovdqa64 %zmm2, 448(%rdx)
	vmovdqu64 16384(%rdi), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm0, %zmm2
	vpermt2q %zmm1, %zmm13, %zmm0
	vpermt2q %zmm1, %zmm14, %zmm2
	vmovdqa64 %zmm0, 512(%rdx)
	vmovdqa64 %zmm2, 576(%rdx)
	xorl %eax, %eax
	.p2align 5
.Lfive_pairs:
	vpmovzxdq 0(%rdx,%rax), %xmm0
	vpmovzxdq 128(%rdx,%rax), %xmm1
	vpmovzxdq 256(%rdx,%rax), %xmm2
	vpmovzxdq 384(%rdx,%rax), %xmm3
	vpmovzxdq 512(%rdx,%rax), %xmm4
	vpxor %xmm0, %xmm2, %xmm5
	vpclmulqdq $0, %xmm1, %xmm2, %xmm6
	vpclmulqdq $17, %xmm1, %xmm2, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 640(%rdx,%rax,2)
	vpxor %xmm1, %xmm3, %xmm5
	vpclmulqdq $0, %xmm2, %xmm3, %xmm6
	vpclmulqdq $17, %xmm2, %xmm3, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 896(%rdx,%rax,2)
	vpxor %xmm2, %xmm4, %xmm5
	vpclmulqdq $0, %xmm3, %xmm4, %xmm6
	vpclmulqdq $17, %xmm3, %xmm4, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 1152(%rdx,%rax,2)
	vpxor %xmm3, %xmm0, %xmm5
	vpclmulqdq $0, %xmm4, %xmm0, %xmm6
	vpclmulqdq $17, %xmm4, %xmm0, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 1408(%rdx,%rax,2)
	vpxor %xmm4, %xmm1, %xmm5
	vpclmulqdq $0, %xmm0, %xmm1, %xmm6
	vpclmulqdq $17, %xmm0, %xmm1, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 1664(%rdx,%rax,2)
	vpmovzxdq 8(%rdx,%rax), %xmm0
	vpmovzxdq 136(%rdx,%rax), %xmm1
	vpmovzxdq 264(%rdx,%rax), %xmm2
	vpmovzxdq 392(%rdx,%rax), %xmm3
	vpmovzxdq 520(%rdx,%rax), %xmm4
	vpxor %xmm0, %xmm2, %xmm5
	vpclmulqdq $0, %xmm1, %xmm2, %xmm6
	vpclmulqdq $17, %xmm1, %xmm2, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 656(%rdx,%rax,2)
	vpxor %xmm1, %xmm3, %xmm5
	vpclmulqdq $0, %xmm2, %xmm3, %xmm6
	vpclmulqdq $17, %xmm2, %xmm3, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 912(%rdx,%rax,2)
	vpxor %xmm2, %xmm4, %xmm5
	vpclmulqdq $0, %xmm3, %xmm4, %xmm6
	vpclmulqdq $17, %xmm3, %xmm4, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 1168(%rdx,%rax,2)
	vpxor %xmm3, %xmm0, %xmm5
	vpclmulqdq $0, %xmm4, %xmm0, %xmm6
	vpclmulqdq $17, %xmm4, %xmm0, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 1424(%rdx,%rax,2)
	vpxor %xmm4, %xmm1, %xmm5
	vpclmulqdq $0, %xmm0, %xmm1, %xmm6
	vpclmulqdq $17, %xmm0, %xmm1, %xmm7
	vpclmulqdq $0, %xmm5, %xmm15, %xmm8
	vpclmulqdq $17, %xmm5, %xmm15, %xmm9
	vpxor %xmm8, %xmm6, %xmm6
	vpxor %xmm9, %xmm7, %xmm7
	vpunpcklqdq %xmm7, %xmm6, %xmm6
	vmovdqa %xmm6, 1680(%rdx,%rax,2)
	addq $16, %rax
	cmpq $128, %rax
	jne .Lfive_pairs
	vmovdqa64 .Lfive_out0(%rip), %zmm10
	vmovdqa64 .Lfive_out1(%rip), %zmm11
	vmovdqa64 .Lfive_out2(%rip), %zmm12
	vmovdqa64 640(%rdx), %zmm0
	vmovdqa64 704(%rdx), %zmm1
	vmovdqa64 768(%rdx), %zmm2
	vmovdqa64 832(%rdx), %zmm3
	vpermt2w %zmm1, %zmm10, %zmm0
	vmovdqa64 %zmm0, 0(%rsi)
	vpermt2w %zmm2, %zmm11, %zmm1
	vmovdqa64 %zmm1, 64(%rsi)
	vpermt2w %zmm3, %zmm12, %zmm2
	vmovdqa64 %zmm2, 128(%rsi)
	vmovdqa64 896(%rdx), %zmm0
	vmovdqa64 960(%rdx), %zmm1
	vmovdqa64 1024(%rdx), %zmm2
	vmovdqa64 1088(%rdx), %zmm3
	vpermt2w %zmm1, %zmm10, %zmm0
	vmovdqa64 %zmm0, 12288(%rsi)
	vpermt2w %zmm2, %zmm11, %zmm1
	vmovdqa64 %zmm1, 12352(%rsi)
	vpermt2w %zmm3, %zmm12, %zmm2
	vmovdqa64 %zmm2, 12416(%rsi)
	vmovdqa64 1152(%rdx), %zmm0
	vmovdqa64 1216(%rdx), %zmm1
	vmovdqa64 1280(%rdx), %zmm2
	vmovdqa64 1344(%rdx), %zmm3
	vpermt2w %zmm1, %zmm10, %zmm0
	vmovdqa64 %zmm0, 24576(%rsi)
	vpermt2w %zmm2, %zmm11, %zmm1
	vmovdqa64 %zmm1, 24640(%rsi)
	vpermt2w %zmm3, %zmm12, %zmm2
	vmovdqa64 %zmm2, 24704(%rsi)
	vmovdqa64 1408(%rdx), %zmm0
	vmovdqa64 1472(%rdx), %zmm1
	vmovdqa64 1536(%rdx), %zmm2
	vmovdqa64 1600(%rdx), %zmm3
	vpermt2w %zmm1, %zmm10, %zmm0
	vmovdqa64 %zmm0, 36864(%rsi)
	vpermt2w %zmm2, %zmm11, %zmm1
	vmovdqa64 %zmm1, 36928(%rsi)
	vpermt2w %zmm3, %zmm12, %zmm2
	vmovdqa64 %zmm2, 36992(%rsi)
	vmovdqa64 1664(%rdx), %zmm0
	vmovdqa64 1728(%rdx), %zmm1
	vmovdqa64 1792(%rdx), %zmm2
	vmovdqa64 1856(%rdx), %zmm3
	vpermt2w %zmm1, %zmm10, %zmm0
	vmovdqa64 %zmm0, 49152(%rsi)
	vpermt2w %zmm2, %zmm11, %zmm1
	vmovdqa64 %zmm1, 49216(%rsi)
	vpermt2w %zmm3, %zmm12, %zmm2
	vmovdqa64 %zmm2, 49280(%rsi)
	addq $64, %rdi
	addq $192, %rsi
	decl %r9d
	jne .Lfive_z
	addq $16384, %rdi
	addq $49152, %rsi
	decl %r8d
	jne .Lfive_y
	vzeroupper
	retq
	.cfi_endproc
	.size rf_products_v4p,.-rf_products_v4p
	.text
	.p2align 6
	.globl rf_products_v4
	.hidden rf_products_v4
	.type rf_products_v4,@function
rf_products_v4:
	.cfi_startproc
	leaq .Lfive_order(%rip), %rax
	testl %ecx, %ecx
	je .Lfive_ordered
	addq $128, %rax
.Lfive_ordered:
	vmovdqa64 (%rax), %zmm30
	vmovdqa64 64(%rax), %zmm31
	vmovdqa64 .Lfive_eval0(%rip), %zmm23
	vmovdqa64 .Lfive_eval1(%rip), %zmm24
	vmovdqa64 .Lfive_eval2(%rip), %zmm25
	vmovdqa64 .Lfive_eval3(%rip), %zmm26
	vmovdqa64 .Lfive_eval4(%rip), %zmm27
	vmovdqa64 .Lfive_eval5(%rip), %zmm28
	vpbroadcastq .Lfive_bit(%rip), %zmm29
	movl $5, %r8d
.Lfive_row:
	movl $8, %r9d
	.p2align 5
.Lfive_strip:
	leaq 512(%rdi), %r10
	cmpl $1, %r9d
	jne .Lfive_ahead
	addq $16384, %r10
	cmpl $1, %r8d
	je .Lfive_tail
.Lfive_ahead:
	movq %rdx, %rcx
	xorl %eax, %eax
	.p2align 5
.Lfive_transpose:
	prefetcht1 0(%r10,%rax)
	vmovdqu64 0(%rdi,%rax), %zmm0
	prefetcht1 64(%r10,%rax)
	vmovdqu64 64(%rdi,%rax), %zmm1
	prefetcht1 128(%r10,%rax)
	vmovdqu64 128(%rdi,%rax), %zmm2
	prefetcht1 192(%r10,%rax)
	vmovdqu64 192(%rdi,%rax), %zmm3
	prefetcht1 256(%r10,%rax)
	vmovdqu64 256(%rdi,%rax), %zmm4
	prefetcht1 320(%r10,%rax)
	vmovdqu64 320(%rdi,%rax), %zmm5
	prefetcht1 384(%r10,%rax)
	vmovdqu64 384(%rdi,%rax), %zmm6
	prefetcht1 448(%r10,%rax)
	vmovdqu64 448(%rdi,%rax), %zmm7
	vpunpcklbw %zmm1, %zmm0, %zmm8
	vpunpckhbw %zmm1, %zmm0, %zmm12
	vpunpcklbw %zmm3, %zmm2, %zmm9
	vpunpckhbw %zmm3, %zmm2, %zmm13
	vpunpcklbw %zmm5, %zmm4, %zmm10
	vpunpckhbw %zmm5, %zmm4, %zmm14
	vpunpcklbw %zmm7, %zmm6, %zmm11
	vpunpckhbw %zmm7, %zmm6, %zmm15
	vpunpcklwd %zmm9, %zmm8, %zmm0
	vpunpckhwd %zmm9, %zmm8, %zmm4
	vpunpcklwd %zmm11, %zmm10, %zmm1
	vpunpckhwd %zmm11, %zmm10, %zmm5
	vpunpcklwd %zmm13, %zmm12, %zmm2
	vpunpckhwd %zmm13, %zmm12, %zmm6
	vpunpcklwd %zmm15, %zmm14, %zmm3
	vpunpckhwd %zmm15, %zmm14, %zmm7
	vpunpckldq %zmm1, %zmm0, %zmm8
	vpunpckhdq %zmm1, %zmm0, %zmm12
	vpunpckldq %zmm3, %zmm2, %zmm9
	vpunpckhdq %zmm3, %zmm2, %zmm13
	vpunpckldq %zmm5, %zmm4, %zmm10
	vpunpckhdq %zmm5, %zmm4, %zmm14
	vpunpckldq %zmm7, %zmm6, %zmm11
	vpunpckhdq %zmm7, %zmm6, %zmm15
	vpunpcklqdq %zmm12, %zmm8, %zmm0
	vmovdqa64 %zmm0, 0(%rcx)
	vpunpckhqdq %zmm12, %zmm8, %zmm1
	vmovdqa64 %zmm1, 64(%rcx)
	vpunpcklqdq %zmm13, %zmm9, %zmm2
	vmovdqa64 %zmm2, 1280(%rcx)
	vpunpckhqdq %zmm13, %zmm9, %zmm3
	vmovdqa64 %zmm3, 1344(%rcx)
	vpunpcklqdq %zmm14, %zmm10, %zmm4
	vmovdqa64 %zmm4, 640(%rcx)
	vpunpckhqdq %zmm14, %zmm10, %zmm5
	vmovdqa64 %zmm5, 704(%rcx)
	vpunpcklqdq %zmm15, %zmm11, %zmm6
	vmovdqa64 %zmm6, 1920(%rcx)
	vpunpckhqdq %zmm15, %zmm11, %zmm7
	vmovdqa64 %zmm7, 1984(%rcx)
	addq $128, %rcx
	addq $4096, %rax
	cmpq $20480, %rax
	jne .Lfive_transpose
.Lfive_eval:
	movq %rdx, %rax
	movq %rsi, %rcx
	movl $4, %r11d
	.p2align 5
.Lfive_group:
	vpermq 0(%rax), %zmm30, %zmm0
	vpermq 64(%rax), %zmm30, %zmm1
	vpermq 128(%rax), %zmm30, %zmm2
	vpermq 192(%rax), %zmm30, %zmm3
	vpermq 256(%rax), %zmm30, %zmm4
	vpermq 320(%rax), %zmm30, %zmm5
	vpermq 384(%rax), %zmm30, %zmm6
	vpermq 448(%rax), %zmm30, %zmm7
	vpermq 512(%rax), %zmm30, %zmm8
	vpermq 576(%rax), %zmm30, %zmm9
	vgf2p8affineqb $0, %zmm23, %zmm1, %zmm10
	vgf2p8affineqb $0, %zmm24, %zmm0, %zmm15
	vgf2p8affineqb $0, %zmm23, %zmm3, %zmm11
	vgf2p8affineqb $0, %zmm24, %zmm2, %zmm16
	vgf2p8affineqb $0, %zmm23, %zmm5, %zmm12
	vgf2p8affineqb $0, %zmm24, %zmm4, %zmm17
	vgf2p8affineqb $0, %zmm23, %zmm7, %zmm13
	vgf2p8affineqb $0, %zmm24, %zmm6, %zmm18
	vgf2p8affineqb $0, %zmm23, %zmm9, %zmm14
	vgf2p8affineqb $0, %zmm24, %zmm8, %zmm19
	vpxorq %zmm15, %zmm10, %zmm10
	vpxorq %zmm16, %zmm11, %zmm11
	vpxorq %zmm17, %zmm12, %zmm12
	vpxorq %zmm18, %zmm13, %zmm13
	vpxorq %zmm19, %zmm14, %zmm14
	vgf2p8mulb %zmm11, %zmm12, %zmm15
	vgf2p8mulb %zmm12, %zmm13, %zmm16
	vgf2p8mulb %zmm13, %zmm14, %zmm17
	vgf2p8mulb %zmm14, %zmm10, %zmm18
	vgf2p8mulb %zmm10, %zmm11, %zmm19
	vpternlogq $150, %zmm12, %zmm10, %zmm15
	vpternlogq $150, %zmm13, %zmm11, %zmm16
	vpternlogq $150, %zmm14, %zmm12, %zmm17
	vpternlogq $150, %zmm10, %zmm13, %zmm18
	vpternlogq $150, %zmm11, %zmm14, %zmm19
	vgf2p8affineqb $0, %zmm15, %zmm29, %zmm15
	vgf2p8affineqb $0, %zmm16, %zmm29, %zmm16
	vgf2p8affineqb $0, %zmm17, %zmm29, %zmm17
	vgf2p8affineqb $0, %zmm18, %zmm29, %zmm18
	vgf2p8affineqb $0, %zmm19, %zmm29, %zmm19
	vmovdqu64 %zmm15, 0(%rcx)
	vmovdqu64 %zmm16, 64(%rcx)
	vmovdqu64 %zmm17, 128(%rcx)
	vmovdqu64 %zmm18, 192(%rcx)
	vmovdqu64 %zmm19, 256(%rcx)
	vgf2p8affineqb $0, %zmm25, %zmm1, %zmm10
	vgf2p8affineqb $0, %zmm26, %zmm0, %zmm15
	vgf2p8affineqb $0, %zmm25, %zmm3, %zmm11
	vgf2p8affineqb $0, %zmm26, %zmm2, %zmm16
	vgf2p8affineqb $0, %zmm25, %zmm5, %zmm12
	vgf2p8affineqb $0, %zmm26, %zmm4, %zmm17
	vgf2p8affineqb $0, %zmm25, %zmm7, %zmm13
	vgf2p8affineqb $0, %zmm26, %zmm6, %zmm18
	vgf2p8affineqb $0, %zmm25, %zmm9, %zmm14
	vgf2p8affineqb $0, %zmm26, %zmm8, %zmm19
	vpxorq %zmm15, %zmm10, %zmm10
	vpxorq %zmm16, %zmm11, %zmm11
	vpxorq %zmm17, %zmm12, %zmm12
	vpxorq %zmm18, %zmm13, %zmm13
	vpxorq %zmm19, %zmm14, %zmm14
	vgf2p8mulb %zmm11, %zmm12, %zmm15
	vgf2p8mulb %zmm12, %zmm13, %zmm16
	vgf2p8mulb %zmm13, %zmm14, %zmm17
	vgf2p8mulb %zmm14, %zmm10, %zmm18
	vgf2p8mulb %zmm10, %zmm11, %zmm19
	vpternlogq $150, %zmm12, %zmm10, %zmm15
	vpternlogq $150, %zmm13, %zmm11, %zmm16
	vpternlogq $150, %zmm14, %zmm12, %zmm17
	vpternlogq $150, %zmm10, %zmm13, %zmm18
	vpternlogq $150, %zmm11, %zmm14, %zmm19
	vgf2p8affineqb $0, %zmm15, %zmm29, %zmm15
	vgf2p8affineqb $0, %zmm16, %zmm29, %zmm16
	vgf2p8affineqb $0, %zmm17, %zmm29, %zmm17
	vgf2p8affineqb $0, %zmm18, %zmm29, %zmm18
	vgf2p8affineqb $0, %zmm19, %zmm29, %zmm19
	vmovdqu64 %zmm15, 102400(%rcx)
	vmovdqu64 %zmm16, 102464(%rcx)
	vmovdqu64 %zmm17, 102528(%rcx)
	vmovdqu64 %zmm18, 102592(%rcx)
	vmovdqu64 %zmm19, 102656(%rcx)
	vgf2p8affineqb $0, %zmm27, %zmm1, %zmm10
	vgf2p8affineqb $0, %zmm28, %zmm0, %zmm15
	vgf2p8affineqb $0, %zmm27, %zmm3, %zmm11
	vgf2p8affineqb $0, %zmm28, %zmm2, %zmm16
	vgf2p8affineqb $0, %zmm27, %zmm5, %zmm12
	vgf2p8affineqb $0, %zmm28, %zmm4, %zmm17
	vgf2p8affineqb $0, %zmm27, %zmm7, %zmm13
	vgf2p8affineqb $0, %zmm28, %zmm6, %zmm18
	vgf2p8affineqb $0, %zmm27, %zmm9, %zmm14
	vgf2p8affineqb $0, %zmm28, %zmm8, %zmm19
	vpxorq %zmm15, %zmm10, %zmm10
	vpxorq %zmm16, %zmm11, %zmm11
	vpxorq %zmm17, %zmm12, %zmm12
	vpxorq %zmm18, %zmm13, %zmm13
	vpxorq %zmm19, %zmm14, %zmm14
	vgf2p8mulb %zmm11, %zmm12, %zmm15
	vgf2p8mulb %zmm12, %zmm13, %zmm16
	vgf2p8mulb %zmm13, %zmm14, %zmm17
	vgf2p8mulb %zmm14, %zmm10, %zmm18
	vgf2p8mulb %zmm10, %zmm11, %zmm19
	vpternlogq $150, %zmm12, %zmm10, %zmm15
	vpternlogq $150, %zmm13, %zmm11, %zmm16
	vpternlogq $150, %zmm14, %zmm12, %zmm17
	vpternlogq $150, %zmm10, %zmm13, %zmm18
	vpternlogq $150, %zmm11, %zmm14, %zmm19
	vgf2p8affineqb $0, %zmm15, %zmm29, %zmm15
	vgf2p8affineqb $0, %zmm16, %zmm29, %zmm16
	vgf2p8affineqb $0, %zmm17, %zmm29, %zmm17
	vgf2p8affineqb $0, %zmm18, %zmm29, %zmm18
	vgf2p8affineqb $0, %zmm19, %zmm29, %zmm19
	vmovdqu64 %zmm15, 204800(%rcx)
	vmovdqu64 %zmm16, 204864(%rcx)
	vmovdqu64 %zmm17, 204928(%rcx)
	vmovdqu64 %zmm18, 204992(%rcx)
	vmovdqu64 %zmm19, 205056(%rcx)
	vpermq 0(%rax), %zmm31, %zmm0
	vpermq 64(%rax), %zmm31, %zmm1
	vpermq 128(%rax), %zmm31, %zmm2
	vpermq 192(%rax), %zmm31, %zmm3
	vpermq 256(%rax), %zmm31, %zmm4
	vpermq 320(%rax), %zmm31, %zmm5
	vpermq 384(%rax), %zmm31, %zmm6
	vpermq 448(%rax), %zmm31, %zmm7
	vpermq 512(%rax), %zmm31, %zmm8
	vpermq 576(%rax), %zmm31, %zmm9
	vgf2p8affineqb $0, %zmm23, %zmm1, %zmm10
	vgf2p8affineqb $0, %zmm24, %zmm0, %zmm15
	vgf2p8affineqb $0, %zmm23, %zmm3, %zmm11
	vgf2p8affineqb $0, %zmm24, %zmm2, %zmm16
	vgf2p8affineqb $0, %zmm23, %zmm5, %zmm12
	vgf2p8affineqb $0, %zmm24, %zmm4, %zmm17
	vgf2p8affineqb $0, %zmm23, %zmm7, %zmm13
	vgf2p8affineqb $0, %zmm24, %zmm6, %zmm18
	vgf2p8affineqb $0, %zmm23, %zmm9, %zmm14
	vgf2p8affineqb $0, %zmm24, %zmm8, %zmm19
	vpxorq %zmm15, %zmm10, %zmm10
	vpxorq %zmm16, %zmm11, %zmm11
	vpxorq %zmm17, %zmm12, %zmm12
	vpxorq %zmm18, %zmm13, %zmm13
	vpxorq %zmm19, %zmm14, %zmm14
	vgf2p8mulb %zmm11, %zmm12, %zmm15
	vgf2p8mulb %zmm12, %zmm13, %zmm16
	vgf2p8mulb %zmm13, %zmm14, %zmm17
	vgf2p8mulb %zmm14, %zmm10, %zmm18
	vgf2p8mulb %zmm10, %zmm11, %zmm19
	vpternlogq $150, %zmm12, %zmm10, %zmm15
	vpternlogq $150, %zmm13, %zmm11, %zmm16
	vpternlogq $150, %zmm14, %zmm12, %zmm17
	vpternlogq $150, %zmm10, %zmm13, %zmm18
	vpternlogq $150, %zmm11, %zmm14, %zmm19
	vgf2p8affineqb $0, %zmm15, %zmm29, %zmm15
	vgf2p8affineqb $0, %zmm16, %zmm29, %zmm16
	vgf2p8affineqb $0, %zmm17, %zmm29, %zmm17
	vgf2p8affineqb $0, %zmm18, %zmm29, %zmm18
	vgf2p8affineqb $0, %zmm19, %zmm29, %zmm19
	vmovdqu64 %zmm15, 51200(%rcx)
	vmovdqu64 %zmm16, 51264(%rcx)
	vmovdqu64 %zmm17, 51328(%rcx)
	vmovdqu64 %zmm18, 51392(%rcx)
	vmovdqu64 %zmm19, 51456(%rcx)
	vgf2p8affineqb $0, %zmm25, %zmm1, %zmm10
	vgf2p8affineqb $0, %zmm26, %zmm0, %zmm15
	vgf2p8affineqb $0, %zmm25, %zmm3, %zmm11
	vgf2p8affineqb $0, %zmm26, %zmm2, %zmm16
	vgf2p8affineqb $0, %zmm25, %zmm5, %zmm12
	vgf2p8affineqb $0, %zmm26, %zmm4, %zmm17
	vgf2p8affineqb $0, %zmm25, %zmm7, %zmm13
	vgf2p8affineqb $0, %zmm26, %zmm6, %zmm18
	vgf2p8affineqb $0, %zmm25, %zmm9, %zmm14
	vgf2p8affineqb $0, %zmm26, %zmm8, %zmm19
	vpxorq %zmm15, %zmm10, %zmm10
	vpxorq %zmm16, %zmm11, %zmm11
	vpxorq %zmm17, %zmm12, %zmm12
	vpxorq %zmm18, %zmm13, %zmm13
	vpxorq %zmm19, %zmm14, %zmm14
	vgf2p8mulb %zmm11, %zmm12, %zmm15
	vgf2p8mulb %zmm12, %zmm13, %zmm16
	vgf2p8mulb %zmm13, %zmm14, %zmm17
	vgf2p8mulb %zmm14, %zmm10, %zmm18
	vgf2p8mulb %zmm10, %zmm11, %zmm19
	vpternlogq $150, %zmm12, %zmm10, %zmm15
	vpternlogq $150, %zmm13, %zmm11, %zmm16
	vpternlogq $150, %zmm14, %zmm12, %zmm17
	vpternlogq $150, %zmm10, %zmm13, %zmm18
	vpternlogq $150, %zmm11, %zmm14, %zmm19
	vgf2p8affineqb $0, %zmm15, %zmm29, %zmm15
	vgf2p8affineqb $0, %zmm16, %zmm29, %zmm16
	vgf2p8affineqb $0, %zmm17, %zmm29, %zmm17
	vgf2p8affineqb $0, %zmm18, %zmm29, %zmm18
	vgf2p8affineqb $0, %zmm19, %zmm29, %zmm19
	vmovdqu64 %zmm15, 153600(%rcx)
	vmovdqu64 %zmm16, 153664(%rcx)
	vmovdqu64 %zmm17, 153728(%rcx)
	vmovdqu64 %zmm18, 153792(%rcx)
	vmovdqu64 %zmm19, 153856(%rcx)
	vgf2p8affineqb $0, %zmm27, %zmm1, %zmm10
	vgf2p8affineqb $0, %zmm28, %zmm0, %zmm15
	vgf2p8affineqb $0, %zmm27, %zmm3, %zmm11
	vgf2p8affineqb $0, %zmm28, %zmm2, %zmm16
	vgf2p8affineqb $0, %zmm27, %zmm5, %zmm12
	vgf2p8affineqb $0, %zmm28, %zmm4, %zmm17
	vgf2p8affineqb $0, %zmm27, %zmm7, %zmm13
	vgf2p8affineqb $0, %zmm28, %zmm6, %zmm18
	vgf2p8affineqb $0, %zmm27, %zmm9, %zmm14
	vgf2p8affineqb $0, %zmm28, %zmm8, %zmm19
	vpxorq %zmm15, %zmm10, %zmm10
	vpxorq %zmm16, %zmm11, %zmm11
	vpxorq %zmm17, %zmm12, %zmm12
	vpxorq %zmm18, %zmm13, %zmm13
	vpxorq %zmm19, %zmm14, %zmm14
	vgf2p8mulb %zmm11, %zmm12, %zmm15
	vgf2p8mulb %zmm12, %zmm13, %zmm16
	vgf2p8mulb %zmm13, %zmm14, %zmm17
	vgf2p8mulb %zmm14, %zmm10, %zmm18
	vgf2p8mulb %zmm10, %zmm11, %zmm19
	vpternlogq $150, %zmm12, %zmm10, %zmm15
	vpternlogq $150, %zmm13, %zmm11, %zmm16
	vpternlogq $150, %zmm14, %zmm12, %zmm17
	vpternlogq $150, %zmm10, %zmm13, %zmm18
	vpternlogq $150, %zmm11, %zmm14, %zmm19
	vgf2p8affineqb $0, %zmm15, %zmm29, %zmm15
	vgf2p8affineqb $0, %zmm16, %zmm29, %zmm16
	vgf2p8affineqb $0, %zmm17, %zmm29, %zmm17
	vgf2p8affineqb $0, %zmm18, %zmm29, %zmm18
	vgf2p8affineqb $0, %zmm19, %zmm29, %zmm19
	vmovdqu64 %zmm15, 256000(%rcx)
	vmovdqu64 %zmm16, 256064(%rcx)
	vmovdqu64 %zmm17, 256128(%rcx)
	vmovdqu64 %zmm18, 256192(%rcx)
	vmovdqu64 %zmm19, 256256(%rcx)
	addq $640, %rax
	addq $12800, %rcx
	decl %r11d
	jne .Lfive_group
	movq %r10, %rdi
	addq $320, %rsi
	decl %r9d
	jne .Lfive_strip
	decl %r8d
	jne .Lfive_row
	vzeroupper
	retq
.Lfive_tail:
	movq %rdx, %rcx
	xorl %eax, %eax
.Lfive_noahead:
	vmovdqu64 0(%rdi,%rax), %zmm0
	vmovdqu64 64(%rdi,%rax), %zmm1
	vmovdqu64 128(%rdi,%rax), %zmm2
	vmovdqu64 192(%rdi,%rax), %zmm3
	vmovdqu64 256(%rdi,%rax), %zmm4
	vmovdqu64 320(%rdi,%rax), %zmm5
	vmovdqu64 384(%rdi,%rax), %zmm6
	vmovdqu64 448(%rdi,%rax), %zmm7
	vpunpcklbw %zmm1, %zmm0, %zmm8
	vpunpckhbw %zmm1, %zmm0, %zmm12
	vpunpcklbw %zmm3, %zmm2, %zmm9
	vpunpckhbw %zmm3, %zmm2, %zmm13
	vpunpcklbw %zmm5, %zmm4, %zmm10
	vpunpckhbw %zmm5, %zmm4, %zmm14
	vpunpcklbw %zmm7, %zmm6, %zmm11
	vpunpckhbw %zmm7, %zmm6, %zmm15
	vpunpcklwd %zmm9, %zmm8, %zmm0
	vpunpckhwd %zmm9, %zmm8, %zmm4
	vpunpcklwd %zmm11, %zmm10, %zmm1
	vpunpckhwd %zmm11, %zmm10, %zmm5
	vpunpcklwd %zmm13, %zmm12, %zmm2
	vpunpckhwd %zmm13, %zmm12, %zmm6
	vpunpcklwd %zmm15, %zmm14, %zmm3
	vpunpckhwd %zmm15, %zmm14, %zmm7
	vpunpckldq %zmm1, %zmm0, %zmm8
	vpunpckhdq %zmm1, %zmm0, %zmm12
	vpunpckldq %zmm3, %zmm2, %zmm9
	vpunpckhdq %zmm3, %zmm2, %zmm13
	vpunpckldq %zmm5, %zmm4, %zmm10
	vpunpckhdq %zmm5, %zmm4, %zmm14
	vpunpckldq %zmm7, %zmm6, %zmm11
	vpunpckhdq %zmm7, %zmm6, %zmm15
	vpunpcklqdq %zmm12, %zmm8, %zmm0
	vmovdqa64 %zmm0, 0(%rcx)
	vpunpckhqdq %zmm12, %zmm8, %zmm1
	vmovdqa64 %zmm1, 64(%rcx)
	vpunpcklqdq %zmm13, %zmm9, %zmm2
	vmovdqa64 %zmm2, 1280(%rcx)
	vpunpckhqdq %zmm13, %zmm9, %zmm3
	vmovdqa64 %zmm3, 1344(%rcx)
	vpunpcklqdq %zmm14, %zmm10, %zmm4
	vmovdqa64 %zmm4, 640(%rcx)
	vpunpckhqdq %zmm14, %zmm10, %zmm5
	vmovdqa64 %zmm5, 704(%rcx)
	vpunpcklqdq %zmm15, %zmm11, %zmm6
	vmovdqa64 %zmm6, 1920(%rcx)
	vpunpckhqdq %zmm15, %zmm11, %zmm7
	vmovdqa64 %zmm7, 1984(%rcx)
	addq $128, %rcx
	addq $4096, %rax
	cmpq $20480, %rax
	jne .Lfive_noahead
	jmp .Lfive_eval
	.cfi_endproc
	.size rf_products_v4,.-rf_products_v4
	.section .rodata
	.p2align 6
.Lfive_lookup:
	.byte 0,11,242,249,10,1,248,243,12,7,254,245,6,13,244,255,0,218,158,68,110,180,240,42,70,156,216,2,40,242,182,108,0,220,126,162,84,136,42,246,252,32,130,94,168,116,214,10,0,200,112,184,134,78,246,62,22,222,102,174,144,88,224,40,0,197,121,188,78,139,55,242,116,177,13,200,58,255,67,134,0,87,28,75,190,233,162,245,82,5,78,25,236,187,240,167,0,124,158,226,20,104,138,246,60,64,162,222,40,84,182,202,0,252,87,171,115,143,36,216,138,118,221,33,249,5,174,82,0,64,127,63,75,11,52,116,114,50,13,77,57,121,70,6,0,83,29,78,4,87,25,74,120,43,101,54,124,47,97,50,0,9,16,25,31,22,15,6,33,40,49,56,62,55,46,39,0,76,119,59,24,84,111,35,129,205,246,186,153,213,238,162
	.p2align 6
.Lfive_masks:
	.long 252645135,16711935,4278255360
	.p2align 6
.Lfive_ones:
	.quad 11647409
	.p2align 6
.Lfive_low:
	.quad 0,1,8,9,2,3,10,11
	.p2align 6
.Lfive_high:
	.quad 4,5,12,13,6,7,14,15
	.p2align 6
.Lfive_out0:
	.short 0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30,32,33,34,36,37,38,40,41
	.p2align 6
.Lfive_out1:
	.short 10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30,32,33,34,36,37,38,40,41,42,44,45,46,48,49,50,52
	.p2align 6
.Lfive_out2:
	.short 21,22,24,25,26,28,29,30,32,33,34,36,37,38,40,41,42,44,45,46,48,49,50,52,53,54,56,57,58,60,61,62
	.p2align 6
.Lfive_order:
	.quad 0,1,2,3,0,1,2,3,4,5,6,7,4,5,6,7,0,1,2,3,4,5,6,7,4,5,6,7,0,1,2,3
	.p2align 6
.Lfive_eval0:
	.byte 13,75,62,163,84,49,161,212,13,75,62,163,84,49,161,212,13,75,62,163,84,49,161,212,13,75,62,163,84,49,161,212,97,184,166,178,138,212,17,177,97,184,166,178,138,212,17,177,97,184,166,178,138,212,17,177,97,184,166,178,138,212,17,177
	.p2align 6
.Lfive_eval1:
	.byte 35,222,118,30,118,13,244,208,35,222,118,30,118,13,244,208,35,222,118,30,118,13,244,208,35,222,118,30,118,13,244,208,122,156,135,170,217,180,187,151,122,156,135,170,217,180,187,151,122,156,135,170,217,180,187,151,122,156,135,170,217,180,187,151
	.p2align 6
.Lfive_eval2:
	.byte 204,37,103,195,83,190,167,48,204,37,103,195,83,190,167,48,204,37,103,195,83,190,167,48,204,37,103,195,83,190,167,48,117,200,161,103,34,209,38,139,117,200,161,103,34,209,38,139,117,200,161,103,34,209,38,139,117,200,161,103,34,209,38,139
	.p2align 6
.Lfive_eval3:
	.byte 198,110,115,149,177,60,200,185,198,110,115,149,177,60,200,185,198,110,115,149,177,60,200,185,198,110,115,149,177,60,200,185,242,208,76,191,106,83,49,193,242,208,76,191,106,83,49,193,242,208,76,191,106,83,49,193,242,208,76,191,106,83,49,193
	.p2align 6
.Lfive_eval4:
	.byte 182,77,43,212,77,92,42,46,182,77,43,212,77,92,42,46,182,77,43,212,77,92,42,46,182,77,43,212,77,92,42,46,236,248,121,206,59,251,4,65,236,248,121,206,59,251,4,65,236,248,121,206,59,251,4,65,236,248,121,206,59,251,4,65
	.p2align 6
.Lfive_eval5:
	.byte 44,48,132,139,204,96,157,220,44,48,132,139,204,96,157,220,44,48,132,139,204,96,157,220,44,48,132,139,204,96,157,220,174,173,157,151,4,218,138,251,174,173,157,151,4,218,138,251,174,173,157,151,4,218,138,251,174,173,157,151,4,218,138,251
	.p2align 6
.Lfive_bit:
	.quad 9241421688590303745
	.text
	.p2align 6
	.globl rf_skip_pack_v4p
	.hidden rf_skip_pack_v4p
	.type rf_skip_pack_v4p,@function
rf_skip_pack_v4p:
	.cfi_startproc
	movq %rdx, %rax
	shlq $6, %rax
	addq %rax, %rdi
	cmpq $1336, %rdx
	jae .Lpair_tail
	andl $63, %edx
	leaq 512(%rdi), %rcx
	cmpq $56, %rdx
	jb .Lpair_ahead
	addq $16384, %rcx
.Lpair_ahead:
	prefetcht1 0(%rcx)
	prefetcht1 64(%rcx)
	prefetcht1 4096(%rcx)
	prefetcht1 4160(%rcx)
	prefetcht1 8192(%rcx)
	prefetcht1 8256(%rcx)
	prefetcht1 12288(%rcx)
	prefetcht1 12352(%rcx)
	prefetcht1 16384(%rcx)
	prefetcht1 16448(%rcx)
.Lpair_tail:
	vbroadcasti32x4 .Lfive_lookup+0(%rip), %zmm16
	vbroadcasti32x4 .Lfive_lookup+16(%rip), %zmm17
	vbroadcasti32x4 .Lfive_lookup+32(%rip), %zmm18
	vbroadcasti32x4 .Lfive_lookup+48(%rip), %zmm19
	vbroadcasti32x4 .Lfive_lookup+64(%rip), %zmm20
	vbroadcasti32x4 .Lfive_lookup+80(%rip), %zmm21
	vbroadcasti32x4 .Lfive_lookup+96(%rip), %zmm22
	vbroadcasti32x4 .Lfive_lookup+112(%rip), %zmm23
	vbroadcasti32x4 .Lfive_lookup+128(%rip), %zmm24
	vbroadcasti32x4 .Lfive_lookup+144(%rip), %zmm25
	vbroadcasti32x4 .Lfive_lookup+160(%rip), %zmm26
	vbroadcasti32x4 .Lfive_lookup+176(%rip), %zmm27
	vpbroadcastd .Lfive_masks(%rip), %zmm28
	vpbroadcastd .Lfive_masks+4(%rip), %zmm29
	vpbroadcastd .Lfive_masks+8(%rip), %zmm30
	vmovdqa64 .Lpair_low(%rip), %zmm13
	vmovdqa64 .Lpair_high(%rip), %zmm14
	xorl %eax, %eax
	.p2align 5
.Lpair_lane:
	vmovdqu64 0(%rdi,%rax), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm0, %zmm8
	vmovdqa64 %zmm1, %zmm9
	vmovdqu64 64(%rdi,%rax), %zmm0
	vpsrlw $4, %zmm0, %zmm1
	vpandd %zmm0, %zmm28, %zmm0
	vpshufb %zmm0, %zmm16, %zmm3
	vpandd %zmm1, %zmm28, %zmm1
	vpshufb %zmm1, %zmm17, %zmm4
	vpshufb %zmm0, %zmm18, %zmm5
	vpshufb %zmm1, %zmm19, %zmm6
	vpxord %zmm5, %zmm6, %zmm5
	vpsrlw $8, %zmm5, %zmm5
	vpternlogq $72, %zmm3, %zmm29, %zmm4
	vpshufb %zmm0, %zmm20, %zmm3
	vpshufb %zmm1, %zmm21, %zmm6
	vpxord %zmm3, %zmm6, %zmm3
	vpsllw $8, %zmm3, %zmm3
	vpshufb %zmm0, %zmm22, %zmm6
	vpshufb %zmm1, %zmm23, %zmm7
	vpxord %zmm6, %zmm7, %zmm6
	vpternlogq $108, %zmm30, %zmm3, %zmm6
	vpternlogq $246, %zmm5, %zmm4, %zmm6
	vpshufb %zmm0, %zmm24, %zmm3
	vpshufb %zmm1, %zmm25, %zmm4
	vpxord %zmm3, %zmm4, %zmm3
	vpshufb %zmm0, %zmm26, %zmm0
	vpshufb %zmm1, %zmm27, %zmm1
	vpxord %zmm0, %zmm1, %zmm0
	vpsrlw $8, %zmm0, %zmm1
	vpternlogq $120, %zmm29, %zmm3, %zmm1
	vpunpcklwd %zmm1, %zmm6, %zmm0
	vpunpckhwd %zmm1, %zmm6, %zmm1
	vmovdqa64 %zmm8, %zmm10
	vpermt2d %zmm0, %zmm13, %zmm10
	vpmovzxdq %ymm10, %zmm11
	vextracti64x4 $1, %zmm10, %ymm12
	vmovdqu64 %zmm11, 0(%rsi)
	vpmovzxdq %ymm12, %zmm12
	vmovdqu64 %zmm12, 128(%rsi)
	vpermt2d %zmm0, %zmm14, %zmm8
	vpmovzxdq %ymm8, %zmm11
	vextracti64x4 $1, %zmm8, %ymm12
	vmovdqu64 %zmm11, 1280(%rsi)
	vpmovzxdq %ymm12, %zmm12
	vmovdqu64 %zmm12, 1408(%rsi)
	vmovdqa64 %zmm9, %zmm10
	vpermt2d %zmm1, %zmm13, %zmm10
	vpmovzxdq %ymm10, %zmm11
	vextracti64x4 $1, %zmm10, %ymm12
	vmovdqu64 %zmm11, 64(%rsi)
	vpmovzxdq %ymm12, %zmm12
	vmovdqu64 %zmm12, 192(%rsi)
	vpermt2d %zmm1, %zmm14, %zmm9
	vpmovzxdq %ymm9, %zmm11
	vextracti64x4 $1, %zmm9, %ymm12
	vmovdqu64 %zmm11, 1344(%rsi)
	vpmovzxdq %ymm12, %zmm12
	vmovdqu64 %zmm12, 1472(%rsi)
	addq $4096, %rax
	addq $256, %rsi
	cmpq $20480, %rax
	jne .Lpair_lane
	vzeroupper
	retq
	.cfi_endproc
	.size rf_skip_pack_v4p,.-rf_skip_pack_v4p
	.section .rodata
	.p2align 6
.Lpair_low:
	.long 0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23
	.p2align 6
.Lpair_high:
	.long 8,24,9,25,10,26,11,27,12,28,13,29,14,30,15,31
	.section .note.GNU-stack,"",@progbits
