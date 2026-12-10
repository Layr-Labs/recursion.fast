# Zen 4 AVX-512 zero-spill, zero-GPR-clobber BitFold OUTPUT_STAGES register transpose
# Input:  %zmm15..%zmm8 = c0[0..7], %zmm7..%zmm0 = c1[0..7]
# Output: %zmm0..%zmm7  = c0[0..7], %zmm8..%zmm15 = c1[0..7]
# Clobbers ONLY %zmm0..%zmm25 (preserves ALL GPRs, FLAGS, and %zmm26..%zmm31!)

	.section	.rodata,"a",@progbits
	.p2align	6
.Lrf_bf_stages:
	# s0_lo
	.byte	0,1,2,3,4,5,6,7,64,65,66,67,68,69,70,71
	.byte	16,17,18,19,20,21,22,23,80,81,82,83,84,85,86,87
	.byte	32,33,34,35,36,37,38,39,96,97,98,99,100,101,102,103
	.byte	48,49,50,51,52,53,54,55,112,113,114,115,116,117,118,119
	# s0_hi
	.byte	8,9,10,11,12,13,14,15,72,73,74,75,76,77,78,79
	.byte	24,25,26,27,28,29,30,31,88,89,90,91,92,93,94,95
	.byte	40,41,42,43,44,45,46,47,104,105,106,107,108,109,110,111
	.byte	56,57,58,59,60,61,62,63,120,121,122,123,124,125,126,127
	# s1_lo
	.byte	0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
	.byte	64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79
	.byte	32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
	.byte	96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111
	# s1_hi
	.byte	16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
	.byte	80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95
	.byte	48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63
	.byte	112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127
	# s2_lo
	.byte	0,8,16,24,64,72,80,88,1,9,17,25,65,73,81,89
	.byte	2,10,18,26,66,74,82,90,3,11,19,27,67,75,83,91
	.byte	4,12,20,28,68,76,84,92,5,13,21,29,69,77,85,93
	.byte	6,14,22,30,70,78,86,94,7,15,23,31,71,79,87,95
	# s2_hi
	.byte	32,40,48,56,96,104,112,120,33,41,49,57,97,105,113,121
	.byte	34,42,50,58,98,106,114,122,35,43,51,59,99,107,115,123
	.byte	36,44,52,60,100,108,116,124,37,45,53,61,101,109,117,125
	.byte	38,46,54,62,102,110,118,126,39,47,55,63,103,111,119,127

	.section	.text.rf_bitfold_transpose_rev_v4,"ax",@progbits
	.p2align	5
	.globl	rf_bitfold_transpose_rev_v4
	.hidden	rf_bitfold_transpose_rev_v4
	.type	rf_bitfold_transpose_rev_v4,@function
rf_bitfold_transpose_rev_v4:
	.cfi_startproc
	vmovdqa64	.Lrf_bf_stages(%rip), %zmm16
	vmovdqa64	.Lrf_bf_stages+64(%rip), %zmm17
	vmovdqa64	%zmm15, %zmm18
	vpermt2b	%zmm14, %zmm16, %zmm15
	vpermt2b	%zmm14, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm14
	vmovdqa64	%zmm13, %zmm18
	vpermt2b	%zmm12, %zmm16, %zmm13
	vpermt2b	%zmm12, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm12
	vmovdqa64	%zmm11, %zmm18
	vpermt2b	%zmm10, %zmm16, %zmm11
	vpermt2b	%zmm10, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm10
	vmovdqa64	%zmm9, %zmm18
	vpermt2b	%zmm8, %zmm16, %zmm9
	vpermt2b	%zmm8, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm8
	vmovdqa64	%zmm7, %zmm18
	vpermt2b	%zmm6, %zmm16, %zmm7
	vpermt2b	%zmm6, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm6
	vmovdqa64	%zmm5, %zmm18
	vpermt2b	%zmm4, %zmm16, %zmm5
	vpermt2b	%zmm4, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm4
	vmovdqa64	%zmm3, %zmm18
	vpermt2b	%zmm2, %zmm16, %zmm3
	vpermt2b	%zmm2, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm2
	vmovdqa64	%zmm1, %zmm18
	vpermt2b	%zmm0, %zmm16, %zmm1
	vpermt2b	%zmm0, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm0
	vmovdqa64	.Lrf_bf_stages+128(%rip), %zmm16
	vmovdqa64	.Lrf_bf_stages+192(%rip), %zmm17
	vmovdqa64	%zmm15, %zmm18
	vpermt2b	%zmm13, %zmm16, %zmm15
	vpermt2b	%zmm13, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm13
	vmovdqa64	%zmm14, %zmm18
	vpermt2b	%zmm12, %zmm16, %zmm14
	vpermt2b	%zmm12, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm12
	vmovdqa64	%zmm11, %zmm18
	vpermt2b	%zmm9, %zmm16, %zmm11
	vpermt2b	%zmm9, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm9
	vmovdqa64	%zmm10, %zmm18
	vpermt2b	%zmm8, %zmm16, %zmm10
	vpermt2b	%zmm8, %zmm17, %zmm18
	vmovdqa64	%zmm18, %zmm8
	vmovdqa64	%zmm7, %zmm18
	vpermt2b	%zmm5, %zmm16, %zmm18
	vmovdqa64	%zmm7, %zmm20
	vpermt2b	%zmm5, %zmm17, %zmm20
	vmovdqa64	%zmm6, %zmm19
	vpermt2b	%zmm4, %zmm16, %zmm19
	vmovdqa64	%zmm6, %zmm21
	vpermt2b	%zmm4, %zmm17, %zmm21
	vmovdqa64	%zmm3, %zmm22
	vpermt2b	%zmm1, %zmm16, %zmm22
	vmovdqa64	%zmm3, %zmm24
	vpermt2b	%zmm1, %zmm17, %zmm24
	vmovdqa64	%zmm2, %zmm23
	vpermt2b	%zmm0, %zmm16, %zmm23
	vmovdqa64	%zmm2, %zmm25
	vpermt2b	%zmm0, %zmm17, %zmm25
	vmovdqa64	.Lrf_bf_stages+256(%rip), %zmm16
	vmovdqa64	.Lrf_bf_stages+320(%rip), %zmm17
	vmovdqa64	%zmm15, %zmm0
	vpermt2b	%zmm11, %zmm16, %zmm0
	vmovdqa64	%zmm15, %zmm4
	vpermt2b	%zmm11, %zmm17, %zmm4
	vmovdqa64	%zmm14, %zmm1
	vpermt2b	%zmm10, %zmm16, %zmm1
	vmovdqa64	%zmm14, %zmm5
	vpermt2b	%zmm10, %zmm17, %zmm5
	vmovdqa64	%zmm13, %zmm2
	vpermt2b	%zmm9, %zmm16, %zmm2
	vmovdqa64	%zmm13, %zmm6
	vpermt2b	%zmm9, %zmm17, %zmm6
	vmovdqa64	%zmm12, %zmm3
	vpermt2b	%zmm8, %zmm16, %zmm3
	vmovdqa64	%zmm12, %zmm7
	vpermt2b	%zmm8, %zmm17, %zmm7
	vmovdqa64	%zmm18, %zmm8
	vpermt2b	%zmm22, %zmm16, %zmm8
	vmovdqa64	%zmm18, %zmm12
	vpermt2b	%zmm22, %zmm17, %zmm12
	vmovdqa64	%zmm19, %zmm9
	vpermt2b	%zmm23, %zmm16, %zmm9
	vmovdqa64	%zmm19, %zmm13
	vpermt2b	%zmm23, %zmm17, %zmm13
	vmovdqa64	%zmm20, %zmm10
	vpermt2b	%zmm24, %zmm16, %zmm10
	vmovdqa64	%zmm20, %zmm14
	vpermt2b	%zmm24, %zmm17, %zmm14
	vmovdqa64	%zmm21, %zmm11
	vpermt2b	%zmm25, %zmm16, %zmm11
	vmovdqa64	%zmm21, %zmm15
	vpermt2b	%zmm25, %zmm17, %zmm15
	retq
.Lrf_bf_end:
	.size	rf_bitfold_transpose_rev_v4, .Lrf_bf_end-rf_bitfold_transpose_rev_v4
	.cfi_endproc

	.section	.note.GNU-stack,"",@progbits
