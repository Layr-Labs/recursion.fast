# Packed tree reconstruction, System V x86-64 AVX-512F.
# rdi and rsi address disjoint 64-byte-aligned [25][64] vectors.
# rdx gives the round constant of the stored layer being consumed.
# Shift chi and iota through theta, then scatter through rho and pi.
# A group ends whenever another destination lane wraps modulo 64.
# Source-independent control except for the public iota value.
	.text
	.p2align 6
	.globl rf_t24_rebuild
	.hidden rf_t24_rebuild
	.type rf_t24_rebuild,@function
rf_t24_rebuild:
	.cfi_startproc
	xorl	%eax, %eax
	vpxord	%zmm25, %zmm25, %zmm25
	vpxord	%zmm26, %zmm26, %zmm26
	vpxord	%zmm27, %zmm27, %zmm27
	vpxord	%zmm28, %zmm28, %zmm28
	vpxord	%zmm29, %zmm29, %zmm29
.Lrf_rebuild_z0:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 6912(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 35648(%rsi,%rax)
	vmovdqa64	%zmm22, 40768(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 81408(%rsi,%rax)
	vmovdqa64	%zmm2, 85888(%rsi,%rax)
	vmovdqa64	%zmm8, 89536(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$128, %eax
	jb	.Lrf_rebuild_z0
.Lrf_rebuild_z2:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 6912(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 35648(%rsi,%rax)
	vmovdqa64	%zmm22, 40768(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 81408(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 89536(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z3:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 6912(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 35648(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 81408(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 89536(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$512, %eax
	jb	.Lrf_rebuild_z3
.Lrf_rebuild_z8:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 6912(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 35648(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 89536(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z9:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 6912(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 35648(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$1216, %eax
	jb	.Lrf_rebuild_z9
.Lrf_rebuild_z19:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 6912(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z20:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 10944(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z21:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 96832(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$1472, %eax
	jb	.Lrf_rebuild_z21
.Lrf_rebuild_z23:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 92608(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$1600, %eax
	jb	.Lrf_rebuild_z23
.Lrf_rebuild_z25:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 67840(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$1792, %eax
	jb	.Lrf_rebuild_z25
.Lrf_rebuild_z28:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 22272(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$2304, %eax
	jb	.Lrf_rebuild_z28
.Lrf_rebuild_z36:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 63168(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z37:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 50752(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$2496, %eax
	jb	.Lrf_rebuild_z37
.Lrf_rebuild_z39:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 13632(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$2752, %eax
	jb	.Lrf_rebuild_z39
.Lrf_rebuild_z43:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 25856(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z44:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 58496(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$2944, %eax
	jb	.Lrf_rebuild_z44
.Lrf_rebuild_z46:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 74688(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$3136, %eax
	jb	.Lrf_rebuild_z46
.Lrf_rebuild_z49:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 17280(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z50:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 70272(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$3456, %eax
	jb	.Lrf_rebuild_z50
.Lrf_rebuild_z54:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 53760(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 66176(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$3584, %eax
	jb	.Lrf_rebuild_z54
.Lrf_rebuild_z56:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 45440(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 49664(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 66176(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$3712, %eax
	jb	.Lrf_rebuild_z56
.Lrf_rebuild_z58:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 28864(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 41344(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 49664(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 66176(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
	cmpl	$3904, %eax
	jb	.Lrf_rebuild_z58
.Lrf_rebuild_z61:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 24768(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 41344(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 49664(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 66176(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 98432(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z62:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 24768(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 41024(%rsi,%rax)
	vmovdqa64	%zmm7, 41344(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 49664(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 66176(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 94336(%rsi,%rax)
	addl	$64, %eax
.Lrf_rebuild_z63:
	callq	.Lrf_rebuild_compute
	vmovdqa64	%zmm0, 0(%rsi,%rax)
	vmovdqa64	%zmm6, 2816(%rsi,%rax)
	vmovdqa64	%zmm12, 6848(%rsi,%rax)
	vmovdqa64	%zmm18, 9536(%rsi,%rax)
	vmovdqa64	%zmm24, 13184(%rsi,%rax)
	vmovdqa64	%zmm3, 18176(%rsi,%rax)
	vmovdqa64	%zmm9, 21760(%rsi,%rax)
	vmovdqa64	%zmm10, 24768(%rsi,%rax)
	vmovdqa64	%zmm16, 31552(%rsi,%rax)
	vmovdqa64	%zmm22, 36672(%rsi,%rax)
	vmovdqa64	%zmm1, 36928(%rsi,%rax)
	vmovdqa64	%zmm7, 41344(%rsi,%rax)
	vmovdqa64	%zmm13, 46656(%rsi,%rax)
	vmovdqa64	%zmm19, 49664(%rsi,%rax)
	vmovdqa64	%zmm20, 54400(%rsi,%rax)
	vmovdqa64	%zmm4, 59072(%rsi,%rax)
	vmovdqa64	%zmm5, 63744(%rsi,%rax)
	vmovdqa64	%zmm11, 66176(%rsi,%rax)
	vmovdqa64	%zmm17, 70592(%rsi,%rax)
	vmovdqa64	%zmm23, 77312(%rsi,%rax)
	vmovdqa64	%zmm2, 81792(%rsi,%rax)
	vmovdqa64	%zmm8, 85440(%rsi,%rax)
	vmovdqa64	%zmm14, 88512(%rsi,%rax)
	vmovdqa64	%zmm15, 92736(%rsi,%rax)
	vmovdqa64	%zmm21, 94336(%rsi,%rax)
	addl	$64, %eax
# Fill the missing z=63 parity in each already rotated z=0 result.
	vpxorq	0(%rsi), %zmm26, %zmm0
	vmovdqa64	%zmm0, 0(%rsi)
	vpxorq	6912(%rsi), %zmm27, %zmm6
	vmovdqa64	%zmm6, 6912(%rsi)
	vpxorq	10944(%rsi), %zmm28, %zmm12
	vmovdqa64	%zmm12, 10944(%rsi)
	vpxorq	13632(%rsi), %zmm29, %zmm18
	vmovdqa64	%zmm18, 13632(%rsi)
	vpxorq	17280(%rsi), %zmm25, %zmm24
	vmovdqa64	%zmm24, 17280(%rsi)
	vpxorq	22272(%rsi), %zmm29, %zmm3
	vmovdqa64	%zmm3, 22272(%rsi)
	vpxorq	25856(%rsi), %zmm25, %zmm9
	vmovdqa64	%zmm9, 25856(%rsi)
	vpxorq	28864(%rsi), %zmm26, %zmm10
	vmovdqa64	%zmm10, 28864(%rsi)
	vpxorq	35648(%rsi), %zmm27, %zmm16
	vmovdqa64	%zmm16, 35648(%rsi)
	vpxorq	40768(%rsi), %zmm28, %zmm22
	vmovdqa64	%zmm22, 40768(%rsi)
	vpxorq	41024(%rsi), %zmm27, %zmm1
	vmovdqa64	%zmm1, 41024(%rsi)
	vpxorq	45440(%rsi), %zmm28, %zmm7
	vmovdqa64	%zmm7, 45440(%rsi)
	vpxorq	50752(%rsi), %zmm29, %zmm13
	vmovdqa64	%zmm13, 50752(%rsi)
	vpxorq	53760(%rsi), %zmm25, %zmm19
	vmovdqa64	%zmm19, 53760(%rsi)
	vpxorq	58496(%rsi), %zmm26, %zmm20
	vmovdqa64	%zmm20, 58496(%rsi)
	vpxorq	63168(%rsi), %zmm25, %zmm4
	vmovdqa64	%zmm4, 63168(%rsi)
	vpxorq	67840(%rsi), %zmm26, %zmm5
	vmovdqa64	%zmm5, 67840(%rsi)
	vpxorq	70272(%rsi), %zmm27, %zmm11
	vmovdqa64	%zmm11, 70272(%rsi)
	vpxorq	74688(%rsi), %zmm28, %zmm17
	vmovdqa64	%zmm17, 74688(%rsi)
	vpxorq	81408(%rsi), %zmm29, %zmm23
	vmovdqa64	%zmm23, 81408(%rsi)
	vpxorq	85888(%rsi), %zmm28, %zmm2
	vmovdqa64	%zmm2, 85888(%rsi)
	vpxorq	89536(%rsi), %zmm29, %zmm8
	vmovdqa64	%zmm8, 89536(%rsi)
	vpxorq	92608(%rsi), %zmm25, %zmm14
	vmovdqa64	%zmm14, 92608(%rsi)
	vpxorq	96832(%rsi), %zmm26, %zmm15
	vmovdqa64	%zmm15, 96832(%rsi)
	vpxorq	98432(%rsi), %zmm27, %zmm21
	vmovdqa64	%zmm21, 98432(%rsi)
	vzeroupper
	retq
	.p2align 6
.Lrf_rebuild_compute:
	.cfi_adjust_cfa_offset 8
# zmm0..24 are the slice. zmm25..29 retain the previous slice parities.
	vmovdqa64	0(%rdi,%rax), %zmm0
	vmovdqa64	4096(%rdi,%rax), %zmm1
	vmovdqa64	8192(%rdi,%rax), %zmm2
	vmovdqa64	12288(%rdi,%rax), %zmm3
	vmovdqa64	16384(%rdi,%rax), %zmm4
	vmovdqa64	%zmm0, %zmm30
	vmovdqa64	%zmm1, %zmm31
	vpternlogq	$210, %zmm2, %zmm1, %zmm0
	vpternlogq	$210, %zmm3, %zmm2, %zmm1
	vpternlogq	$210, %zmm4, %zmm3, %zmm2
	vpternlogq	$210, %zmm30, %zmm4, %zmm3
	vpternlogq	$210, %zmm31, %zmm30, %zmm4
	shrq	$1, %rdx
	jnc	.Lrf_rebuild_no_rc
	vpternlogq	$85, %zmm0, %zmm0, %zmm0
.Lrf_rebuild_no_rc:
	vmovdqa64	20480(%rdi,%rax), %zmm5
	vmovdqa64	24576(%rdi,%rax), %zmm6
	vmovdqa64	28672(%rdi,%rax), %zmm7
	vmovdqa64	32768(%rdi,%rax), %zmm8
	vmovdqa64	36864(%rdi,%rax), %zmm9
	vmovdqa64	%zmm5, %zmm30
	vmovdqa64	%zmm6, %zmm31
	vpternlogq	$210, %zmm7, %zmm6, %zmm5
	vpternlogq	$210, %zmm8, %zmm7, %zmm6
	vpternlogq	$210, %zmm9, %zmm8, %zmm7
	vpternlogq	$210, %zmm30, %zmm9, %zmm8
	vpternlogq	$210, %zmm31, %zmm30, %zmm9
	vmovdqa64	40960(%rdi,%rax), %zmm10
	vmovdqa64	45056(%rdi,%rax), %zmm11
	vmovdqa64	49152(%rdi,%rax), %zmm12
	vmovdqa64	53248(%rdi,%rax), %zmm13
	vmovdqa64	57344(%rdi,%rax), %zmm14
	vmovdqa64	%zmm10, %zmm30
	vmovdqa64	%zmm11, %zmm31
	vpternlogq	$210, %zmm12, %zmm11, %zmm10
	vpternlogq	$210, %zmm13, %zmm12, %zmm11
	vpternlogq	$210, %zmm14, %zmm13, %zmm12
	vpternlogq	$210, %zmm30, %zmm14, %zmm13
	vpternlogq	$210, %zmm31, %zmm30, %zmm14
	vmovdqa64	61440(%rdi,%rax), %zmm15
	vmovdqa64	65536(%rdi,%rax), %zmm16
	vmovdqa64	69632(%rdi,%rax), %zmm17
	vmovdqa64	73728(%rdi,%rax), %zmm18
	vmovdqa64	77824(%rdi,%rax), %zmm19
	vmovdqa64	%zmm15, %zmm30
	vmovdqa64	%zmm16, %zmm31
	vpternlogq	$210, %zmm17, %zmm16, %zmm15
	vpternlogq	$210, %zmm18, %zmm17, %zmm16
	vpternlogq	$210, %zmm19, %zmm18, %zmm17
	vpternlogq	$210, %zmm30, %zmm19, %zmm18
	vpternlogq	$210, %zmm31, %zmm30, %zmm19
	vmovdqa64	81920(%rdi,%rax), %zmm20
	vmovdqa64	86016(%rdi,%rax), %zmm21
	vmovdqa64	90112(%rdi,%rax), %zmm22
	vmovdqa64	94208(%rdi,%rax), %zmm23
	vmovdqa64	98304(%rdi,%rax), %zmm24
	vmovdqa64	%zmm20, %zmm30
	vmovdqa64	%zmm21, %zmm31
	vpternlogq	$210, %zmm22, %zmm21, %zmm20
	vpternlogq	$210, %zmm23, %zmm22, %zmm21
	vpternlogq	$210, %zmm24, %zmm23, %zmm22
	vpternlogq	$210, %zmm30, %zmm24, %zmm23
	vpternlogq	$210, %zmm31, %zmm30, %zmm24
# Capture each current parity before overwriting the corresponding column.
# After theta(x), carry x+1 is free for the next current parity.
	vmovdqa64	%zmm4, %zmm30
	vpternlogq	$150, %zmm9, %zmm14, %zmm30
	vpternlogq	$150, %zmm19, %zmm24, %zmm30
	vmovdqa64	%zmm0, %zmm31
	vpternlogq	$150, %zmm5, %zmm10, %zmm31
	vpternlogq	$150, %zmm15, %zmm20, %zmm31
	vpternlogq	$150, %zmm30, %zmm26, %zmm0
	vpternlogq	$150, %zmm30, %zmm26, %zmm5
	vpternlogq	$150, %zmm30, %zmm26, %zmm10
	vpternlogq	$150, %zmm30, %zmm26, %zmm15
	vpternlogq	$150, %zmm30, %zmm26, %zmm20
	vmovdqa64	%zmm1, %zmm26
	vpternlogq	$150, %zmm6, %zmm11, %zmm26
	vpternlogq	$150, %zmm16, %zmm21, %zmm26
	vpternlogq	$150, %zmm31, %zmm27, %zmm1
	vpternlogq	$150, %zmm31, %zmm27, %zmm6
	vpternlogq	$150, %zmm31, %zmm27, %zmm11
	vpternlogq	$150, %zmm31, %zmm27, %zmm16
	vpternlogq	$150, %zmm31, %zmm27, %zmm21
	vmovdqa64	%zmm2, %zmm27
	vpternlogq	$150, %zmm7, %zmm12, %zmm27
	vpternlogq	$150, %zmm17, %zmm22, %zmm27
	vpternlogq	$150, %zmm26, %zmm28, %zmm2
	vpternlogq	$150, %zmm26, %zmm28, %zmm7
	vpternlogq	$150, %zmm26, %zmm28, %zmm12
	vpternlogq	$150, %zmm26, %zmm28, %zmm17
	vpternlogq	$150, %zmm26, %zmm28, %zmm22
	vmovdqa64	%zmm3, %zmm28
	vpternlogq	$150, %zmm8, %zmm13, %zmm28
	vpternlogq	$150, %zmm18, %zmm23, %zmm28
	vpternlogq	$150, %zmm27, %zmm29, %zmm3
	vpternlogq	$150, %zmm27, %zmm29, %zmm8
	vpternlogq	$150, %zmm27, %zmm29, %zmm13
	vpternlogq	$150, %zmm27, %zmm29, %zmm18
	vpternlogq	$150, %zmm27, %zmm29, %zmm23
	vpternlogq	$150, %zmm28, %zmm25, %zmm4
	vpternlogq	$150, %zmm28, %zmm25, %zmm9
	vpternlogq	$150, %zmm28, %zmm25, %zmm14
	vpternlogq	$150, %zmm28, %zmm25, %zmm19
	vpternlogq	$150, %zmm28, %zmm25, %zmm24
	vmovdqa64	%zmm30, %zmm29
	vmovdqa64	%zmm31, %zmm25
	retq
	.cfi_adjust_cfa_offset -8
	.cfi_endproc
	.size rf_t24_rebuild,.-rf_t24_rebuild
