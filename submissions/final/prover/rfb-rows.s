	.file	"rows3.c"
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0                          # -- Begin function rfb_rows
.LCPI0_0:
	.quad	1                               # 0x1
.LCPI0_1:
	.quad	-9223372036854775808            # 0x8000000000000000
	.section	.rodata,"a",@progbits
	.p2align	6, 0x0
.LCPI0_2:
	.quad	0                               # 0x0
	.quad	98                              # 0x62
	.quad	196                             # 0xc4
	.quad	294                             # 0x126
	.quad	392                             # 0x188
	.quad	490                             # 0x1ea
	.quad	588                             # 0x24c
	.quad	686                             # 0x2ae
	.text
	.globl	rfb_rows
	.p2align	4
	.type	rfb_rows,@function
rfb_rows:                               # @rfb_rows
# %bb.0:
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	andq	$-64, %rsp
	subq	$9280, %rsp                     # imm = 0x2440
	movq	24(%rbp), %r12
	movq	16(%rbp), %r13
	movq	%rsi, %rbx
	cmpq	$768, %r9                       # imm = 0x300
	je	.LBB0_5
# %bb.1:
	cmpq	$128, %r9
	jne	.LBB0_10
# %bb.2:
	vbroadcastsd	(%rdi), %zmm0
	vpbroadcastq	.LCPI0_1(%rip), %zmm1   # zmm1 = [9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808]
	vmovaps	%zmm0, 1600(%rsp)
	vbroadcastsd	8(%rdi), %zmm0
	vmovaps	%zmm0, 1664(%rsp)
	vbroadcastsd	16(%rdi), %zmm0
	vmovaps	%zmm0, 1728(%rsp)
	vbroadcastsd	24(%rdi), %zmm0
	vmovaps	%zmm0, 1792(%rsp)
	vpbroadcastq	.LCPI0_0(%rip), %zmm0   # zmm0 = [1,1,1,1,1,1,1,1]
	vmovdqa64	%zmm0, 2880(%rsp)
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqa64	%zmm0, 2944(%rsp)
	vmovdqa64	%zmm0, 3008(%rsp)
	vmovdqa64	%zmm0, 3072(%rsp)
	vmovdqa64	%zmm0, 3136(%rsp)
	vmovdqa64	%zmm0, 3200(%rsp)
	vmovdqa64	%zmm0, 3264(%rsp)
	vmovdqa64	%zmm0, 3328(%rsp)
	vmovdqa64	%zmm0, 3392(%rsp)
	vmovdqa64	%zmm0, 3456(%rsp)
	vmovdqa64	%zmm0, 3520(%rsp)
	vmovdqa64	%zmm0, 3584(%rsp)
	vmovdqa64	%zmm0, 3648(%rsp)
	vmovdqa64	%zmm1, 3712(%rsp)
	testq	%r12, %r12
	je	.LBB0_15
# %bb.3:
	xorl	%r14d, %r14d
	movq	%rsp, %r15
	.p2align	4
.LBB0_4:                                # =>This Inner Loop Header: Depth=1
	vmovdqu64	512(%rbx,%r14,4), %zmm0
	vmovdqu64	640(%rbx,%r14,4), %zmm1
	vmovdqu64	768(%rbx,%r14,4), %zmm2
	vmovdqu64	896(%rbx,%r14,4), %zmm3
	vmovdqu64	(%rbx,%r14,4), %zmm9
	vmovdqu64	128(%rbx,%r14,4), %zmm5
	vmovdqu64	256(%rbx,%r14,4), %zmm6
	vmovdqu64	384(%rbx,%r14,4), %zmm7
	movl	$1, %esi
	movl	$1, %ecx
	leaq	2688(%rsp), %rdx
	movq	%r15, %rdi
	xorl	%r8d, %r8d
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vpunpckhqdq	%zmm7, %zmm6, %zmm8     # zmm8 = zmm6[1],zmm7[1],zmm6[3],zmm7[3],zmm6[5],zmm7[5],zmm6[7],zmm7[7]
	vpunpcklqdq	%zmm7, %zmm6, %zmm6     # zmm6 = zmm6[0],zmm7[0],zmm6[2],zmm7[2],zmm6[4],zmm7[4],zmm6[6],zmm7[6]
	vpunpckhqdq	%zmm5, %zmm9, %zmm7     # zmm7 = zmm9[1],zmm5[1],zmm9[3],zmm5[3],zmm9[5],zmm5[5],zmm9[7],zmm5[7]
	vpunpcklqdq	%zmm5, %zmm9, %zmm3     # zmm3 = zmm9[0],zmm5[0],zmm9[2],zmm5[2],zmm9[4],zmm5[4],zmm9[6],zmm5[6]
	vinserti64x4	$1, %ymm6, %zmm3, %zmm5
	vshufi64x2	$238, %zmm6, %zmm3, %zmm6 # zmm6 = zmm3[4,5,6,7],zmm6[4,5,6,7]
	vinserti64x4	$1, %ymm8, %zmm7, %zmm3
	vshufi64x2	$238, %zmm8, %zmm7, %zmm7 # zmm7 = zmm7[4,5,6,7],zmm8[4,5,6,7]
	vshufi64x2	$238, %zmm2, %zmm0, %zmm8 # zmm8 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vshufi64x2	$238, %zmm1, %zmm4, %zmm10 # zmm10 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vinserti64x4	$1, %ymm2, %zmm0, %zmm9
	vinserti64x4	$1, %ymm1, %zmm4, %zmm1
	vshufi64x2	$136, %zmm1, %zmm5, %zmm0 # zmm0 = zmm5[0,1,4,5],zmm1[0,1,4,5]
	vshufi64x2	$221, %zmm1, %zmm5, %zmm1 # zmm1 = zmm5[2,3,6,7],zmm1[2,3,6,7]
	vshufi64x2	$136, %zmm9, %zmm3, %zmm2 # zmm2 = zmm3[0,1,4,5],zmm9[0,1,4,5]
	vshufi64x2	$221, %zmm9, %zmm3, %zmm3 # zmm3 = zmm3[2,3,6,7],zmm9[2,3,6,7]
	vshufi64x2	$136, %zmm8, %zmm7, %zmm20 # zmm20 = zmm7[0,1,4,5],zmm8[0,1,4,5]
	vshufi64x2	$136, %zmm10, %zmm6, %zmm4 # zmm4 = zmm6[0,1,4,5],zmm10[0,1,4,5]
	vshufi64x2	$221, %zmm10, %zmm6, %zmm5 # zmm5 = zmm6[2,3,6,7],zmm10[2,3,6,7]
	vshufi64x2	$221, %zmm8, %zmm7, %zmm7 # zmm7 = zmm7[2,3,6,7],zmm8[2,3,6,7]
	vmovdqa64	%zmm0, 1856(%rsp)
	vmovdqa64	%zmm1, 1984(%rsp)
	vmovdqa64	%zmm2, 1920(%rsp)
	vmovdqa64	%zmm3, 2048(%rsp)
	vmovdqa64	%zmm4, 2112(%rsp)
	vmovdqa64	%zmm5, 2240(%rsp)
	vmovdqa64	%zmm20, 2176(%rsp)
	vmovdqa64	%zmm7, 2304(%rsp)
	vmovdqu64	576(%rbx,%r14,4), %zmm8
	vmovdqu64	704(%rbx,%r14,4), %zmm9
	vmovdqu64	832(%rbx,%r14,4), %zmm10
	vmovdqu64	960(%rbx,%r14,4), %zmm11
	vmovdqu64	64(%rbx,%r14,4), %zmm17
	vmovdqu64	192(%rbx,%r14,4), %zmm13
	vmovdqu64	320(%rbx,%r14,4), %zmm14
	vmovdqu64	448(%rbx,%r14,4), %zmm15
	vpunpcklqdq	%zmm9, %zmm8, %zmm12    # zmm12 = zmm8[0],zmm9[0],zmm8[2],zmm9[2],zmm8[4],zmm9[4],zmm8[6],zmm9[6]
	vpunpckhqdq	%zmm9, %zmm8, %zmm8     # zmm8 = zmm8[1],zmm9[1],zmm8[3],zmm9[3],zmm8[5],zmm9[5],zmm8[7],zmm9[7]
	vpunpcklqdq	%zmm11, %zmm10, %zmm9   # zmm9 = zmm10[0],zmm11[0],zmm10[2],zmm11[2],zmm10[4],zmm11[4],zmm10[6],zmm11[6]
	vpunpckhqdq	%zmm11, %zmm10, %zmm10  # zmm10 = zmm10[1],zmm11[1],zmm10[3],zmm11[3],zmm10[5],zmm11[5],zmm10[7],zmm11[7]
	vpunpckhqdq	%zmm15, %zmm14, %zmm16  # zmm16 = zmm14[1],zmm15[1],zmm14[3],zmm15[3],zmm14[5],zmm15[5],zmm14[7],zmm15[7]
	vpunpcklqdq	%zmm15, %zmm14, %zmm14  # zmm14 = zmm14[0],zmm15[0],zmm14[2],zmm15[2],zmm14[4],zmm15[4],zmm14[6],zmm15[6]
	vpunpckhqdq	%zmm13, %zmm17, %zmm15  # zmm15 = zmm17[1],zmm13[1],zmm17[3],zmm13[3],zmm17[5],zmm13[5],zmm17[7],zmm13[7]
	vpunpcklqdq	%zmm13, %zmm17, %zmm11  # zmm11 = zmm17[0],zmm13[0],zmm17[2],zmm13[2],zmm17[4],zmm13[4],zmm17[6],zmm13[6]
	vinserti64x4	$1, %ymm14, %zmm11, %zmm13
	vinserti64x4	$1, %ymm16, %zmm15, %zmm19
	vshufi64x2	$238, %zmm10, %zmm8, %zmm18 # zmm18 = zmm8[4,5,6,7],zmm10[4,5,6,7]
	vshufi64x2	$238, %zmm9, %zmm12, %zmm17 # zmm17 = zmm12[4,5,6,7],zmm9[4,5,6,7]
	vshufi64x2	$238, %zmm14, %zmm11, %zmm11 # zmm11 = zmm11[4,5,6,7],zmm14[4,5,6,7]
	vshufi64x2	$238, %zmm16, %zmm15, %zmm15 # zmm15 = zmm15[4,5,6,7],zmm16[4,5,6,7]
	vinserti64x4	$1, %ymm9, %zmm12, %zmm9
	vinserti64x4	$1, %ymm10, %zmm8, %zmm8
	vshufi64x2	$136, %zmm9, %zmm13, %zmm12 # zmm12 = zmm13[0,1,4,5],zmm9[0,1,4,5]
	vshufi64x2	$221, %zmm9, %zmm13, %zmm9 # zmm9 = zmm13[2,3,6,7],zmm9[2,3,6,7]
	vshufi64x2	$136, %zmm8, %zmm19, %zmm13 # zmm13 = zmm19[0,1,4,5],zmm8[0,1,4,5]
	vshufi64x2	$221, %zmm8, %zmm19, %zmm8 # zmm8 = zmm19[2,3,6,7],zmm8[2,3,6,7]
	vshufi64x2	$136, %zmm17, %zmm11, %zmm14 # zmm14 = zmm11[0,1,4,5],zmm17[0,1,4,5]
	vshufi64x2	$221, %zmm17, %zmm11, %zmm10 # zmm10 = zmm11[2,3,6,7],zmm17[2,3,6,7]
	vshufi64x2	$136, %zmm18, %zmm15, %zmm11 # zmm11 = zmm15[0,1,4,5],zmm18[0,1,4,5]
	vshufi64x2	$221, %zmm18, %zmm15, %zmm15 # zmm15 = zmm15[2,3,6,7],zmm18[2,3,6,7]
	vmovdqa64	%zmm12, 2368(%rsp)
	vmovdqa64	%zmm9, 2496(%rsp)
	vmovdqa64	%zmm13, 2432(%rsp)
	vmovdqa64	%zmm8, 2560(%rsp)
	vmovdqa64	%zmm14, 2624(%rsp)
	vmovdqa64	%zmm10, 2752(%rsp)
	vmovdqa64	%zmm11, 2688(%rsp)
	vmovdqa64	%zmm15, 2816(%rsp)
	vmovdqa64	1600(%rsp), %zmm10
	vmovaps	1664(%rsp), %zmm11
	vmovaps	1728(%rsp), %zmm15
	vmovdqa64	%zmm10, (%rsp)
	vmovaps	%zmm11, 64(%rsp)
	vmovdqa64	1792(%rsp), %zmm11
	vmovaps	%zmm15, 128(%rsp)
	vmovdqa64	%zmm11, 192(%rsp)
	vmovdqa64	%zmm0, 256(%rsp)
	vmovdqa64	%zmm2, 320(%rsp)
	vmovdqa64	%zmm1, 384(%rsp)
	vmovdqa64	%zmm3, 448(%rsp)
	vmovdqa64	%zmm4, 512(%rsp)
	vmovdqa64	%zmm20, 576(%rsp)
	vmovdqa64	%zmm5, 640(%rsp)
	vmovdqa64	%zmm7, 704(%rsp)
	vmovdqa64	%zmm12, 768(%rsp)
	vmovdqa64	%zmm13, 832(%rsp)
	vmovdqa64	%zmm9, 896(%rsp)
	vmovdqa64	%zmm8, 960(%rsp)
	vmovdqa64	%zmm14, 1024(%rsp)
	vzeroupper
	callq	rfb_permute@PLT
	vmovdqa64	(%rsp), %zmm0
	vmovdqa64	64(%rsp), %zmm1
	vmovdqa64	128(%rsp), %zmm2
	vmovdqa64	192(%rsp), %zmm3
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm3
	vinserti64x4	$1, %ymm2, %zmm0, %zmm5
	vshufi64x2	$238, %zmm1, %zmm4, %zmm1 # zmm1 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vshufi64x2	$238, %zmm2, %zmm0, %zmm0 # zmm0 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vshufi64x2	$136, %zmm5, %zmm3, %zmm6 # zmm6 = zmm3[0,1,4,5],zmm5[0,1,4,5]
	vshufi64x2	$221, %zmm5, %zmm3, %zmm3 # zmm3 = zmm3[2,3,6,7],zmm5[2,3,6,7]
	vshufi64x2	$136, %zmm0, %zmm1, %zmm2 # zmm2 = zmm1[0,1,4,5],zmm0[0,1,4,5]
	vshufi64x2	$221, %zmm0, %zmm1, %zmm0 # zmm0 = zmm1[2,3,6,7],zmm0[2,3,6,7]
	vmovdqu64	%zmm6, (%r13,%r14)
	vmovdqu64	%zmm3, 64(%r13,%r14)
	vmovdqu64	%zmm2, 128(%r13,%r14)
	vmovdqu64	%zmm0, 192(%r13,%r14)
	addq	$256, %r14                      # imm = 0x100
	addq	$-8, %r12
	jne	.LBB0_4
	jmp	.LBB0_15
.LBB0_5:
	vbroadcastsd	(%rdi), %zmm0
	vpbroadcastq	.LCPI0_0(%rip), %zmm2   # zmm2 = [1,1,1,1,1,1,1,1]
	vpbroadcastq	.LCPI0_1(%rip), %zmm1   # zmm1 = [9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808]
	vmovaps	%zmm0, 1600(%rsp)
	vbroadcastsd	8(%rdi), %zmm0
	vmovaps	%zmm0, 1664(%rsp)
	vbroadcastsd	16(%rdi), %zmm0
	vmovaps	%zmm0, 1728(%rsp)
	vpbroadcastq	24(%rdi), %zmm0
	vmovdqa64	%zmm0, 1792(%rsp)
	vmovdqa64	%zmm2, 8000(%rsp)
	vmovdqa64	%zmm1, 8064(%rsp)
	testq	%r12, %r12
	je	.LBB0_15
# %bb.6:
	leaq	2816(%rsp), %r14
	movq	%rsp, %r15
	.p2align	4
.LBB0_7:                                # =>This Loop Header: Depth=1
                                        #     Child Loop BB0_8 Depth 2
	movq	$-8, %rax
	movq	%r14, %rcx
	.p2align	4
.LBB0_8:                                #   Parent Loop BB0_7 Depth=1
                                        # =>  This Inner Loop Header: Depth=2
	vmovdqu64	3136(%rbx,%rax,8), %zmm0
	vmovdqu64	3904(%rbx,%rax,8), %zmm1
	vmovdqu64	4672(%rbx,%rax,8), %zmm2
	vmovdqu64	5440(%rbx,%rax,8), %zmm3
	vmovdqu64	1600(%rbx,%rax,8), %zmm8
	vmovdqu64	2368(%rbx,%rax,8), %zmm5
	vmovdqu64	64(%rbx,%rax,8), %zmm9
	vmovdqu64	832(%rbx,%rax,8), %zmm7
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vpunpckhqdq	%zmm5, %zmm8, %zmm6     # zmm6 = zmm8[1],zmm5[1],zmm8[3],zmm5[3],zmm8[5],zmm5[5],zmm8[7],zmm5[7]
	vpunpcklqdq	%zmm5, %zmm8, %zmm3     # zmm3 = zmm8[0],zmm5[0],zmm8[2],zmm5[2],zmm8[4],zmm5[4],zmm8[6],zmm5[6]
	vpunpcklqdq	%zmm7, %zmm9, %zmm5     # zmm5 = zmm9[0],zmm7[0],zmm9[2],zmm7[2],zmm9[4],zmm7[4],zmm9[6],zmm7[6]
	vpunpckhqdq	%zmm7, %zmm9, %zmm8     # zmm8 = zmm9[1],zmm7[1],zmm9[3],zmm7[3],zmm9[5],zmm7[5],zmm9[7],zmm7[7]
	vinserti64x4	$1, %ymm3, %zmm5, %zmm7
	vshufi64x2	$238, %zmm1, %zmm4, %zmm10 # zmm10 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm1
	vshufi64x2	$238, %zmm3, %zmm5, %zmm3 # zmm3 = zmm5[4,5,6,7],zmm3[4,5,6,7]
	vinserti64x4	$1, %ymm6, %zmm8, %zmm11
	vshufi64x2	$238, %zmm2, %zmm0, %zmm9 # zmm9 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vinserti64x4	$1, %ymm2, %zmm0, %zmm0
	vshufi64x2	$238, %zmm6, %zmm8, %zmm6 # zmm6 = zmm8[4,5,6,7],zmm6[4,5,6,7]
	vshufi64x2	$136, %zmm1, %zmm7, %zmm4 # zmm4 = zmm7[0,1,4,5],zmm1[0,1,4,5]
	vshufi64x2	$221, %zmm1, %zmm7, %zmm1 # zmm1 = zmm7[2,3,6,7],zmm1[2,3,6,7]
	vshufi64x2	$136, %zmm0, %zmm11, %zmm7 # zmm7 = zmm11[0,1,4,5],zmm0[0,1,4,5]
	vshufi64x2	$221, %zmm0, %zmm11, %zmm0 # zmm0 = zmm11[2,3,6,7],zmm0[2,3,6,7]
	vshufi64x2	$136, %zmm9, %zmm6, %zmm2 # zmm2 = zmm6[0,1,4,5],zmm9[0,1,4,5]
	vmovdqa64	%zmm4, -960(%rcx)
	vmovdqa64	%zmm1, -832(%rcx)
	vshufi64x2	$136, %zmm10, %zmm3, %zmm4 # zmm4 = zmm3[0,1,4,5],zmm10[0,1,4,5]
	vshufi64x2	$221, %zmm10, %zmm3, %zmm1 # zmm1 = zmm3[2,3,6,7],zmm10[2,3,6,7]
	vmovdqa64	%zmm7, -896(%rcx)
	vmovdqa64	%zmm0, -768(%rcx)
	vmovdqa64	%zmm4, -704(%rcx)
	vmovdqa64	%zmm1, -576(%rcx)
	vshufi64x2	$221, %zmm9, %zmm6, %zmm1 # zmm1 = zmm6[2,3,6,7],zmm9[2,3,6,7]
	vmovdqa64	%zmm2, -640(%rcx)
	vmovdqa64	%zmm1, -512(%rcx)
	vmovdqu64	3200(%rbx,%rax,8), %zmm0
	vmovdqu64	3968(%rbx,%rax,8), %zmm1
	vmovdqu64	4736(%rbx,%rax,8), %zmm2
	vmovdqu64	5504(%rbx,%rax,8), %zmm3
	vmovdqu64	1664(%rbx,%rax,8), %zmm7
	vmovdqu64	2432(%rbx,%rax,8), %zmm5
	vmovdqu64	128(%rbx,%rax,8), %zmm9
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vpunpckhqdq	%zmm5, %zmm7, %zmm6     # zmm6 = zmm7[1],zmm5[1],zmm7[3],zmm5[3],zmm7[5],zmm5[5],zmm7[7],zmm5[7]
	vpunpcklqdq	%zmm5, %zmm7, %zmm3     # zmm3 = zmm7[0],zmm5[0],zmm7[2],zmm5[2],zmm7[4],zmm5[4],zmm7[6],zmm5[6]
	vmovdqu64	896(%rbx,%rax,8), %zmm7
	addq	$16, %rax
	vshufi64x2	$238, %zmm2, %zmm0, %zmm10 # zmm10 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vinserti64x4	$1, %ymm2, %zmm0, %zmm0
	vpunpcklqdq	%zmm7, %zmm9, %zmm5     # zmm5 = zmm9[0],zmm7[0],zmm9[2],zmm7[2],zmm9[4],zmm7[4],zmm9[6],zmm7[6]
	vpunpckhqdq	%zmm7, %zmm9, %zmm8     # zmm8 = zmm9[1],zmm7[1],zmm9[3],zmm7[3],zmm9[5],zmm7[5],zmm9[7],zmm7[7]
	vshufi64x2	$238, %zmm1, %zmm4, %zmm9 # zmm9 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm1
	vinserti64x4	$1, %ymm3, %zmm5, %zmm7
	vinserti64x4	$1, %ymm6, %zmm8, %zmm11
	vshufi64x2	$238, %zmm3, %zmm5, %zmm3 # zmm3 = zmm5[4,5,6,7],zmm3[4,5,6,7]
	vshufi64x2	$238, %zmm6, %zmm8, %zmm6 # zmm6 = zmm8[4,5,6,7],zmm6[4,5,6,7]
	vshufi64x2	$136, %zmm1, %zmm7, %zmm4 # zmm4 = zmm7[0,1,4,5],zmm1[0,1,4,5]
	vshufi64x2	$221, %zmm1, %zmm7, %zmm1 # zmm1 = zmm7[2,3,6,7],zmm1[2,3,6,7]
	vshufi64x2	$136, %zmm10, %zmm6, %zmm2 # zmm2 = zmm6[0,1,4,5],zmm10[0,1,4,5]
	vmovdqa64	%zmm4, -448(%rcx)
	vshufi64x2	$136, %zmm0, %zmm11, %zmm4 # zmm4 = zmm11[0,1,4,5],zmm0[0,1,4,5]
	vmovdqa64	%zmm1, -320(%rcx)
	vshufi64x2	$221, %zmm0, %zmm11, %zmm0 # zmm0 = zmm11[2,3,6,7],zmm0[2,3,6,7]
	vshufi64x2	$221, %zmm9, %zmm3, %zmm1 # zmm1 = zmm3[2,3,6,7],zmm9[2,3,6,7]
	vmovdqa64	%zmm4, -384(%rcx)
	vshufi64x2	$136, %zmm9, %zmm3, %zmm4 # zmm4 = zmm3[0,1,4,5],zmm9[0,1,4,5]
	vmovdqa64	%zmm0, -256(%rcx)
	vmovdqa64	%zmm4, -192(%rcx)
	vmovdqa64	%zmm1, -64(%rcx)
	vshufi64x2	$221, %zmm10, %zmm6, %zmm1 # zmm1 = zmm6[2,3,6,7],zmm10[2,3,6,7]
	vmovdqa64	%zmm2, -128(%rcx)
	vmovdqa64	%zmm1, (%rcx)
	addq	$1024, %rcx                     # imm = 0x400
	cmpq	$87, %rax
	jbe	.LBB0_8
# %bb.9:                                #   in Loop: Header=BB0_7 Depth=1
	vmovaps	1600(%rsp), %zmm0
	vmovaps	1664(%rsp), %zmm1
	vmovaps	1728(%rsp), %zmm2
	vmovaps	1792(%rsp), %zmm3
	vmovaps	2176(%rsp), %zmm4
	movl	$1, %esi
	movl	$5, %ecx
	leaq	2688(%rsp), %rdx
	movq	%r15, %rdi
	xorl	%r8d, %r8d
	vmovaps	%zmm0, (%rsp)
	vmovaps	%zmm1, 64(%rsp)
	vmovaps	1856(%rsp), %zmm1
	vmovaps	%zmm2, 128(%rsp)
	vmovaps	%zmm3, 192(%rsp)
	vmovaps	1920(%rsp), %zmm2
	vmovaps	2368(%rsp), %zmm3
	vmovaps	%zmm1, 256(%rsp)
	vmovaps	1984(%rsp), %zmm1
	vmovaps	%zmm2, 320(%rsp)
	vmovaps	2048(%rsp), %zmm2
	vmovaps	%zmm1, 384(%rsp)
	vmovaps	2112(%rsp), %zmm1
	vmovaps	%zmm2, 448(%rsp)
	vmovaps	2304(%rsp), %zmm2
	vmovaps	%zmm1, 512(%rsp)
	vmovaps	2240(%rsp), %zmm1
	vmovaps	%zmm4, 576(%rsp)
	vmovaps	%zmm1, 640(%rsp)
	vmovaps	%zmm2, 704(%rsp)
	vmovaps	2432(%rsp), %zmm2
	vmovaps	2496(%rsp), %zmm1
	vmovaps	%zmm3, 768(%rsp)
	vmovaps	%zmm2, 832(%rsp)
	vmovaps	%zmm1, 896(%rsp)
	vmovaps	2560(%rsp), %zmm2
	vmovaps	2624(%rsp), %zmm1
	vmovaps	%zmm2, 960(%rsp)
	vmovaps	%zmm1, 1024(%rsp)
	vzeroupper
	callq	rfb_permute@PLT
	vmovdqa64	(%rsp), %zmm0
	vmovdqa64	64(%rsp), %zmm1
	vmovdqa64	128(%rsp), %zmm2
	vmovdqa64	192(%rsp), %zmm3
	addq	$6144, %rbx                     # imm = 0x1800
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm3
	vinserti64x4	$1, %ymm2, %zmm0, %zmm5
	vshufi64x2	$238, %zmm1, %zmm4, %zmm1 # zmm1 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vshufi64x2	$238, %zmm2, %zmm0, %zmm0 # zmm0 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vshufi64x2	$136, %zmm5, %zmm3, %zmm6 # zmm6 = zmm3[0,1,4,5],zmm5[0,1,4,5]
	vshufi64x2	$221, %zmm5, %zmm3, %zmm3 # zmm3 = zmm3[2,3,6,7],zmm5[2,3,6,7]
	vshufi64x2	$136, %zmm0, %zmm1, %zmm2 # zmm2 = zmm1[0,1,4,5],zmm0[0,1,4,5]
	vshufi64x2	$221, %zmm0, %zmm1, %zmm0 # zmm0 = zmm1[2,3,6,7],zmm0[2,3,6,7]
	vmovdqu64	%zmm6, (%r13)
	vmovdqu64	%zmm3, 64(%r13)
	vmovdqu64	%zmm2, 128(%r13)
	vmovdqu64	%zmm0, 192(%r13)
	addq	$256, %r13                      # imm = 0x100
	addq	$-8, %r12
	jne	.LBB0_7
	jmp	.LBB0_15
.LBB0_10:
	vbroadcastsd	(%rdi), %zmm0
	vpbroadcastq	.LCPI0_1(%rip), %zmm1   # zmm1 = [9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808]
	vmovaps	%zmm0, 1600(%rsp)
	vbroadcastsd	8(%rdi), %zmm0
	vmovaps	%zmm0, 1664(%rsp)
	vbroadcastsd	16(%rdi), %zmm0
	vmovaps	%zmm0, 1728(%rsp)
	vbroadcastsd	24(%rdi), %zmm0
	vmovaps	%zmm0, 1792(%rsp)
	vpbroadcastq	.LCPI0_0(%rip), %zmm0   # zmm0 = [1,1,1,1,1,1,1,1]
	vmovdqa64	%zmm0, 8128(%rsp)
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqa64	%zmm0, 8192(%rsp)
	vmovdqa64	%zmm0, 8256(%rsp)
	vmovdqa64	%zmm0, 8320(%rsp)
	vmovdqa64	%zmm0, 8384(%rsp)
	vmovdqa64	%zmm0, 8448(%rsp)
	vmovdqa64	%zmm0, 8512(%rsp)
	vmovdqa64	%zmm0, 8576(%rsp)
	vmovdqa64	%zmm0, 8640(%rsp)
	vmovdqa64	%zmm0, 8704(%rsp)
	vmovdqa64	%zmm0, 8768(%rsp)
	vmovdqa64	%zmm0, 8832(%rsp)
	vmovdqa64	%zmm0, 8896(%rsp)
	vmovdqa64	%zmm0, 8960(%rsp)
	vmovdqa64	%zmm0, 9024(%rsp)
	vmovdqa64	%zmm0, 9088(%rsp)
	vmovdqa64	%zmm1, 9152(%rsp)
	testq	%r12, %r12
	je	.LBB0_15
# %bb.11:
	leaq	2816(%rsp), %r14
	movq	%rsp, %r15
	.p2align	4
.LBB0_12:                               # =>This Loop Header: Depth=1
                                        #     Child Loop BB0_13 Depth 2
	movq	$-8, %rax
	movq	%r14, %rcx
	.p2align	4
.LBB0_13:                               #   Parent Loop BB0_12 Depth=1
                                        # =>  This Inner Loop Header: Depth=2
	vmovdqu64	3200(%rbx,%rax,8), %zmm0
	vmovdqu64	3984(%rbx,%rax,8), %zmm1
	vmovdqu64	4768(%rbx,%rax,8), %zmm2
	vmovdqu64	5552(%rbx,%rax,8), %zmm3
	vmovdqu64	1632(%rbx,%rax,8), %zmm8
	vmovdqu64	2416(%rbx,%rax,8), %zmm5
	vmovdqu64	64(%rbx,%rax,8), %zmm9
	vmovdqu64	848(%rbx,%rax,8), %zmm7
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vpunpckhqdq	%zmm5, %zmm8, %zmm6     # zmm6 = zmm8[1],zmm5[1],zmm8[3],zmm5[3],zmm8[5],zmm5[5],zmm8[7],zmm5[7]
	vpunpcklqdq	%zmm5, %zmm8, %zmm3     # zmm3 = zmm8[0],zmm5[0],zmm8[2],zmm5[2],zmm8[4],zmm5[4],zmm8[6],zmm5[6]
	vpunpcklqdq	%zmm7, %zmm9, %zmm5     # zmm5 = zmm9[0],zmm7[0],zmm9[2],zmm7[2],zmm9[4],zmm7[4],zmm9[6],zmm7[6]
	vpunpckhqdq	%zmm7, %zmm9, %zmm8     # zmm8 = zmm9[1],zmm7[1],zmm9[3],zmm7[3],zmm9[5],zmm7[5],zmm9[7],zmm7[7]
	vinserti64x4	$1, %ymm3, %zmm5, %zmm7
	vshufi64x2	$238, %zmm1, %zmm4, %zmm10 # zmm10 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm1
	vshufi64x2	$238, %zmm3, %zmm5, %zmm3 # zmm3 = zmm5[4,5,6,7],zmm3[4,5,6,7]
	vinserti64x4	$1, %ymm6, %zmm8, %zmm11
	vshufi64x2	$238, %zmm2, %zmm0, %zmm9 # zmm9 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vinserti64x4	$1, %ymm2, %zmm0, %zmm0
	vshufi64x2	$238, %zmm6, %zmm8, %zmm6 # zmm6 = zmm8[4,5,6,7],zmm6[4,5,6,7]
	vshufi64x2	$136, %zmm1, %zmm7, %zmm4 # zmm4 = zmm7[0,1,4,5],zmm1[0,1,4,5]
	vshufi64x2	$221, %zmm1, %zmm7, %zmm1 # zmm1 = zmm7[2,3,6,7],zmm1[2,3,6,7]
	vshufi64x2	$136, %zmm0, %zmm11, %zmm7 # zmm7 = zmm11[0,1,4,5],zmm0[0,1,4,5]
	vshufi64x2	$221, %zmm0, %zmm11, %zmm0 # zmm0 = zmm11[2,3,6,7],zmm0[2,3,6,7]
	vshufi64x2	$136, %zmm9, %zmm6, %zmm2 # zmm2 = zmm6[0,1,4,5],zmm9[0,1,4,5]
	vmovdqa64	%zmm4, -960(%rcx)
	vmovdqa64	%zmm1, -832(%rcx)
	vshufi64x2	$136, %zmm10, %zmm3, %zmm4 # zmm4 = zmm3[0,1,4,5],zmm10[0,1,4,5]
	vshufi64x2	$221, %zmm10, %zmm3, %zmm1 # zmm1 = zmm3[2,3,6,7],zmm10[2,3,6,7]
	vmovdqa64	%zmm7, -896(%rcx)
	vmovdqa64	%zmm0, -768(%rcx)
	vmovdqa64	%zmm4, -704(%rcx)
	vmovdqa64	%zmm1, -576(%rcx)
	vshufi64x2	$221, %zmm9, %zmm6, %zmm1 # zmm1 = zmm6[2,3,6,7],zmm9[2,3,6,7]
	vmovdqa64	%zmm2, -640(%rcx)
	vmovdqa64	%zmm1, -512(%rcx)
	vmovdqu64	3264(%rbx,%rax,8), %zmm0
	vmovdqu64	4048(%rbx,%rax,8), %zmm1
	vmovdqu64	4832(%rbx,%rax,8), %zmm2
	vmovdqu64	5616(%rbx,%rax,8), %zmm3
	vmovdqu64	1696(%rbx,%rax,8), %zmm7
	vmovdqu64	2480(%rbx,%rax,8), %zmm5
	vmovdqu64	128(%rbx,%rax,8), %zmm9
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vpunpckhqdq	%zmm5, %zmm7, %zmm6     # zmm6 = zmm7[1],zmm5[1],zmm7[3],zmm5[3],zmm7[5],zmm5[5],zmm7[7],zmm5[7]
	vpunpcklqdq	%zmm5, %zmm7, %zmm3     # zmm3 = zmm7[0],zmm5[0],zmm7[2],zmm5[2],zmm7[4],zmm5[4],zmm7[6],zmm5[6]
	vmovdqu64	912(%rbx,%rax,8), %zmm7
	addq	$16, %rax
	vshufi64x2	$238, %zmm2, %zmm0, %zmm10 # zmm10 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vinserti64x4	$1, %ymm2, %zmm0, %zmm0
	vpunpcklqdq	%zmm7, %zmm9, %zmm5     # zmm5 = zmm9[0],zmm7[0],zmm9[2],zmm7[2],zmm9[4],zmm7[4],zmm9[6],zmm7[6]
	vpunpckhqdq	%zmm7, %zmm9, %zmm8     # zmm8 = zmm9[1],zmm7[1],zmm9[3],zmm7[3],zmm9[5],zmm7[5],zmm9[7],zmm7[7]
	vshufi64x2	$238, %zmm1, %zmm4, %zmm9 # zmm9 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm1
	vinserti64x4	$1, %ymm3, %zmm5, %zmm7
	vinserti64x4	$1, %ymm6, %zmm8, %zmm11
	vshufi64x2	$238, %zmm3, %zmm5, %zmm3 # zmm3 = zmm5[4,5,6,7],zmm3[4,5,6,7]
	vshufi64x2	$238, %zmm6, %zmm8, %zmm6 # zmm6 = zmm8[4,5,6,7],zmm6[4,5,6,7]
	vshufi64x2	$136, %zmm1, %zmm7, %zmm4 # zmm4 = zmm7[0,1,4,5],zmm1[0,1,4,5]
	vshufi64x2	$221, %zmm1, %zmm7, %zmm1 # zmm1 = zmm7[2,3,6,7],zmm1[2,3,6,7]
	vshufi64x2	$136, %zmm10, %zmm6, %zmm2 # zmm2 = zmm6[0,1,4,5],zmm10[0,1,4,5]
	vmovdqa64	%zmm4, -448(%rcx)
	vshufi64x2	$136, %zmm0, %zmm11, %zmm4 # zmm4 = zmm11[0,1,4,5],zmm0[0,1,4,5]
	vmovdqa64	%zmm1, -320(%rcx)
	vshufi64x2	$221, %zmm0, %zmm11, %zmm0 # zmm0 = zmm11[2,3,6,7],zmm0[2,3,6,7]
	vshufi64x2	$221, %zmm9, %zmm3, %zmm1 # zmm1 = zmm3[2,3,6,7],zmm9[2,3,6,7]
	vmovdqa64	%zmm4, -384(%rcx)
	vshufi64x2	$136, %zmm9, %zmm3, %zmm4 # zmm4 = zmm3[0,1,4,5],zmm9[0,1,4,5]
	vmovdqa64	%zmm0, -256(%rcx)
	vmovdqa64	%zmm4, -192(%rcx)
	vmovdqa64	%zmm1, -64(%rcx)
	vshufi64x2	$221, %zmm10, %zmm6, %zmm1 # zmm1 = zmm6[2,3,6,7],zmm10[2,3,6,7]
	vmovdqa64	%zmm2, -128(%rcx)
	vmovdqa64	%zmm1, (%rcx)
	addq	$1024, %rcx                     # imm = 0x400
	cmpq	$82, %rax
	jbe	.LBB0_13
# %bb.14:                               #   in Loop: Header=BB0_12 Depth=1
	vmovdqa64	.LCPI0_2(%rip), %zmm1   # zmm1 = [0,98,196,294,392,490,588,686]
	kxnorw	%k0, %k0, %k1
	vpxor	%xmm0, %xmm0, %xmm0
	movl	$1, %esi
	movl	$6, %ecx
	leaq	2688(%rsp), %rdx
	movq	%r15, %rdi
	xorl	%r8d, %r8d
	vpgatherqq	768(%rbx,%zmm1,8), %zmm0 {%k1}
	kxnorw	%k0, %k0, %k1
	vmovdqa64	%zmm0, 8000(%rsp)
	vpxor	%xmm0, %xmm0, %xmm0
	vpgatherqq	776(%rbx,%zmm1,8), %zmm0 {%k1}
	vmovdqa64	%zmm0, 8064(%rsp)
	vmovaps	1600(%rsp), %zmm0
	vmovaps	1664(%rsp), %zmm1
	vmovaps	1728(%rsp), %zmm2
	vmovaps	1792(%rsp), %zmm3
	vmovaps	2176(%rsp), %zmm4
	vmovaps	%zmm0, (%rsp)
	vmovaps	%zmm1, 64(%rsp)
	vmovaps	1856(%rsp), %zmm1
	vmovaps	%zmm2, 128(%rsp)
	vmovaps	%zmm3, 192(%rsp)
	vmovaps	1920(%rsp), %zmm2
	vmovaps	2368(%rsp), %zmm3
	vmovaps	%zmm1, 256(%rsp)
	vmovaps	1984(%rsp), %zmm1
	vmovaps	%zmm2, 320(%rsp)
	vmovaps	2048(%rsp), %zmm2
	vmovaps	%zmm1, 384(%rsp)
	vmovaps	2112(%rsp), %zmm1
	vmovaps	%zmm2, 448(%rsp)
	vmovaps	2304(%rsp), %zmm2
	vmovaps	%zmm1, 512(%rsp)
	vmovaps	2240(%rsp), %zmm1
	vmovaps	%zmm4, 576(%rsp)
	vmovaps	%zmm1, 640(%rsp)
	vmovaps	%zmm2, 704(%rsp)
	vmovaps	2432(%rsp), %zmm2
	vmovaps	2496(%rsp), %zmm1
	vmovaps	%zmm3, 768(%rsp)
	vmovaps	%zmm2, 832(%rsp)
	vmovaps	%zmm1, 896(%rsp)
	vmovaps	2560(%rsp), %zmm2
	vmovaps	2624(%rsp), %zmm1
	vmovaps	%zmm2, 960(%rsp)
	vmovaps	%zmm1, 1024(%rsp)
	vzeroupper
	callq	rfb_permute@PLT
	vmovdqa64	(%rsp), %zmm0
	vmovdqa64	64(%rsp), %zmm1
	vmovdqa64	128(%rsp), %zmm2
	vmovdqa64	192(%rsp), %zmm3
	addq	$6272, %rbx                     # imm = 0x1880
	vpunpcklqdq	%zmm1, %zmm0, %zmm4     # zmm4 = zmm0[0],zmm1[0],zmm0[2],zmm1[2],zmm0[4],zmm1[4],zmm0[6],zmm1[6]
	vpunpckhqdq	%zmm1, %zmm0, %zmm0     # zmm0 = zmm0[1],zmm1[1],zmm0[3],zmm1[3],zmm0[5],zmm1[5],zmm0[7],zmm1[7]
	vpunpcklqdq	%zmm3, %zmm2, %zmm1     # zmm1 = zmm2[0],zmm3[0],zmm2[2],zmm3[2],zmm2[4],zmm3[4],zmm2[6],zmm3[6]
	vpunpckhqdq	%zmm3, %zmm2, %zmm2     # zmm2 = zmm2[1],zmm3[1],zmm2[3],zmm3[3],zmm2[5],zmm3[5],zmm2[7],zmm3[7]
	vinserti64x4	$1, %ymm1, %zmm4, %zmm3
	vinserti64x4	$1, %ymm2, %zmm0, %zmm5
	vshufi64x2	$238, %zmm1, %zmm4, %zmm1 # zmm1 = zmm4[4,5,6,7],zmm1[4,5,6,7]
	vshufi64x2	$238, %zmm2, %zmm0, %zmm0 # zmm0 = zmm0[4,5,6,7],zmm2[4,5,6,7]
	vshufi64x2	$136, %zmm5, %zmm3, %zmm6 # zmm6 = zmm3[0,1,4,5],zmm5[0,1,4,5]
	vshufi64x2	$221, %zmm5, %zmm3, %zmm3 # zmm3 = zmm3[2,3,6,7],zmm5[2,3,6,7]
	vshufi64x2	$136, %zmm0, %zmm1, %zmm2 # zmm2 = zmm1[0,1,4,5],zmm0[0,1,4,5]
	vshufi64x2	$221, %zmm0, %zmm1, %zmm0 # zmm0 = zmm1[2,3,6,7],zmm0[2,3,6,7]
	vmovdqu64	%zmm6, (%r13)
	vmovdqu64	%zmm3, 64(%r13)
	vmovdqu64	%zmm2, 128(%r13)
	vmovdqu64	%zmm0, 192(%r13)
	addq	$256, %r13                      # imm = 0x100
	addq	$-8, %r12
	jne	.LBB0_12
.LBB0_15:
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	vzeroupper
	retq
.Lfunc_end0:
	.size	rfb_rows, .Lfunc_end0-rfb_rows
                                        # -- End function
	.ident	"Apple clang version 21.0.0 (clang-2100.5.3.3)"
	.section	".note.GNU-stack","",@progbits
# Added fixed-width row packing from submission 356e2782 for 3ee65a79.
