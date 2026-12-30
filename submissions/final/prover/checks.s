	.text
	.file	"checks.cpp"
	.globl	gz13_checks                     # -- Begin function gz13_checks
	.p2align	4, 0x90
	.type	gz13_checks,@function
gz13_checks:                            # @gz13_checks
# %bb.0:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$197512, %rsp                   # imm = 0x30388
	movq	%rdi, %rbx
	leaq	320(%rsp), %rdi
	xorl	%r14d, %r14d
	movl	$576, %edx                      # imm = 0x240
	xorl	%esi, %esi
	callq	memset@PLT
	movq	%rbx, 96(%rsp)                  # 8-byte Spill
	leaq	216(%rbx), %rax
	movq	%rax, 104(%rsp)                 # 8-byte Spill
	leaq	_ZL1w+8(%rip), %r15
	leaq	_ZL5roots(%rip), %r12
	movl	$27, %eax
	vmovq	%rax, %xmm0
	jmp	.LBB0_1
	.p2align	4, 0x90
.LBB0_11:                               #   in Loop: Header=BB0_1 Depth=1
	incq	%r14
	addq	$16, %r15
	cmpq	$28, %r14
	je	.LBB0_12
.LBB0_1:                                # =>This Loop Header: Depth=1
                                        #     Child Loop BB0_2 Depth 2
                                        #       Child Loop BB0_3 Depth 3
                                        #     Child Loop BB0_6 Depth 2
                                        #     Child Loop BB0_8 Depth 2
	movq	%r15, 112(%rsp)                 # 8-byte Spill
	movl	$1, %eax
	movl	%r14d, %ecx
	shlq	%cl, %rax
	movq	$1, 896(%rsp)
	xorl	%ecx, %ecx
	jmp	.LBB0_2
	.p2align	4, 0x90
.LBB0_4:                                #   in Loop: Header=BB0_2 Depth=2
	xorq	(%rdx), %rax
	vmovq	%rax, %xmm2
	vpclmulqdq	$0, %xmm2, %xmm1, %xmm1
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm2
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm3
	vpxor	%xmm2, %xmm1, %xmm1
	vpxor	%xmm3, %xmm1, %xmm1
	vmovq	%xmm1, %rax
	incq	%rcx
	cmpq	$15, %rcx
	je	.LBB0_5
.LBB0_2:                                #   Parent Loop BB0_1 Depth=1
                                        # =>  This Loop Header: Depth=2
                                        #       Child Loop BB0_3 Depth 3
	movq	%rcx, %rdi
	shlq	$4, %rdi
	leaq	(%r12,%rdi), %rdx
	vmovq	%rax, %xmm1
	movl	$1, %esi
	shll	%cl, %esi
	vmovq	8(%rdi,%r12), %xmm2             # xmm2 = mem[0],zero
	vpclmulqdq	$0, %xmm2, %xmm1, %xmm2
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm3
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm4
	vpxor	%xmm3, %xmm2, %xmm2
	vpxor	%xmm4, %xmm2, %xmm2
	leaq	(%rsp,%rsi,8), %rdi
	addq	$896, %rdi                      # imm = 0x380
	movl	$1, %r8d
	.p2align	4, 0x90
.LBB0_3:                                #   Parent Loop BB0_1 Depth=1
                                        #     Parent Loop BB0_2 Depth=2
                                        # =>    This Inner Loop Header: Depth=3
	vmovq	888(%rsp,%r8,8), %xmm3          # xmm3 = mem[0],zero
	vpclmulqdq	$0, %xmm2, %xmm3, %xmm3
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm4
	vpclmulqdq	$1, %xmm0, %xmm4, %xmm5
	vpxor	%xmm4, %xmm3, %xmm3
	vpxor	%xmm5, %xmm3, %xmm3
	vmovq	%xmm3, -8(%rdi,%r8,8)
	cmpq	%rsi, %r8
	jae	.LBB0_4
# %bb.13:                               #   in Loop: Header=BB0_3 Depth=3
	leaq	(%rsi,%r8), %r9
	incq	%r8
	cmpq	$24576, %r9                     # imm = 0x6000
	jb	.LBB0_3
	jmp	.LBB0_4
	.p2align	4, 0x90
.LBB0_5:                                #   in Loop: Header=BB0_1 Depth=1
	movq	%r14, 120(%rsp)                 # 8-byte Spill
	movq	104(%rsp), %rcx                 # 8-byte Reload
	xorl	%edi, %edi
	xorl	%esi, %esi
	xorl	%ebx, %ebx
	xorl	%edx, %edx
	xorl	%r14d, %r14d
	xorl	%eax, %eax
	xorl	%ebp, %ebp
	xorl	%r12d, %r12d
	movq	$0, (%rsp)                      # 8-byte Folded Spill
	movq	$0, 16(%rsp)                    # 8-byte Folded Spill
	movq	$0, 32(%rsp)                    # 8-byte Folded Spill
	xorl	%r9d, %r9d
	xorl	%r8d, %r8d
	.p2align	4, 0x90
.LBB0_6:                                #   Parent Loop BB0_1 Depth=1
                                        # =>  This Inner Loop Header: Depth=2
	movq	%r9, 64(%rsp)                   # 8-byte Spill
	movq	%r8, 80(%rsp)                   # 8-byte Spill
	vmovq	896(%rsp,%r8,8), %xmm1          # xmm1 = mem[0],zero
	vmovq	-88(%rcx), %xmm2                # xmm2 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm2, %xmm2
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm4
	vmovq	%xmm2, %r9
	vmovq	-80(%rcx), %xmm2                # xmm2 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm2, %xmm2
	xorq	%rdi, %r9
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm3
	vmovq	%xmm2, %rdi
	xorq	%rsi, %rdi
	vmovq	%xmm4, %r10
	vmovq	-72(%rcx), %xmm2                # xmm2 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm2, %xmm5
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm6
	vpclmulqdq	$1, %xmm0, %xmm4, %xmm2
	vmovq	%xmm5, %rsi
	xorq	%rbx, %rsi
	vmovq	-64(%rcx), %xmm4                # xmm4 = mem[0],zero
	vmovq	%xmm3, %r8
	vpclmulqdq	$0, %xmm1, %xmm4, %xmm4
	vmovq	%xmm4, %rbx
	xorq	%rdx, %rbx
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm5
	vmovq	%xmm6, %r11
	vpclmulqdq	$1, %xmm0, %xmm6, %xmm3
	vpclmulqdq	$1, %xmm0, %xmm4, %xmm4
	xorq	%r9, %r10
	vmovq	%xmm4, %r9
	vmovq	-56(%rcx), %xmm6                # xmm6 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm6, %xmm7
	xorq	%rdi, %r8
	vpclmulqdq	$1, %xmm0, %xmm7, %xmm6
	vmovq	%xmm7, %rdx
	xorq	%r14, %rdx
	xorq	%rsi, %r11
	vmovq	%xmm6, %r13
	vmovq	-48(%rcx), %xmm7                # xmm7 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm7, %xmm8
	xorq	%rbx, %r9
	movq	%r9, %r14
	vpclmulqdq	$1, %xmm0, %xmm8, %xmm7
	vmovq	%xmm8, %rsi
	xorq	%rax, %rsi
	xorq	%rdx, %r13
	vmovq	%xmm7, %r15
	xorq	%rsi, %r15
	vmovq	-40(%rcx), %xmm8                # xmm8 = mem[0],zero
	vmovq	%xmm2, %rdi
	vpclmulqdq	$0, %xmm1, %xmm8, %xmm2
	vmovq	%xmm2, %rax
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm2
	vmovq	%xmm5, %rsi
	xorq	%rbp, %rax
	vmovq	%xmm2, %r9
	xorq	%rax, %r9
	vmovq	%xmm3, %rbx
	vpclmulqdq	$1, %xmm0, %xmm4, %xmm3
	vpclmulqdq	$1, %xmm0, %xmm6, %xmm4
	vmovq	-32(%rcx), %xmm5                # xmm5 = mem[0],zero
	xorq	%r10, %rdi
	vpclmulqdq	$0, %xmm1, %xmm5, %xmm5
	vmovq	%xmm5, %rax
	xorq	%r12, %rax
	vmovq	%xmm3, %rdx
	vpclmulqdq	$1, %xmm0, %xmm7, %xmm6
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm2
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm3
	xorq	%r8, %rsi
	vmovq	%xmm3, %r8
	xorq	%rax, %r8
	vmovq	-24(%rcx), %xmm5                # xmm5 = mem[0],zero
	xorq	%r11, %rbx
	vpclmulqdq	$0, %xmm1, %xmm5, %xmm5
	vmovq	%xmm5, %rax
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm5
	vmovq	%xmm4, %r10
	xorq	(%rsp), %rax                    # 8-byte Folded Reload
	vmovq	%xmm5, %r11
	xorq	%rax, %r11
	xorq	%r14, %rdx
	vmovq	-16(%rcx), %xmm4                # xmm4 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm4, %xmm4
	vmovq	%xmm4, %r12
	vmovq	%xmm6, %rax
	xorq	16(%rsp), %r12                  # 8-byte Folded Reload
	vmovq	%xmm2, %r14
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm2
	xorq	%r13, %r10
	movq	%r10, 48(%rsp)                  # 8-byte Spill
	vmovq	%xmm2, %rbp
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm2
	vpclmulqdq	$1, %xmm0, %xmm4, %xmm3
	xorq	%r15, %rax
	vmovq	%xmm3, %r15
	xorq	%r12, %r15
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm3
	xorq	%r9, %r14
	vmovq	-8(%rcx), %xmm4                 # xmm4 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm4, %xmm4
	vmovq	%xmm4, %r9
	vmovq	%xmm2, %r13
	xorq	32(%rsp), %r9                   # 8-byte Folded Reload
	vmovq	%xmm3, %r12
	vpclmulqdq	$1, %xmm0, %xmm4, %xmm2
	xorq	%r8, %rbp
	vmovq	%xmm2, %r8
	xorq	%r9, %r8
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm2
	vmovq	%xmm2, %r10
	vmovq	(%rcx), %xmm2                   # xmm2 = mem[0],zero
	vpclmulqdq	$0, %xmm1, %xmm2, %xmm1
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm2
	xorq	%r11, %r13
	movq	%r13, (%rsp)                    # 8-byte Spill
	vmovq	%xmm1, %r9
	xorq	64(%rsp), %r9                   # 8-byte Folded Reload
	vmovq	%xmm2, %r11
	xorq	%r15, %r12
	movq	%r12, 16(%rsp)                  # 8-byte Spill
	xorq	%r9, %r11
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm1
	vmovq	%xmm1, %r9
	xorq	%r8, %r10
	movq	80(%rsp), %r8                   # 8-byte Reload
	movq	%r10, 32(%rsp)                  # 8-byte Spill
	movq	%rbp, %r12
	movq	%r14, %rbp
	movq	48(%rsp), %r14                  # 8-byte Reload
	xorq	%r11, %r9
	incq	%r8
	addq	$256, %rcx                      # imm = 0x100
	cmpq	$24576, %r8                     # imm = 0x6000
	jne	.LBB0_6
# %bb.7:                                #   in Loop: Header=BB0_1 Depth=1
	vmovq	%rsi, %xmm1
	vmovdqa	%xmm1, 80(%rsp)                 # 16-byte Spill
	vmovq	%rdi, %xmm1
	vmovdqa	%xmm1, 64(%rsp)                 # 16-byte Spill
	xorq	%rdi, %rsi
	vmovq	%rsi, %xmm1
	vmovdqa	%xmm1, 304(%rsp)                # 16-byte Spill
	vmovq	%rdx, %xmm1
	vmovdqa	%xmm1, 288(%rsp)                # 16-byte Spill
	vmovq	%rbx, %xmm1
	vmovdqa	%xmm1, 272(%rsp)                # 16-byte Spill
	xorq	%rbx, %rdx
	vmovq	%rdx, %xmm1
	vmovdqa	%xmm1, 256(%rsp)                # 16-byte Spill
	vmovq	%rax, %xmm1
	vmovdqa	%xmm1, 240(%rsp)                # 16-byte Spill
	vmovq	%r14, %xmm1
	vmovdqa	%xmm1, 224(%rsp)                # 16-byte Spill
	xorq	%r14, %rax
	vmovq	%rax, %xmm1
	vmovdqa	%xmm1, 48(%rsp)                 # 16-byte Spill
	vmovq	%r12, %xmm1
	vmovdqa	%xmm1, 208(%rsp)                # 16-byte Spill
	vmovq	%rbp, %xmm1
	vmovdqa	%xmm1, 192(%rsp)                # 16-byte Spill
	xorq	%rbp, %r12
	vmovq	%r12, %xmm1
	vmovdqa	%xmm1, 176(%rsp)                # 16-byte Spill
	movq	16(%rsp), %rax                  # 8-byte Reload
	vmovq	%rax, %xmm1
	vmovdqa	%xmm1, 160(%rsp)                # 16-byte Spill
	movq	(%rsp), %rcx                    # 8-byte Reload
	vmovq	%rcx, %xmm1
	vmovdqa	%xmm1, 144(%rsp)                # 16-byte Spill
	xorq	%rcx, %rax
	vmovq	%rax, %xmm1
	vmovdqa	%xmm1, 16(%rsp)                 # 16-byte Spill
	vmovq	%r9, %xmm1
	vmovdqa	%xmm1, (%rsp)                   # 16-byte Spill
	movq	32(%rsp), %rdx                  # 8-byte Reload
	xorq	%rdx, %r9
	movl	$8, %ecx
	movq	112(%rsp), %r15                 # 8-byte Reload
	movq	%r15, %r8
	movq	%r9, %rax
	leaq	320(%rsp), %r9
	vmovq	%rdx, %xmm1
	vmovdqa	%xmm1, 32(%rsp)                 # 16-byte Spill
	vmovq	%rax, %xmm1
	vmovdqa	%xmm1, 128(%rsp)                # 16-byte Spill
	movq	120(%rsp), %r14                 # 8-byte Reload
	leaq	_ZL5roots(%rip), %r12
	movl	$2, %r13d
	jmp	.LBB0_8
	.p2align	4, 0x90
.LBB0_10:                               #   in Loop: Header=BB0_8 Depth=2
	addq	$96, %r9
	addq	$4, %rcx
	addq	$64, %r8
	cmpq	$32, %rcx
	je	.LBB0_11
.LBB0_8:                                #   Parent Loop BB0_1 Depth=1
                                        # =>  This Inner Loop Header: Depth=2
	leaq	-8(%rcx), %rax
	cmpq	%r14, %rax
	setbe	%al
	cmpq	%rcx, %r14
	setb	%dl
	andb	%al, %dl
	cmpb	$1, %dl
	jne	.LBB0_10
# %bb.9:                                #   in Loop: Header=BB0_8 Depth=2
	movq	-8(%r8), %rax
	movq	(%r8), %rdx
	vmovq	%rdx, %xmm7
	vmovq	%rax, %xmm6
	xorq	%rax, %rdx
	vmovq	%rdx, %xmm4
	vpclmulqdq	$0, 80(%rsp), %xmm7, %xmm5 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm10
	vpclmulqdq	$1, %xmm0, %xmm10, %xmm11
	vpclmulqdq	$0, 64(%rsp), %xmm6, %xmm8 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm8, %xmm9
	vpclmulqdq	$1, %xmm0, %xmm9, %xmm2
	vpclmulqdq	$0, 304(%rsp), %xmm4, %xmm1 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm12
	vmovq	%xmm1, %rax
	vmovq	%xmm12, %rdx
	vpclmulqdq	$1, %xmm0, %xmm12, %xmm1
	vmovq	%xmm1, %rsi
	xorq	8(%r9), %rax
	xorq	%rdx, %rax
	xorq	%rsi, %rax
	vpclmulqdq	$0, 288(%rsp), %xmm7, %xmm12 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm12, %xmm14
	vpclmulqdq	$1, %xmm0, %xmm14, %xmm15
	vpclmulqdq	$0, 272(%rsp), %xmm6, %xmm1 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm3
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm13
	vpunpcklqdq	%xmm13, %xmm2, %xmm13   # xmm13 = xmm2[0],xmm13[0]
	vpclmulqdq	$0, 256(%rsp), %xmm4, %xmm2 # 16-byte Folded Reload
	vmovq	%xmm2, %rdx
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm2
	vmovq	%xmm2, %rsi
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm2
	xorq	24(%r9), %rdx
	vmovq	%xmm2, %rdi
	xorq	%rsi, %rdx
	xorq	%rdi, %rdx
	vpxor	%xmm5, %xmm10, %xmm2
	vpxor	%xmm2, %xmm11, %xmm10
	vmovq	%r13, %xmm5
	vpclmulqdq	$0, %xmm10, %xmm5, %xmm2
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm11
	vmovq	%xmm2, %rsi
	xorq	%rax, %rsi
	vpclmulqdq	$1, %xmm0, %xmm11, %xmm2
	vpunpcklqdq	%xmm15, %xmm2, %xmm2    # xmm2 = xmm2[0],xmm15[0]
	vpbroadcastq	%xmm14, %xmm14
	vpinsrq	$0, %rsi, %xmm14, %xmm14
	vpunpcklqdq	%xmm12, %xmm11, %xmm11  # xmm11 = xmm11[0],xmm12[0]
	vpxor	%xmm11, %xmm14, %xmm11
	vpxor	%xmm2, %xmm11, %xmm2
	vpunpcklqdq	%xmm3, %xmm9, %xmm3     # xmm3 = xmm9[0],xmm3[0]
	vpunpcklqdq	%xmm1, %xmm8, %xmm1     # xmm1 = xmm8[0],xmm1[0]
	vpxor	%xmm1, %xmm3, %xmm1
	vpxor	%xmm1, %xmm13, %xmm1
	vpermq	$80, %ymm1, %ymm1               # ymm1 = ymm1[0,0,1,1]
	vpshufd	$238, %xmm2, %xmm3              # xmm3 = xmm2[2,3,2,3]
	vpclmulqdq	$0, %xmm3, %xmm5, %xmm8
	vpclmulqdq	$1, %xmm0, %xmm8, %xmm9
	vmovq	%xmm8, %rax
	xorq	%rdx, %rax
	vmovq	%xmm9, %rdx
	xorq	%rax, %rdx
	vpclmulqdq	$1, %xmm0, %xmm9, %xmm8
	vmovq	%xmm8, %rax
	xorq	%rdx, %rax
	vpunpcklqdq	%xmm2, %xmm10, %xmm2    # xmm2 = xmm10[0],xmm2[0]
	vinserti128	$1, %xmm3, %ymm2, %ymm2
	vmovq	%rax, %xmm3
	vpbroadcastq	%xmm3, %ymm3
	vpblendd	$192, %ymm3, %ymm2, %ymm3       # ymm3 = ymm2[0,1,2,3,4,5],ymm3[6,7]
	vmovq	(%r9), %xmm8                    # xmm8 = mem[0],zero
	vpunpcklqdq	%ymm2, %ymm8, %ymm2     # ymm2 = ymm8[0],ymm2[0],ymm8[2],ymm2[2]
	vpbroadcastq	16(%r9), %ymm8
	vpblendd	$48, %ymm8, %ymm2, %ymm2        # ymm2 = ymm2[0,1,2,3],ymm8[4,5],ymm2[6,7]
	vpxor	%ymm1, %ymm2, %ymm1
	vpxor	%ymm1, %ymm3, %ymm1
	vmovdqu	%ymm1, (%r9)
	vpclmulqdq	$0, 240(%rsp), %xmm7, %xmm11 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm11, %xmm14
	vpclmulqdq	$1, %xmm0, %xmm14, %xmm15
	vpclmulqdq	$0, 224(%rsp), %xmm6, %xmm8 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm8, %xmm9
	vpclmulqdq	$1, %xmm0, %xmm9, %xmm3
	vpclmulqdq	$0, 48(%rsp), %xmm4, %xmm1 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm2
	vmovq	%xmm1, %rax
	vmovq	%xmm2, %rsi
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm1
	vmovq	%xmm1, %rdi
	vpclmulqdq	$0, 208(%rsp), %xmm7, %xmm2 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm1
	vpclmulqdq	$0, 192(%rsp), %xmm6, %xmm10 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm10, %xmm13
	vpclmulqdq	$1, %xmm0, %xmm13, %xmm12
	vpunpcklqdq	%xmm12, %xmm3, %xmm12   # xmm12 = xmm3[0],xmm12[0]
	vpclmulqdq	$0, 176(%rsp), %xmm4, %xmm3 # 16-byte Folded Reload
	vmovq	%xmm3, %rdx
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm3
	vmovq	%xmm3, %r10
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm3
	vmovq	%xmm3, %r11
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm3
	vpxor	%xmm14, %xmm11, %xmm11
	vpxor	%xmm15, %xmm11, %xmm11
	vpclmulqdq	$0, %xmm11, %xmm5, %xmm14
	vpclmulqdq	$1, %xmm0, %xmm14, %xmm15
	vmovq	%xmm14, %rbx
	vpclmulqdq	$1, %xmm0, %xmm15, %xmm14
	vpunpcklqdq	%xmm3, %xmm14, %xmm3    # xmm3 = xmm14[0],xmm3[0]
	xorq	40(%r9), %rax
	vpunpcklqdq	%xmm2, %xmm15, %xmm2    # xmm2 = xmm15[0],xmm2[0]
	xorq	%rsi, %rax
	xorq	%rdi, %rax
	xorq	%rax, %rbx
	vpbroadcastq	%xmm1, %xmm1
	vpinsrq	$0, %rbx, %xmm1, %xmm1
	vpxor	%xmm2, %xmm1, %xmm1
	xorq	56(%r9), %rdx
	xorq	%r10, %rdx
	xorq	%r11, %rdx
	vpxor	%xmm3, %xmm1, %xmm1
	vpunpcklqdq	%xmm13, %xmm9, %xmm2    # xmm2 = xmm9[0],xmm13[0]
	vpunpcklqdq	%xmm10, %xmm8, %xmm3    # xmm3 = xmm8[0],xmm10[0]
	vpxor	%xmm3, %xmm2, %xmm2
	vpxor	%xmm2, %xmm12, %xmm2
	vpermq	$80, %ymm2, %ymm2               # ymm2 = ymm2[0,0,1,1]
	vpshufd	$238, %xmm1, %xmm3              # xmm3 = xmm1[2,3,2,3]
	vpclmulqdq	$0, %xmm3, %xmm5, %xmm8
	vpclmulqdq	$1, %xmm0, %xmm8, %xmm9
	vmovq	%xmm8, %rax
	xorq	%rdx, %rax
	vmovq	%xmm9, %rdx
	xorq	%rax, %rdx
	vpclmulqdq	$1, %xmm0, %xmm9, %xmm8
	vmovq	%xmm8, %rax
	xorq	%rdx, %rax
	vpunpcklqdq	%xmm1, %xmm11, %xmm1    # xmm1 = xmm11[0],xmm1[0]
	vinserti128	$1, %xmm3, %ymm1, %ymm1
	vmovq	%rax, %xmm3
	vpbroadcastq	%xmm3, %ymm3
	vpblendd	$192, %ymm3, %ymm1, %ymm3       # ymm3 = ymm1[0,1,2,3,4,5],ymm3[6,7]
	vmovq	32(%r9), %xmm8                  # xmm8 = mem[0],zero
	vpbroadcastq	48(%r9), %ymm9
	vpunpcklqdq	%ymm1, %ymm8, %ymm1     # ymm1 = ymm8[0],ymm1[0],ymm8[2],ymm1[2]
	vpblendd	$48, %ymm9, %ymm1, %ymm1        # ymm1 = ymm1[0,1,2,3],ymm9[4,5],ymm1[6,7]
	vpxor	%ymm2, %ymm1, %ymm1
	vpxor	%ymm1, %ymm3, %ymm1
	vmovdqu	%ymm1, 32(%r9)
	vpclmulqdq	$0, 160(%rsp), %xmm7, %xmm10 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm10, %xmm11
	vpclmulqdq	$1, %xmm0, %xmm11, %xmm12
	vpclmulqdq	$0, 144(%rsp), %xmm6, %xmm8 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm8, %xmm9
	vpclmulqdq	$1, %xmm0, %xmm9, %xmm2
	vpclmulqdq	$0, 16(%rsp), %xmm4, %xmm1 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm3
	vmovq	%xmm1, %rdi
	vmovq	%xmm3, %r10
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm1
	vmovq	%xmm1, %r11
	vpclmulqdq	$0, (%rsp), %xmm7, %xmm1 # 16-byte Folded Reload
	vpclmulqdq	$0, 32(%rsp), %xmm6, %xmm6 # 16-byte Folded Reload
	vpclmulqdq	$1, %xmm0, %xmm6, %xmm13
	vpclmulqdq	$1, %xmm0, %xmm13, %xmm3
	vpunpcklqdq	%xmm3, %xmm2, %xmm7     # xmm7 = xmm2[0],xmm3[0]
	vpclmulqdq	$1, %xmm0, %xmm1, %xmm2
	vpclmulqdq	$0, 128(%rsp), %xmm4, %xmm3 # 16-byte Folded Reload
	vmovq	%xmm3, %rax
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm3
	vmovq	%xmm3, %rdx
	vpclmulqdq	$1, %xmm0, %xmm3, %xmm3
	vmovq	%xmm3, %rsi
	vpclmulqdq	$1, %xmm0, %xmm2, %xmm3
	vpxor	%xmm11, %xmm10, %xmm4
	vpxor	%xmm4, %xmm12, %xmm4
	vpclmulqdq	$0, %xmm4, %xmm5, %xmm10
	vpclmulqdq	$1, %xmm0, %xmm10, %xmm11
	vmovq	%xmm10, %rbx
	vpclmulqdq	$1, %xmm0, %xmm11, %xmm10
	vpunpcklqdq	%xmm3, %xmm10, %xmm3    # xmm3 = xmm10[0],xmm3[0]
	vpunpcklqdq	%xmm1, %xmm11, %xmm1    # xmm1 = xmm11[0],xmm1[0]
	xorq	72(%r9), %rdi
	xorq	%r10, %rdi
	xorq	%r11, %rdi
	xorq	%rdi, %rbx
	vpbroadcastq	%xmm2, %xmm2
	vpinsrq	$0, %rbx, %xmm2, %xmm2
	vpxor	%xmm1, %xmm2, %xmm1
	vpxor	%xmm3, %xmm1, %xmm1
	vpunpcklqdq	%xmm13, %xmm9, %xmm2    # xmm2 = xmm9[0],xmm13[0]
	vpunpcklqdq	%xmm6, %xmm8, %xmm3     # xmm3 = xmm8[0],xmm6[0]
	xorq	88(%r9), %rax
	vpxor	%xmm3, %xmm2, %xmm2
	vpxor	%xmm7, %xmm2, %xmm2
	vpshufd	$238, %xmm1, %xmm3              # xmm3 = xmm1[2,3,2,3]
	vpclmulqdq	$0, %xmm3, %xmm5, %xmm5
	vmovq	%xmm5, %rdi
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm5
	vmovq	%xmm5, %r10
	vpclmulqdq	$1, %xmm0, %xmm5, %xmm5
	vmovq	%xmm5, %r11
	xorq	%rdx, %rax
	xorq	%rsi, %rax
	xorq	%rax, %rdi
	xorq	%rdi, %r10
	xorq	%r10, %r11
	vpunpcklqdq	%xmm1, %xmm4, %xmm1     # xmm1 = xmm4[0],xmm1[0]
	vinserti128	$1, %xmm3, %ymm1, %ymm1
	vmovq	%r11, %xmm3
	vpbroadcastq	%xmm3, %ymm3
	vpblendd	$192, %ymm3, %ymm1, %ymm3       # ymm3 = ymm1[0,1,2,3,4,5],ymm3[6,7]
	vmovq	64(%r9), %xmm4                  # xmm4 = mem[0],zero
	vpunpcklqdq	%ymm1, %ymm4, %ymm1     # ymm1 = ymm4[0],ymm1[0],ymm4[2],ymm1[2]
	vpbroadcastq	80(%r9), %ymm4
	vpblendd	$48, %ymm4, %ymm1, %ymm1        # ymm1 = ymm1[0,1,2,3],ymm4[4,5],ymm1[6,7]
	vpermq	$80, %ymm2, %ymm2               # ymm2 = ymm2[0,0,1,1]
	vpxor	%ymm2, %ymm1, %ymm1
	vpxor	%ymm1, %ymm3, %ymm1
	vmovdqu	%ymm1, 64(%r9)
	jmp	.LBB0_10
.LBB0_12:
	vmovaps	320(%rsp), %xmm0
	movq	96(%rsp), %rax                  # 8-byte Reload
	vmovups	%xmm0, 6291584(%rax)
	vmovaps	336(%rsp), %xmm0
	vmovups	%xmm0, 6291600(%rax)
	vmovaps	352(%rsp), %xmm0
	vmovups	%xmm0, 6291616(%rax)
	vmovaps	368(%rsp), %xmm0
	vmovups	%xmm0, 6291632(%rax)
	vmovaps	384(%rsp), %xmm0
	vmovups	%xmm0, 6291648(%rax)
	vmovaps	400(%rsp), %xmm0
	vmovups	%xmm0, 6291664(%rax)
	vmovaps	416(%rsp), %xmm0
	vmovups	%xmm0, 6291840(%rax)
	vmovaps	432(%rsp), %xmm0
	vmovups	%xmm0, 6291856(%rax)
	vmovaps	448(%rsp), %xmm0
	vmovups	%xmm0, 6291872(%rax)
	vmovaps	464(%rsp), %xmm0
	vmovups	%xmm0, 6291888(%rax)
	vmovaps	480(%rsp), %xmm0
	vmovups	%xmm0, 6291904(%rax)
	vmovaps	496(%rsp), %xmm0
	vmovups	%xmm0, 6291920(%rax)
	vmovaps	512(%rsp), %xmm0
	vmovups	%xmm0, 6292096(%rax)
	vmovaps	528(%rsp), %xmm0
	vmovups	%xmm0, 6292112(%rax)
	vmovaps	544(%rsp), %xmm0
	vmovups	%xmm0, 6292128(%rax)
	vmovaps	560(%rsp), %xmm0
	vmovups	%xmm0, 6292144(%rax)
	vmovaps	576(%rsp), %xmm0
	vmovups	%xmm0, 6292160(%rax)
	vmovaps	592(%rsp), %xmm0
	vmovups	%xmm0, 6292176(%rax)
	vmovaps	608(%rsp), %xmm0
	vmovups	%xmm0, 6292352(%rax)
	vmovaps	624(%rsp), %xmm0
	vmovups	%xmm0, 6292368(%rax)
	vmovaps	640(%rsp), %xmm0
	vmovups	%xmm0, 6292384(%rax)
	vmovaps	656(%rsp), %xmm0
	vmovups	%xmm0, 6292400(%rax)
	vmovaps	672(%rsp), %xmm0
	vmovups	%xmm0, 6292416(%rax)
	vmovaps	688(%rsp), %xmm0
	vmovups	%xmm0, 6292432(%rax)
	vmovaps	704(%rsp), %xmm0
	vmovups	%xmm0, 6292608(%rax)
	vmovaps	720(%rsp), %xmm0
	vmovups	%xmm0, 6292624(%rax)
	vmovaps	736(%rsp), %xmm0
	vmovups	%xmm0, 6292640(%rax)
	vmovaps	752(%rsp), %xmm0
	vmovups	%xmm0, 6292656(%rax)
	vmovaps	768(%rsp), %xmm0
	vmovups	%xmm0, 6292672(%rax)
	vmovaps	784(%rsp), %xmm0
	vmovups	%xmm0, 6292688(%rax)
	vmovaps	800(%rsp), %xmm0
	vmovups	%xmm0, 6292864(%rax)
	vmovaps	816(%rsp), %xmm0
	vmovups	%xmm0, 6292880(%rax)
	vmovaps	832(%rsp), %xmm0
	vmovups	%xmm0, 6292896(%rax)
	vmovaps	848(%rsp), %xmm0
	vmovups	%xmm0, 6292912(%rax)
	vmovaps	864(%rsp), %xmm0
	vmovups	%xmm0, 6292928(%rax)
	vmovaps	880(%rsp), %xmm0
	vmovups	%xmm0, 6292944(%rax)
	addq	$197512, %rsp                   # imm = 0x30388
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	vzeroupper
	retq
.Lfunc_end0:
	.size	gz13_checks, .Lfunc_end0-gz13_checks
                                        # -- End function
	.type	_ZL5roots,@object               # @_ZL5roots
	.section	.rodata,"a",@progbits
	.p2align	4, 0x0
_ZL5roots:
	.quad	1                               # 0x1
	.quad	1                               # 0x1
	.quad	6725905515691015432             # 0x5d57376e5f9a7d08
	.quad	529184141663686738              # 0x7580a2c50a25052
	.quad	6764974841196205920             # 0x5de204c693f45760
	.quad	6821875858948401376             # 0x5eac2bf32a6ea8e0
	.quad	-1295395854023370586            # 0xee05d455856c58a6
	.quad	-6209251323174750106            # 0xa9d44ed1d10b7866
	.quad	4813813507532192842             # 0x42ce19e1636efc4a
	.quad	-599264246492471188             # 0xf7aefc57c539606c
	.quad	1275507280264752520             # 0x11b3831d0c9aed88
	.quad	-5947467197355035760            # 0xad765a18545d7390
	.quad	-5825654932631284213            # 0xaf271db45482960b
	.quad	-848978232339250463             # 0xf437d2cbb76142e1
	.quad	6196030599846684073             # 0x55fcb900a94fe5a9
	.quad	-5816127976710027494            # 0xaf48f66b9bfcc71a
	.quad	-5905180830588596197            # 0xae0c95525252101b
	.quad	-5541679109883571325            # 0xb3180035ec2fd383
	.quad	1890344572142546519             # 0x1a3bda5f75a4ee57
	.quad	2091283293963086316             # 0x1d05bb136560e9ec
	.quad	-5350233696206967531            # 0xb5c026ccd0422d15
	.quad	5771912831995528525             # 0x5019f423c99cc54d
	.quad	-6096128988906491977            # 0xab6632fbb7446fb7
	.quad	1699323174159708269             # 0x1795356c6a60f06d
	.quad	-6511242982023929274            # 0xa5a36b0182356246
	.quad	-1836708449335383642            # 0xe682b3658967e9a6
	.quad	4905450909947800268             # 0x4413a99cc68e2acc
	.quad	-4866017533395869541            # 0xbc786ed5ab1de09b
	.quad	-4960123119017102639            # 0xbb2a1a4d98c872d1
	.quad	6843215383266672037             # 0x5ef7fc2259193da5
	.quad	-6576516840270270119            # 0xa4bb84c71450f159
	.quad	494117786786504605              # 0x6db7582569c9f9d
	.size	_ZL5roots, 256

	.type	_ZL1w,@object                   # @_ZL1w
	.p2align	4, 0x0
_ZL1w:
	.quad	-9097468491130805087            # 0x81bf4c9b96d6e4a1
	.quad	-8426571688186740817            # 0x8b0ecdb20b43ffaf
	.quad	-9034859645045498065            # 0x829dbb05858d1f2f
	.quad	-3670647985909241231            # 0xcd0f3d1ad0606a71
	.quad	-3918326062040096616            # 0xc99f4f34edf1e098
	.quad	6796011218983415334             # 0x5e50483265136e26
	.quad	-8234523979237971611            # 0x8db91811bb15a965
	.quad	5440881346596470412             # 0x4b81e4c1f8ee7e8c
	.quad	3938427881475215583             # 0x36a81b4aa0d310df
	.quad	2850700789666048498             # 0x278fb943b8f869f2
	.quad	5008956694875517116             # 0x458363934d5eb0bc
	.quad	4867052748177894221             # 0x438b3eb00e3b6b4d
	.quad	95770835333456006               # 0x1543f113be4a086
	.quad	-5916714001012331081            # 0xade39bf6d4146db7
	.quad	-7094211566661299265            # 0x9d8c4c2ab7af93bf
	.quad	4703235912459210455             # 0x41454024c0fdced7
	.quad	5636233934352287939             # 0x4e37ece6b81208c3
	.quad	1084868778157802993             # 0xf0e3a67e60205f1
	.quad	2958025189723321472             # 0x290d043cde1db480
	.quad	2475207180851040586             # 0x2259b3d1181f514a
	.quad	5100036200018041365             # 0x46c6f7e71bb55a15
	.quad	2113252035152395895             # 0x1d53c7878c213e77
	.quad	-2096224404675673217            # 0xe2e8b7029dcd437f
	.quad	1326654491848510139             # 0x1269393b3e4e8abb
	.quad	-4409278337024355854            # 0xc2cf18b6bdd691f2
	.quad	4662286154313688045             # 0x40b3c48e3516e3ed
	.quad	5873093048690528339             # 0x51816b02c403d053
	.quad	-5429061141777479741            # 0xb4a819a7ec7a07c3
	.quad	9119720415189239677             # 0x7e8fc166363b877d
	.quad	-7470351494024210585            # 0x9853fae55360d767
	.quad	6677446867855367002             # 0x5cab0e8c35105b5a
	.quad	3202171963772544538             # 0x2c70666f6a60a61a
	.quad	-4256015974626843905            # 0xc4ef980539faa2ff
	.quad	1652005182545142598             # 0x16ed19f5f8b52346
	.quad	-6446620127530389030            # 0xa689012650aaf1da
	.quad	-5139114409714301719            # 0xb8ae32ac2ce344e9
	.quad	7215335444710663748             # 0x6422055bc543a644
	.quad	-906239164433889339             # 0xf36c64480a5f07c5
	.quad	-2659848179433783461            # 0xdb16522c5c613f5b
	.quad	3100264002812638094             # 0x2b0659af4593f38e
	.quad	7940605230613862961             # 0x6e32b262d8591a31
	.quad	-140800237738792779             # 0xfe0bc6ee0549e8b5
	.quad	3629389668960538200             # 0x325e2eacb1dd8e58
	.quad	-4785862344401285934            # 0xbd95338dea0b0cd2
	.quad	6788684051153687725             # 0x5e36402d316014ad
	.quad	-4776310598923473768            # 0xbdb722d0f63bac98
	.quad	-8325366940224621277            # 0x8c765ae0a7217523
	.quad	-718630155014366104             # 0xf606e9ae757c1c68
	.quad	-8870231268539771384            # 0x84e69ba8631fd608
	.quad	4364715910964723702             # 0x3c9295feea8c3ff6
	.quad	-7739652884139394769            # 0x94973ab5540b392f
	.quad	4586501419416742670             # 0x3fa686bd9a28eb0e
	.quad	5401584659814230265             # 0x4af648a1186d28f9
	.quad	-8203019263269185239            # 0x8e29057107275929
	.quad	-4220191111992280479            # 0xc56ede8b0d707a61
	.quad	5600729087806240362             # 0x4db9c96e71e3766a
	.quad	4049879891800951898             # 0x3834104dedcb0c5a
	.quad	7265020918919759644             # 0x64d28a08b5fe871c
	.quad	-1541383191760532380            # 0xea9be827585b0c64
	.quad	3019407705882173453             # 0x29e7174f9d2f200d
	.quad	-4092484549195255686            # 0xc73492fc4471307a
	.quad	6258578048104163070             # 0x56daef934c4e66fe
	.quad	3340316907897809601             # 0x2e5b3087ac7aeac1
	.quad	8167356253616939138             # 0x7158473d7ae72082
	.quad	-2327476193455214316            # 0xdfb324bbc9ec7114
	.quad	2553370804992511117             # 0x236f6538036e8c8d
	.quad	2020823641117941067             # 0x1c0b6865128bdd4b
	.quad	-4474897778652345246            # 0xc1e5f82de93e0c62
	.quad	5771973697947852213             # 0x501a2b7f3f145db5
	.quad	-7690772272665508248            # 0x9544e35d8f594668
	.quad	534418200451907705              # 0x76aa28597708079
	.quad	-900672803411306237             # 0xf3802adb75d05903
	.quad	-1409778540625660480            # 0xec6f75e2fa09f5c0
	.quad	3606996791974728018             # 0x320ea078bba09152
	.quad	7698445231312048538             # 0x6ad65f265727919a
	.quad	1193462826692108047             # 0x1090081e1d9ddf0f
	.quad	4275097708004231383             # 0x3b5432b709adc8d7
	.quad	5589966270701366745             # 0x4d938cb4cf91edd9
	.quad	1248227746759159177             # 0x11529885b45dad89
	.quad	333661903455523561              # 0x4a167bbbe8c12e9
	.quad	-3215990353712172148            # 0xd35e81cff5e7338c
	.quad	8936441952761616932             # 0x7c049e9bd6411a24
	.quad	6572588813179062367             # 0x5b3686b3d83e885f
	.quad	5078418163053361707             # 0x467a2a69a5affa2b
	.quad	-5183632023530374429            # 0xb8100a237f21fae3
	.quad	2217117732014648693             # 0x1ec4c8d499f3ed75
	.quad	3541526236437784730             # 0x312607592599a89a
	.quad	254219521377345189              # 0x3872b4ecaaa9ea5
	.quad	-5312042819633265575            # 0xb647d53330184459
	.quad	6069564382513552452             # 0x543b6ca5e1155c44
	.quad	-1536854338508015453            # 0xeaabff1f29b638a3
	.quad	-4694842812190542766            # 0xbed891562f163452
	.quad	5234323015434444253             # 0x48a40d0cc69f1ddd
	.quad	251974767809072272              # 0x37f31b75f9f0c90
	.quad	-5718276341483959370            # 0xb0a499f6d2540bb6
	.quad	-6869561973601628551            # 0xa0aa69c810f18e79
	.size	_ZL1w, 768

	.ident	"Apple clang version 17.0.0 (clang-1700.0.13.5)"
	.section	".note.GNU-stack","",@progbits
