	.file	"inplace30.c"
	.text
	.hidden	rf_inplace30_pack               # -- Begin function rf_inplace30_pack
	.globl	rf_inplace30_pack
	.p2align	4
	.type	rf_inplace30_pack,@function
rf_inplace30_pack:                      # @rf_inplace30_pack
# %bb.0:
	movq	16(%rdi), %rax
	leaq	-96929(%rax), %rcx
	cmpq	$-20475, %rcx                   # imm = 0xB005
	jb	.LBB0_9
# %bb.1:
	cmpq	(%rdi), %rax
	ja	.LBB0_9
# %bb.2:
	movq	8(%rdi), %rcx
	movabsq	$72057827802639443, %rdx        # imm = 0x10000366D766C53
	cmpq	%rdx, (%rcx)
	jne	.LBB0_9
# %bb.3:
	movq	8(%rcx), %rdx
	cmpq	$1, %rdx
	ja	.LBB0_9
# %bb.4:
	cmpq	$131072, 16(%rcx)               # imm = 0x20000
	jne	.LBB0_9
# %bb.5:
	cmpq	$0, 1064(%rcx)
	jne	.LBB0_9
# %bb.6:
	testb	%dl, %dl
	je	.LBB0_7
.LBB0_8:
	movb	%dl, 1(%rcx)
	movups	-30(%rcx,%rax), %xmm0
	movups	%xmm0, 2(%rcx)
	movq	-16(%rcx,%rax), %rdx
	movq	%rdx, 16(%rcx)
	movq	-8(%rcx,%rax), %rdx
	movq	%rdx, 1064(%rcx)
	addq	$-30, %rax
	movq	%rax, 16(%rdi)
	retq
.LBB0_7:
	movdqu	56(%rcx), %xmm0
	movdqu	72(%rcx), %xmm1
	por	%xmm0, %xmm1
	pxor	%xmm0, %xmm0
	pcmpeqd	%xmm1, %xmm0
	movmskps	%xmm0, %esi
	xorl	$15, %esi
	je	.LBB0_8
.LBB0_9:
	retq
.Lfunc_end0:
	.size	rf_inplace30_pack, .Lfunc_end0-rf_inplace30_pack
                                        # -- End function
	.hidden	rf_inplace30_head               # -- Begin function rf_inplace30_head
	.globl	rf_inplace30_head
	.p2align	4
	.type	rf_inplace30_head,@function
rf_inplace30_head:                      # @rf_inplace30_head
# %bb.0:
	addq	$-76424, %rdx                   # imm = 0xFFFED578
	cmpq	$20474, %rdx                    # imm = 0x4FFA
	ja	.LBB1_4
# %bb.1:
	cmpb	$83, (%rsi)
	jne	.LBB1_4
# %bb.2:
	movzbl	1(%rsi), %eax
	cmpq	$1, %rax
	jbe	.LBB1_3
.LBB1_4:
	movq	16(%rsi), %rax
	movq	%rax, 16(%rdi)
	movups	(%rsi), %xmm0
	movups	%xmm0, (%rdi)
	retq
.LBB1_3:
	movabsq	$72057827802639443, %rcx        # imm = 0x10000366D766C53
	movq	%rcx, (%rdi)
	movq	%rax, 8(%rdi)
	movq	$131072, 16(%rdi)               # imm = 0x20000
	retq
.Lfunc_end1:
	.size	rf_inplace30_head, .Lfunc_end1-rf_inplace30_head
                                        # -- End function
	.hidden	rf_inplace30_expand             # -- Begin function rf_inplace30_expand
	.globl	rf_inplace30_expand
	.p2align	4
	.type	rf_inplace30_expand,@function
rf_inplace30_expand:                    # @rf_inplace30_expand
# %bb.0:
	leaq	-76424(%rdx), %rax
	cmpq	$20474, %rax                    # imm = 0x4FFA
	ja	.LBB2_4
# %bb.1:
	cmpb	$83, (%rsi)
	jne	.LBB2_8
# %bb.2:
	cmpb	$1, 1(%rsi)
	ja	.LBB2_6
# %bb.3:
	jmp	expand_restored                 # TAILCALL
.LBB2_4:
	cmpq	$20504, %rax                    # imm = 0x5018
	ja	.LBB2_8
# %bb.5:
	cmpb	$83, (%rsi)
	jne	.LBB2_8
.LBB2_6:
	cmpb	$1, 1(%rsi)
	ja	.LBB2_8
# %bb.7:
	movq	$-1, (%rdi)
	retq
.LBB2_8:
	jmpq	*%rcx                           # TAILCALL
.Lfunc_end2:
	.size	rf_inplace30_expand, .Lfunc_end2-rf_inplace30_expand
                                        # -- End function
	.p2align	4                               # -- Begin function expand_restored
	.type	expand_restored,@function
expand_restored:                        # @expand_restored
# %bb.0:
	pushq	%r15
	pushq	%r14
	pushq	%r12
	pushq	%rbx
	movq	%rsp, %r11
	subq	$94208, %r11                    # imm = 0x17000
.LBB3_1:                                # =>This Inner Loop Header: Depth=1
	subq	$4096, %rsp                     # imm = 0x1000
	movq	$0, (%rsp)
	cmpq	%r11, %rsp
	jne	.LBB3_1
# %bb.2:
	subq	$2728, %rsp                     # imm = 0xAA8
	movq	%rcx, %rbx
	movq	%rdx, %r14
	movq	%rsi, %r12
	movq	%rdi, %r15
	movzbl	1(%rsi), %eax
	movabsq	$72057827802639443, %rcx        # imm = 0x10000366D766C53
	movq	%rcx, (%rsp)
	movq	%rax, 8(%rsp)
	movq	$131072, 16(%rsp)               # imm = 0x20000
	leaq	24(%rsp), %rdi
	addq	$24, %rsi
	movl	$1040, %edx                     # imm = 0x410
	callq	memcpy@PLT
	movq	$0, 1064(%rsp)
	leaq	1072(%rsp), %rdi
	leaq	1072(%r12), %rsi
	leaq	-1072(%r14), %rdx
	callq	memcpy@PLT
	movups	2(%r12), %xmm0
	movups	%xmm0, (%rsp,%r14)
	movq	16(%r12), %rax
	movq	%rax, 14(%rsp,%r14)
	movq	1064(%r12), %rax
	movq	%rax, 22(%rsp,%r14)
	addq	$30, %r14
	movq	%rsp, %rsi
	movq	%r15, %rdi
	movq	%r14, %rdx
	callq	*%rbx
	addq	$96936, %rsp                    # imm = 0x17AA8
	popq	%rbx
	popq	%r12
	popq	%r14
	popq	%r15
	retq
.Lfunc_end3:
	.size	expand_restored, .Lfunc_end3-expand_restored
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
