	.file	"overlap.c"
	.text
	.globl	rfb_early                       # -- Begin function rfb_early
	.p2align	4
	.type	rfb_early,@function
rfb_early:                              # @rfb_early
# %bb.0:
	pushq	%r15
	pushq	%r14
	pushq	%r12
	pushq	%rbx
	pushq	%rax
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r15
	callq	rfb_qbin@PLT
	movq	queued(%rip), %rax
	cmpq	$2, %rax
	setae	%cl
	leaq	-67108865(%rbx), %rdx
	cmpq	$-67108864, %rdx                # imm = 0xFC000000
	setb	%dl
	orb	%cl, %dl
	jne	.LBB0_6
# %bb.1:
	cmpq	$-1, 32(%r15)
	je	.LBB0_6
# %bb.2:
	leaq	1(%rax), %rcx
	movq	%rcx, queued(%rip)
	imulq	$1600, %rax, %r12               # imm = 0x640
	leaq	slots(%rip), %r15
	movq	%rbx, 8(%r12,%r15)
	movq	%rbx, %rdi
	callq	malloc@PLT
	movq	%rax, 24(%r12,%r15)
	testq	%rax, %rax
	je	.LBB0_6
# %bb.3:
	addq	%r12, %r15
	movq	%rax, %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	callq	memcpy@PLT
	leaq	prepare(%rip), %rdx
	movq	%r15, %rdi
	xorl	%esi, %esi
	movq	%r15, %rcx
	callq	pthread_create@PLT
	testl	%eax, %eax
	je	.LBB0_5
# %bb.4:
	movq	24(%r15), %rdi
	callq	free@PLT
	movq	$0, 24(%r15)
	jmp	.LBB0_6
.LBB0_5:
	movl	$1, 48(%r15)
.LBB0_6:
	addq	$8, %rsp
	popq	%rbx
	popq	%r12
	popq	%r14
	popq	%r15
	retq
.Lfunc_end0:
	.size	rfb_early, .Lfunc_end0-rfb_early
                                        # -- End function
	.p2align	4                               # -- Begin function prepare
	.type	prepare,@function
prepare:                                # @prepare
# %bb.0:
	pushq	%r15
	pushq	%r14
	pushq	%rbx
	subq	$16, %rsp
	movq	%rdi, %rbx
	addq	$64, %rdi
	movq	8(%rbx), %rdx
	movq	24(%rbx), %rsi
	callq	rfb_qbin@PLT
	cmpq	$-1, 96(%rbx)
	je	.LBB1_5
# %bb.1:
	movq	136(%rbx), %r14
	leaq	-4000001(%r14), %rax
	cmpq	$-4000000, %rax                 # imm = 0xFFC2F700
	jb	.LBB1_5
# %bb.2:
	cmpq	120(%rbx), %r14
	ja	.LBB1_5
# %bb.3:
	movq	128(%rbx), %rax
	movq	%rax, 40(%rbx)
	movq	%r14, 16(%rbx)
	movq	%r14, %r15
	shlq	$5, %r15
	movq	%r15, %rdi
	callq	malloc@PLT
	movq	%rax, 32(%rbx)
	testq	%rax, %rax
	je	.LBB1_5
# %bb.4:
	movq	40(%rbx), %rsi
	movq	%rax, %rdi
	movq	%r15, %rdx
	callq	memcpy@PLT
	leaq	384(%rbx), %rdi
	movq	40(%rbx), %rsi
	movq	$6, (%rsp)
	movl	$7, %ecx
	movl	$5, %r8d
	movl	$7, %r9d
	movq	%r14, %rdx
	callq	rfb_plan@PLT
	movl	$1, 56(%rbx)
.LBB1_5:
	xorl	%eax, %eax
	addq	$16, %rsp
	popq	%rbx
	popq	%r14
	popq	%r15
	retq
.Lfunc_end1:
	.size	prepare, .Lfunc_end1-prepare
                                        # -- End function
	.globl	rfb_late                        # -- Begin function rfb_late
	.p2align	4
	.type	rfb_late,@function
rfb_late:                               # @rfb_late
# %bb.0:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movq	%rdx, %r15
	movq	%rsi, %r12
	movq	%rdi, %r14
	movq	queued(%rip), %rax
	testq	%rax, %rax
	je	.LBB2_7
# %bb.1:
	leaq	slots+64(%rip), %rbx
	xorl	%r13d, %r13d
	jmp	.LBB2_2
	.p2align	4
.LBB2_6:                                #   in Loop: Header=BB2_2 Depth=1
	incq	%r13
	addq	$1600, %rbx                     # imm = 0x640
	cmpq	%rax, %r13
	jae	.LBB2_7
.LBB2_2:                                # =>This Inner Loop Header: Depth=1
	cmpl	$0, -16(%rbx)
	je	.LBB2_6
# %bb.3:                                #   in Loop: Header=BB2_2 Depth=1
	cmpq	%r15, -56(%rbx)
	jne	.LBB2_6
# %bb.4:                                #   in Loop: Header=BB2_2 Depth=1
	movq	-40(%rbx), %rdi
	movq	%r12, %rsi
	movq	%r15, %rdx
	callq	memcmp@PLT
	testl	%eax, %eax
	je	.LBB2_8
# %bb.5:                                #   in Loop: Header=BB2_2 Depth=1
	movq	queued(%rip), %rax
	jmp	.LBB2_6
.LBB2_8:
	movq	-64(%rbx), %rdi
	xorl	%esi, %esi
	callq	pthread_join@PLT
	testl	%eax, %eax
	je	.LBB2_9
.LBB2_7:
	movq	%r14, %rdi
	movq	%r12, %rsi
	movq	%r15, %rdx
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	jmp	rfb_qbin@PLT                    # TAILCALL
.LBB2_9:
	movl	$0, -16(%rbx)
	cmpq	$-1, 32(%rbx)
	je	.LBB2_7
# %bb.10:
	movl	$296, %edx                      # imm = 0x128
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	memcpy@PLT
	movq	-40(%rbx), %rdi
	callq	free@PLT
	movq	$0, -40(%rbx)
	movl	$1, -12(%rbx)
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	retq
.Lfunc_end2:
	.size	rfb_late, .Lfunc_end2-rfb_late
                                        # -- End function
	.globl	rfb_consume                     # -- Begin function rfb_consume
	.p2align	4
	.type	rfb_consume,@function
rfb_consume:                            # @rfb_consume
# %bb.0:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	pushq	%rax
	movq	64(%rsp), %rax
	movq	%rcx, %r10
	xorq	$7, %r10
	movq	%r8, %r11
	xorq	$5, %r11
	orq	%r10, %r11
	movq	%r9, %r10
	xorq	$7, %r10
	orq	%r11, %r10
	setne	%r10b
	cmpb	$6, %al
	setne	%al
	orb	%r10b, %al
	jne	.LBB3_10
# %bb.1:
	movq	queued(%rip), %rax
	testq	%rax, %rax
	je	.LBB3_10
# %bb.2:
	leaq	slots+384(%rip), %rbx
	jmp	.LBB3_3
	.p2align	4
.LBB3_9:                                #   in Loop: Header=BB3_3 Depth=1
	addq	$1600, %rbx                     # imm = 0x640
	decq	%rax
	je	.LBB3_10
.LBB3_3:                                # =>This Inner Loop Header: Depth=1
	cmpl	$0, -332(%rbx)
	je	.LBB3_9
# %bb.4:                                #   in Loop: Header=BB3_3 Depth=1
	cmpl	$0, -328(%rbx)
	je	.LBB3_9
# %bb.5:                                #   in Loop: Header=BB3_3 Depth=1
	cmpq	%rdx, -368(%rbx)
	jne	.LBB3_9
# %bb.6:                                #   in Loop: Header=BB3_3 Depth=1
	cmpq	%rsi, -344(%rbx)
	jne	.LBB3_9
# %bb.7:
	movq	-352(%rbx), %rax
	movq	%rdx, %r10
	shlq	$5, %r10
	movq	%rdi, (%rsp)                    # 8-byte Spill
	movq	%rax, %rdi
	movq	%rsi, %r14
	movq	%rdx, %r12
	movq	%r10, %rdx
	movq	%r9, %r13
	movq	%r8, %r15
	movq	%rcx, %rbp
	callq	memcmp@PLT
	movq	%r14, %rsi
	movq	%r12, %rdx
	movq	(%rsp), %rdi                    # 8-byte Reload
	movq	%rbp, %rcx
	movq	%r15, %r8
	movq	%r13, %r9
	testl	%eax, %eax
	je	.LBB3_8
.LBB3_10:
	addq	$8, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	jmp	rfb_plan@PLT                    # TAILCALL
.LBB3_8:
	movl	$1216, %edx                     # imm = 0x4C0
	movq	%rbx, %rsi
	callq	memcpy@PLT
	movl	$0, -328(%rbx)
	movq	-352(%rbx), %rdi
	callq	free@PLT
	movq	$0, -352(%rbx)
	addq	$8, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.Lfunc_end3:
	.size	rfb_consume, .Lfunc_end3-rfb_consume
                                        # -- End function
	.type	queued,@object                  # @queued
	.local	queued
	.comm	queued,8,8
	.type	slots,@object                   # @slots
	.local	slots
	.comm	slots,3200,64
	.section	".note.GNU-stack","",@progbits
# Added split-plan preparation from submission 356e2782 for 3ee65a79.
