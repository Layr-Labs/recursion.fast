	.file	"rice.c"
	.text
	.globl	rice_terminal                   # -- Begin function rice_terminal
	.p2align	4
	.type	rice_terminal,@function
rice_terminal:                          # @rice_terminal
# %bb.0:
	testq	%rdi, %rdi
	sete	%al
	leaq	-134217729(%rsi), %rcx
	cmpq	$-134197001, %rcx               # imm = 0xF80050F7
	setb	%cl
	orb	%al, %cl
	jne	.LBB0_1
# %bb.3:
	cmpb	$83, (%rdi)
	jne	.LBB0_1
# %bb.4:
	cmpb	$3, 7(%rdi)
	jne	.LBB0_1
# %bb.5:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$296, %rsp                      # imm = 0x128
	leaq	1(%rdi), %rax
	movq	%rax, 24(%rsp)                  # 8-byte Spill
	movzwl	5(%rdi), %eax
	movw	%ax, 164(%rsp)
	movl	1(%rdi), %eax
	movl	%eax, 160(%rsp)
	leaq	4792(%rdi), %rax
	movq	%rax, 16(%rsp)                  # 8-byte Spill
	movups	4792(%rdi), %xmm0
	movups	4808(%rdi), %xmm1
	movups	4824(%rdi), %xmm2
	movups	4840(%rdi), %xmm3
	movups	%xmm0, 166(%rsp)
	movups	%xmm1, 182(%rsp)
	movups	%xmm2, 198(%rsp)
	movups	%xmm3, 214(%rsp)
	movq	4856(%rdi), %rax
	movq	%rax, 230(%rsp)
	leaq	6272(%rdi), %rax
	movq	%rax, 8(%rsp)                   # 8-byte Spill
	movups	6272(%rdi), %xmm0
	movups	6288(%rdi), %xmm1
	movups	6304(%rdi), %xmm2
	movups	%xmm1, 254(%rsp)
	movups	%xmm0, 238(%rsp)
	movups	%xmm2, 270(%rsp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 32(%rsp)
	movaps	%xmm0, 48(%rsp)
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 80(%rsp)
	movaps	%xmm0, 96(%rsp)
	movaps	%xmm0, 112(%rsp)
	movaps	%xmm0, 128(%rsp)
	movups	%xmm0, 142(%rsp)
	xorl	%edx, %edx
	leaq	widths(%rip), %r8
	leaq	lows(%rip), %r9
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	jmp	.LBB0_6
.LBB0_1:
	xorl	%eax, %eax
	retq
	.p2align	4
.LBB0_17:                               #   in Loop: Header=BB0_6 Depth=1
	addq	%rbx, %r10
.LBB0_18:                               #   in Loop: Header=BB0_6 Depth=1
	leaq	(%r10,%rbp), %r13
	movl	%r13d, %ecx
	andb	$7, %cl
	movb	$1, %al
	shlb	%cl, %al
	movq	%r13, %rcx
	shrq	$3, %rcx
	orb	%al, 32(%rsp,%rcx)
	addq	%r12, %r11
	addq	%rbp, %r10
	incq	%r10
	incq	%rdx
	cmpq	$107, %rdx
	je	.LBB0_19
.LBB0_6:                                # =>This Loop Header: Depth=1
                                        #     Child Loop BB0_7 Depth 2
                                        #     Child Loop BB0_14 Depth 2
	movzbl	(%rdx,%r8), %eax
	cmpb	$1, %al
	adcl	$0, %eax
	movzbl	%al, %r12d
	movl	%r12d, %ebp
	andl	$-2, %ebp
	xorl	%eax, %eax
	xorl	%r13d, %r13d
	.p2align	4
.LBB0_7:                                #   Parent Loop BB0_6 Depth=1
                                        # =>  This Inner Loop Header: Depth=2
	leaq	(%r11,%rax), %rcx
	leaq	(%r11,%rax), %r15
	incq	%r15
	movq	%rcx, %rbx
	shrq	$3, %rbx
	movzbl	160(%rsp,%rbx), %r14d
	andl	$7, %ecx
	xorl	%ebx, %ebx
	btl	%ecx, %r14d
	setb	%bl
	movl	%eax, %ecx
	shlq	%cl, %rbx
	orq	%r13, %rbx
	movq	%r15, %rcx
	shrq	$3, %rcx
	movzbl	160(%rsp,%rcx), %ecx
	andl	$7, %r15d
	xorl	%r13d, %r13d
	btl	%r15d, %ecx
	setb	%r13b
	leal	1(%rax), %ecx
                                        # kill: def $cl killed $cl killed $ecx
	shlq	%cl, %r13
	orq	%rbx, %r13
	addq	$2, %rax
	cmpq	%rbp, %rax
	jne	.LBB0_7
# %bb.8:                                #   in Loop: Header=BB0_6 Depth=1
	testb	$1, %r12b
	je	.LBB0_10
# %bb.9:                                #   in Loop: Header=BB0_6 Depth=1
	movq	%rax, %rcx
	addq	%r11, %rcx
	shrq	$3, %rcx
	movzbl	160(%rsp,%rcx), %ecx
	leal	(%r11,%rax), %ebx
	andl	$7, %ebx
	xorl	%ebp, %ebp
	btl	%ebx, %ecx
	setb	%bpl
	movl	%eax, %ecx
	shlq	%cl, %rbp
	orq	%rbp, %r13
.LBB0_10:                               #   in Loop: Header=BB0_6 Depth=1
	movzbl	(%rdx,%r9), %eax
	movq	%r13, %rbp
	movl	%eax, %ecx
	shrq	%cl, %rbp
	leaq	(%rax,%rbp), %rcx
	addq	$-63, %rcx
	cmpq	$-64, %rcx
	jb	.LBB0_20
# %bb.11:                               #   in Loop: Header=BB0_6 Depth=1
	leaq	(%r10,%rax), %rcx
	addq	%rbp, %rcx
	addq	$-896, %rcx                     # imm = 0xFC80
	cmpq	$-897, %rcx                     # imm = 0xFC7F
	jb	.LBB0_20
# %bb.12:                               #   in Loop: Header=BB0_6 Depth=1
	testq	%rax, %rax
	je	.LBB0_18
# %bb.13:                               #   in Loop: Header=BB0_6 Depth=1
	xorl	%ebx, %ebx
	jmp	.LBB0_14
	.p2align	4
.LBB0_16:                               #   in Loop: Header=BB0_14 Depth=2
	incq	%rbx
	cmpq	%rbx, %rax
	je	.LBB0_17
.LBB0_14:                               #   Parent Loop BB0_6 Depth=1
                                        # =>  This Inner Loop Header: Depth=2
	btq	%rbx, %r13
	jae	.LBB0_16
# %bb.15:                               #   in Loop: Header=BB0_14 Depth=2
	leaq	(%r10,%rbx), %r14
	leal	(%r10,%rbx), %ecx
	andb	$7, %cl
	movb	$1, %r15b
                                        # kill: def $cl killed $cl killed $ecx
	shlb	%cl, %r15b
	shrq	$3, %r14
	orb	%r15b, 32(%rsp,%r14)
	jmp	.LBB0_16
.LBB0_19:
	addq	$8, %r13
	shrq	$3, %r13
	leaq	-113(%r13), %rax
	cmpq	$-57, %rax
	jbe	.LBB0_20
# %bb.21:
	movl	$125, %edx
	subq	%r13, %rdx
	movq	%rsi, %rax
	subq	%rdx, %rax
	cmpq	$20727, %rax                    # imm = 0x50F7
	ja	.LBB0_22
.LBB0_20:
	xorl	%eax, %eax
	cmpb	$57, 6319(%rdi)
	cmovbq	%rsi, %rax
.LBB0_23:
	addq	$296, %rsp                      # imm = 0x128
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.LBB0_22:
	leaq	(%rsp,%r13), %rcx
	addq	$32, %rcx
	leaq	(%rdi,%rax), %rsi
	movq	%rdi, %r14
	movq	%rcx, %rdi
	movq	%rax, %rbx
	callq	memcpy@PLT
	movq	%rbx, %rax
	movq	96(%rsp), %rcx
	movq	16(%rsp), %rdx                  # 8-byte Reload
	movq	%rcx, 64(%rdx)
	movaps	32(%rsp), %xmm0
	movaps	48(%rsp), %xmm1
	movaps	64(%rsp), %xmm2
	movaps	80(%rsp), %xmm3
	movups	%xmm3, 48(%rdx)
	movups	%xmm2, 32(%rdx)
	movups	%xmm1, 16(%rdx)
	movups	%xmm0, (%rdx)
	movups	104(%rsp), %xmm0
	movups	120(%rsp), %xmm1
	movups	135(%rsp), %xmm2
	movq	8(%rsp), %rcx                   # 8-byte Reload
	movups	%xmm2, 31(%rcx)
	movups	%xmm1, 16(%rcx)
	movups	%xmm0, (%rcx)
	movl	151(%rsp), %ecx
	movq	24(%rsp), %rdx                  # 8-byte Reload
	movl	%ecx, (%rdx)
	movzwl	155(%rsp), %ecx
	movw	%cx, 4(%rdx)
	movb	%r13b, 6319(%r14)
	jmp	.LBB0_23
.Lfunc_end0:
	.size	rice_terminal, .Lfunc_end0-rice_terminal
                                        # -- End function
	.type	widths,@object                  # @widths
	.section	.rodata,"a",@progbits
	.p2align	4, 0x0
widths:
	.ascii	"\013\006\006\006\006\006\006\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\b\b\b\b\b\b\b\b\b\b\007\006\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\b\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\007\b\007\024\025\b\027\027\027\026\021\036\013\022\022\022\021\013\036\013\f\f\r\f\""
	.size	widths, 107

	.type	lows,@object                    # @lows
	.p2align	4, 0x0
lows:
	.ascii	"\005\000\000\000\000\000\000\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\002\002\002\002\002\002\002\002\002\002\001\000\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\002\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\002\001\r\017\001\020\020\020\017\n\027\n\013\013\013\n\005\027\004\005\005\006\005\027"
	.size	lows, 107

	.section	".note.GNU-stack","",@progbits
