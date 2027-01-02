# Yukon AVX-512 prefix and terminal.
	.text
	.globl	main
	.type	main,@function
	.p2align	4
main:
	pushq	%rbx
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	movq	%rdi, %r12			# argc
	movq	%rsi, %r13			# argv
	movq	%rdx, %r14			# envp
	xorl	%r15d, %r15d			# bit 0: v2, bit 1: v4 + pclmul, bit 2: v4 fast, bit 3: v4 (cpuid)

	xorl	%eax, %eax
	xorl	%ecx, %ecx
	cpuid
	movl	%eax, %r8d			# highest basic leaf
	movl	$0x80000000, %eax
	xorl	%ecx, %ecx
	cpuid
	movl	%eax, %r9d			# highest extended leaf
	movl	$1, %eax
	xorl	%ecx, %ecx
	cpuid
	movl	%ecx, %r10d			# leaf 1 ecx
	xorl	%r11d, %r11d
	cmpl	$0x80000001, %r9d
	jb	1f
	movl	$0x80000001, %eax
	xorl	%ecx, %ecx
	cpuid
	movl	%ecx, %r11d			# leaf 0x80000001 ecx
1:	xorl	%edi, %edi
	xorl	%esi, %esi
	cmpl	$7, %r8d
	jb	2f
	movl	$7, %eax
	xorl	%ecx, %ecx
	cpuid
	movl	%ebx, %edi			# leaf 7.0 ebx
	movl	%ecx, %esi			# leaf 7.0 ecx
2:	xorl	%r8d, %r8d
	btl	$27, %r10d			# OSXSAVE: xgetbv is allowed
	jnc	3f
	xorl	%ecx, %ecx
	xgetbv
	movl	%eax, %r8d			# XCR0 (low half)
3:
	# x86-64-v2: leaf 1 ecx SSE3 0, SSSE3 9, CX16 13, SSE4.1 19, SSE4.2 20, POPCNT 23; LAHF (ext ecx 0)
	movl	%r10d, %eax
	andl	$0x00982203, %eax
	cmpl	$0x00982203, %eax
	jne	.Lfeat_done
	testl	$1, %r11d
	jz	.Lfeat_done
	orl	$1, %r15d
	# x86-64-v3: leaf 1 ecx FMA 12, MOVBE 22, XSAVE 26, OSXSAVE 27, AVX 28, F16C 29; LZCNT (ext ecx 5);
	# leaf 7 ebx BMI1 3, AVX2 5, BMI2 8; XCR0 SSE and AVX state
	movl	%r10d, %eax
	andl	$0x3C401000, %eax
	cmpl	$0x3C401000, %eax
	jne	.Lfeat_done
	testl	$0x20, %r11d
	jz	.Lfeat_done
	movl	%edi, %eax
	andl	$0x128, %eax
	cmpl	$0x128, %eax
	jne	.Lfeat_done
	movl	%r8d, %eax
	andl	$0x6, %eax
	cmpl	$0x6, %eax
	jne	.Lfeat_done
	# x86-64-v4: leaf 7 ebx AVX512F 16, DQ 17, CD 28, BW 30, VL 31; XCR0 opmask, ZMM_Hi256, Hi16_ZMM
	movl	%edi, %eax
	andl	$0xD0030000, %eax
	cmpl	$0xD0030000, %eax
	jne	.Lfeat_done
	movl	%r8d, %eax
	andl	$0xE6, %eax
	cmpl	$0xE6, %eax
	jne	.Lfeat_done
	orl	$8, %r15d			# bit 3: x86-64-v4 itself (cpuid), PCLMULQDQ aside
	# PCLMULQDQ: leaf 1 ecx 1
	testl	$2, %r10d
	jz	.Lfeat_done
	orl	$2, %r15d
	# the fast variant: leaf 7 ecx AVX512VBMI 1, GFNI 8, VPCLMULQDQ 10
	movl	%esi, %eax
	andl	$0x502, %eax
	cmpl	$0x502, %eax
	jne	.Lfeat_done
	orl	$4, %r15d
.Lfeat_done:
	testl $4, %r15d
	jz .Lunsupported_terminal
	jmp .Lgo_v4
.Lunsupported_terminal:
	movl	$1, %eax			# write
	movl	$2, %edi
	leaq	.Lnocpu(%rip), %rsi
	movl	$.Lnocpu_end - .Lnocpu, %edx
	syscall
	movl	$231, %eax			# exit_group
	movl	$1, %edi
	syscall
	hlt

.Lgo_v4:
	leaq	lvm_main_v4(%rip), %rax
	jmp	.Lgo
.Lgo:
	movq	%r12, %rdi
	movq	%r13, %rsi
	movq	%r14, %rdx
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbx
	jmp	*%rax
	.size	main, .-main
	.section .rodata
.Lnocpu:
	.ascii "unified terminal requires x86-64-v4 + PCLMULQDQ + VBMI + GFNI + VPCLMULQDQ\n"
.Lnocpu_end:

	.section	.note.GNU-stack,"",@progbits
