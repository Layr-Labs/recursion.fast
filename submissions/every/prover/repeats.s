	.text
	.p2align 4
	.globl rf_l0_repeat_bytes
	.hidden rf_l0_repeat_bytes
	.type rf_l0_repeat_bytes,@function
rf_l0_repeat_bytes:
	.cfi_startproc
	pushq %rdi
	.cfi_adjust_cfa_offset 8
	pushq %rsi
	.cfi_adjust_cfa_offset 8
	pushq %rdx
	.cfi_adjust_cfa_offset 8
	pushq %r8
	.cfi_adjust_cfa_offset 8
	movq 16(%rax), %rdi
	xorl %eax, %eax
	testq %rdi, %rdi
	je .Lrf_repeat_done
	cmpq $0, 16(%rdi)
	je .Lrf_repeat_done
	movq 8(%rdi), %rdi
	cmpq $74, 16(%rdi)
	jne .Lrf_repeat_done
	movq 8(%rdi), %rdi
	movl $1, %esi
.Lrf_repeat_outer:
	movq (%rdi,%rsi,8), %r8
	xorl %edx, %edx
.Lrf_repeat_inner:
	cmpq (%rdi,%rdx,8), %r8
	je .Lrf_repeat_seen
	incq %rdx
	cmpq %rsi, %rdx
	jb .Lrf_repeat_inner
	jmp .Lrf_repeat_next
.Lrf_repeat_seen:
	addl $32, %eax
.Lrf_repeat_next:
	incq %rsi
	cmpq $74, %rsi
	jb .Lrf_repeat_outer
.Lrf_repeat_done:
	popq %r8
	.cfi_adjust_cfa_offset -8
	popq %rdx
	.cfi_adjust_cfa_offset -8
	popq %rsi
	.cfi_adjust_cfa_offset -8
	popq %rdi
	.cfi_adjust_cfa_offset -8
	retq
	.cfi_endproc
	.size rf_l0_repeat_bytes, .-rf_l0_repeat_bytes
	.section .note.GNU-stack,"",@progbits
