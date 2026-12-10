	.file	"pre_c3.c"
	.text
	.p2align 4
	.type	noop, @function
noop:
.LFB40:
	.cfi_startproc
	endbr64
	movq	%rdi, %rax
	ret
	.cfi_endproc
.LFE40:
	.size	noop, .-noop
	.p2align 4
	.type	trim_one, @function
trim_one:
.LFB45:
	.cfi_startproc
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	subq	$4096, %rsp
	.cfi_def_cfa_offset 4128
	orq	$0, (%rsp)
	subq	$288, %rsp
	.cfi_def_cfa_offset 4416
	movq	%fs:40, %rax
	movq	%rax, 4376(%rsp)
	xorl	%eax, %eax
	movq	%rdi, %r12
	call	strlen
	movq	work_dl(%rip), %rbx
	testq	%rbx, %rbx
	je	.L3
	movq	%rax, %rbp
	leaq	1(%rbx,%rax), %rax
	cmpq	$4232, %rax
	jbe	.L12
.L3:
	movq	4376(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L13
	addq	$4384, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L12:
	.cfi_restore_state
	movq	%rbx, %rdx
	movl	$4232, %ecx
	movl	$work_dir, %esi
	leaq	144(%rsp), %rdi
	call	__memcpy_chk
	movl	$4232, %ecx
	leaq	1(%rbp), %rdx
	movq	%r12, %rsi
	cmpq	%rcx, %rbx
	leaq	144(%rsp), %rax
	cmovnb	%rbx, %rcx
	leaq	(%rax,%rbx), %rdi
	subq	%rbx, %rcx
	call	__memcpy_chk
	movl	$657409, %esi
	leaq	144(%rsp), %rdi
	xorl	%eax, %eax
	call	open
	movl	%eax, %ebx
	testl	%eax, %eax
	js	.L3
	movq	%rsp, %rsi
	movl	%eax, %edi
	call	fstat
	testl	%eax, %eax
	jne	.L5
	movl	24(%rsp), %eax
	andl	$61440, %eax
	cmpl	$32768, %eax
	je	.L14
.L5:
	movl	%ebx, %edi
	call	close
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L14:
	cmpq	$0, 48(%rsp)
	jle	.L5
	xorl	%esi, %esi
	movl	%ebx, %edi
	call	ftruncate
	jmp	.L5
.L13:
	call	__stack_chk_fail
	.cfi_endproc
.LFE45:
	.size	trim_one, .-trim_one
	.p2align 4
	.type	drop_cb, @function
drop_cb:
.LFB46:
	.cfi_startproc
	endbr64
	pushq	%r14
	.cfi_def_cfa_offset 16
	.cfi_offset 14, -16
	pushq	%r13
	.cfi_def_cfa_offset 24
	.cfi_offset 13, -24
	pushq	%r12
	.cfi_def_cfa_offset 32
	.cfi_offset 12, -32
	pushq	%rbp
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -40
	movq	%rdi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 48
	.cfi_offset 3, -48
	movq	8(%rdi), %rax
	testq	%rax, %rax
	je	.L20
	xorl	%edx, %edx
	cmpb	$0, (%rax)
	jne	.L15
.L20:
	movzwl	24(%rbp), %edx
	testw	%dx, %dx
	je	.L18
	leal	-1(%rdx), %esi
	movq	16(%rbp), %rcx
	xorl	%r13d, %r13d
	movq	$-1, %r12
	leaq	0(,%rsi,8), %rdx
	movabsq	$12884901887, %r8
	movabsq	$8589934593, %rdi
	subq	%rsi, %rdx
	movq	%rcx, %rax
	leaq	56(%rcx,%rdx,8), %r9
	jmp	.L24
	.p2align 4,,10
	.p2align 3
.L43:
	movl	(%rax), %edx
	cmpl	$7, %edx
	je	.L21
	cmpl	$1685382482, %edx
	je	.L21
	addq	$56, %rax
	cmpq	%r9, %rax
	je	.L42
.L24:
	movq	(%rax), %rdx
	andq	%r8, %rdx
	cmpq	%rdi, %rdx
	jne	.L43
.L21:
	movq	16(%rax), %rdx
	addq	0(%rbp), %rdx
	movq	%rdx, %rsi
	andq	$-4096, %rsi
	cmpq	%rsi, %r12
	cmova	%rsi, %r12
	movq	40(%rax), %rsi
	leaq	4095(%rdx,%rsi), %rdx
	andq	$-4096, %rdx
	cmpq	%rdx, %r13
	cmovb	%rdx, %r13
	addq	$56, %rax
	cmpq	%r9, %rax
	jne	.L24
.L42:
	movabsq	$12884901887, %r14
	xorl	%ebx, %ebx
	jmp	.L28
	.p2align 4,,10
	.p2align 3
.L26:
	cmpq	%rsi, %rdi
	jb	.L27
.L25:
	movzwl	24(%rbp), %eax
	addq	$1, %rbx
	cmpl	%ebx, %eax
	jle	.L18
.L44:
	movq	16(%rbp), %rcx
.L28:
	leaq	0(,%rbx,8), %rax
	subq	%rbx, %rax
	leaq	(%rcx,%rax,8), %rax
	movq	(%rax), %rdx
	andq	%r14, %rdx
	cmpq	$1, %rdx
	jne	.L25
	movq	16(%rax), %rsi
	addq	0(%rbp), %rsi
	leaq	4095(%rsi), %rdi
	addq	40(%rax), %rsi
	andq	$-4096, %rdi
	andq	$-4096, %rsi
	movq	%rdi, %rax
	cmpq	%rdi, %r12
	cmovnb	%r12, %rax
	cmpq	%r13, %rax
	jnb	.L26
	cmpq	%rsi, %r12
	jnb	.L26
	cmpq	%r12, %rdi
	jb	.L30
	cmpq	%r13, %rdi
	cmovb	%r13, %rdi
	cmpq	%rsi, %rdi
	jnb	.L25
	.p2align 4,,10
	.p2align 3
.L27:
	subq	%rdi, %rsi
	movl	$4, %edx
	call	madvise
.L45:
	movzwl	24(%rbp), %eax
	addq	$1, %rbx
	cmpl	%ebx, %eax
	jg	.L44
	.p2align 4,,10
	.p2align 3
.L18:
	movl	$1, %edx
.L15:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movl	%edx, %eax
	popq	%rbp
	.cfi_def_cfa_offset 32
	popq	%r12
	.cfi_def_cfa_offset 24
	popq	%r13
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L30:
	.cfi_restore_state
	movq	%r12, %rsi
	movl	$4, %edx
	subq	%rdi, %rsi
	call	madvise
	jmp	.L45
	.cfi_endproc
.LFE46:
	.size	drop_cb, .-drop_cb
	.p2align 4
	.type	warm_stacks, @function
warm_stacks:
.LFB41:
	.cfi_startproc
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	movq	%rdi, %rbx
	subq	$144, %rsp
	.cfi_def_cfa_offset 176
	movq	%fs:40, %rax
	movq	%rax, 136(%rsp)
	xorl	%eax, %eax
	movq	%rsp, %rdi
	call	pthread_attr_init
	testl	%eax, %eax
	je	.L64
.L46:
	movq	136(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L65
	addq	$144, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L64:
	.cfi_restore_state
	movq	%rbx, %rsi
	movq	%rsp, %rdi
	call	pthread_attr_setstacksize
	movl	%eax, %ebp
	testl	%eax, %eax
	jne	.L48
	leaq	64(%rsp), %rbx
	movq	%rbx, %r12
	.p2align 4,,10
	.p2align 3
.L50:
	xorl	%ecx, %ecx
	movl	$noop, %edx
	movq	%rsp, %rsi
	movq	%r12, %rdi
	call	pthread_create
	testl	%eax, %eax
	jne	.L49
	addl	$1, %ebp
	addq	$8, %r12
	cmpl	$8, %ebp
	jne	.L50
	movq	%rsp, %rdi
	call	pthread_attr_destroy
.L55:
	movslq	%ebp, %rbp
	leaq	(%rbx,%rbp,8), %rbp
	.p2align 4,,10
	.p2align 3
.L54:
	movq	(%rbx), %rdi
	xorl	%esi, %esi
	addq	$8, %rbx
	call	pthread_join
	cmpq	%rbp, %rbx
	jne	.L54
	jmp	.L46
	.p2align 4,,10
	.p2align 3
.L48:
	movq	%rsp, %rdi
	call	pthread_attr_destroy
	jmp	.L46
	.p2align 4,,10
	.p2align 3
.L49:
	movq	%rsp, %rdi
	call	pthread_attr_destroy
	testl	%ebp, %ebp
	jne	.L55
	jmp	.L46
.L65:
	call	__stack_chk_fail
	.cfi_endproc
.LFE41:
	.size	warm_stacks, .-warm_stacks
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"proof.bin"
	.text
	.p2align 4
	.type	prefault_output, @function
prefault_output:
.LFB43:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset 3, -16
	subq	$4096, %rsp
	.cfi_def_cfa_offset 4112
	orq	$0, (%rsp)
	subq	$288, %rsp
	.cfi_def_cfa_offset 4400
	movq	work_dl(%rip), %rbx
	movq	%fs:40, %rax
	movq	%rax, 4376(%rsp)
	xorl	%eax, %eax
	leaq	-4223(%rbx), %rax
	cmpq	$-4234, %rax
	jbe	.L66
	testq	%rbx, %rbx
	je	.L66
	movl	$4232, %ecx
	movq	%rbx, %rdx
	movl	$work_dir, %esi
	leaq	144(%rsp), %rdi
	call	__memcpy_chk
	movl	$4232, %ecx
	movl	$.LC0, %esi
	leaq	144(%rsp), %rax
	cmpq	%rcx, %rbx
	leaq	(%rax,%rbx), %rdi
	movl	$10, %edx
	cmovnb	%rbx, %rcx
	subq	%rbx, %rcx
	call	__memcpy_chk
	movq	%rsp, %rsi
	leaq	144(%rsp), %rdi
	call	stat
	testl	%eax, %eax
	je	.L66
	movl	$438, %edx
	movl	$524481, %esi
	leaq	144(%rsp), %rdi
	xorl	%eax, %eax
	call	open
	movl	%eax, %ebx
	testl	%eax, %eax
	js	.L66
	xorl	%edx, %edx
	movl	$704512, %ecx
	movl	$1, %esi
	movl	%eax, %edi
	call	fallocate
	testl	%eax, %eax
	jne	.L70
	movq	%rsp, %rsi
	movl	%ebx, %edi
	call	fstat
	testl	%eax, %eax
	jne	.L70
	movq	(%rsp), %rax
	movl	%ebx, pre_fd(%rip)
	movq	%rax, pre_dev(%rip)
	movq	8(%rsp), %rax
	movq	%rax, pre_ino(%rip)
	.p2align 4,,10
	.p2align 3
.L66:
	movq	4376(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L77
	addq	$4384, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L70:
	.cfi_restore_state
	movl	%ebx, %edi
	call	close
	leaq	144(%rsp), %rdi
	call	unlink
	jmp	.L66
.L77:
	call	__stack_chk_fail
	.cfi_endproc
.LFE43:
	.size	prefault_output, .-prefault_output
	.section	.rodata.str1.1
.LC1:
	.string	"/proc/self/cmdline"
.LC2:
	.string	"first"
.LC3:
	.string	"step"
	.text
	.p2align 4
	.type	find_work_dir, @function
find_work_dir:
.LFB42:
	.cfi_startproc
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	subq	$4096, %rsp
	.cfi_def_cfa_offset 4128
	orq	$0, (%rsp)
	subq	$48, %rsp
	.cfi_def_cfa_offset 4176
	movl	$524288, %esi
	movl	$.LC1, %edi
	movq	%fs:40, %rax
	movq	%rax, 4136(%rsp)
	xorl	%eax, %eax
	call	open
	testl	%eax, %eax
	js	.L78
	movl	%eax, %edi
	movl	$4095, %edx
	leaq	32(%rsp), %rsi
	movl	%eax, %ebx
	call	read
	movl	%ebx, %edi
	movq	%rax, %r12
	call	close
	testq	%r12, %r12
	jle	.L78
	movb	$0, 32(%rsp,%r12)
	movl	$1, %ebx
	xorl	%ebp, %ebp
.L80:
	leaq	32(%rsp), %rax
	leaq	(%rax,%rbp), %rdi
	movq	%rdi, -8(%rsp,%rbx,8)
	call	strlen
	movq	%rbx, %rcx
	leaq	1(%rbp,%rax), %rbp
	cmpq	%r12, %rbp
	setl	%dl
	cmpl	$2, %ebx
	setle	%al
	addq	$1, %rbx
	testb	%al, %dl
	jne	.L80
	cmpl	$3, %ecx
	jne	.L78
	movq	8(%rsp), %rbx
	movl	$.LC2, %esi
	movq	%rbx, %rdi
	call	strcmp
	testl	%eax, %eax
	jne	.L90
.L81:
	movq	16(%rsp), %rbp
	movq	%rbp, %rdi
	call	strlen
	movq	%rax, %rbx
	leaq	2(%rax), %rax
	cmpq	$4199, %rax
	ja	.L78
	testq	%rbx, %rbx
	je	.L78
	movq	%rbx, %rdx
	movq	%rbp, %rsi
	movl	$work_dir, %edi
	call	memcpy
	cmpb	$47, work_dir-1(%rbx)
	je	.L82
	movb	$47, work_dir(%rbx)
	addq	$1, %rbx
.L82:
	movq	%rbx, work_dl(%rip)
	.p2align 4,,10
	.p2align 3
.L78:
	movq	4136(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L91
	addq	$4144, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L90:
	.cfi_restore_state
	movl	$.LC3, %esi
	movq	%rbx, %rdi
	call	strcmp
	testl	%eax, %eax
	je	.L81
	jmp	.L78
.L91:
	call	__stack_chk_fail
	.cfi_endproc
.LFE42:
	.size	find_work_dir, .-find_work_dir
	.p2align 4
	.globl	rf_pmemcpy
	.type	rf_pmemcpy, @function
rf_pmemcpy:
.LFB39:
	.cfi_startproc
	endbr64
	jmp	memcpy
	.cfi_endproc
.LFE39:
	.size	rf_pmemcpy, .-rf_pmemcpy
	.p2align 4
	.globl	rf_open64
	.type	rf_open64, @function
rf_open64:
.LFB44:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movl	%esi, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	subq	$232, %rsp
	.cfi_def_cfa_offset 256
	movq	%rdx, 192(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 168(%rsp)
	xorl	%eax, %eax
	andl	$4259904, %esi
	jne	.L109
	xorl	%edx, %edx
.L94:
	movl	pre_fd(%rip), %ebx
	testl	%ebx, %ebx
	js	.L97
	movl	%ebp, %eax
	andl	$707, %eax
	cmpl	$577, %eax
	je	.L110
.L97:
	movl	%ebp, %esi
	xorl	%eax, %eax
	call	open64
	movl	%eax, %ebx
.L93:
	movq	168(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L111
	addq	$232, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	movl	%ebx, %eax
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L109:
	.cfi_restore_state
	leaq	256(%rsp), %rax
	movl	$16, 16(%rsp)
	movl	192(%rsp), %edx
	movq	%rax, 24(%rsp)
	leaq	176(%rsp), %rax
	movq	%rax, 32(%rsp)
	jmp	.L94
	.p2align 4,,10
	.p2align 3
.L110:
	leaq	16(%rsp), %rsi
	movl	%edx, 12(%rsp)
	movq	%rdi, (%rsp)
	call	stat
	movq	(%rsp), %rdi
	movl	12(%rsp), %edx
	testl	%eax, %eax
	jne	.L97
	movq	pre_dev(%rip), %rax
	cmpq	%rax, 16(%rsp)
	jne	.L97
	movq	pre_ino(%rip), %rax
	cmpq	%rax, 24(%rsp)
	jne	.L97
	cmpq	$0, 64(%rsp)
	jne	.L97
	movl	$-1, %ecx
	movl	%ebx, %eax
	lock cmpxchgl	%ecx, pre_fd(%rip)
	jne	.L97
	andl	$524288, %ebp
	jne	.L93
	xorl	%edx, %edx
	movl	$2, %esi
	movl	%ebx, %edi
	xorl	%eax, %eax
	call	fcntl
	jmp	.L93
.L111:
	call	__stack_chk_fail
	.cfi_endproc
.LFE44:
	.size	rf_open64, .-rf_open64
	.section	.rodata.str1.1
.LC4:
	.string	"leaf.bin"
.LC5:
	.string	"prev.bin"
	.text
	.p2align 4
	.globl	rf_trim_inputs
	.type	rf_trim_inputs, @function
rf_trim_inputs:
.LFB48:
	.cfi_startproc
	endbr64
	movl	done.1(%rip), %eax
	testl	%eax, %eax
	je	.L117
	ret
	.p2align 4,,10
	.p2align 3
.L117:
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	movl	$.LC4, %edi
	movl	$1, done.1(%rip)
	call	trim_one
	movl	$.LC5, %edi
	call	trim_one
	xorl	%esi, %esi
	movl	$drop_cb, %edi
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	jmp	dl_iterate_phdr
	.cfi_endproc
.LFE48:
	.size	rf_trim_inputs, .-rf_trim_inputs
	.p2align 4
	.globl	rf_qx_pre_v4
	.type	rf_qx_pre_v4, @function
rf_qx_pre_v4:
.LFB49:
	.cfi_startproc
	endbr64
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	movl	warmed.0(%rip), %eax
	testl	%eax, %eax
	je	.L127
.L119:
	movl	_RNvNtCsjEYoCh6Zz6z_7r3typed7circuit7CIRCUIT_lvm_v4+168(%rip), %eax
	testl	%eax, %eax
	jne	.L118
	movq	_RNvNtCsjEYoCh6Zz6z_7r3typed7circuit7CIRCUIT_lvm_v4+40(%rip), %r8
	movq	_RNvNtCsjEYoCh6Zz6z_7r3typed7circuit7CIRCUIT_lvm_v4+32(%rip), %r9
	testq	%r8, %r8
	je	.L124
	movq	%r8, %rcx
	movq	%r9, %rax
	xorl	%esi, %esi
	xorl	%edi, %edi
	salq	$5, %rcx
	addq	%r9, %rcx
	.p2align 4,,10
	.p2align 3
.L123:
	movl	16(%rax), %edx
	orl	20(%rax), %edx
	jne	.L122
	cmpb	$0, 24(%rax)
	jne	.L122
	xorq	(%rax), %rdi
	xorq	8(%rax), %rsi
.L122:
	addq	$32, %rax
	cmpq	%rax, %rcx
	jne	.L123
.L121:
	movq	%rdi, rf_qx_q0(%rip)
	movq	%rsi, rf_qx_q1(%rip)
	movq	%r8, rf_qx_len(%rip)
	movq	%r9, rf_qx_ptr(%rip)
.L118:
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L127:
	.cfi_restore_state
	movl	$1, warmed.0(%rip)
	movl	$2097152, %edi
	call	warm_stacks
	movl	$65536, %edi
	call	warm_stacks
	call	find_work_dir
	call	prefault_output
	jmp	.L119
	.p2align 4,,10
	.p2align 3
.L124:
	xorl	%esi, %esi
	xorl	%edi, %edi
	jmp	.L121
	.cfi_endproc
.LFE49:
	.size	rf_qx_pre_v4, .-rf_qx_pre_v4
	.local	warmed.0
	.comm	warmed.0,4,4
	.local	done.1
	.comm	done.1,4,4
	.local	pre_ino
	.comm	pre_ino,8,8
	.local	pre_dev
	.comm	pre_dev,8,8
	.data
	.align 4
	.type	pre_fd, @object
	.size	pre_fd, 4
pre_fd:
	.long	-1
	.local	work_dl
	.comm	work_dl,8,8
	.local	work_dir
	.comm	work_dir,4200,32
	.globl	rf_qx_q1
	.bss
	.align 8
	.type	rf_qx_q1, @object
	.size	rf_qx_q1, 8
rf_qx_q1:
	.zero	8
	.globl	rf_qx_q0
	.align 8
	.type	rf_qx_q0, @object
	.size	rf_qx_q0, 8
rf_qx_q0:
	.zero	8
	.globl	rf_qx_len
	.align 8
	.type	rf_qx_len, @object
	.size	rf_qx_len, 8
rf_qx_len:
	.zero	8
	.globl	rf_qx_ptr
	.align 8
	.type	rf_qx_ptr, @object
	.size	rf_qx_ptr, 8
rf_qx_ptr:
	.zero	8
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:
