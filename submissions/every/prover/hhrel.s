	.file	"hhrel_c3.c"
	.text
	.p2align 4
	.type	res_alloc, @function
res_alloc:
.LFB72:
	.cfi_startproc
	cmpq	$0, res_base(%rip)
	je	.L6
	movl	$64, %eax
	cmpq	%rax, %rsi
	cmovb	%rax, %rsi
	movq	res_off(%rip), %rax
	leaq	63(%rsi), %r8
	negq	%rsi
.L7:
	leaq	(%r8,%rax), %rdx
	andq	%rsi, %rdx
	movq	%rdx, %rcx
	addq	%rdi, %rcx
	jc	.L6
	cmpq	$8388608, %rcx
	ja	.L6
	lock cmpxchgq	%rcx, res_off(%rip)
	jne	.L7
	movq	res_base(%rip), %rax
	movq	%rdi, -8(%rax,%rdx)
	addq	%rdx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L6:
	xorl	%eax, %eax
	ret
	.cfi_endproc
.LFE72:
	.size	res_alloc, .-res_alloc
	.p2align 4
	.type	reg_del, @function
reg_del:
.LFB76:
	.cfi_startproc
	jmp	.L12
	.p2align 4,,10
	.p2align 3
.L13:
	rep nop
.L12:
	movl	rel_busy(%rip), %eax
	testl	%eax, %eax
	jne	.L13
	movl	$1, %edx
	jmp	.L14
	.p2align 4,,10
	.p2align 3
.L15:
	rep nop
.L14:
	movl	%edx, %eax
	xchgl	reg_lock(%rip), %eax
	testl	%eax, %eax
	jne	.L15
	movl	nreg(%rip), %ecx
	testl	%ecx, %ecx
	jle	.L16
	movslq	%ecx, %rdx
	xorl	%eax, %eax
	jmp	.L18
	.p2align 4,,10
	.p2align 3
.L17:
	addq	$1, %rax
	cmpq	%rdx, %rax
	je	.L16
.L18:
	cmpq	%rdi, reg_p(,%rax,8)
	jne	.L17
	subl	$1, %ecx
	cltq
	movslq	%ecx, %rdx
	movl	%ecx, nreg(%rip)
	movq	reg_p(,%rdx,8), %rsi
	movq	reg_n(,%rdx,8), %rdx
	movq	%rsi, reg_p(,%rax,8)
	movq	%rdx, reg_n(,%rax,8)
.L16:
	xorl	%eax, %eax
	xchgl	reg_lock(%rip), %eax
	ret
	.cfi_endproc
.LFE76:
	.size	reg_del, .-reg_del
	.p2align 4
	.type	rel_worker, @function
rel_worker:
.LFB84:
	.cfi_startproc
	endbr64
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	jmp	.L22
	.p2align 4,,10
	.p2align 3
.L24:
	cltq
	movl	$4, %edx
	movq	ps_(,%rax,8), %rdi
	movq	pe_(,%rax,8), %rsi
	subq	%rdi, %rsi
	call	madvise
.L22:
	movl	$1, %eax
	lock xaddl	%eax, next_piece(%rip)
	cmpl	%eax, npieces(%rip)
	jg	.L24
	xorl	%eax, %eax
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE84:
	.size	rel_worker, .-rel_worker
	.p2align 4
	.type	rel_master, @function
rel_master:
.LFB85:
	.cfi_startproc
	endbr64
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	movl	$9, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	movl	$1073741824, %ebx
	subq	$80, %rsp
	.cfi_def_cfa_offset 112
	movq	%fs:40, %rax
	movq	%rax, 72(%rsp)
	xorl	%eax, %eax
	movl	$0, nblk(%rip)
	movl	$0, npieces(%rip)
.L26:
	movslq	%eax, %r12
	cmpl	$511, %eax
	jg	.L28
	.p2align 4,,10
	.p2align 3
.L36:
	movq	%rbx, %rdi
	call	malloc
	testq	%rax, %rax
	je	.L28
	cmpq	hh_lo(%rip), %rax
	jb	.L29
	leaq	(%rax,%rbx), %rdx
	cmpq	%rdx, hh_hi(%rip)
	jb	.L29
	leaq	2097215(%rax), %rdi
	movq	%rax, blk(,%r12,8)
	leaq	-16(%rdx), %rax
	leal	1(%r12), %ecx
	andq	$-2097152, %rdi
	andq	$-2097152, %rax
	movl	%ecx, nblk(%rip)
	cmpq	%rax, %rdi
	jnb	.L32
	movslq	npieces(%rip), %rcx
	xorl	%r8d, %r8d
	jmp	.L33
	.p2align 4,,10
	.p2align 3
.L34:
	leaq	134217728(%rdi), %rdx
	movq	%rdi, ps_(,%rcx,8)
	movl	$1, %r8d
	cmpq	%rax, %rdx
	cmova	%rax, %rdx
	movq	%rdx, pe_(,%rcx,8)
	addq	$1, %rcx
	cmpq	%rax, %rdx
	jnb	.L82
	movq	%rdx, %rdi
.L33:
	movl	%ecx, %esi
	cmpl	$1023, %ecx
	jle	.L34
	testb	%r8b, %r8b
	je	.L32
	movl	%ecx, npieces(%rip)
.L32:
	addq	$1, %r12
	cmpl	$511, %r12d
	jle	.L36
.L28:
	shrq	%rbx
	subl	$1, %ebp
	je	.L83
.L76:
	movl	nblk(%rip), %eax
	jmp	.L26
	.p2align 4,,10
	.p2align 3
.L82:
	addl	$1, %esi
	movl	%esi, npieces(%rip)
	jmp	.L32
.L29:
	movq	%rax, %rdi
	shrq	%rbx
	call	free
	subl	$1, %ebp
	jne	.L76
.L83:
	movl	$1, %edx
	jmp	.L38
.L40:
	rep nop
.L38:
	movl	%edx, %eax
	xchgl	reg_lock(%rip), %eax
	testl	%eax, %eax
	jne	.L40
	movslq	nreg(%rip), %rax
	testl	%eax, %eax
	jle	.L42
	movq	hh_lo(%rip), %r11
	movl	npieces(%rip), %edx
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	movq	hh_hi(%rip), %rbx
	leaq	0(,%rax,8), %r10
.L43:
	cmpl	$1023, %edx
	jg	.L81
.L53:
	movq	reg_p(%rdi), %rax
	cmpq	%r11, %rax
	jb	.L79
	movq	reg_n(%rdi), %rsi
	addq	%rax, %rsi
	cmpq	%rsi, %rbx
	jnb	.L47
.L79:
	addq	$8, %rdi
	cmpq	%r10, %rdi
	jne	.L53
.L81:
	testb	%r8b, %r8b
	je	.L42
	movl	%edx, npieces(%rip)
.L42:
	xorl	%eax, %eax
	movl	%eax, %ebx
	xchgl	reg_lock(%rip), %ebx
	xchgl	next_piece(%rip), %eax
	leaq	16(%rsp), %rdi
	call	pthread_attr_init
	movl	$65536, %esi
	leaq	16(%rsp), %rdi
	call	pthread_attr_setstacksize
	xorl	%ecx, %ecx
	movq	%rsp, %rdi
	movl	$rel_worker, %edx
	leaq	16(%rsp), %rsi
	call	pthread_create
	xorl	%edi, %edi
	movl	%eax, %ebx
	call	rel_worker
	testl	%ebx, %ebx
	jne	.L54
	movq	(%rsp), %rdi
	xorl	%esi, %esi
	call	pthread_join
.L54:
	movslq	nblk(%rip), %rax
	movl	$blk, %ebx
	leaq	blk(,%rax,8), %rbp
	testl	%eax, %eax
	jle	.L57
.L56:
	movq	(%rbx), %rdi
	addq	$8, %rbx
	call	free
	cmpq	%rbx, %rbp
	jne	.L56
.L57:
	xorl	%eax, %eax
	xchgl	rel_busy(%rip), %eax
	movq	72(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L84
	addq	$80, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 32
	xorl	%eax, %eax
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
.L47:
	.cfi_restore_state
	leaq	2097151(%rax), %rcx
	andq	$-2097152, %rsi
	andq	$-2097152, %rcx
	cmpq	%rsi, %rcx
	jnb	.L79
	movslq	%edx, %rdx
	jmp	.L49
	.p2align 4,,10
	.p2align 3
.L51:
	leaq	134217728(%rcx), %rax
	movq	%rcx, ps_(,%rdx,8)
	movl	$1, %r8d
	cmpq	%rsi, %rax
	cmova	%rsi, %rax
	movq	%rax, pe_(,%rdx,8)
	addq	$1, %rdx
	cmpq	%rsi, %rax
	jnb	.L85
	movq	%rax, %rcx
.L49:
	movl	%edx, %r9d
	cmpl	$1023, %edx
	jle	.L51
	addq	$8, %rdi
	cmpq	%r10, %rdi
	jne	.L43
	jmp	.L81
	.p2align 4,,10
	.p2align 3
.L85:
	addq	$8, %rdi
	leal	1(%r9), %edx
	cmpq	%r10, %rdi
	jne	.L43
	jmp	.L81
.L84:
	call	__stack_chk_fail
	.cfi_endproc
.LFE85:
	.size	rel_master, .-rel_master
	.p2align 4
	.type	reg_add.part.0, @function
reg_add.part.0:
.LFB88:
	.cfi_startproc
	movl	$1, %edx
	jmp	.L87
	.p2align 4,,10
	.p2align 3
.L88:
	rep nop
.L87:
	movl	%edx, %eax
	xchgl	reg_lock(%rip), %eax
	testl	%eax, %eax
	jne	.L88
	movl	nreg(%rip), %eax
	cmpl	$255, %eax
	jg	.L89
	movslq	%eax, %rdx
	addl	$1, %eax
	movq	%rdi, reg_p(,%rdx,8)
	movq	%rsi, reg_n(,%rdx,8)
	movl	%eax, nreg(%rip)
.L89:
	xorl	%eax, %eax
	xchgl	reg_lock(%rip), %eax
	ret
	.cfi_endproc
.LFE88:
	.size	reg_add.part.0, .-reg_add.part.0
	.section	.text.startup,"ax",@progbits
	.p2align 4
	.type	rf_hugeheap_ctor, @function
rf_hugeheap_ctor:
.LFB74:
	.cfi_startproc
	endbr64
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	xorl	%esi, %esi
	movl	$-4, %edi
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	movl	$3087007744, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	call	mallopt
	movl	$-1, %esi
	movl	$-1, %edi
	call	mallopt
	movl	$-8, %edi
	movl	$1, %esi
	call	mallopt
	movq	%rbp, %rdi
	call	malloc
	testq	%rax, %rax
	je	.L90
	leaq	2097151(%rax), %r12
	addq	%rax, %rbp
	movq	%rax, %rbx
	andq	$-2097152, %r12
	andq	$-2097152, %rbp
	cmpq	%rbp, %r12
	jb	.L110
.L93:
	movl	$3087007744, %edx
	movq	%rbx, %rax
	addq	%rbx, %rdx
.L94:
	movb	$0, (%rax)
	addq	$8192, %rax
	movb	$0, -4096(%rax)
	cmpq	%rdx, %rax
	jne	.L94
	movq	%rbx, %rdi
	movq	%r12, hh_lo(%rip)
	movq	%rbp, hh_hi(%rip)
	call	free
	movl	$8388608, %esi
	movl	$2097152, %edi
	call	memalign
	testq	%rax, %rax
	je	.L95
	movl	$8388608, %edx
	xorl	%esi, %esi
	movq	%rax, %rdi
	call	memset
	movq	%rax, res_base(%rip)
.L95:
	movl	$16777216, %esi
	movl	$2097152, %edi
	call	memalign
	testq	%rax, %rax
	je	.L96
	movl	$16777216, %edx
	xorl	%esi, %esi
	movq	%rax, %rdi
	call	memset
	movq	%rax, zblk(%rip)
.L96:
	movl	$4194304, %esi
	movl	$2097152, %edi
	call	memalign
	testq	%rax, %rax
	je	.L90
	movl	$4194304, %edx
	xorl	%esi, %esi
	movq	%rax, %rdi
	call	memset
	movq	%rax, zblk+8(%rip)
.L90:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
.L110:
	.cfi_restore_state
	movq	%rbp, %rsi
	movl	$14, %edx
	movq	%r12, %rdi
	subq	%r12, %rsi
	call	madvise
	jmp	.L93
	.cfi_endproc
.LFE74:
	.size	rf_hugeheap_ctor, .-rf_hugeheap_ctor
	.section	.init_array,"aw"
	.align 8
	.quad	rf_hugeheap_ctor
	.text
	.p2align 4
	.globl	rf_malloc
	.type	rf_malloc, @function
rf_malloc:
.LFB79:
	.cfi_startproc
	endbr64
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset 3, -16
	movq	%rdi, %rbx
	subq	$16, %rsp
	.cfi_def_cfa_offset 32
	movl	post_sign(%rip), %eax
	testl	%eax, %eax
	jne	.L112
.L116:
	leaq	-1025(%rbx), %rax
	cmpq	$134143, %rax
	ja	.L134
	cmpq	$16384, %rbx
	ja	.L117
	xorl	%eax, %eax
	cmpq	$4096, %rbx
	jbe	.L118
	xorl	%eax, %eax
	cmpq	$8192, %rbx
	seta	%al
	addl	$1, %eax
.L118:
	movslq	%eax, %rdx
	movzbl	%fs:tc_cnt@tpoff(%rdx), %eax
	testb	%al, %al
	je	.L121
	subl	$1, %eax
	movb	%al, %fs:tc_cnt@tpoff(%rdx)
	movzbl	%al, %eax
	leaq	(%rax,%rdx,4), %rax
	movq	%fs:tc_slots@tpoff(,%rax,8), %rax
	testq	%rax, %rax
	jne	.L111
.L121:
	movq	tc_sz(,%rdx,8), %rsi
	addq	$16, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 16
	movl	$64, %edi
	popq	%rbx
	.cfi_def_cfa_offset 8
	jmp	memalign
	.p2align 4,,10
	.p2align 3
.L134:
	.cfi_restore_state
	movq	%rbx, %rdi
	call	malloc
	cmpq	$4194303, %rbx
	ja	.L135
.L111:
	addq	$16, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L117:
	.cfi_restore_state
	cmpq	$65536, %rbx
	jbe	.L136
	movl	$5, %eax
	cmpq	$81920, %rbx
	jbe	.L118
	xorl	%eax, %eax
	cmpq	$106496, %rbx
	seta	%al
	addl	$6, %eax
	jmp	.L118
	.p2align 4,,10
	.p2align 3
.L136:
	xorl	%eax, %eax
	cmpq	$32768, %rbx
	seta	%al
	addl	$3, %eax
	jmp	.L118
	.p2align 4,,10
	.p2align 3
.L112:
	movl	$64, %esi
	call	res_alloc
	testq	%rax, %rax
	jne	.L111
	jmp	.L116
	.p2align 4,,10
	.p2align 3
.L135:
	testq	%rax, %rax
	je	.L111
	movq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%rax, 8(%rsp)
	call	reg_add.part.0
	movq	8(%rsp), %rax
	jmp	.L111
	.cfi_endproc
.LFE79:
	.size	rf_malloc, .-rf_malloc
	.p2align 4
	.globl	rf_calloc
	.type	rf_calloc, @function
rf_calloc:
.LFB80:
	.cfi_startproc
	endbr64
	pushq	%r13
	.cfi_def_cfa_offset 16
	.cfi_offset 13, -16
	movq	%rdi, %rax
	pushq	%r12
	.cfi_def_cfa_offset 24
	.cfi_offset 12, -24
	pushq	%rbp
	.cfi_def_cfa_offset 32
	.cfi_offset 6, -32
	movq	%rsi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 40
	.cfi_offset 3, -40
	movq	%rdi, %rbx
	subq	$8, %rsp
	.cfi_def_cfa_offset 48
	mulq	%rsi
	jo	.L153
	movq	%rax, %r12
	movl	post_sign(%rip), %eax
	testl	%eax, %eax
	jne	.L177
.L145:
	leaq	-1025(%r12), %rax
	cmpq	$134143, %rax
	jbe	.L178
	cmpq	$4194303, %r12
	ja	.L179
.L153:
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movq	%rbp, %rsi
	movq	%rbx, %rdi
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%rbp
	.cfi_def_cfa_offset 24
	popq	%r12
	.cfi_def_cfa_offset 16
	popq	%r13
	.cfi_def_cfa_offset 8
	jmp	calloc
	.p2align 4,,10
	.p2align 3
.L178:
	.cfi_restore_state
	cmpq	$16384, %r12
	jbe	.L180
	cmpq	$65536, %r12
	ja	.L148
	xorl	%eax, %eax
	cmpq	$32768, %r12
	seta	%al
	addl	$3, %eax
.L147:
	cltq
	movzbl	%fs:tc_cnt@tpoff(%rax), %edx
	testb	%dl, %dl
	je	.L152
	subl	$1, %edx
	movb	%dl, %fs:tc_cnt@tpoff(%rax)
	movzbl	%dl, %edx
	leaq	(%rdx,%rax,4), %rdx
	movq	%fs:tc_slots@tpoff(,%rdx,8), %r13
	testq	%r13, %r13
	je	.L152
.L150:
	movq	%r12, %rdx
	xorl	%esi, %esi
	movq	%r13, %rdi
	call	memset
.L137:
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movq	%r13, %rax
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%rbp
	.cfi_def_cfa_offset 24
	popq	%r12
	.cfi_def_cfa_offset 16
	popq	%r13
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L180:
	.cfi_restore_state
	xorl	%eax, %eax
	cmpq	$4096, %r12
	jbe	.L147
	xorl	%eax, %eax
	cmpq	$8192, %r12
	seta	%al
	addl	$1, %eax
	jmp	.L147
	.p2align 4,,10
	.p2align 3
.L152:
	movq	tc_sz(,%rax,8), %rsi
	movl	$64, %edi
	call	memalign
	movq	%rax, %r13
	testq	%rax, %rax
	jne	.L150
	jmp	.L153
	.p2align 4,,10
	.p2align 3
.L177:
	movl	$64, %esi
	movq	%r12, %rdi
	call	res_alloc
	movq	%rax, %r13
	testq	%rax, %rax
	jne	.L137
	jmp	.L145
	.p2align 4,,10
	.p2align 3
.L148:
	movl	$5, %eax
	cmpq	$81920, %r12
	jbe	.L147
	xorl	%eax, %eax
	cmpq	$106496, %r12
	seta	%al
	addl	$6, %eax
	jmp	.L147
	.p2align 4,,10
	.p2align 3
.L179:
	cmpq	$16777216, %r12
	je	.L181
	cmpq	$4194304, %r12
	jne	.L158
	cmpq	$0, zblk+8(%rip)
	je	.L158
	movl	$1, %eax
	xchgl	zused+4(%rip), %eax
	testl	%eax, %eax
	je	.L182
	.p2align 4,,10
	.p2align 3
.L158:
	movq	%rbp, %rsi
	movq	%rbx, %rdi
	call	calloc
	movq	%rax, %r13
	testq	%rax, %rax
	je	.L137
.L156:
	movq	%r12, %rsi
	movq	%r13, %rdi
	call	reg_add.part.0
	jmp	.L137
	.p2align 4,,10
	.p2align 3
.L181:
	cmpq	$0, zblk(%rip)
	je	.L158
	movl	$1, %eax
	xchgl	zused(%rip), %eax
	testl	%eax, %eax
	jne	.L158
	xorl	%eax, %eax
.L157:
	movq	zblk(,%rax,8), %r13
	testq	%r13, %r13
	jne	.L156
	jmp	.L158
.L182:
	movl	$1, %eax
	jmp	.L157
	.cfi_endproc
.LFE80:
	.size	rf_calloc, .-rf_calloc
	.p2align 4
	.globl	rf_posix_memalign
	.type	rf_posix_memalign, @function
rf_posix_memalign:
.LFB81:
	.cfi_startproc
	endbr64
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	movq	%rdi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	movq	%rdx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	movl	post_sign(%rip), %eax
	movq	%rsi, %rbx
	testl	%eax, %eax
	jne	.L209
.L184:
	leaq	-8(%rbx), %rax
	cmpq	$56, %rax
	ja	.L186
	leaq	-1(%rbx), %rax
	testq	%rbx, %rax
	jne	.L186
	leaq	-1025(%rbp), %rax
	cmpq	$134143, %rax
	jbe	.L210
.L186:
	movq	%rbp, %rdx
	movq	%rbx, %rsi
	movq	%r12, %rdi
	call	posix_memalign
	testl	%eax, %eax
	jne	.L183
	movq	(%r12), %rdi
	cmpq	$4194303, %rbp
	jbe	.L185
	testq	%rdi, %rdi
	jne	.L211
.L185:
	xorl	%eax, %eax
.L183:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L210:
	.cfi_restore_state
	cmpq	$16384, %rbp
	ja	.L187
	xorl	%eax, %eax
	cmpq	$4096, %rbp
	jbe	.L188
	xorl	%eax, %eax
	cmpq	$8192, %rbp
	seta	%al
	addl	$1, %eax
.L188:
	cltq
	movzbl	%fs:tc_cnt@tpoff(%rax), %edx
	testb	%dl, %dl
	je	.L192
	subl	$1, %edx
	movb	%dl, %fs:tc_cnt@tpoff(%rax)
	movzbl	%dl, %edx
	leaq	(%rdx,%rax,4), %rdx
	movq	%fs:tc_slots@tpoff(,%rdx,8), %rdx
	testq	%rdx, %rdx
	je	.L192
.L191:
	movq	%rdx, (%r12)
	xorl	%eax, %eax
	jmp	.L183
	.p2align 4,,10
	.p2align 3
.L209:
	movq	%rdx, %rdi
	call	res_alloc
	testq	%rax, %rax
	je	.L184
	movq	%rax, (%r12)
	xorl	%eax, %eax
	jmp	.L183
	.p2align 4,,10
	.p2align 3
.L187:
	cmpq	$65536, %rbp
	jbe	.L212
	movl	$5, %eax
	cmpq	$81920, %rbp
	jbe	.L188
	xorl	%eax, %eax
	cmpq	$106496, %rbp
	seta	%al
	addl	$6, %eax
	jmp	.L188
	.p2align 4,,10
	.p2align 3
.L192:
	movq	tc_sz(,%rax,8), %rsi
	movl	$64, %edi
	call	memalign
	movq	%rax, %rdx
	testq	%rax, %rax
	jne	.L191
	jmp	.L186
	.p2align 4,,10
	.p2align 3
.L211:
	movq	%rbp, %rsi
	call	reg_add.part.0
	xorl	%eax, %eax
	jmp	.L183
	.p2align 4,,10
	.p2align 3
.L212:
	xorl	%eax, %eax
	cmpq	$32768, %rbp
	seta	%al
	addl	$3, %eax
	jmp	.L188
	.cfi_endproc
.LFE81:
	.size	rf_posix_memalign, .-rf_posix_memalign
	.p2align 4
	.globl	rf_free
	.type	rf_free, @function
rf_free:
.LFB82:
	.cfi_startproc
	endbr64
	movl	post_sign(%rip), %eax
	testq	%rdi, %rdi
	je	.L213
	testl	%eax, %eax
	jne	.L213
	movq	-8(%rdi), %rax
	movq	%rax, %rdx
	andq	$-8, %rdx
	cmpq	$4194303, %rdx
	ja	.L231
	leaq	-4096(%rdx), %rcx
	cmpq	$131344, %rcx
	ja	.L216
	movq	%rdi, %rcx
	andl	$2, %eax
	andl	$63, %ecx
	orq	%rcx, %rax
	jne	.L216
	leaq	-16(%rdx), %rax
	cmpq	$33024, %rax
	ja	.L217
	cmpq	$8448, %rax
	jbe	.L232
	subq	$16400, %rdx
	cmpq	$256, %rdx
	jbe	.L223
	movl	$3, %edx
	cmpq	$32767, %rax
	jbe	.L216
	.p2align 4,,10
	.p2align 3
.L219:
	movslq	%edx, %rax
	movzbl	%fs:tc_cnt@tpoff(%rax), %edx
	cmpb	$3, %dl
	ja	.L216
	leal	1(%rdx), %ecx
	movb	%cl, %fs:tc_cnt@tpoff(%rax)
	leaq	(%rdx,%rax,4), %rax
	movq	%rdi, %fs:tc_slots@tpoff(,%rax,8)
	ret
	.p2align 4,,10
	.p2align 3
.L217:
	cmpq	$82176, %rax
	ja	.L220
	subq	$65552, %rdx
	cmpq	$256, %rdx
	jbe	.L225
	movl	$5, %edx
	cmpq	$81919, %rax
	ja	.L219
.L216:
	jmp	free
	.p2align 4,,10
	.p2align 3
.L213:
	ret
	.p2align 4,,10
	.p2align 3
.L231:
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	call	reg_del
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	jmp	free
	.p2align 4,,10
	.p2align 3
.L232:
	subq	$4112, %rdx
	cmpq	$256, %rdx
	jbe	.L221
	cmpq	$8191, %rax
	jbe	.L216
	movl	$1, %edx
	jmp	.L219
	.p2align 4,,10
	.p2align 3
.L220:
	leaq	-106512(%rdx), %rax
	cmpq	$256, %rax
	jbe	.L227
	subq	$135184, %rdx
	cmpq	$256, %rdx
	ja	.L216
	movl	$7, %edx
	jmp	.L219
.L221:
	xorl	%edx, %edx
	jmp	.L219
.L223:
	movl	$2, %edx
	jmp	.L219
.L227:
	movl	$6, %edx
	jmp	.L219
.L225:
	movl	$4, %edx
	jmp	.L219
	.cfi_endproc
.LFE82:
	.size	rf_free, .-rf_free
	.p2align 4
	.globl	rf_realloc
	.type	rf_realloc, @function
rf_realloc:
.LFB83:
	.cfi_startproc
	endbr64
	pushq	%r13
	.cfi_def_cfa_offset 16
	.cfi_offset 13, -16
	pushq	%r12
	.cfi_def_cfa_offset 24
	.cfi_offset 12, -24
	movq	%rsi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 32
	.cfi_offset 6, -32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	.cfi_offset 3, -40
	subq	$8, %rsp
	.cfi_def_cfa_offset 48
	testq	%rdi, %rdi
	je	.L234
	movl	post_sign(%rip), %eax
	movq	%rdi, %rbx
	testl	%eax, %eax
	jne	.L271
	movq	-8(%rdi), %rax
	andq	$-8, %rax
	cmpq	$4194303, %rax
	ja	.L272
.L241:
	movq	%r12, %rsi
	movq	%rbx, %rdi
	call	realloc
	movq	%rax, %rbp
	testq	%rax, %rax
	je	.L269
	cmpq	$4194303, %r12
	ja	.L246
	testq	%rax, %rax
	jne	.L233
.L269:
	testq	%r12, %r12
	je	.L244
	movq	-8(%rbx), %rsi
	andq	$-8, %rsi
	cmpq	$4194303, %rsi
	ja	.L273
.L244:
	xorl	%ebp, %ebp
.L274:
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movq	%rbp, %rax
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%rbp
	.cfi_def_cfa_offset 24
	popq	%r12
	.cfi_def_cfa_offset 16
	popq	%r13
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L271:
	.cfi_restore_state
	movq	res_base(%rip), %rax
	testq	%rax, %rax
	je	.L236
	cmpq	%rax, %rdi
	jb	.L236
	addq	$8388608, %rax
	cmpq	%rax, %rdi
	jnb	.L236
	movq	-8(%rdi), %r13
	movl	$64, %esi
	movq	%r12, %rdi
	call	res_alloc
	movq	%rax, %rbp
	testq	%rax, %rax
	jne	.L239
	call	malloc
	movq	%rax, %rbp
	testq	%rax, %rax
	je	.L244
.L239:
	cmpq	%r13, %r12
	movq	%r13, %rdx
	movq	%rbx, %rsi
	movq	%rbp, %rdi
	cmovbe	%r12, %rdx
	call	memcpy
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movq	%rbp, %rax
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%rbp
	.cfi_def_cfa_offset 24
	popq	%r12
	.cfi_def_cfa_offset 16
	popq	%r13
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L234:
	.cfi_restore_state
	movq	%rsi, %rdi
	call	malloc
	movq	%rax, %rbp
	testq	%rax, %rax
	je	.L233
	cmpq	$4194303, %r12
	jbe	.L233
.L246:
	movq	%r12, %rsi
	movq	%rbp, %rdi
	call	reg_add.part.0
.L233:
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movq	%rbp, %rax
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%rbp
	.cfi_def_cfa_offset 24
	popq	%r12
	.cfi_def_cfa_offset 16
	popq	%r13
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L236:
	.cfi_restore_state
	movq	%rbx, %rdi
	call	malloc_usable_size
	movl	$64, %esi
	movq	%r12, %rdi
	movq	%rax, %r13
	call	res_alloc
	movq	%rax, %rbp
	testq	%rax, %rax
	jne	.L239
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	movq	%r12, %rsi
	movq	%rbx, %rdi
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%rbp
	.cfi_def_cfa_offset 24
	popq	%r12
	.cfi_def_cfa_offset 16
	popq	%r13
	.cfi_def_cfa_offset 8
	jmp	realloc
	.p2align 4,,10
	.p2align 3
.L272:
	.cfi_restore_state
	call	reg_del
	jmp	.L241
	.p2align 4,,10
	.p2align 3
.L273:
	subq	$16, %rsi
	movq	%rbx, %rdi
	xorl	%ebp, %ebp
	call	reg_add.part.0
	jmp	.L274
	.cfi_endproc
.LFE83:
	.size	rf_realloc, .-rf_realloc
	.p2align 4
	.globl	send
	.type	send, @function
send:
.LFB86:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	subq	$88, %rsp
	.cfi_def_cfa_offset 112
	movq	%fs:40, %rax
	movq	%rax, 72(%rsp)
	xorl	%eax, %eax
	cmpq	$15, %rdx
	jbe	.L276
	cmpb	$2, (%rsi)
	je	.L290
.L276:
	movq	72(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L288
	addq	$88, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	jmp	__libc_send
	.p2align 4,,10
	.p2align 3
.L290:
	.cfi_restore_state
	cmpb	$0, 1(%rsi)
	jne	.L276
	cmpb	$0, 2(%rsi)
	jne	.L276
	cmpb	$0, 3(%rsi)
	jne	.L276
	cmpq	$0, hh_hi(%rip)
	je	.L276
	movl	4(%rsi), %eax
	testl	%eax, %eax
	je	.L276
	movq	8(%rsi), %rax
	addq	$16, %rax
	cmpq	%rdx, %rax
	jne	.L276
	movl	$1, %ebx
	movl	%ebx, %edx
	xchgl	post_sign(%rip), %edx
	movq	%rax, %rdx
	call	__libc_send
	movq	%rax, %rbp
	xorl	%eax, %eax
	lock cmpxchgl	%ebx, rel_busy(%rip)
	jne	.L277
	leaq	16(%rsp), %rdi
	call	pthread_attr_init
	movl	$65536, %esi
	leaq	16(%rsp), %rdi
	call	pthread_attr_setstacksize
	movl	$1, %esi
	leaq	16(%rsp), %rdi
	call	pthread_attr_setdetachstate
	xorl	%ecx, %ecx
	movl	$rel_master, %edx
	leaq	16(%rsp), %rsi
	leaq	8(%rsp), %rdi
	call	pthread_create
	testl	%eax, %eax
	jne	.L291
.L277:
	call	rf_trim_inputs
	movq	72(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L288
	addq	$88, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	movq	%rbp, %rax
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
.L288:
	.cfi_restore_state
	call	__stack_chk_fail
.L291:
	xorl	%eax, %eax
	xchgl	rel_busy(%rip), %eax
	jmp	.L277
	.cfi_endproc
.LFE86:
	.size	send, .-send
	.local	pe_
	.comm	pe_,8192,32
	.local	ps_
	.comm	ps_,8192,32
	.local	nreg
	.comm	nreg,4,4
	.local	reg_n
	.comm	reg_n,2048,32
	.local	reg_p
	.comm	reg_p,2048,32
	.local	reg_lock
	.comm	reg_lock,4,4
	.local	res_off
	.comm	res_off,8,8
	.local	res_base
	.comm	res_base,8,8
	.local	post_sign
	.comm	post_sign,4,4
	.section	.tbss,"awT",@nobits
	.align 8
	.type	tc_cnt, @object
	.size	tc_cnt, 8
tc_cnt:
	.zero	8
	.align 8
	.type	tc_slots, @object
	.size	tc_slots, 256
tc_slots:
	.zero	256
	.section	.rodata
	.align 32
	.type	tc_sz, @object
	.size	tc_sz, 64
tc_sz:
	.quad	4096
	.quad	8192
	.quad	16384
	.quad	32768
	.quad	65536
	.quad	81920
	.quad	106496
	.quad	135168
	.local	npieces
	.comm	npieces,4,4
	.local	next_piece
	.comm	next_piece,4,4
	.local	nblk
	.comm	nblk,4,4
	.local	blk
	.comm	blk,4096,32
	.local	rel_busy
	.comm	rel_busy,4,4
	.local	hh_hi
	.comm	hh_hi,8,8
	.local	hh_lo
	.comm	hh_lo,8,8
	.local	zused
	.comm	zused,8,8
	.local	zblk
	.comm	zblk,16,16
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
