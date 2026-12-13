	.file	"clean_thp_tc.c"
	.text
	.p2align 4
	.type	tc_init_key, @function
tc_init_key:
	movl	$tc_destructor, %esi
	movl	$tc_key, %edi
	jmp	pthread_key_create
	.size	tc_init_key, .-tc_init_key
	.p2align 4
	.type	tc_destructor, @function
tc_destructor:
	testq	%rdi, %rdi
	je	.L3
	pushq	%r14
	leaq	8(%rdi), %r14
	pushq	%r13
	movq	%rdi, %r13
	pushq	%r12
	pushq	%rbp
	movq	%rdi, %rbp
	pushq	%rbx
	.p2align 4,,10
	.p2align 3
.L5:
	movl	%ebp, %r12d
	xorl	%ebx, %ebx
	subl	%r13d, %r12d
	movslq	%r12d, %r12
	salq	$3, %r12
	cmpb	$0, 512(%rbp)
	je	.L8
	.p2align 4,,10
	.p2align 3
.L6:
	movzbl	%bl, %eax
	addl	$1, %ebx
	addq	%r12, %rax
	movq	0(%r13,%rax,8), %rdi
	call	free
	cmpb	512(%rbp), %bl
	jb	.L6
.L8:
	addq	$1, %rbp
	cmpq	%rbp, %r14
	jne	.L5
	popq	%rbx
	movq	%r13, %rdi
	popq	%rbp
	popq	%r12
	popq	%r13
	popq	%r14
	jmp	free
.L3:
	ret
	.size	tc_destructor, .-tc_destructor
	.p2align 4
	.type	rf_malloc.part.0, @function
rf_malloc.part.0:
	pushq	%rbp
	pushq	%rbx
	subq	$8, %rsp
	cmpq	$16384, %rdi
	ja	.L16
	xorl	%ebx, %ebx
	cmpq	$4096, %rdi
	jbe	.L17
	xorl	%ebx, %ebx
	cmpq	$8192, %rdi
	seta	%bl
	addl	$1, %ebx
.L17:
	movq	%fs:tc_tls@tpoff, %rbp
	testq	%rbp, %rbp
	je	.L36
.L19:
	movslq	%ebx, %rbx
	movzbl	512(%rbp,%rbx), %eax
	testb	%al, %al
	je	.L20
	subl	$1, %eax
	movb	%al, 512(%rbp,%rbx)
	movzbl	%al, %eax
	leaq	(%rax,%rbx,8), %rax
	movq	0(%rbp,%rax,8), %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	ret
.L37:
	movslq	%ebx, %rbx
.L20:
	movq	tc_sz(,%rbx,8), %rsi
	addq	$8, %rsp
	movl	$64, %edi
	popq	%rbx
	popq	%rbp
	jmp	memalign
	.p2align 4,,10
	.p2align 3
.L16:
	cmpq	$65536, %rdi
	ja	.L18
	movq	%fs:tc_tls@tpoff, %rbp
	xorl	%ebx, %ebx
	cmpq	$32768, %rdi
	seta	%bl
	addl	$3, %ebx
	testq	%rbp, %rbp
	jne	.L19
.L36:
	movl	$tc_init_key, %esi
	movl	$tc_once, %edi
	call	pthread_once
	movl	$520, %esi
	movl	$1, %edi
	call	calloc
	movq	%rax, %rbp
	testq	%rax, %rax
	je	.L37
	movq	%rax, %fs:tc_tls@tpoff
	movl	tc_key(%rip), %edi
	movq	%rax, %rsi
	call	pthread_setspecific
	jmp	.L19
	.p2align 4,,10
	.p2align 3
.L18:
	movl	$5, %ebx
	cmpq	$81920, %rdi
	jbe	.L17
	xorl	%ebx, %ebx
	cmpq	$106496, %rdi
	seta	%bl
	addl	$6, %ebx
	jmp	.L17
	.size	rf_malloc.part.0, .-rf_malloc.part.0
	.section	.text.startup,"ax",@progbits
	.p2align 4
	.type	rf_hugeheap_ctor, @function
rf_hugeheap_ctor:
	pushq	%rbp
	xorl	%esi, %esi
	movl	$-4, %edi
	movl	$2147483648, %ebp
	pushq	%rbx
	subq	$8, %rsp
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
	je	.L38
	leaq	2097151(%rax), %rdi
	addq	%rax, %rbp
	movq	%rax, %rbx
	andq	$-2097152, %rdi
	andq	$-2097152, %rbp
	cmpq	%rbp, %rdi
	jb	.L44
.L40:
	movl	$2147483648, %edx
	movq	%rbx, %rax
	addq	%rbx, %rdx
	.p2align 4,,10
	.p2align 3
.L41:
	movb	$0, (%rax)
	addq	$4096, %rax
	cmpq	%rdx, %rax
	jne	.L41
	addq	$8, %rsp
	movq	%rbx, %rdi
	popq	%rbx
	popq	%rbp
	jmp	free
.L44:
	movq	%rbp, %rsi
	movl	$14, %edx
	subq	%rdi, %rsi
	call	madvise
	jmp	.L40
.L38:
	popq	%rax
	popq	%rbx
	popq	%rbp
	ret
	.size	rf_hugeheap_ctor, .-rf_hugeheap_ctor
	.section	.init_array,"aw"
	.align 8
	.quad	rf_hugeheap_ctor
	.text
	.p2align 4
	.globl	rf_malloc
	.type	rf_malloc, @function
rf_malloc:
	leaq	-1025(%rdi), %rax
	cmpq	$134143, %rax
	ja	.L46
	jmp	rf_malloc.part.0
	.p2align 4,,10
	.p2align 3
.L46:
	jmp	malloc
	.size	rf_malloc, .-rf_malloc
	.p2align 4
	.globl	rf_free
	.type	rf_free, @function
rf_free:
	testq	%rdi, %rdi
	je	.L70
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	movq	%rdi, %rbx
	call	malloc_usable_size
	leaq	-4096(%rax), %rdx
	cmpq	$131328, %rdx
	ja	.L49
	cmpq	$33024, %rax
	ja	.L50
	cmpq	$8448, %rax
	ja	.L51
	cmpq	$256, %rdx
	jbe	.L56
	cmpq	$8191, %rax
	jbe	.L49
	movl	$1, %ebp
	jmp	.L52
	.p2align 4,,10
	.p2align 3
.L50:
	cmpq	$82176, %rax
	ja	.L54
	leaq	-65536(%rax), %rdx
	cmpq	$256, %rdx
	jbe	.L60
	movl	$5, %ebp
	cmpq	$81919, %rax
	ja	.L52
.L49:
	movq	%rbx, %rdi
	popq	%rbx
	popq	%rbp
	popq	%r12
	jmp	free
	.p2align 4,,10
	.p2align 3
.L54:
	leaq	-106496(%rax), %rdx
	cmpq	$256, %rdx
	jbe	.L62
	subq	$135168, %rax
	cmpq	$256, %rax
	ja	.L49
	movl	$7, %ebp
	.p2align 4,,10
	.p2align 3
.L52:
	movq	%fs:tc_tls@tpoff, %r12
	testq	%r12, %r12
	je	.L73
.L55:
	movzbl	512(%r12,%rbp), %eax
	cmpb	$7, %al
	ja	.L49
	leal	1(%rax), %edx
	leaq	(%rax,%rbp,8), %rax
	movb	%dl, 512(%r12,%rbp)
	movq	%rbx, (%r12,%rax,8)
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
	.p2align 4,,10
	.p2align 3
.L51:
	cmpq	$16640, %rax
	ja	.L53
	movl	$2, %ebp
	cmpq	$16383, %rax
	ja	.L52
	jmp	.L49
	.p2align 4,,10
	.p2align 3
.L70:
	ret
	.p2align 4,,10
	.p2align 3
.L53:
	movl	$3, %ebp
	cmpq	$32767, %rax
	ja	.L52
	jmp	.L49
	.p2align 4,,10
	.p2align 3
.L56:
	xorl	%ebp, %ebp
	jmp	.L52
	.p2align 4,,10
	.p2align 3
.L73:
	movl	$tc_init_key, %esi
	movl	$tc_once, %edi
	call	pthread_once
	movl	$520, %esi
	movl	$1, %edi
	call	calloc
	movq	%rax, %r12
	testq	%rax, %rax
	je	.L49
	movq	%rax, %fs:tc_tls@tpoff
	movl	tc_key(%rip), %edi
	movq	%rax, %rsi
	call	pthread_setspecific
	jmp	.L55
	.p2align 4,,10
	.p2align 3
.L60:
	movl	$4, %ebp
	jmp	.L52
	.p2align 4,,10
	.p2align 3
.L62:
	movl	$6, %ebp
	jmp	.L52
	.size	rf_free, .-rf_free
	.p2align 4
	.globl	rf_calloc
	.type	rf_calloc, @function
rf_calloc:
	movq	%rdi, %rax
	pushq	%rbx
	mulq	%rsi
	jo	.L76
	movq	%rax, %rbx
	leaq	-1025(%rax), %rax
	cmpq	$134143, %rax
	jbe	.L86
	popq	%rbx
	jmp	calloc
	.p2align 4,,10
	.p2align 3
.L86:
	movq	%rbx, %rdi
	call	rf_malloc.part.0
	testq	%rax, %rax
	je	.L80
	movq	%rbx, %rdx
	xorl	%esi, %esi
	movq	%rax, %rdi
	call	memset
	popq	%rbx
	movq	%rax, %rcx
	movq	%rcx, %rax
	ret
.L76:
	call	__errno_location
	movl	$12, (%rax)
.L80:
	xorl	%ecx, %ecx
	popq	%rbx
	movq	%rcx, %rax
	ret
	.size	rf_calloc, .-rf_calloc
	.p2align 4
	.globl	rf_realloc
	.type	rf_realloc, @function
rf_realloc:
	jmp	realloc
	.size	rf_realloc, .-rf_realloc
	.p2align 4
	.globl	rf_posix_memalign
	.type	rf_posix_memalign, @function
rf_posix_memalign:
	leaq	-1025(%rdx), %rax
	pushq	%rbx
	movq	%rdi, %rbx
	cmpq	$134143, %rax
	ja	.L89
	cmpq	$64, %rsi
	jbe	.L100
.L89:
	movq	%rbx, %rdi
	call	posix_memalign
	testl	%eax, %eax
	jne	.L88
	xorl	%eax, %eax
.L88:
	popq	%rbx
	ret
	.p2align 4,,10
	.p2align 3
.L100:
	movq	%rdx, %rdi
	call	rf_malloc.part.0
	testq	%rax, %rax
	je	.L92
	movq	%rax, (%rbx)
	xorl	%eax, %eax
	jmp	.L88
	.p2align 4,,10
	.p2align 3
.L92:
	movl	$12, %eax
	popq	%rbx
	ret
	.size	rf_posix_memalign, .-rf_posix_memalign
	.local	tc_once
	.comm	tc_once,4,4
	.local	tc_key
	.comm	tc_key,4,4
	.section	.tbss,"awT",@nobits
	.align 8
	.type	tc_tls, @object
	.size	tc_tls, 8
tc_tls:
	.zero	8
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
	.ident	"GCC: (Debian 12.2.0-14+deb12u1) 12.2.0"
	.section	.note.GNU-stack,"",@progbits
