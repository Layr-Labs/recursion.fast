# Deferred tree's last trace. SysV, x86-64 AVX-512F.
# rdi reads 64 x 25 post-theta vectors. rsi streams 25 x 64 pre-chi vectors.
# Each vector has 512 bits and is 64-byte aligned. No pointer alias.
# The tree already owns its Keccak outputs. No state follows this trace.
# Each group walks five output lanes. Start a new interval when rho wraps.
# eax advances the output by 64 bytes and r8d the source by 25 vectors.
# The caller fences every worker's streaming writes before joining.
	.text
	.p2align 6
	.globl rf_t24_finish
	.hidden rf_t24_finish
	.type rf_t24_finish,@function
rf_t24_finish:
	.cfi_startproc
	xorl	%eax, %eax
	xorl	%r8d, %r8d
.Lfinish0_z0:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 0(%rsi,%rax)
	vmovntdq	%zmm1, 4096(%rsi,%rax)
	vmovntdq	%zmm2, 8192(%rsi,%rax)
	vmovntdq	%zmm3, 12288(%rsi,%rax)
	vmovntdq	%zmm4, 16384(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$896, %eax
	jb	.Lfinish0_z0
.Lfinish0_z14:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 0(%rsi,%rax)
	vmovntdq	%zmm1, 4096(%rsi,%rax)
	vmovntdq	%zmm2, 8192(%rsi,%rax)
	vmovntdq	%zmm3, 12288(%rsi,%rax)
	vmovntdq	%zmm4, 16384(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1344, %eax
	jb	.Lfinish0_z14
.Lfinish0_z21:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 0(%rsi,%rax)
	vmovntdq	%zmm1, 4096(%rsi,%rax)
	vmovntdq	%zmm2, 8192(%rsi,%rax)
	vmovntdq	%zmm3, 12288(%rsi,%rax)
	vmovntdq	%zmm4, 16384(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2752, %eax
	jb	.Lfinish0_z21
.Lfinish0_z43:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 0(%rsi,%rax)
	vmovntdq	%zmm1, 4096(%rsi,%rax)
	vmovntdq	%zmm2, 8192(%rsi,%rax)
	vmovntdq	%zmm3, 12288(%rsi,%rax)
	vmovntdq	%zmm4, 16384(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
.Lfinish0_z44:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 0(%rsi,%rax)
	vmovntdq	%zmm1, 4096(%rsi,%rax)
	vmovntdq	%zmm2, 8192(%rsi,%rax)
	vmovntdq	%zmm3, 12288(%rsi,%rax)
	vmovntdq	%zmm4, 16384(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$4096, %eax
	jb	.Lfinish0_z44
	xorl	%eax, %eax
	xorl	%r8d, %r8d
.Lfinish5_z0:
	vmovdqa64	57792(%rdi,%r8), %zmm0
	vmovdqa64	70976(%rdi,%r8), %zmm1
	vmovdqa64	98240(%rdi,%r8), %zmm2
	vmovdqa64	31424(%rdi,%r8), %zmm3
	vmovdqa64	6208(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 20480(%rsi,%rax)
	vmovntdq	%zmm1, 24576(%rsi,%rax)
	vmovntdq	%zmm2, 28672(%rsi,%rax)
	vmovntdq	%zmm3, 32768(%rsi,%rax)
	vmovntdq	%zmm4, 36864(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$192, %eax
	jb	.Lfinish5_z0
.Lfinish5_z3:
	vmovdqa64	57792(%rdi,%r8), %zmm0
	vmovdqa64	70976(%rdi,%r8), %zmm1
	vmovdqa64	-4160(%rdi,%r8), %zmm2
	vmovdqa64	31424(%rdi,%r8), %zmm3
	vmovdqa64	6208(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 20480(%rsi,%rax)
	vmovntdq	%zmm1, 24576(%rsi,%rax)
	vmovntdq	%zmm2, 28672(%rsi,%rax)
	vmovntdq	%zmm3, 32768(%rsi,%rax)
	vmovntdq	%zmm4, 36864(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1280, %eax
	jb	.Lfinish5_z3
.Lfinish5_z20:
	vmovdqa64	57792(%rdi,%r8), %zmm0
	vmovdqa64	-31424(%rdi,%r8), %zmm1
	vmovdqa64	-4160(%rdi,%r8), %zmm2
	vmovdqa64	31424(%rdi,%r8), %zmm3
	vmovdqa64	6208(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 20480(%rsi,%rax)
	vmovntdq	%zmm1, 24576(%rsi,%rax)
	vmovntdq	%zmm2, 28672(%rsi,%rax)
	vmovntdq	%zmm3, 32768(%rsi,%rax)
	vmovntdq	%zmm4, 36864(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1792, %eax
	jb	.Lfinish5_z20
.Lfinish5_z28:
	vmovdqa64	-44608(%rdi,%r8), %zmm0
	vmovdqa64	-31424(%rdi,%r8), %zmm1
	vmovdqa64	-4160(%rdi,%r8), %zmm2
	vmovdqa64	31424(%rdi,%r8), %zmm3
	vmovdqa64	6208(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 20480(%rsi,%rax)
	vmovntdq	%zmm1, 24576(%rsi,%rax)
	vmovntdq	%zmm2, 28672(%rsi,%rax)
	vmovntdq	%zmm3, 32768(%rsi,%rax)
	vmovntdq	%zmm4, 36864(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2880, %eax
	jb	.Lfinish5_z28
.Lfinish5_z45:
	vmovdqa64	-44608(%rdi,%r8), %zmm0
	vmovdqa64	-31424(%rdi,%r8), %zmm1
	vmovdqa64	-4160(%rdi,%r8), %zmm2
	vmovdqa64	-70976(%rdi,%r8), %zmm3
	vmovdqa64	6208(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 20480(%rsi,%rax)
	vmovntdq	%zmm1, 24576(%rsi,%rax)
	vmovntdq	%zmm2, 28672(%rsi,%rax)
	vmovntdq	%zmm3, 32768(%rsi,%rax)
	vmovntdq	%zmm4, 36864(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$3904, %eax
	jb	.Lfinish5_z45
.Lfinish5_z61:
	vmovdqa64	-44608(%rdi,%r8), %zmm0
	vmovdqa64	-31424(%rdi,%r8), %zmm1
	vmovdqa64	-4160(%rdi,%r8), %zmm2
	vmovdqa64	-70976(%rdi,%r8), %zmm3
	vmovdqa64	-96192(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 20480(%rsi,%rax)
	vmovntdq	%zmm1, 24576(%rsi,%rax)
	vmovntdq	%zmm2, 28672(%rsi,%rax)
	vmovntdq	%zmm3, 32768(%rsi,%rax)
	vmovntdq	%zmm4, 36864(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$4096, %eax
	jb	.Lfinish5_z61
	xorl	%eax, %eax
	xorl	%r8d, %r8d
.Lfinish10_z0:
	vmovdqa64	100864(%rdi,%r8), %zmm0
	vmovdqa64	93248(%rdi,%r8), %zmm1
	vmovdqa64	63232(%rdi,%r8), %zmm2
	vmovdqa64	90816(%rdi,%r8), %zmm3
	vmovdqa64	74880(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 40960(%rsi,%rax)
	vmovntdq	%zmm1, 45056(%rsi,%rax)
	vmovntdq	%zmm2, 49152(%rsi,%rax)
	vmovntdq	%zmm3, 53248(%rsi,%rax)
	vmovntdq	%zmm4, 57344(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
.Lfinish10_z1:
	vmovdqa64	-1536(%rdi,%r8), %zmm0
	vmovdqa64	93248(%rdi,%r8), %zmm1
	vmovdqa64	63232(%rdi,%r8), %zmm2
	vmovdqa64	90816(%rdi,%r8), %zmm3
	vmovdqa64	74880(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 40960(%rsi,%rax)
	vmovntdq	%zmm1, 45056(%rsi,%rax)
	vmovntdq	%zmm2, 49152(%rsi,%rax)
	vmovntdq	%zmm3, 53248(%rsi,%rax)
	vmovntdq	%zmm4, 57344(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$384, %eax
	jb	.Lfinish10_z1
.Lfinish10_z6:
	vmovdqa64	-1536(%rdi,%r8), %zmm0
	vmovdqa64	-9152(%rdi,%r8), %zmm1
	vmovdqa64	63232(%rdi,%r8), %zmm2
	vmovdqa64	90816(%rdi,%r8), %zmm3
	vmovdqa64	74880(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 40960(%rsi,%rax)
	vmovntdq	%zmm1, 45056(%rsi,%rax)
	vmovntdq	%zmm2, 49152(%rsi,%rax)
	vmovntdq	%zmm3, 53248(%rsi,%rax)
	vmovntdq	%zmm4, 57344(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$512, %eax
	jb	.Lfinish10_z6
.Lfinish10_z8:
	vmovdqa64	-1536(%rdi,%r8), %zmm0
	vmovdqa64	-9152(%rdi,%r8), %zmm1
	vmovdqa64	63232(%rdi,%r8), %zmm2
	vmovdqa64	-11584(%rdi,%r8), %zmm3
	vmovdqa64	74880(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 40960(%rsi,%rax)
	vmovntdq	%zmm1, 45056(%rsi,%rax)
	vmovntdq	%zmm2, 49152(%rsi,%rax)
	vmovntdq	%zmm3, 53248(%rsi,%rax)
	vmovntdq	%zmm4, 57344(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1152, %eax
	jb	.Lfinish10_z8
.Lfinish10_z18:
	vmovdqa64	-1536(%rdi,%r8), %zmm0
	vmovdqa64	-9152(%rdi,%r8), %zmm1
	vmovdqa64	63232(%rdi,%r8), %zmm2
	vmovdqa64	-11584(%rdi,%r8), %zmm3
	vmovdqa64	-27520(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 40960(%rsi,%rax)
	vmovntdq	%zmm1, 45056(%rsi,%rax)
	vmovntdq	%zmm2, 49152(%rsi,%rax)
	vmovntdq	%zmm3, 53248(%rsi,%rax)
	vmovntdq	%zmm4, 57344(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1600, %eax
	jb	.Lfinish10_z18
.Lfinish10_z25:
	vmovdqa64	-1536(%rdi,%r8), %zmm0
	vmovdqa64	-9152(%rdi,%r8), %zmm1
	vmovdqa64	-39168(%rdi,%r8), %zmm2
	vmovdqa64	-11584(%rdi,%r8), %zmm3
	vmovdqa64	-27520(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 40960(%rsi,%rax)
	vmovntdq	%zmm1, 45056(%rsi,%rax)
	vmovntdq	%zmm2, 49152(%rsi,%rax)
	vmovntdq	%zmm3, 53248(%rsi,%rax)
	vmovntdq	%zmm4, 57344(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$4096, %eax
	jb	.Lfinish10_z25
	xorl	%eax, %eax
	xorl	%r8d, %r8d
.Lfinish15_z0:
	vmovdqa64	59456(%rdi,%r8), %zmm0
	vmovdqa64	45120(%rdi,%r8), %zmm1
	vmovdqa64	87104(%rdi,%r8), %zmm2
	vmovdqa64	79488(%rdi,%r8), %zmm3
	vmovdqa64	14272(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 61440(%rsi,%rax)
	vmovntdq	%zmm1, 65536(%rsi,%rax)
	vmovntdq	%zmm2, 69632(%rsi,%rax)
	vmovntdq	%zmm3, 73728(%rsi,%rax)
	vmovntdq	%zmm4, 77824(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$640, %eax
	jb	.Lfinish15_z0
.Lfinish15_z10:
	vmovdqa64	59456(%rdi,%r8), %zmm0
	vmovdqa64	45120(%rdi,%r8), %zmm1
	vmovdqa64	-15296(%rdi,%r8), %zmm2
	vmovdqa64	79488(%rdi,%r8), %zmm3
	vmovdqa64	14272(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 61440(%rsi,%rax)
	vmovntdq	%zmm1, 65536(%rsi,%rax)
	vmovntdq	%zmm2, 69632(%rsi,%rax)
	vmovntdq	%zmm3, 73728(%rsi,%rax)
	vmovntdq	%zmm4, 77824(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$960, %eax
	jb	.Lfinish15_z10
.Lfinish15_z15:
	vmovdqa64	59456(%rdi,%r8), %zmm0
	vmovdqa64	45120(%rdi,%r8), %zmm1
	vmovdqa64	-15296(%rdi,%r8), %zmm2
	vmovdqa64	-22912(%rdi,%r8), %zmm3
	vmovdqa64	14272(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 61440(%rsi,%rax)
	vmovntdq	%zmm1, 65536(%rsi,%rax)
	vmovntdq	%zmm2, 69632(%rsi,%rax)
	vmovntdq	%zmm3, 73728(%rsi,%rax)
	vmovntdq	%zmm4, 77824(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1728, %eax
	jb	.Lfinish15_z15
.Lfinish15_z27:
	vmovdqa64	-42944(%rdi,%r8), %zmm0
	vmovdqa64	45120(%rdi,%r8), %zmm1
	vmovdqa64	-15296(%rdi,%r8), %zmm2
	vmovdqa64	-22912(%rdi,%r8), %zmm3
	vmovdqa64	14272(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 61440(%rsi,%rax)
	vmovntdq	%zmm1, 65536(%rsi,%rax)
	vmovntdq	%zmm2, 69632(%rsi,%rax)
	vmovntdq	%zmm3, 73728(%rsi,%rax)
	vmovntdq	%zmm4, 77824(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2304, %eax
	jb	.Lfinish15_z27
.Lfinish15_z36:
	vmovdqa64	-42944(%rdi,%r8), %zmm0
	vmovdqa64	-57280(%rdi,%r8), %zmm1
	vmovdqa64	-15296(%rdi,%r8), %zmm2
	vmovdqa64	-22912(%rdi,%r8), %zmm3
	vmovdqa64	14272(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 61440(%rsi,%rax)
	vmovntdq	%zmm1, 65536(%rsi,%rax)
	vmovntdq	%zmm2, 69632(%rsi,%rax)
	vmovntdq	%zmm3, 73728(%rsi,%rax)
	vmovntdq	%zmm4, 77824(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$3584, %eax
	jb	.Lfinish15_z36
.Lfinish15_z56:
	vmovdqa64	-42944(%rdi,%r8), %zmm0
	vmovdqa64	-57280(%rdi,%r8), %zmm1
	vmovdqa64	-15296(%rdi,%r8), %zmm2
	vmovdqa64	-22912(%rdi,%r8), %zmm3
	vmovdqa64	-88128(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 61440(%rsi,%rax)
	vmovntdq	%zmm1, 65536(%rsi,%rax)
	vmovntdq	%zmm2, 69632(%rsi,%rax)
	vmovntdq	%zmm3, 73728(%rsi,%rax)
	vmovntdq	%zmm4, 77824(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$4096, %eax
	jb	.Lfinish15_z56
	xorl	%eax, %eax
	xorl	%r8d, %r8d
.Lfinish20_z0:
	vmovdqa64	3328(%rdi,%r8), %zmm0
	vmovdqa64	14912(%rdi,%r8), %zmm1
	vmovdqa64	40896(%rdi,%r8), %zmm2
	vmovdqa64	37760(%rdi,%r8), %zmm3
	vmovdqa64	100544(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 81920(%rsi,%rax)
	vmovntdq	%zmm1, 86016(%rsi,%rax)
	vmovntdq	%zmm2, 90112(%rsi,%rax)
	vmovntdq	%zmm3, 94208(%rsi,%rax)
	vmovntdq	%zmm4, 98304(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$128, %eax
	jb	.Lfinish20_z0
.Lfinish20_z2:
	vmovdqa64	3328(%rdi,%r8), %zmm0
	vmovdqa64	14912(%rdi,%r8), %zmm1
	vmovdqa64	40896(%rdi,%r8), %zmm2
	vmovdqa64	37760(%rdi,%r8), %zmm3
	vmovdqa64	-1856(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 81920(%rsi,%rax)
	vmovntdq	%zmm1, 86016(%rsi,%rax)
	vmovntdq	%zmm2, 90112(%rsi,%rax)
	vmovntdq	%zmm3, 94208(%rsi,%rax)
	vmovntdq	%zmm4, 98304(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2496, %eax
	jb	.Lfinish20_z2
.Lfinish20_z39:
	vmovdqa64	3328(%rdi,%r8), %zmm0
	vmovdqa64	14912(%rdi,%r8), %zmm1
	vmovdqa64	-61504(%rdi,%r8), %zmm2
	vmovdqa64	37760(%rdi,%r8), %zmm3
	vmovdqa64	-1856(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 81920(%rsi,%rax)
	vmovntdq	%zmm1, 86016(%rsi,%rax)
	vmovntdq	%zmm2, 90112(%rsi,%rax)
	vmovntdq	%zmm3, 94208(%rsi,%rax)
	vmovntdq	%zmm4, 98304(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2624, %eax
	jb	.Lfinish20_z39
.Lfinish20_z41:
	vmovdqa64	3328(%rdi,%r8), %zmm0
	vmovdqa64	14912(%rdi,%r8), %zmm1
	vmovdqa64	-61504(%rdi,%r8), %zmm2
	vmovdqa64	-64640(%rdi,%r8), %zmm3
	vmovdqa64	-1856(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 81920(%rsi,%rax)
	vmovntdq	%zmm1, 86016(%rsi,%rax)
	vmovntdq	%zmm2, 90112(%rsi,%rax)
	vmovntdq	%zmm3, 94208(%rsi,%rax)
	vmovntdq	%zmm4, 98304(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$3520, %eax
	jb	.Lfinish20_z41
.Lfinish20_z55:
	vmovdqa64	3328(%rdi,%r8), %zmm0
	vmovdqa64	-87488(%rdi,%r8), %zmm1
	vmovdqa64	-61504(%rdi,%r8), %zmm2
	vmovdqa64	-64640(%rdi,%r8), %zmm3
	vmovdqa64	-1856(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 81920(%rsi,%rax)
	vmovntdq	%zmm1, 86016(%rsi,%rax)
	vmovntdq	%zmm2, 90112(%rsi,%rax)
	vmovntdq	%zmm3, 94208(%rsi,%rax)
	vmovntdq	%zmm4, 98304(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$3968, %eax
	jb	.Lfinish20_z55
.Lfinish20_z62:
	vmovdqa64	-99072(%rdi,%r8), %zmm0
	vmovdqa64	-87488(%rdi,%r8), %zmm1
	vmovdqa64	-61504(%rdi,%r8), %zmm2
	vmovdqa64	-64640(%rdi,%r8), %zmm3
	vmovdqa64	-1856(%rdi,%r8), %zmm4
	vmovntdq	%zmm0, 81920(%rsi,%rax)
	vmovntdq	%zmm1, 86016(%rsi,%rax)
	vmovntdq	%zmm2, 90112(%rsi,%rax)
	vmovntdq	%zmm3, 94208(%rsi,%rax)
	vmovntdq	%zmm4, 98304(%rsi,%rax)
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$4096, %eax
	jb	.Lfinish20_z62
	vzeroupper
	retq
	.cfi_endproc
	.size rf_t24_finish,.-rf_t24_finish
