# SysV x86-64 T24 witness round. Inputs and outputs use 64-byte vectors.
# rdi and rsi address two disjoint [64][25] states, after theta.
# rdx receives the rho/pi trace in [25][64] order. rcx is the iota mask.
# zmm0..24 hold the current chi values. zmm25..29 hold the preceding
# five column parities. At z=0 take these as zero and apply C[63] last.
# Generate one load sequence per interval of z with fixed rho wrap.
	.text
	.p2align 6
	.globl rf_t24_theta
	.hidden rf_t24_theta
	.type rf_t24_theta,@function
rf_t24_theta:
	.cfi_startproc
	xorl	%eax, %eax
	xorl	%r8d, %r8d
	vpxord	%zmm25, %zmm25, %zmm25
	vpxord	%zmm26, %zmm26, %zmm26
	vpxord	%zmm27, %zmm27, %zmm27
	vpxord	%zmm28, %zmm28, %zmm28
	vpxord	%zmm29, %zmm29, %zmm29
.Lt24_start_0:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	98240(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	100864(%rdi,%r8), %zmm10
	vmovdqa64	93248(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	90816(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	87104(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	100544(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_1:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	98240(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	93248(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	90816(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	87104(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	100544(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_2:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	98240(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	93248(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	90816(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	87104(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_3:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	93248(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	90816(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	87104(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$384, %eax
	jb	.Lt24_start_3
.Lt24_start_6:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	90816(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	87104(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$512, %eax
	jb	.Lt24_start_6
.Lt24_start_8:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	87104(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$640, %eax
	jb	.Lt24_start_8
.Lt24_start_10:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	81536(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$896, %eax
	jb	.Lt24_start_10
.Lt24_start_14:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	79488(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_15:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	74880(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1152, %eax
	jb	.Lt24_start_15
.Lt24_start_18:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	70976(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1280, %eax
	jb	.Lt24_start_18
.Lt24_start_20:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	69952(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_21:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	63232(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1600, %eax
	jb	.Lt24_start_21
.Lt24_start_25:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	59456(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$1728, %eax
	jb	.Lt24_start_25
.Lt24_start_27:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	57792(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_28:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	45120(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2304, %eax
	jb	.Lt24_start_28
.Lt24_start_36:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	40896(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2496, %eax
	jb	.Lt24_start_36
.Lt24_start_39:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	37760(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2624, %eax
	jb	.Lt24_start_39
.Lt24_start_41:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	34368(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$2752, %eax
	jb	.Lt24_start_41
.Lt24_start_43:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	32384(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_44:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	31424(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_45:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	-70976(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	14912(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$3520, %eax
	jb	.Lt24_start_45
.Lt24_start_55:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	-70976(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	14272(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	-87488(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_56:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	-70976(%rdi,%r8), %zmm8
	vmovdqa64	6208(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	-88128(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	-87488(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$3904, %eax
	jb	.Lt24_start_56
.Lt24_start_61:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	-70976(%rdi,%r8), %zmm8
	vmovdqa64	-96192(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	-88128(%rdi,%r8), %zmm19
	vmovdqa64	3328(%rdi,%r8), %zmm20
	vmovdqa64	-87488(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
.Lt24_start_62:
	vmovdqa64	0(%rdi,%r8), %zmm0
	vmovdqa64	-70016(%rdi,%r8), %zmm1
	vmovdqa64	-68032(%rdi,%r8), %zmm2
	vmovdqa64	-32448(%rdi,%r8), %zmm3
	vmovdqa64	-20864(%rdi,%r8), %zmm4
	vmovdqa64	-44608(%rdi,%r8), %zmm5
	vmovdqa64	-31424(%rdi,%r8), %zmm6
	vmovdqa64	-4160(%rdi,%r8), %zmm7
	vmovdqa64	-70976(%rdi,%r8), %zmm8
	vmovdqa64	-96192(%rdi,%r8), %zmm9
	vmovdqa64	-1536(%rdi,%r8), %zmm10
	vmovdqa64	-9152(%rdi,%r8), %zmm11
	vmovdqa64	-39168(%rdi,%r8), %zmm12
	vmovdqa64	-11584(%rdi,%r8), %zmm13
	vmovdqa64	-27520(%rdi,%r8), %zmm14
	vmovdqa64	-42944(%rdi,%r8), %zmm15
	vmovdqa64	-57280(%rdi,%r8), %zmm16
	vmovdqa64	-15296(%rdi,%r8), %zmm17
	vmovdqa64	-22912(%rdi,%r8), %zmm18
	vmovdqa64	-88128(%rdi,%r8), %zmm19
	vmovdqa64	-99072(%rdi,%r8), %zmm20
	vmovdqa64	-87488(%rdi,%r8), %zmm21
	vmovdqa64	-61504(%rdi,%r8), %zmm22
	vmovdqa64	-64640(%rdi,%r8), %zmm23
	vmovdqa64	-1856(%rdi,%r8), %zmm24
	callq	.Lt24_compute
	addl	$64, %eax
	addl	$1600, %r8d
	cmpl	$4096, %eax
	jb	.Lt24_start_62
# Complete z=0's delayed parity from z=63.
	vpxorq	0(%rsi), %zmm26, %zmm0
	vmovdqa64	%zmm0, 0(%rsi)
	vpxorq	64(%rsi), %zmm27, %zmm1
	vmovdqa64	%zmm1, 64(%rsi)
	vpxorq	128(%rsi), %zmm28, %zmm2
	vmovdqa64	%zmm2, 128(%rsi)
	vpxorq	192(%rsi), %zmm29, %zmm3
	vmovdqa64	%zmm3, 192(%rsi)
	vpxorq	256(%rsi), %zmm25, %zmm4
	vmovdqa64	%zmm4, 256(%rsi)
	vpxorq	320(%rsi), %zmm26, %zmm5
	vmovdqa64	%zmm5, 320(%rsi)
	vpxorq	384(%rsi), %zmm27, %zmm6
	vmovdqa64	%zmm6, 384(%rsi)
	vpxorq	448(%rsi), %zmm28, %zmm7
	vmovdqa64	%zmm7, 448(%rsi)
	vpxorq	512(%rsi), %zmm29, %zmm8
	vmovdqa64	%zmm8, 512(%rsi)
	vpxorq	576(%rsi), %zmm25, %zmm9
	vmovdqa64	%zmm9, 576(%rsi)
	vpxorq	640(%rsi), %zmm26, %zmm10
	vmovdqa64	%zmm10, 640(%rsi)
	vpxorq	704(%rsi), %zmm27, %zmm11
	vmovdqa64	%zmm11, 704(%rsi)
	vpxorq	768(%rsi), %zmm28, %zmm12
	vmovdqa64	%zmm12, 768(%rsi)
	vpxorq	832(%rsi), %zmm29, %zmm13
	vmovdqa64	%zmm13, 832(%rsi)
	vpxorq	896(%rsi), %zmm25, %zmm14
	vmovdqa64	%zmm14, 896(%rsi)
	vpxorq	960(%rsi), %zmm26, %zmm15
	vmovdqa64	%zmm15, 960(%rsi)
	vpxorq	1024(%rsi), %zmm27, %zmm0
	vmovdqa64	%zmm0, 1024(%rsi)
	vpxorq	1088(%rsi), %zmm28, %zmm1
	vmovdqa64	%zmm1, 1088(%rsi)
	vpxorq	1152(%rsi), %zmm29, %zmm2
	vmovdqa64	%zmm2, 1152(%rsi)
	vpxorq	1216(%rsi), %zmm25, %zmm3
	vmovdqa64	%zmm3, 1216(%rsi)
	vpxorq	1280(%rsi), %zmm26, %zmm4
	vmovdqa64	%zmm4, 1280(%rsi)
	vpxorq	1344(%rsi), %zmm27, %zmm5
	vmovdqa64	%zmm5, 1344(%rsi)
	vpxorq	1408(%rsi), %zmm28, %zmm6
	vmovdqa64	%zmm6, 1408(%rsi)
	vpxorq	1472(%rsi), %zmm29, %zmm7
	vmovdqa64	%zmm7, 1472(%rsi)
	vpxorq	1536(%rsi), %zmm25, %zmm8
	vmovdqa64	%zmm8, 1536(%rsi)
	vzeroupper
	retq
	.p2align 6
.Lt24_compute:
	.cfi_adjust_cfa_offset 8
	vmovntdq	%zmm0, 0(%rdx,%rax)
	vmovntdq	%zmm1, 4096(%rdx,%rax)
	vmovntdq	%zmm2, 8192(%rdx,%rax)
	vmovntdq	%zmm3, 12288(%rdx,%rax)
	vmovntdq	%zmm4, 16384(%rdx,%rax)
	vmovdqa64	%zmm0, %zmm30
	vmovdqa64	%zmm1, %zmm31
	vpternlogq	$210, %zmm2, %zmm1, %zmm0
	vpternlogq	$210, %zmm3, %zmm2, %zmm1
	vpternlogq	$210, %zmm4, %zmm3, %zmm2
	vpternlogq	$210, %zmm30, %zmm4, %zmm3
	vpternlogq	$210, %zmm31, %zmm30, %zmm4
	shrq	$1, %rcx
	jnc	.Lt24_no_rc_0
	vpternlogq	$85, %zmm0, %zmm0, %zmm0
.Lt24_no_rc_0:
	vmovntdq	%zmm5, 20480(%rdx,%rax)
	vmovntdq	%zmm6, 24576(%rdx,%rax)
	vmovntdq	%zmm7, 28672(%rdx,%rax)
	vmovntdq	%zmm8, 32768(%rdx,%rax)
	vmovntdq	%zmm9, 36864(%rdx,%rax)
	vmovdqa64	%zmm5, %zmm30
	vmovdqa64	%zmm6, %zmm31
	vpternlogq	$210, %zmm7, %zmm6, %zmm5
	vpternlogq	$210, %zmm8, %zmm7, %zmm6
	vpternlogq	$210, %zmm9, %zmm8, %zmm7
	vpternlogq	$210, %zmm30, %zmm9, %zmm8
	vpternlogq	$210, %zmm31, %zmm30, %zmm9
	vmovntdq	%zmm10, 40960(%rdx,%rax)
	vmovntdq	%zmm11, 45056(%rdx,%rax)
	vmovntdq	%zmm12, 49152(%rdx,%rax)
	vmovntdq	%zmm13, 53248(%rdx,%rax)
	vmovntdq	%zmm14, 57344(%rdx,%rax)
	vmovdqa64	%zmm10, %zmm30
	vmovdqa64	%zmm11, %zmm31
	vpternlogq	$210, %zmm12, %zmm11, %zmm10
	vpternlogq	$210, %zmm13, %zmm12, %zmm11
	vpternlogq	$210, %zmm14, %zmm13, %zmm12
	vpternlogq	$210, %zmm30, %zmm14, %zmm13
	vpternlogq	$210, %zmm31, %zmm30, %zmm14
	vmovntdq	%zmm15, 61440(%rdx,%rax)
	vmovntdq	%zmm16, 65536(%rdx,%rax)
	vmovntdq	%zmm17, 69632(%rdx,%rax)
	vmovntdq	%zmm18, 73728(%rdx,%rax)
	vmovntdq	%zmm19, 77824(%rdx,%rax)
	vmovdqa64	%zmm15, %zmm30
	vmovdqa64	%zmm16, %zmm31
	vpternlogq	$210, %zmm17, %zmm16, %zmm15
	vpternlogq	$210, %zmm18, %zmm17, %zmm16
	vpternlogq	$210, %zmm19, %zmm18, %zmm17
	vpternlogq	$210, %zmm30, %zmm19, %zmm18
	vpternlogq	$210, %zmm31, %zmm30, %zmm19
	vmovntdq	%zmm20, 81920(%rdx,%rax)
	vmovntdq	%zmm21, 86016(%rdx,%rax)
	vmovntdq	%zmm22, 90112(%rdx,%rax)
	vmovntdq	%zmm23, 94208(%rdx,%rax)
	vmovntdq	%zmm24, 98304(%rdx,%rax)
	vmovdqa64	%zmm20, %zmm30
	vmovdqa64	%zmm21, %zmm31
	vpternlogq	$210, %zmm22, %zmm21, %zmm20
	vpternlogq	$210, %zmm23, %zmm22, %zmm21
	vpternlogq	$210, %zmm24, %zmm23, %zmm22
	vpternlogq	$210, %zmm30, %zmm24, %zmm23
	vpternlogq	$210, %zmm31, %zmm30, %zmm24
	vmovdqa64	%zmm4, %zmm30
	vpternlogq	$150, %zmm9, %zmm14, %zmm30
	vpternlogq	$150, %zmm19, %zmm24, %zmm30
	vmovdqa64	%zmm0, %zmm31
	vpternlogq	$150, %zmm5, %zmm10, %zmm31
	vpternlogq	$150, %zmm15, %zmm20, %zmm31
	vpternlogq	$150, %zmm30, %zmm26, %zmm0
	vmovdqa64	%zmm0, 0(%rsi,%r8)
	vpternlogq	$150, %zmm30, %zmm26, %zmm5
	vmovdqa64	%zmm5, 320(%rsi,%r8)
	vpternlogq	$150, %zmm30, %zmm26, %zmm10
	vmovdqa64	%zmm10, 640(%rsi,%r8)
	vpternlogq	$150, %zmm30, %zmm26, %zmm15
	vmovdqa64	%zmm15, 960(%rsi,%r8)
	vpternlogq	$150, %zmm30, %zmm26, %zmm20
	vmovdqa64	%zmm20, 1280(%rsi,%r8)
	vmovdqa64	%zmm1, %zmm0
	vpternlogq	$150, %zmm6, %zmm11, %zmm0
	vpternlogq	$150, %zmm16, %zmm21, %zmm0
	vmovdqa64	%zmm2, %zmm5
	vpternlogq	$150, %zmm7, %zmm12, %zmm5
	vpternlogq	$150, %zmm17, %zmm22, %zmm5
	vmovdqa64	%zmm3, %zmm10
	vpternlogq	$150, %zmm8, %zmm13, %zmm10
	vpternlogq	$150, %zmm18, %zmm23, %zmm10
	vpternlogq	$150, %zmm31, %zmm27, %zmm1
	vmovdqa64	%zmm1, 64(%rsi,%r8)
	vpternlogq	$150, %zmm31, %zmm27, %zmm6
	vmovdqa64	%zmm6, 384(%rsi,%r8)
	vpternlogq	$150, %zmm31, %zmm27, %zmm11
	vmovdqa64	%zmm11, 704(%rsi,%r8)
	vpternlogq	$150, %zmm31, %zmm27, %zmm16
	vmovdqa64	%zmm16, 1024(%rsi,%r8)
	vpternlogq	$150, %zmm31, %zmm27, %zmm21
	vmovdqa64	%zmm21, 1344(%rsi,%r8)
	vpternlogq	$150, %zmm0, %zmm28, %zmm2
	vmovdqa64	%zmm2, 128(%rsi,%r8)
	vpternlogq	$150, %zmm0, %zmm28, %zmm7
	vmovdqa64	%zmm7, 448(%rsi,%r8)
	vpternlogq	$150, %zmm0, %zmm28, %zmm12
	vmovdqa64	%zmm12, 768(%rsi,%r8)
	vpternlogq	$150, %zmm0, %zmm28, %zmm17
	vmovdqa64	%zmm17, 1088(%rsi,%r8)
	vpternlogq	$150, %zmm0, %zmm28, %zmm22
	vmovdqa64	%zmm22, 1408(%rsi,%r8)
	vpternlogq	$150, %zmm5, %zmm29, %zmm3
	vmovdqa64	%zmm3, 192(%rsi,%r8)
	vpternlogq	$150, %zmm5, %zmm29, %zmm8
	vmovdqa64	%zmm8, 512(%rsi,%r8)
	vpternlogq	$150, %zmm5, %zmm29, %zmm13
	vmovdqa64	%zmm13, 832(%rsi,%r8)
	vpternlogq	$150, %zmm5, %zmm29, %zmm18
	vmovdqa64	%zmm18, 1152(%rsi,%r8)
	vpternlogq	$150, %zmm5, %zmm29, %zmm23
	vmovdqa64	%zmm23, 1472(%rsi,%r8)
	vpternlogq	$150, %zmm10, %zmm25, %zmm4
	vmovdqa64	%zmm4, 256(%rsi,%r8)
	vpternlogq	$150, %zmm10, %zmm25, %zmm9
	vmovdqa64	%zmm9, 576(%rsi,%r8)
	vpternlogq	$150, %zmm10, %zmm25, %zmm14
	vmovdqa64	%zmm14, 896(%rsi,%r8)
	vpternlogq	$150, %zmm10, %zmm25, %zmm19
	vmovdqa64	%zmm19, 1216(%rsi,%r8)
	vpternlogq	$150, %zmm10, %zmm25, %zmm24
	vmovdqa64	%zmm24, 1536(%rsi,%r8)
	vmovdqa64	%zmm31, %zmm25
	vmovdqa64	%zmm0, %zmm26
	vmovdqa64	%zmm5, %zmm27
	vmovdqa64	%zmm10, %zmm28
	vmovdqa64	%zmm30, %zmm29
	retq
	.cfi_adjust_cfa_offset -8
	.cfi_endproc
	.size rf_t24_theta,.-rf_t24_theta
