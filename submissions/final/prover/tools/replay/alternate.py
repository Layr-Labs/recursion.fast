"""Visit the two independent residue banks in alternating order on the single-block path."""

import subprocess as sp
from pathlib import Path
import tempfile

start = "\taddq\t136(%rsp), %rdi\n"
end = ".LBB565_66:\n"
original = """	movb	$1, %cl
	movzbl	14(%rsp), %eax
	movq	$0, 24(%rsp)
	movq	%rdi, 176(%rsp)
	jmp	.LBB565_66
	.p2align	4
.LBB565_67:
	movl	$1, %eax
	movq	%rax, 24(%rsp)
	movzbl	15(%rsp), %eax
	testb	$1, 60(%rsp)
	movl	$0, %ecx
	je	.LBB565_68
"""
replacement = """	# Alternate the first half on consecutive row bytes. Each half still
	# sees all 40 rows in order. The two sets of accumulators are disjoint.
	movq	%rdi, 176(%rsp)
	movl	%edi, %eax
	andl	$1, %eax
	movl	$1, %ecx
	jmp	.Lskip_select_half
	.p2align	4
.LBB565_67:
	testb	$1, 60(%rsp)
	je	.LBB565_68
	movl	24(%rsp), %eax
	xorl	$1, %eax
	xorl	%ecx, %ecx
.Lskip_select_half:
	movq	%rax, 24(%rsp)
	movzbl	14(%rsp,%rax), %eax
"""


def check_selector(code):
    # Execute just the integer instructions of the caller. Replace the unchanged
    # vector loop by an observer, clobbering its temporary registers between visits.
    wrapper = (
        """
.text
.globl select_half
select_half:
	subq $200, %rsp
	movw %si, 14(%rsp)
	xorl %r8d, %r8d
"""
        + code
        + end
        + """	movl	%ecx, 60(%rsp)
	testb	$1, %al
	je	.LBB565_67
	movq	24(%rsp), %rcx
	cmpq	$1, %rcx
	ja	.Lbad
	cmpq	%rdi, 176(%rsp)
	jne	.Lbad
	leal	1(%rcx,%r8,4), %r8d
	movl	$-1, %eax
	movl	$-1, %ecx
	jmp	.LBB565_67
.Lbad:
	movl $-1, %r8d
.LBB565_68:
	movl %r8d, %eax
	addq $200, %rsp
	ret
.section .note.GNU-stack,"",@progbits
"""
    )
    import ctypes as c

    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp) / "control.so"
        sp.run(
            ["gcc", "-x", "assembler", "-fPIC", "-shared", "-o", so, "-"],
            input=wrapper,
            text=True,
            check=True,
        )
        fn = c.CDLL(str(so)).select_half
        fn.argtypes = (c.c_uint64, c.c_uint16)
        fn.restype = c.c_uint32
        checks = 0
        for mask in (0, 1, 256, 257):
            log = [[], []]
            for i in range(40):
                got = fn(i, mask)
                order = []
                while got:
                    half = (got & 3) - 1
                    assert half in (0, 1)
                    order.insert(0, half)
                    got >>= 2
                ideal = [h for h in (0, 1) if mask >> (8 * h) & 1]
                if code == replacement and i % 2:
                    ideal.reverse()
                assert order == ideal, (mask, i, order)
                for h in order:
                    log[h].append(i)
                checks += 1
            for h in (0, 1):
                assert log[h] == (list(range(40)) if mask >> (8 * h) & 1 else [])
        return checks


def transform(text, num):
    prefix = f".LBB{num}_"
    before = (start + original + end).replace(".LBB565_", prefix)
    after = (start + replacement + end).replace(".LBB565_", prefix)
    if text.count(before) != 1 or ".Lskip_select_half" in text:
        raise ValueError("unexpected selector")
    return text.replace(before, after)


if __name__ == "__main__":
    for variant in (original, replacement):
        print(check_selector(variant), "integer selector cases passed")
