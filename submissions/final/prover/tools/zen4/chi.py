"""Rewrite exactly the v4 sparse quad and four-way fold, rejecting unmatched code."""

from pathlib import Path
import hashlib
import re

HERE = Path(__file__).resolve().parent
QUAD = (HERE / "quad.inc").read_text()
FOLD = (HERE / "fold.inc").read_text()
FOLD_SETUP = """	# Fold three weighted differences with Karatsuba, reduce their sum once.
	vpxorq	%zmm1, %zmm2, %zmm3
	vpxorq	%zmm5, %zmm6, %zmm7
	vpxorq	%zmm9, %zmm10, %zmm11
	vpxord	%xmm31, %xmm31, %xmm31
"""


def matrix(shift):
    # GFNI output bit i is the dot product with byte 7-i of the matrix.
    return sum(((0x87 << j) >> (shift + i) & 1) << (8 * (7 - i) + j) for i in range(8) for j in range(8))


QUAD_SETUP = f"""	# Bytewise low and carry matrices for the fixed 0x87 polynomial.
	movabsq	$0x{matrix(0):016x}, %rax
	vpbroadcastq	%rax, %zmm17
	movabsq	$0x{matrix(8):016x}, %rax
	vpbroadcastq	%rax, %zmm18
"""


def one(regex, code):
    hits = list(re.finditer(regex, code, re.M))
    if len(hits) != 1:
        raise ValueError(f"expected one match for {regex}, found {len(hits)}")
    return hits[0]


def check(name, code, expected):
    clean = re.sub(r"#.*", "", code)
    clean = re.sub(r"\.L(BB|CPI)\d+_\d+", r".L\1", clean)
    digest = hashlib.sha256("".join(clean.split()).encode()).hexdigest()
    if digest != expected:
        raise ValueError(f"unrecognized {name} instructions ({digest})")


def patch(text, quad=True, fold=True):
    one(r"^rf_chi_quad(?:_lvm_v4)?:\s*$", text)
    if quad:
        first = one(r"^\.Lrf_quad_inner:\n", text).end()
        last = one(r"^\s*jne\s+\.Lrf_quad_inner$", text).start()
        body = text[first:last]
        check("quad", body, "359b69375eb82c318f1ef9a3154ed51acdd8c1c1528895603064f3f7ed7c67f6")
        cutoff = one(r"^[ \t]*vmovdqu64\s+\(%r9,\s*%r11\),\s*%zmm8$", body).start()
        start = text.index(".Lrf_quad_src:")
        prologue = text[start:first]
        init = one(r"^[ \t]*vpbroadcastq\s+(?:0)?\(%rcx\),\s*%zmm17\n", prologue)
        if re.search(r"%[xyz]mm1[78]\b", prologue[init.end() :]):
            raise ValueError("quad matrix register clobber")
        text = (
            text[: start + init.start()] + QUAD_SETUP + prologue[init.end() :] + QUAD + text[first + cutoff :]
        )
    if fold:
        entry = one(r"^_R\w+keccak_gkr\w+5Round4folds0_0B\w+_(:|_lvm_v4:)$", text)
        end = text.index("\n\t.size", entry.end())
        function = text[entry.end() : end]
        match = one(r"^(\.LBB\d+_\d+):\n(?=\s+vmovdqu64\s+\(%r12,\s*%rcx\),\s*%zmm13$)", function)
        b = match[1]
        branch = one(r"^\s*jne\s+" + re.escape(b) + "$", function)
        setup = function.rindex("vpbroadcastq\t48(%r8), %zmm0", 0, match.start())
        check(
            "four-way fold",
            function[setup : branch.end()],
            "9dd91ab30ac14d5a79f70359538da547ddf7e3a3810f261264d4505e8ecb85fb",
        )
        pos = function.rindex("\t.p2align", 0, match.start())
        stop = function.rindex("\taddq", match.end(), branch.start())
        text = (
            text[: entry.end() + pos]
            + FOLD_SETUP
            + function[pos : match.end()]
            + FOLD
            + text[entry.end() + stop :]
        )
    return text
