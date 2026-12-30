//! SmallCapsDense2 compact wire format for the `stage2A` (`PH` 37 riding stretches + `H(0)` + `Mask24`)
//! `P17_EVERY` shape (`SmallCapsDense2.lean` / `SmallCapsS2Verify.lean` / `SmallCapsS2V.lean`):
//! - `FRONT_BYTES = 62,208` (`7,776` logical words: `6,885` stored + `739` coded + `2` repeats + `150` derived),
//! - `CK_OFFSET = 55,080` (`32 B` `ckByte2` at `ckChain2 = 794`),
//! - `STREAM_OFFSET = 55,112`, `STREAM_BYTES = 396` (`739` escape-coded nonces),
//! - `SHORT_FRONT_BYTES = 55,508`, `PAYLOAD_CAP = 90,624`, `PACKED_BYTES = 146,132`,
//! - Unpadded variable-length wire proofs in `SHORT_FRONT_BYTES..=PACKED_BYTES` (`short_front ‖ payload`),
//! - `RAW_BYTES = 165,408` (`Mask24` `192 B` L0 leaves), `TRACE_LEN = 3,217`, `FALLBACK_BYTES = 268,352`.

/// Non-opening proof front length in bytes (`SmallCapsS2.frontBytes = 62,208 B`).
pub const FRONT_BYTES: usize = fs6::params::EVERY_FRONT_RAW;
/// Byte offset of the 32-byte chain checkpoint in the packed front (`SmallCapsDense2.ckByte2 = 55,080`).
pub const CK_OFFSET: usize = fs6::params::EVERY_CK_OFFSET;
/// Trace index whose 32-byte oracle answer is written at `CK_OFFSET..CK_OFFSET + 32` (`ckChain2 = 794`).
pub const CK_CHAIN: usize = fs6::params::EVERY_CK_CHAIN;
/// Byte offset in the packed front where the escape-coded nonce bit-stream begins (`streamByte2 = 55,112`).
pub const STREAM_OFFSET: usize = fs6::params::EVERY_STREAM_OFFSET;
/// Byte length of the escape-coded nonce bit-stream (`396 B`).
pub const STREAM_BYTES: usize = fs6::params::EVERY_STREAM_BYTES;
/// Compressed front length in bytes (`shortFrontBytes2 = 55,508 B`).
pub const SHORT_FRONT_BYTES: usize = fs6::params::EVERY_FRONT_PACKED;
/// Maximum compressed opening payload bytes (`PACKED_BYTES - SHORT_FRONT_BYTES = 90,624 B`).
pub const PAYLOAD_CAP: usize = fs6::params::EVERY_PAYLOAD_CAP;
/// Minimum compact proof size on the wire (`ShortFrontAligned.logicalFront = 76,424 B`, matching
/// `SmallCapsDense2.minPackedBytes2` so `ShortFrontMachine.denseInput`'s 9,553-word virtual front never overlaps `posL`).
pub const MIN_PACKED_BYTES: usize = 76_424;
/// Maximum compact proof size on the wire (`packedBytes2 = 146,132 B`).
pub const PACKED_BYTES: usize = fs6::params::EVERY_PACKED_LEN;
/// Raw (uncompressed row-major) proof length (`rawBytes = 165,408 B`).
pub const RAW_BYTES: usize = fs6::params::P17_EVERY.pi_len;
/// Fallback proof length (`268,352 B`).
pub const FALLBACK_BYTES: usize = fs6::params::EVERY_FALLBACK_LEN;
/// Number of oracle queries in a `P17_EVERY` trace (`qS = 3,217`).
pub const TRACE_LEN: usize = fs6::params::P17_EVERY.qs;
/// Number of logical 64-bit words in the unpacked front (`7,776`).
pub const LOGICAL_WORDS: usize = FRONT_BYTES / 8;
/// Number of stored 64-bit words before `CK_OFFSET` (`6,885`).
pub const STORED_WORDS: usize = CK_OFFSET / 8;
/// Number of escape-coded nonce fields in the bit-stream (`739`).
pub const CODED_WORDS: usize = 739;
/// Number of repeated 64-bit header words (`2`: `hs[0]` lo/hi from `acc_in.y` at `@808, @816`).
pub const REPEAT_WORDS: usize = 2;
/// Number of derived 64-bit words omitted from the wire (`150` words = `75` `FE2` scalars).
pub const DERIVED_WORDS: usize = 150;

/// True iff `len` is a valid unpadded `SmallCapsS2` compact proof byte length (`76,424..=146,132`).
#[inline]
pub const fn is_compact_len(len: usize) -> bool {
    len >= MIN_PACKED_BYTES && len <= PACKED_BYTES
}

/// Physical opening groups `(i0, t, path, leaf_bytes)` (`Lvm6Plan2Memo.opensTab2`).
pub(crate) const OPEN_GROUPS: [(usize, usize, usize, usize); 3] = [
    (838, 75, 17, fs6::params::EVERY_L0_LEAF),
    (2_219, 46, 15, 256),
    (2_969, 29, 16, 256),
];

/// Non-opening front byte offsets where `o0`, `o1`, `o2` weave into the raw proof (`SmallCapsS2Verify.frames`).
pub(crate) const WEAVE_OFFS: [usize; 3] = [51_632, 52_080, 60_632];

/// 3-tier variable-width nonce escape code `(a, b, c)` (`NonceCode.Spec`).
/// Setting `b = 0` yields a 2-tier escape code (`a` bits direct, `a + c` bits escaped).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeSpec {
    pub a: u8,
    pub b: u8,
    pub c: u8,
}

impl CodeSpec {
    pub const fn new(a: u8, b: u8, c: u8) -> Self {
        Self { a, b, c }
    }
}

/// Run-length table `(count, spec)` for the `739` escape-coded front nonces (`SmallCapsDense2.codedRuns2`).
pub const CODED_RUNS: &[(u16, CodeSpec)] = &[
    (1, CodeSpec::new(21, 0, 32)),
    (1, CodeSpec::new(7, 7, 16)),
    (1, CodeSpec::new(2, 3, 8)),
    (1, CodeSpec::new(4, 5, 8)),
    (32, CodeSpec::new(2, 3, 8)),
    (1, CodeSpec::new(5, 6, 16)),
    (17, CodeSpec::new(2, 3, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (12, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (2, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (9, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (3, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (8, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (4, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (7, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (5, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (6, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (10, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (3, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (8, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (3, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(2, 3, 8)),
    (8, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (11, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (14, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (5, CodeSpec::new(3, 4, 8)),
    (2, CodeSpec::new(2, 3, 8)),
    (1, CodeSpec::new(8, 8, 16)),
    (13, CodeSpec::new(3, 4, 8)),
    (1, CodeSpec::new(17, 0, 32)),
    (2, CodeSpec::new(13, 0, 32)),
    (3, CodeSpec::new(11, 11, 16)),
    (1, CodeSpec::new(20, 0, 32)),
    (1, CodeSpec::new(21, 0, 32)),
    (4, CodeSpec::new(11, 11, 16)),
    (2, CodeSpec::new(20, 0, 32)),
    (4, CodeSpec::new(11, 11, 16)),
    (1, CodeSpec::new(20, 0, 32)),
    (2, CodeSpec::new(3, 4, 8)),
    (3, CodeSpec::new(3, 4, 16)),
    (4, CodeSpec::new(3, 4, 8)),
];

/// Segment table `(kind, arg)` (`SmallCapsDense2.frontSegs2`, `1,336` segments, `7,776` logical words):
/// - `kind == 0`: copy `arg` raw 64-bit words verbatim into the stored-word prefix (`0..CK_OFFSET`),
/// - `kind == 1`: escape-code `arg` 64-bit nonce words into the bit-stream (`STREAM_OFFSET..SHORT_FRONT_BYTES`),
/// - `kind == 2`: repeat 1 already-stored 64-bit word at packed byte offset `arg`,
/// - `kind == 3`: `arg` derived 64-bit words omitted from the wire (zero in `expand_front`, filled during replay).
pub const FRONT_SEGS: &[(u8, u16)] = &[
    (0, 135), (1, 1), (0, 6), (1, 1), (0, 16), (1, 1), (3, 42), (1, 33),
    (0, 50), (1, 1), (0, 2), (1, 17), (3, 2), (0, 92), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 2), (3, 6), (1, 1), (3, 6), (1, 1),
    (3, 6), (1, 1), (3, 2), (0, 4), (1, 1), (3, 2), (0, 92), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 3), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 8), (1, 1),
    (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 3), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 14), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 2),
    (0, 6), (1, 1), (0, 6), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 2),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (3, 2),
    (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 2), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (3, 2),
    (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 2), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1),
    (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 2), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 2), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 3), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 8), (1, 1), (3, 2), (0, 92),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 3), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 2), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 8), (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 3), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 2),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 8), (1, 1),
    (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 3), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 92), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 3), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 16), (1, 2),
    (2, 808), (2, 816), (3, 2), (0, 84), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 132), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (3, 2),
    (0, 126), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 42), (1, 1), (0, 2), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1),
    (0, 16), (1, 1), (0, 2), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 1032), (1, 1), (3, 4), (1, 1),
    (3, 4), (1, 1), (3, 4), (1, 1), (3, 4), (1, 1), (3, 4), (1, 1),
    (3, 4), (1, 1), (3, 4), (1, 1), (3, 4), (1, 1), (3, 4), (1, 1),
];

/// Expanded `739`-element table of per-field nonce escape codes, expanded from [`CODED_RUNS`] at compile time.
pub const CODES: [CodeSpec; CODED_WORDS] = {
    let mut out = [CodeSpec::new(0, 0, 0); CODED_WORDS];
    let mut r = 0usize;
    let mut idx = 0usize;
    while r < CODED_RUNS.len() {
        let (cnt, spec) = CODED_RUNS[r];
        let mut k = 0usize;
        while k < cnt as usize {
            out[idx] = spec;
            idx += 1;
            k += 1;
        }
        r += 1;
    }
    assert!(idx == CODED_WORDS);
    out
};

// Compile-time structural invariants matching `SmallCapsDense2.consts2`.
const _: () = {
    assert!(FRONT_SEGS.len() == 1_336);
    let mut words = 0usize;
    let mut stored = 0usize;
    let mut coded = 0usize;
    let mut repeats = 0usize;
    let mut derived = 0usize;
    let mut i = 0usize;
    while i < FRONT_SEGS.len() {
        let (kind, arg) = FRONT_SEGS[i];
        let arg = arg as usize;
        if kind == 0 {
            words += arg;
            stored += 8 * arg;
        } else if kind == 1 {
            words += arg;
            coded += arg;
        } else if kind == 2 {
            assert!(arg.is_multiple_of(8) && arg + 8 <= stored);
            words += 1;
            repeats += 1;
        } else {
            assert!(kind == 3);
            words += arg;
            derived += arg;
        }
        i += 1;
    }
    assert!(words == LOGICAL_WORDS);
    assert!(words * 8 == FRONT_BYTES);
    assert!(stored == CK_OFFSET);
    assert!(stored / 8 == STORED_WORDS);
    assert!(CK_OFFSET + 32 == STREAM_OFFSET);
    assert!(coded == CODED_WORDS);
    assert!(repeats == REPEAT_WORDS);
    assert!(derived == DERIVED_WORDS);
    assert!(STREAM_OFFSET + STREAM_BYTES == SHORT_FRONT_BYTES);
    assert!(SHORT_FRONT_BYTES + PAYLOAD_CAP == PACKED_BYTES);
    assert!(RAW_BYTES + TRACE_LEN * 32 == FALLBACK_BYTES);
};

#[inline(always)]
const fn ones(bits: u8) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline(always)]
fn get64(src: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(src[off..off + 8].try_into().unwrap())
}

/// Bounds-safe little-endian 64-bit word read matching Lean `SmallCapsDense.rd64` / `tapeWord`:
/// out-of-range bytes past `src.len()` read as `0` (needed for short unpadded `SmallCapsS2` proofs
/// when the final stream word straddles `SHORT_FRONT_BYTES`).
#[inline(always)]
fn get64_zero(src: &[u8], off: usize) -> u64 {
    if off + 8 <= src.len() {
        return get64(src, off);
    }
    if off >= src.len() {
        return 0;
    }
    let mut buf = [0u8; 8];
    let n = src.len() - off;
    buf[..n].copy_from_slice(&src[off..]);
    u64::from_le_bytes(buf)
}

#[inline(always)]
fn put64(dst: &mut [u8], off: usize, val: u64) {
    dst[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

/// Encode `x` under 3-tier escape code `c`, returning `(encoded_bits, bit_len)` or `None` on overflow.
#[inline(always)]
fn encode_code(mut x: u64, c: CodeSpec) -> Option<(u64, usize)> {
    let m1 = ones(c.a);
    if x < m1 {
        return Some((x, c.a as usize));
    }
    let m2 = ones(c.b);
    x -= m1;
    if x < m2 {
        return Some((m1 | (x << c.a), (c.a + c.b) as usize));
    }
    x -= m2;
    if x > ones(c.c) {
        return None;
    }
    let ab = c.a + c.b;
    Some((ones(ab) | (x << ab), (ab + c.c) as usize))
}

/// Decode one value from 64-bit bit-window `bits` under `c`, returning `(value, bit_len)`.
#[inline(always)]
fn decode_code(bits: u64, c: CodeSpec) -> (u64, usize) {
    let m1 = ones(c.a);
    let f = bits & m1;
    let mut n = c.a as usize;
    if f != m1 {
        return (f, n);
    }
    let m2 = ones(c.b);
    let g = (bits >> n) & m2;
    n += c.b as usize;
    if g != m2 {
        return (f + g, n);
    }
    let h = (bits >> n) & ones(c.c);
    n += c.c as usize;
    (f + g + h, n)
}

/// Extract the 32-byte chain checkpoint (`ckOf2`) from a compact `SmallCapsS2` proof.
#[inline]
pub fn checkpoint_of(packed: &[u8]) -> Option<fs6::Digest> {
    if !is_compact_len(packed.len()) {
        return None;
    }
    Some(packed[CK_OFFSET..CK_OFFSET + 32].try_into().unwrap())
}

/// Exact total `NonceCode` bit length of all `kind == 1` words written so far in `hdr ‖ body`
/// (`hdr.len() + body.len() <= FRONT_BYTES`). At `hdr.len() + body.len() == FRONT_BYTES`,
/// `STREAM_OFFSET + coded_bits_prefix(hdr, body).div_ceil(8)` equals `pack_front(&[hdr, body].concat(), ck)?.len()`.
pub fn coded_bits_prefix(hdr: &[u8], body: &[u8]) -> usize {
    let avail_words = (hdr.len() + body.len()) / 8;
    let hdr_len = hdr.len();
    let rd_word = |w: usize| -> u64 {
        let off = 8 * w;
        if off + 8 <= hdr_len {
            get64(hdr, off)
        } else {
            get64(body, off - hdr_len)
        }
    };
    let (mut p, mut word, mut field) = (0usize, 0usize, 0usize);
    for &(kind, arg) in FRONT_SEGS {
        let arg = arg as usize;
        if word >= avail_words {
            break;
        }
        if kind == 0 || kind == 3 {
            word += arg;
        } else if kind == 2 {
            word += 1;
        } else {
            for _ in 0..arg {
                if word >= avail_words {
                    return p;
                }
                let x = rd_word(word);
                word += 1;
                let (_, n) = encode_code(x, CODES[field]).unwrap_or((0, 64));
                field += 1;
                p += n;
            }
        }
    }
    p
}

/// Compress a `FRONT_BYTES`-byte unpacked front + 32-byte checkpoint `ck` (`trace[CK_CHAIN].1`) into
/// an exact-byte unpadded `STREAM_OFFSET + ceil(bit_len / 8)` prefix (`<= SHORT_FRONT_BYTES = 55,508 B`).
/// Returns `None` if any repeat segment mismatches, any nonce overflows its escape code, or the bit-stream exceeds `STREAM_BYTES`.
pub fn pack_front(front: &[u8], ck: &fs6::Digest) -> Option<Vec<u8>> {
    if front.len() != FRONT_BYTES {
        return None;
    }
    let mut wire = vec![0u8; SHORT_FRONT_BYTES];
    wire[CK_OFFSET..CK_OFFSET + 32].copy_from_slice(ck);
    let (mut p, mut word, mut field, mut stored) = (0usize, 0usize, 0usize, 0usize);
    let mut bit_buf: u128 = 0;
    let mut bit_cnt: usize = 0;
    let mut out_off: usize = STREAM_OFFSET;
    for &(kind, arg) in FRONT_SEGS {
        let arg = arg as usize;
        if kind == 0 {
            let bytes = 8 * arg;
            wire[stored..stored + bytes].copy_from_slice(&front[8 * word..8 * word + bytes]);
            stored += bytes;
            word += arg;
        } else if kind == 2 {
            if get64(front, 8 * word) != get64(&wire, arg) {
                return None;
            }
            word += 1;
        } else if kind == 3 {
            // Derived words are omitted from the wire and reconstructed during verifier replay.
            word += arg;
        } else {
            for _ in 0..arg {
                let x = get64(front, 8 * word);
                word += 1;
                let (encoded, n) = encode_code(x, CODES[field])?;
                field += 1;
                if p + n > 8 * STREAM_BYTES {
                    return None;
                }
                bit_buf |= ((encoded & ones(n as u8)) as u128) << bit_cnt;
                bit_cnt += n;
                p += n;
                if bit_cnt >= 64 {
                    let chunk = bit_buf as u64;
                    bit_buf >>= 64;
                    bit_cnt -= 64;
                    wire[out_off..out_off + 8].copy_from_slice(&chunk.to_le_bytes());
                    out_off += 8;
                }
            }
        }
    }
    while bit_cnt > 0 {
        wire[out_off] = bit_buf as u8;
        bit_buf >>= 8;
        bit_cnt = bit_cnt.saturating_sub(8);
        out_off += 1;
    }
    if word == LOGICAL_WORDS && stored == CK_OFFSET && field == CODED_WORDS {
        wire.truncate(STREAM_OFFSET + ((p + 7) >> 3));
        Some(wire)
    } else {
        None
    }
}

/// Inflate the unpadded `SmallCapsS2` compact front (`MIN_PACKED_BYTES <= packed.len() <= PACKED_BYTES`)
/// back to `FRONT_BYTES` (`62,208 B`), returning `(front0, payload_byte_offset)` while checking
/// `SmallCapsDense2.streamCanonicalW2` (`bit_len <= 8 * STREAM_BYTES` and zero high padding bits in the final stream byte).
pub fn expand_front_with_end(packed: &[u8]) -> Option<(Vec<u8>, usize)> {
    if !is_compact_len(packed.len()) {
        return None;
    }
    let mut raw = vec![0u8; FRONT_BYTES];
    let (mut p, mut word, mut field, mut stored) = (0usize, 0usize, 0usize, 0usize);
    for &(kind, arg) in FRONT_SEGS {
        let arg = arg as usize;
        if kind == 0 {
            let bytes = 8 * arg;
            raw[8 * word..8 * word + bytes].copy_from_slice(&packed[stored..stored + bytes]);
            stored += bytes;
            word += arg;
        } else if kind == 2 {
            put64(&mut raw, 8 * word, get64(packed, arg));
            word += 1;
        } else if kind == 3 {
            word += arg;
        } else {
            for _ in 0..arg {
                // Match Lean `NonceCode.decodeAll` / `decodeW`: `tapeWordW` indexes proof words from `streamBase2`,
                // without a 10-bit wrap (at `396 B`, `p >> 6 < 50 << 1024`).
                let w_off = STREAM_OFFSET + 8 * (p >> 6);
                let shift = p & 63;
                let mut bits = get64_zero(packed, w_off) >> shift;
                if shift != 0 {
                    bits |= get64_zero(packed, w_off + 8) << (64 - shift);
                }
                let (val, n) = decode_code(bits, CODES[field]);
                field += 1;
                put64(&mut raw, 8 * word, val);
                word += 1;
                p += n;
            }
        }
    }
    if word != LOGICAL_WORDS || stored != CK_OFFSET || field != CODED_WORDS || p > 8 * STREAM_BYTES {
        return None;
    }
    let rem = p & 7;
    if rem != 0 {
        let last_byte = *packed.get(STREAM_OFFSET + (p >> 3)).unwrap_or(&0);
        if (last_byte >> rem) != 0 {
            return None;
        }
    }
    let payload_off = STREAM_OFFSET + ((p + 7) >> 3);
    Some((raw, payload_off))
}

/// Inflate the compact front of an unpadded `SmallCapsS2` proof back to `FRONT_BYTES` (`62,208 B`),
/// with `kind == 3` derived words zero-initialized as `SmallCapsDense2.expandFrontW2` + `streamCanonicalW2` produces.
pub fn expand_front(packed: &[u8]) -> Option<Vec<u8>> {
    expand_front_with_end(packed).map(|(raw, _)| raw)
}

/// Populate `raw` (`FRONT_BYTES` bytes) as a valid `SmallCapsDense2` round-trip fixture,
/// zeroing `kind == 3` derived words, copying stored values into `{2, off}` repeat words, and exercising all 3 escape tiers.
pub fn front_fixture(raw: &mut [u8]) {
    assert_eq!(raw.len(), FRONT_BYTES);
    let mut static_words = vec![0u64; STORED_WORDS];
    let (mut word, mut field, mut stored) = (0usize, 0usize, 0usize);
    for &(kind, arg) in FRONT_SEGS {
        let arg = arg as usize;
        if kind == 0 {
            for _ in 0..arg {
                static_words[stored] = get64(raw, 8 * word);
                stored += 1;
                word += 1;
            }
        } else if kind == 2 {
            put64(raw, 8 * word, static_words[arg / 8]);
            word += 1;
        } else if kind == 3 {
            for _ in 0..arg {
                put64(raw, 8 * word, 0);
                word += 1;
            }
        } else {
            for _ in 0..arg {
                let c = CODES[field];
                let x = if field == 2 {
                    ones(c.a) + ones(c.b) + 1
                } else if field == 10 || field == 25 || field == 100 {
                    ones(c.a)
                } else {
                    (field % 2) as u64
                };
                put64(raw, 8 * word, x);
                word += 1;
                field += 1;
            }
        }
    }
    assert_eq!((word, stored, field), (LOGICAL_WORDS, STORED_WORDS, CODED_WORDS));
}

/// Map a canonical (row-major) trace index `i < TRACE_LEN` to its physical (layer-major) index (`SmallCapsMap.toSigned`).
fn to_physical(i: usize) -> usize {
    for &(i0, t, path, _) in &OPEN_GROUPS {
        let span = t * (1 + path);
        if i >= i0 && i < i0 + span {
            let rel = i - i0;
            let row = rel / (1 + path);
            let slot = rel % (1 + path);
            return i0 + slot * t + row;
        }
    }
    i
}

/// Encode the `FALLBACK_BYTES`-byte fallback proof (`SmallCapsAnswerEncoding.encodeFallback`):
/// reconstructed `RAW_BYTES`-byte raw proof followed by all `TRACE_LEN` oracle answers in canonical (row-major) order.
pub fn encode_fallback(front: &[u8], trace: &fs6::Trace, positions: &[Vec<usize>]) -> Vec<u8> {
    assert_eq!(front.len(), FRONT_BYTES);
    assert_eq!(trace.len(), TRACE_LEN);
    assert_eq!(positions.len(), 3);
    let mut ops: [Vec<u8>; 3] = std::array::from_fn(|_| Vec::new());
    for (k, &(i0, t, path, leaf_b)) in OPEN_GROUPS.iter().enumerate() {
        assert_eq!(positions[k].len(), t);
        let op = &mut ops[k];
        op.reserve(t * (leaf_b + 32 * path));
        for row in 0..t {
            let leaf = &trace[i0 + row].0;
            assert_eq!(leaf.len(), leaf_b);
            op.extend_from_slice(leaf);
            let pos = positions[k][row];
            for lvl in 0..path {
                let q = &trace[i0 + t + lvl * t + row].0;
                assert_eq!(q.len(), 64);
                let sib = if (pos >> lvl) & 1 == 0 { &q[32..64] } else { &q[0..32] };
                op.extend_from_slice(sib);
            }
        }
    }
    let mut out = Vec::with_capacity(FALLBACK_BYTES);
    out.extend_from_slice(&front[0..WEAVE_OFFS[0]]);
    out.extend_from_slice(&ops[0]);
    out.extend_from_slice(&front[WEAVE_OFFS[0]..WEAVE_OFFS[1]]);
    out.extend_from_slice(&ops[1]);
    out.extend_from_slice(&front[WEAVE_OFFS[1]..WEAVE_OFFS[2]]);
    out.extend_from_slice(&ops[2]);
    out.extend_from_slice(&front[WEAVE_OFFS[2]..FRONT_BYTES]);
    assert_eq!(out.len(), RAW_BYTES);
    for i in 0..TRACE_LEN {
        out.extend_from_slice(&trace[to_physical(i)].1);
    }
    assert_eq!(out.len(), FALLBACK_BYTES);
    out
}

/// Pack `(front, payload)` into an unpadded exact-length `SmallCapsS2` proof (`short_front ‖ payload`),
/// falling back to `FALLBACK_BYTES`-byte [`encode_fallback`] if `short_front.len() + payload.len()` lies outside
/// `MIN_PACKED_BYTES..=PACKED_BYTES` or front compression fails.
pub fn pack(front: &[u8], payload: &[u8], trace: &fs6::Trace, positions: &[Vec<usize>]) -> Vec<u8> {
    assert_eq!(front.len(), FRONT_BYTES, "SmallCaps front must be {FRONT_BYTES} bytes");
    assert_eq!(trace.len(), TRACE_LEN, "SmallCaps trace must have {TRACE_LEN} queries");
    let ck = &trace[CK_CHAIN].1;
    if payload.len() <= PAYLOAD_CAP
        && let Some(short_front) = pack_front(front, ck)
        && is_compact_len(short_front.len().saturating_add(payload.len()))
    {
        let mut pi = Vec::with_capacity(short_front.len() + payload.len());
        pi.extend_from_slice(&short_front);
        pi.extend_from_slice(payload);
        debug_assert!(is_compact_len(pi.len()));
        debug_assert_eq!(checkpoint_of(&pi).as_ref(), Some(ck));
        return pi;
    }
    eprintln!(
        "smallcaps: falling back to {FALLBACK_BYTES} B answer-tape proof (payload {} B vs cap {PAYLOAD_CAP} B)",
        payload.len()
    );
    encode_fallback(front, trace, positions)
}
