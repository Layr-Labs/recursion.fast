import LvmSchedule
import PackedBundle0037

section ScopeLvmSchedLit


/-! # `phases P20` as a literal (GOLF-MID)

The `decide +kernel` checks over `P20`'s schedule (`qcItems_P20`, `stA_P20`, `blocks_segs`, `phB20`,
`midItems_noPosB`) each rebuilt the 2,489 items of `phases P20` from `smp`/`rd`/`sumcheckI`/… (2.6M kernel
heartbeats, ≈ 0.6 s, each). They rewrite with `phases_P20_lit` instead and read the literal: one kernel comparison
here (≈ 3.6M heartbeats), about 1.3M heartbeats saved per check. -/

namespace Lvm

/-- The items of phase `.commit` at `P20`. -/
def ph20_commit : List Item := [
    .cap 8 ⟨.main, 0⟩]

/-- The items of phase `.bus` at `P20`. -/
def ph20_bus : List Item := [
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample,
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 3, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 4, .read 4, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 1, .sample, .sample, .read 44, .sample, .read 1, .sample, .sample, .sample, .sample, .sample, .read 2,
    .sample, .read 12, .sample, .sample, .sample, .read 4, .sample, .read 4, .sample, .read 12, .sample, .sample,
    .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 12, .sample, .sample,
    .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4,
    .sample, .read 12, .sample, .sample, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4,
    .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 12, .sample, .sample,
    .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4,
    .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 4, .sample, .read 12, .sample, .sample,
    .read 1]

/-- The items of phase `.tables` at `P20`. -/
def ph20_tables : List Item := [
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 633]

/-- The items of phase `.tape` at `P20`. -/
def ph20_tape : List Item := [
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample,
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .read 25, .sample, .sample, .sample,
    .sample, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample,
    .read 3, .sample]

/-- The items of phase `.wire` at `P20`. -/
def ph20_wire : List Item := [
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 1, .read 2, .sample, .read 2, .sample, .read 64, .sample, .sample,
    .sample, .sample, .sample, .sample]

/-- The items of phase `.ks` at `P20`. -/
def ph20_ks : List Item := [
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample,
    .sample, .read 25, .sample, .sample, .sample, .sample, .sample, .sample, .read 1, .read 47, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 47, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 47,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3,
    .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 3, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 1, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 64, .sample, .sample, .sample, .sample, .sample,
    .sample]

/-- The items of phase `.ksLink` at `P20`. -/
def ph20_ksLink : List Item := [
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample,
    .sample, .sample, .sample, .sample, .sample, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 4]

/-- The items of phase `.openMain` at `P20`. -/
def ph20_openMain : List Item := [
    .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .cap 7 ⟨.main, 1⟩, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample,
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .read 1, .read 2, .sample,
    .read 1, .sample, .positions ⟨.main, 0⟩, .sample, .opening ⟨.main, 0⟩, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .cap 7 ⟨.main, 2⟩, .sample, .sample, .sample, .sample, .sample,
    .sample, .sample, .sample, .sample, .sample, .sample, .sample, .sample, .read 1, .read 2, .sample, .read 1,
    .sample, .positions ⟨.main, 1⟩, .sample, .opening ⟨.main, 1⟩, .read 2, .sample, .read 2, .sample, .read 2,
    .sample, .read 2, .sample, .read 2, .read 512, .sample, .read 1, .sample, .positions ⟨.main, 2⟩, .sample,
    .opening ⟨.main, 2⟩, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample,
    .read 2, .sample, .read 2, .sample, .read 2, .sample, .read 2, .sample]

/-- **`phases P20`**, phase by phase (`phases_P20_lit`). -/
def phases20 : List (Phase × List Item) :=
  [(.commit, ph20_commit),
   (.bus, ph20_bus),
   (.tables, ph20_tables),
   (.tape, ph20_tape),
   (.wire, ph20_wire),
   (.ks, ph20_ks),
   (.ksLink, ph20_ksLink),
   (.openMain, ph20_openMain)]

/-- **The phases at `P20` are `phases20`** (one kernel evaluation of `phases P20` and one comparison). -/
theorem phases_P20_lit : phases P20 = phases20 := by decide +kernel

end Lvm

end ScopeLvmSchedLit

section ScopeLvmKS14Layout
-- New for lvm2 (CR-K, KS14): where `KS` takes its messages from, and the one definition of the `C_main`
-- words the node program reads `KS`'s output and `X` lanes from.



/-!
# KS14: the split of `KS`'s message rows

`KS` has `2^ksLog` rows. Rows `j < ksSplit p` take their message lanes from the stream columns
`M_l[j]`; rows `j ≥ ksSplit p` take them from `X_l[j − ksSplit p]`, 17 columns of `2^ksXLog p` words. (M′,
`S2GM`: both are `C_main`'s stream block `S`, column `l` at `S + l·2^recRowsLog`; `X_l` is its rows from the
split.) The rows from the split are a subcube: their top `ksLog − ksXLog` bits are all one,
so V_S's selector is the product of those coordinates of `ρ'`.

* KS14 (`ksLog ≤ recRowsLog`, `P20`): `X` has `2^(ksLog − 4)` rows, the split is `2^14 − 2^10 = 15,360`,
  the selector `x₁₃x₁₂x₁₁x₁₀`.
* v1's layout (`ksLog = recRowsLog + 1`, `P8`): `X` has `2^recRowsLog` rows, the split is `2^recRowsLog`,
  the selector `x_r` (one variable).

**`ksYW20 l i`**, **`ksXW20 l i`**: the `C_main` word of `KS`'s output lane `l < 14` (slot `50 + l`) and
of `X_l`, row `i`, at `P20`. Every input bundle of the node program over these columns starts at one
of them (`ys`: `ksYW20 l (ksSplit P20)`, `md`: `ksYW20 l (spongeBlocks P20 − 1)`, `xs`: `ksXW20 l 0`).
-/

set_option autoImplicit false

namespace Lvm

/-- `X`'s rows (log): `ksLog − 4` under KS14 (`ksLog ≤ recRowsLog`), else `recRowsLog`. -/
def ksXLog (p : Params) : Nat := if p.ksLog ≤ p.recRowsLog then p.ksLog - 4 else p.recRowsLog

/-- **The first `KS` row whose message comes from `X`**: `2^ksLog − 2^ksXLog`. -/
def ksSplit (p : Params) : Nat := 2 ^ p.ksLog - 2 ^ ksXLog p

theorem ksXLog_P20 : ksXLog P20 = 9 := by decide

theorem ksSplit_P20 : ksSplit P20 = 7680 := by decide

theorem ksXLog_P8 : ksXLog P8 = 10 := by decide

theorem ksSplit_P8 : ksSplit P8 = 15360 := by decide

namespace CMain

/-- **`KS`'s output lane `l < 14`, row `i`, at `P20`**: `KS` slot `50 + l` of the `KS` block. -/
def ksYW20 (l i : Nat) : Nat := ksOff20 + 2 ^ P20.ksLog * (50 + l) + i

/-- **`X_l`'s row `i` at `P20`** (`KS` row `ksSplit P20 + i`'s message lane `l`; M′, `S2GM`: row
`ksSplit P20 + i` of the stream block's column `l`, so the column stride is `2^recRowsLog`). -/
def ksXW20 (l i : Nat) : Nat := xOff20 + l * 2 ^ P20.recRowsLog + i

/-- **The stream block's column `c`, row `i`, at `P20`** (M′: `C_rec`'s old word `c·2^14 + i`). -/
def sW20 (c i : Nat) : Nat := sOff20 + c * 2 ^ P20.recRowsLog + i

theorem ksYW20_eq (l i : Nat) : ksYW20 l i = 5242880 + 8192 * (50 + l) + i := rfl

theorem ksXW20_eq (l i : Nat) : ksXW20 l i = 5774848 + l * 16384 + i := rfl

theorem sW20_eq (c i : Nat) : sW20 c i = 5767168 + c * 16384 + i := rfl

end CMain

end Lvm

end ScopeLvmKS14Layout
