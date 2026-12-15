#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
"""Check the 1,620-AND proof's packet selection and binary ranks.

Run with Python 3.12 and a directory containing Candidate.lean and witness.bin.
The witness records a support and its 1,600-bit coefficient vector in 4 and
200 little-endian bytes. This check takes those vectors as input. It does not
evaluate Keccak or invoke Lean.
"""

import argparse
import hashlib
import re
import struct
from pathlib import Path

FULL = (1 << 25) - 1
AXES = tuple(1 << j for j in range(20, 25))
PADDING = [(1 << 20) | (m << 13) for m in (7, 11, 13)]
RECORD = struct.Struct("<I200s")
WITNESS_SHA256 = "3739a74ab96624dbf5da616837bcdf5cff4cc905d02edcc30d166bae663bb73c"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def read_plan(source: str) -> tuple[list[int], int]:
    """Check the layout this script implements and extract the two Lean tables."""
    compact = " ".join(source.split())
    masks = re.findall(r"def lowMasks:List N:=\[([0-9, ]+)\]", compact)
    picks = re.findall(
        r"def pick \(b k:Nat\):=digit 5 ([0-9]+) \(19\*\(b\+1\)\.log2\+k\)%25\b",
        compact,
    )
    require(len(masks) == len(picks) == 1, "expected unique lowMasks and Window.pick")
    # Guard against applying this specialized check to a different layout.
    for fragment in (
        "countBits (k/16) 7+countBits (lowMasks[k%16]?.getD 0) 13)≥17",
        "decide (d≤3 ∨ (d=4 ∧",
        "h≥3 ∨ h=2 ∧ m%1048576≤32832 ∨ m=1105920 ∨ m=1138688 ∨ m=1155072",
        "let nums:=(Array.range 1920).reverse",
        "countBits (addr j) 26≥22",
        "countBits (addr j) 26<22",
        "a[128*i+j]?.getD 0) 12 128",
        "if i<1352 then tap i else 0",
        "tap (1352+576*j+i)",
        "forge 1600 1360 1344 576 raw (extra 0)",
        "for i in [:565] do let m:=ordinary (1355+i)",
        "for j in [:5] do if !m.testBit (20+j) then",
        "let key:=fun x:Nat=> (x>>>20)%16*33554432+33554431-x",
        "a:=a.qsort fun x y=>key x<key y",
        "a[(128*k+j)%390]?.getD 0",
        "if (stem i).testBit (20+j) then pending (lower i j) else 0",
        "lowerAt (i%400) q",
        "sumAt (b+1) 5 (fun j=>know j (pick b k)) 5",
        "reduce 257 256 304 0 (zeta b)",
        "slice data 257 320 0 256",
        "⟨257,19,16,256,0,z0 b,atRow r 16",
    ):
        require(fragment in compact, f"unexpected Lean layout: {fragment}")
    return [int(x) for x in masks[0].split(",")], int(picks[0])


def read_witness(data: bytes, low_masks: list[int]) -> dict[int, int]:
    """Reconstruct the selected supports independently using omitted coordinates."""
    require(len(data) == 1920 * RECORD.size, "expected exactly 1,920 witness records")
    low_full = (1 << 13) - 1
    omissions = [0, 4352, 6144] + [1 << j for j in range(13)]
    require(low_masks == sorted(low_full ^ x for x in omissions), "wrong low masks")

    expected = []
    for high in range(1 << 12):
        for low in low_masks:
            support = (high << 13) | low
            missing = FULL ^ support
            d = missing.bit_count()
            h = (missing >> 20).bit_count()
            eligible = h >= 3 or (h == 2 and missing % (1 << 20) <= 32832)
            if d <= 3 or (d == 4 and (eligible or missing in PADDING)):
                expected.append(support)

    rows = {}
    for i, ((support, raw), want) in enumerate(
        zip(RECORD.iter_unpack(data), expected, strict=True)
    ):
        require(support == want, f"row {i}: support {support} differs from {want}")
        rows[support] = int.from_bytes(raw, "little")
    return rows


def shared_elimination(rows: dict[int, int]) -> dict[int, int]:
    """Use the first available pivot in each of columns 0 through 1,343."""
    ordinary = [s for s in reversed(rows) if s.bit_count() >= 22]
    extra = [s for s in reversed(rows) if s.bit_count() == 21]
    require((len(ordinary), len(extra)) == (1352, 568), "unexpected degree counts")
    require([FULL ^ s for s in extra[:3]] == PADDING, "wrong three padding supports")

    # Only ordinary rows may supply shared pivots. The unused eight slots on
    # the right default to witness index zero in tapAt and never enter remap.
    pool = [rows[s] for s in ordinary] + [0] * 8
    pool += [rows[s] for s in extra] + [rows[next(iter(rows))]] * 8
    for i in range(1344):
        bit = 1 << i
        j = next((k for k in range(i, 1360) if pool[k] & bit), None)
        if j is None:
            raise ValueError(f"no ordinary pivot in column {i}")
        pool[i], pool[j] = pool[j], pool[i]
        pivot = pool[i]
        for k in range(i + 1, len(pool)):
            if pool[k] & bit:
                pool[k] ^= pivot

    low = (1 << 1344) - 1
    require(all(not (v & low) for v in pool[1344:]), "incomplete elimination")
    require(rank(pool[1344:1360]) == 8, "ordinary rank below 1,352")
    return {s: pool[1360 + i] >> 1344 for i, s in enumerate(extra) if i >= 3}


def rank(vectors: list[int]) -> int:
    """Binary elimination from the most significant bit, with no packed arithmetic."""
    basis = {}
    for x in vectors:
        while x:
            top = x.bit_length() - 1
            if top not in basis:
                basis[top] = x
                break
            x ^= basis[top]
    return len(basis)


def packet_table(extra: dict[int, int], encoded: int) -> list[list[int]]:
    """Derive the 19 packet numbers for each possible highest multiplier bit."""
    stems = {s | h for s in extra for h in AXES if not (s & h)}
    require(len(stems) == 390, "expected 390 distinct degree-22 supports")
    erasures = {s ^ h for s in stems for h in AXES if s & h}
    require(erasures == extra.keys(), "wrong set of 565 erasures")

    # Window.shadows orders by bits 20..23, then by decreasing support.
    ordered = sorted(stems, key=lambda s: ((s >> 20) & 15, -s))
    packets = [ordered[i : i + 16] for i in range(0, 390, 16)]
    table = []
    for h in AXES:
        # Score the last packet on its six genuine positions. Prefer lower
        # packet numbers on ties, then store the selected numbers in order.
        scores = [sum(bool(s & h) for s in packet) for packet in packets]
        best = sorted(range(25), key=lambda i: (-scores[i], i))[:19]
        table.append(sorted(best))

    packed = sum(
        k << (5 * (19 * j + i))
        for j, group in enumerate(table)
        for i, k in enumerate(group)
    )
    require(packed == encoded, "regenerated packet table differs from Window.pick")

    # Window.stem uses position modulo 390, so the last ten entries wrap
    # to the start of the list only after packet selection.
    packets[-1].extend(ordered[:10])
    return [[s for k in group for s in packets[k]] for group in table]


def verify(directory: Path) -> None:
    source = (directory / "Candidate.lean").read_text(encoding="utf-8")
    data = (directory / "witness.bin").read_bytes()
    low_masks, encoded = read_plan(source)
    rows = read_witness(data, low_masks)
    extra = shared_elimination(rows)
    selected = packet_table(extra, encoded)
    for mask in range(1, 32):
        vectors = []
        for s in selected[mask.bit_length() - 1]:
            # At degree 22 the ordinary coefficient vanishes on a prospective
            # mask. For x_j times that function only the erasure at j remains.
            x = 0
            for j, h in enumerate(AXES):
                if mask & (1 << j) and s & h:
                    x ^= extra[s ^ h]
            vectors.append(x)
        # The 320-wide slice pads the coefficient matrix after elimination.
        # Only 304 positions participate in the residual rank test.
        require(len(vectors) == 304, f"multiplier {mask}: wrong packet count")
        r = rank(vectors)
        require(r == 256, f"multiplier {mask}: residual rank {r}, expected 256")

    digest = hashlib.sha256(data).hexdigest()
    require(digest == WITNESS_SHA256, "witness digest differs from the published rows")
    print(f"Verified 1,920 rows, SHA-256 {digest}")
    print("Rebuilt all 95 packet indices from 390 supports and 565 erasures.")
    print("All 31 multipliers have rank 1,344 + 256 = 1,600.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="contains Candidate.lean and witness.bin"
    )
    try:
        verify(parser.parse_args().directory)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Verification failed: {error}\n")
