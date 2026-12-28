#!/usr/bin/env python3
"""Standalone zero-float Python verification script (stdlib only) for
`results/stab3-purity-threshold/`.

Independently checks, using exact integer arithmetic directly from the
Lean source files in this directory:
  1. The 15-Pauli-term sharpness witness `xStar` against all 1,080 pure 3-qubit
     stabilizer states (135 Lagrangian subspaces x 8 sign assignments).
  2. The exact degree-8 polynomial `-P_8(u) = -(1-u)(u+7)(u+1)^2(u+3)^4` coefficients.
  3. The exact denominator LCMs, Frobenius norm bounds `||Delta||_F < eps`, and
     total denominator consistency for `B0`, `B1`, and `Proof.lean`.
"""
from __future__ import annotations

import re
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def parse_tree8_ints(line: str) -> dict[int, int]:
    """Parse a Lean `Tree8 ℤ` / `Tree8 Int` / `NatTree8` definition line."""
    expr = line.split(":=", 1)[1].strip()
    tokens = re.findall(r"\(|\)|Tree8\.node|Tree8\.leaf|NatTree8\.node|NatTree8\.leaf|\.node|\.leaf|-?\d+", expr)
    idx = 0

    def pnode():
        nonlocal idx
        if tokens[idx] == "(":
            idx += 1
            res = pnode()
            assert tokens[idx] == ")", f"Expected ')', got {tokens[idx]}"
            idx += 1
            return res
        tag = tokens[idx]
        idx += 1
        if tag.endswith(".leaf"):
            if tokens[idx] == "(":
                idx += 1
                v = int(tokens[idx])
                idx += 1
                assert tokens[idx] == ")"
                idx += 1
            else:
                v = int(tokens[idx])
                idx += 1
            return ("leaf", v)
        assert tag.endswith(".node"), f"Unexpected tag {tag}"
        kids = [pnode() for _ in range(8)]
        return ("node", kids)

    tree = pnode()

    def lookup(k: int) -> int:
        t = tree
        while t[0] == "node":
            t = t[1][k % 8]
            k //= 8
        return t[1]

    return lookup  # type: ignore[return-value]


def parse_def_int(text: str, name: str) -> int:
    m = re.search(rf"^def {re.escape(name)}\s*:\s*(?:ℕ|Nat|ℤ|Int)\s*:=\s*\(?(-?\d+)\)?", text, re.MULTILINE)
    assert m is not None, f"Could not find `def {name}`"
    return int(m.group(1))


def symp_ip(u: int, v: int) -> int:
    ux, uz = u >> 3, u & 7
    vx, vz = v >> 3, v & 7
    w = (ux & vz) ^ (uz & vx)
    return ((w & 1) ^ ((w >> 1) & 1) ^ ((w >> 2) & 1))


def pauli_phase_mod4(u: int, v: int) -> int:
    """Return e in {0,1,2,3} such that P_u P_v = i^e P_{u xor v}."""
    tot = 0
    for q in range(3):
        ux, uz = (u >> (3 + q)) & 1, (u >> q) & 1
        vx, vz = (v >> (3 + q)) & 1, (v >> q) & 1
        # Map (x,z): (0,0)=I, (1,0)=X, (1,1)=Y, (0,1)=Z
        tbl = {
            ((1, 0), (1, 1)): 1, ((1, 1), (0, 1)): 1, ((0, 1), (1, 0)): 1,
            ((1, 1), (1, 0)): 3, ((0, 1), (1, 1)): 3, ((1, 0), (0, 1)): 3,
        }
        tot = (tot + tbl.get(((ux, uz), (vx, vz)), 0)) % 4
    return tot


def check_sharpness_witness() -> None:
    stab_txt = (HERE / "Stab3Purity" / "Stab1080.lean").read_text(encoding="utf-8")
    xline = next(l for l in stab_txt.splitlines() if l.startswith("def xStarTree"))
    xget = parse_tree8_ints(xline)
    xstar = [xget(a) for a in range(63)]
    norm_sq = sum(v * v for v in xstar)
    assert norm_sq == 15, f"Expected ||xStar||^2 = 15, got {norm_sq}"

    # Enumerate all 135 maximal isotropic subspaces (Lagrangians) of F_2^6
    lags = set()
    for g1 in range(1, 64):
        for g2 in range(g1 + 1, 64):
            if symp_ip(g1, g2) != 0:
                continue
            span12 = {0, g1, g2, g1 ^ g2}
            for g3 in range(g2 + 1, 64):
                if g3 in span12 or symp_ip(g1, g3) != 0 or symp_ip(g2, g3) != 0:
                    continue
                sub = frozenset(
                    (a * g1) ^ (b * g2) ^ (c * g3)
                    for a in (0, 1) for b in (0, 1) for c in (0, 1)
                )
                lags.add(sub)
    assert len(lags) == 135, f"Expected 135 Lagrangians, got {len(lags)}"

    max_ov = -10**9
    hit_count = 0
    for sub in sorted(lags, key=lambda s: sorted(s)):
        nz = sorted(x for x in sub if x != 0)
        m1 = nz[0]
        m2 = next(x for x in nz if x != m1)
        m3 = next(x for x in nz if x not in (m1, m2, m1 ^ m2))
        for bits in range(8):
            s1 = 1 if (bits & 1) == 0 else -1
            s2 = 1 if (bits & 2) == 0 else -1
            s3 = 1 if (bits & 4) == 0 else -1
            ov = 0
            for e in range(1, 8):
                a, b, c = e & 1, (e >> 1) & 1, (e >> 2) & 1
                idx = 0
                sgn = 1
                if a:
                    idx = m1
                    sgn *= s1
                if b:
                    ph = pauli_phase_mod4(idx, m2)
                    assert ph in (0, 2)
                    sgn *= s2 * (1 if ph == 0 else -1)
                    idx ^= m2
                if c:
                    ph = pauli_phase_mod4(idx, m3)
                    assert ph in (0, 2)
                    sgn *= s3 * (1 if ph == 0 else -1)
                    idx ^= m3
                ov += sgn * xstar[idx - 1]
            if ov > max_ov:
                max_ov = ov
            if ov == 1:
                hit_count += 1
    assert max_ov == 1, f"Expected max stabilizer overlap = 1, got {max_ov}"
    print(f"[PASS] Sharpness witness: ||x*||^2 = {norm_sq}, max overlap across 1,080 states = {max_ov} (attained at {hit_count} states)")


def check_p8_polynomial() -> None:
    # Multiply -(1-u)(u+7)(u+1)^2(u+3)^4 = (u-1)(u+7)(u+1)^2(u+3)^4
    poly = [1]
    factors = [[-1, 1], [7, 1], [1, 1], [1, 1], [3, 1], [3, 1], [3, 1], [3, 1]]
    for fac in factors:
        nxt = [0] * (len(poly) + len(fac) - 1)
        for i, a in enumerate(poly):
            for j, b in enumerate(fac):
                nxt[i + j] += a * b
        poly = nxt
    expected = [-567, -1404, -756, 780, 1166, 604, 156, 20, 1]
    assert poly == expected, f"P8 mismatch: {poly} != {expected}"
    print(f"[PASS] Exact -P8(u) integer coefficients verified: {poly}")


def parse_tree_or_split(text: str, name: str):
    if f"def {name}_0 " in text:
        subs = [
            parse_tree8_ints(next(l for l in text.splitlines() if l.startswith(f"def {name}_{r} ")))
            for r in range(8)
        ]
        return lambda s: subs[s % 8](s // 8)
    return parse_tree8_ints(next(l for l in text.splitlines() if l.startswith(f"def {name} ")))


def parse_orb_sizes(text: str) -> dict[int, int]:
    m = re.search(r"def orbSizeNat \(a : ℕ\) : ℕ :=\n\s*match a with\n((?:\s*\| [^\n]+\n)+)", text)
    assert m is not None, "Could not find orbSizeNat"
    sizes: dict[int, int] = {}
    default_val = 0
    for line in m.group(1).splitlines():
        m_num = re.match(r"\s*\|\s*(\d+)\s*=>\s*(\d+)", line)
        m_def = re.match(r"\s*\|\s*_\s*=>\s*(\d+)", line)
        if m_num:
            sizes[int(m_num.group(1))] = int(m_num.group(2))
        elif m_def:
            default_val = int(m_def.group(1))
    sizes[-1] = default_val
    return sizes


def check_block_frob_and_consts() -> None:
    proof_txt = (HERE / "Stab3Purity" / "Proof.lean").read_text(encoding="utf-8")
    D_H = parse_def_int(proof_txt, "D_H")
    D_tot = parse_def_int(proof_txt, "D_tot")
    m_B0 = parse_def_int(proof_txt, "m_B0")
    m_B1 = parse_def_int(proof_txt, "m_B1")
    m_H = parse_def_int(proof_txt, "m_H")

    D_Qs = {}
    for blk, M_sym in (("B0", 147), ("B1", 701)):
        constants = "B0KronData" if blk == "B0" else "B1KronConstants"
        kd = (HERE / "Stab3Purity" / f"{constants}.lean").read_text(encoding="utf-8")
        # The vertex sizes, raw rows and symmetric pair tables live in separate modules.
        orb = "\n".join(
            (HERE / "Stab3Purity" / f"{blk}{part}.lean").read_text(encoding="utf-8")
            for part in ("VertexOrbits", "RowOrbits" if blk == "B0" else "RowData", "SymBasis")
        )
        D_P = parse_def_int(kd, "D_P")
        D_R = parse_def_int(kd, "D_R")
        D_Q = parse_def_int(kd, "D_Q")
        D_Delta = parse_def_int(kd, "D_Delta")
        eps_num = parse_def_int(kd, "eps_num")
        eps_den = parse_def_int(kd, "eps_den")
        L_RR = parse_def_int(kd, "L_RR")
        m_RR = parse_def_int(kd, "m_RR")
        m_P = parse_def_int(kd, "m_P")
        m_Delta = parse_def_int(kd, "m_Delta")
        m_Q = parse_def_int(kd, "m_Q")
        assert m_RR * D_R * D_R == L_RR
        assert m_P * eps_den * D_P == eps_num * L_RR
        assert m_Delta * D_Delta == L_RR
        assert m_Q * D_Q == L_RR
        D_Qs[blk] = D_Q

        d_get = parse_tree_or_split(kd, "Delta_Z_tree")
        raw_get = parse_tree_or_split(orb, "rawInfoTree")
        sym_get = parse_tree_or_split(orb, "symInfoTree")
        osizes = parse_orb_sizes(orb)

        def nnz_sym(s: int) -> int:
            si = sym_get(s)
            k1 = si // 4096
            k2 = (si // 2) % 2048
            ri = raw_get(k1)
            a = ri // 16777216
            rcnt = ri % 4096
            osz = osizes.get(a, osizes[-1])
            card = osz * rcnt
            return card if k1 == k2 else 2 * card

        frob_int = sum(nnz_sym(s) * (d_get(s) ** 2) for s in range(M_sym))
        lhs = frob_int * (eps_den ** 2)
        rhs = (eps_num ** 2) * (D_Delta ** 2)
        assert lhs < rhs, f"{blk} Frobenius bound failed!"
        millionths = isqrt((lhs * 10**12) // rhs)
        print(f"[PASS] {blk} exact constants & Frobenius bound: eps = {eps_num}/{eps_den}, ||Delta||_F / eps < 1 (truncated to six places: 0.{millionths:06d})")

    assert m_B0 * D_Qs["B0"] == D_tot
    assert m_B1 * D_Qs["B1"] == D_tot
    assert m_H * D_H == D_tot
    print(f"[PASS] Proof.lean exact denominator consistency verified (D_tot has {len(str(D_tot))} digits)")


def main() -> int:
    check_sharpness_witness()
    check_p8_polynomial()
    check_block_frob_and_consts()
    print("ALL ZERO-FLOAT PYTHON CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
