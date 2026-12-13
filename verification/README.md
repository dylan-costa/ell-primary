# Verification

Two Magma files check every computational claim of the paper `main_v14.tex`.

| File | What it checks | Needs Sutherland's code | Time |
|---|---|---|---|
| `verify_noncm.m` | Sections 1 to 3 and the Appendix (non-CM curves) | yes | about 15 seconds |
| `verify_cm.m` | Sections 4 and 5 (CM curves) | no | about 3 minutes |

Times measured on 2026-12-10 with Magma V2.25-3 on a Windows desktop (6 threads). `verify_cm.m` spends almost all of its
time in Part A, which tries every matrix and every vector modulo l^n.

## What you need

1. **Magma** (tested with V2.25-3).
2. **Sutherland's l-adic images code** (Rouse, Sutherland, Zureick-Brown), for `verify_noncm.m` only. Download it from
   https://github.com/AndrewVSutherland/ell-adic-galois-images and put it anywhere on your computer. You will give
   Magma the folder that contains `gl2.m`, `gl2data.m`, `gl2_Qcheck.txt` and `examples.txt` (the folder `groups`
   of that repository).

## How to run

Open a terminal in this folder (`verification`) and type

```
magma -b QUIT:=1 GL2DIR:="/path/to/the/folder/with/gl2.m" verify_noncm.m
magma -b QUIT:=1 verify_cm.m
```

`QUIT:=1` makes Magma exit when the file is done. Without it Magma stays open at its prompt, so you can keep
working with the functions and data of the file (type `quit;` to leave). To save the output, add
`> verify_noncm_OUTPUT.txt` (in Windows PowerShell 5.1: `| Out-File -Encoding ascii verify_noncm_OUTPUT.txt`).

On Windows a path looks like `GL2DIR:="C:/Users/you/ell-adic-galois-images/groups"`. In PowerShell, if the path
contains spaces, put the whole argument in single quotes: `'GL2DIR:="C:/My Folder/groups"'`. If `magma` is not on
your PATH, type the full path of the Magma program instead of `magma`.

The files read the data in `../nonCM_results` and `../CM_results`. To run them from another folder, add
`NONCMDIR:="/path/to/ell-primary/nonCM_results"` (for `verify_noncm.m`) or `CMDIR:="/path/to/ell-primary/CM_results"`
(for `verify_cm.m`). Without the data the file stops at once with a message saying which setting to give.

Instead of typing these settings every time, you can open the file, find the SETTINGS block at the top, remove the
`//` in front of a line and put your value there. Both files can also be run from inside Magma:
`ChangeDirectory("/path/to/ell-primary/verification");` and then `load "verify_noncm.m";`.

## What the output looks like

Each claim of the paper gets one line, which starts with `PASS` or `FAIL`. Then comes the result in the paper and
what was computed. For example

```
PASS Theorem 3.1 (newmain2), Table 2 (ex3): g_{s,N}(Q,3) : all 9 entries match
PASS Lemma 5.6 (lem-kernelstabilizer) : l <= 5, l^N <= 125, 13 orders: 939900 (v, k) checks, 0 failures
```

The numbers (Theorem 3.1, Lemma 5.6, Table 2) are the numbers in the PDF of `main_v14.tex`. The name in brackets
is the LaTeX label. The last line gives the totals. A correct run ends with

```
Non-CM part of the paper: 56 passed, 0 failed
CM part of the paper: 84 passed, 0 failed
```

The outputs of the last run are in `verify_noncm_OUTPUT.txt` and `verify_cm_OUTPUT.txt`.

## What is checked, and how

**`verify_noncm.m`.** Part A reads the degree data `../nonCM_results/ellprimary_Ss.txt`. For every l-adic image
of a non-CM elliptic curve over Q (and the subgroups of the open cases) it lists the degrees [Q(T):Q] for
T = E[l^s] + <P>. From these sets the file recomputes:
- the number of images (Theorem 2.2) and the surjective case (Theorem 2.1)
- Tables 1 to 10, Theorem 1.2 and the chart of Example 1.3
- Corollaries 3.3 and 3.4, including the case l = 13
- Theorem 3.5: every bound, the exceptional images and their exact degrees from the proof (|G_1| = 96, 72, 36, 18 for l = 7,
  240 for l = 11, 288 for l = 13), the images that attain the bounds, and Remark 3.2
- the open cases of Remarks 2.4 and 3.6 (levels 25, 49 and 121)
- the minimal degrees of Remark 5.27
- the printed tables in `../nonCM_results/tables_noncm_OUTPUT.txt`

Part B works with explicit curves and uses Sutherland's code. It checks:
- the curves 54.b2 and 54.b3 of Example 1.1
- the exceptional j-invariants and the j-maps of Theorems 1.2 and 3.5
- the model of X_ns^+(11)
- the smaller images inside the exceptional groups
- every family E_t of Tables 17 and 19
- the example after Table 17 and the models of Table 18 (LMFDB 11.a3 and 17.a4)

**`verify_cm.m`.** Part A checks the lemmas and examples of Sections 5.1 to 5.4 straight from the definitions.
For every matrix of the normalizer N_{δ,φ}(Z/l^n) and every vector modulo l^n, at small levels and for all 13
orders of class number one, it checks:
- Lemmas 5.1, 5.2 (with the "if and only if" over all a, b, and the last statement), 5.4, 5.6, 5.9 and 5.10
- Theorem 5.11, Lemma 5.12 and Theorem 5.17
- Proposition 5.21 for N = 1 and Theorem 5.30 for Δ = −16, s = N = 1 (the group N_{δ,φ}(Z/2))
- Proposition 5.22
- Examples 5.5 (with the trace argument), 5.7, 5.13 and 5.14

Part B reads the CM degree data in `../CM_results/` (the files `ellprimaryCM_Ss_ell<p>.txt` and
`ellprimaryCM_Sslong_ell<p>.txt`) and checks:
- Theorem 4.2, Table 11, Definition 5.19, and the invariant M stored with every image (Lemmas 5.9, 5.10)
- Corollaries 5.16 (including the case M = 0) and 5.18, and Theorem 5.17
- Propositions 5.21 and 5.22
- Tables 12 to 16
- Theorem 5.24 (with its proof and Remark 5.25), for l = 2 and 3 up to N = 30 and for every prime 5 ≤ l < 20000
- Remarks 5.26 and 5.27, Corollaries 5.28 and 5.29, and Theorem 5.30

Part C checks the explicit CM curves of Sections 4 and 5, that every (order, twist) in the data gives a curve
with CM by that order, and that the tables printed by `../CM_results/tables_cm.m` agree with the data.

`VERIFICATION_REPORT.md` lists every result of the paper with the line that checks it.

The Lean 4 proofs of the algebraic lemmas are in `../formalization` (see its README). They are a separate check
and do not use Magma.
