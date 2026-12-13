# CM results (Sections 4 and 5 of `main_v14.tex`)

This folder is the CM counterpart of `../nonCM_results`: the script, the data files and the table files have the
same names with `CM` added, and the same format.

| File | Content |
|---|---|
| `ellprimaryCM.m` | For every l-adic image G of a CM elliptic curve over Q (the orders of class number one, Tables 2, 3 and 4 of [GJLRY]): the sets of degrees [Q(T):Q] = \|G_N\|/\|H_T\| for T ≅ Z/l^s ⊕ Z/l^N and 0 ≤ s ≤ N, level by level inside the normalizer N_{δ,φ}(Z/l^N), until the degrees stabilize (Theorem 5.17). One prime per run. |
| `ellprimaryCM_Ss_ell<p>.txt` | like `ellprimary_Ss.txt`: `SSCM_<p> := < <label, D, data>, ... >`, where `data[s+1]` lists the degree sets for N = max(s,1), ..., Nmax (Magma can load it). `D` is the discriminant of the CM order, since one label can occur for several orders. |
| `ellprimaryCM_Sslong_ell<p>.txt` | like `ellprimary_Sslong.txt`: `<label, D, data, <t, d_0, M, e, stable, ratios>, <generators>>`, with t the twist of the model for D, d_0 the level of definition, M the invariant of Definition 5.8 (−1 means ∞), e the growth exponent and the stability test of the run |
| `times_ellprimaryCM_Ss_ell<p>.txt` | like `times_ellprimary_Ss.txt`: CPU time per image |
| `ellprimaryCM_ell<p>_OUTPUT.txt` | the printed summary of the run for p: for each image d, M, the checks of Theorem 5.11 and the values g_{s,N}(G), and at the end (section `============ CM, ell = <p> ============`) the tables g^CM_{s,N}(Q,l), m^CM_{s,N}(Q,l) |
| `tables_cm.m` | like `../nonCM_results/tables_noncm.m`: reads the data and prints m^CM_{s,N}(Q,l) and g^CM_{s,N}(Q,l) of Theorem 5.24 (Tables 12 and 13, the values of Table 14, and Remark 5.27) for every computed prime, the images where m does not divide g, and the images attaining the minimal degrees with their CM order and twist. Only Magma is needed, and it takes a few seconds. |
| `tables_cm_OUTPUT.txt` | its output, in the same layout as `../nonCM_results/tables_noncm_OUTPUT.txt` |

The functions of `ellprimaryCM.m` mirror those of `../nonCM_results/ellprimary.m`:

| `ellprimary.m` (non-CM) | `ellprimaryCM.m` (CM) | what it computes |
|---|---|---|
| `aux_Id(p,m,s)` | `aux_IdCM(p,m,s)` | whether the matrix m is the identity mod p^s |
| `aux_Deg(p,v,G,N,s)` | `aux_DegCM(p,v,G,D,N,s)` | \|G_N\|/\|H_T\| for one vector v, from the definition |
| `DegN(p,G,N,s)` | `DegNCM(p,G,D,d,N,s)` | the sorted set of degrees at level N, for one s |
| `nQ(p)` | `nCM(p)` | n(Q,l), resp. n^CM(Q,l) (Definition 5.19) |
| `Degs(G,p,s)` | `DegsCM(G,p,D,d,s,Nmax)` | the row s of the data file |

The CM functions also take D (which gives δ and φ) and d (the level of definition), because G_N is the full
preimage of G inside N_{δ,φ}(Z/l^N), whose kernel of reduction has order l^2 (Lemma 5.4), not inside GL(2,Z/l^N).
`DegNCM` runs over orbit representatives (the functions `DegreesAtLevel` and `LeanDegreesAtLevel`), and every run
checks it against `aux_DegCM` over all vectors at the first levels.

The checks of these files against the paper are in `../verification/verify_cm.m`.

## How to run

The script needs Sutherland's l-adic images code (https://github.com/AndrewVSutherland/ell-adic-galois-images).
`GL2DIR` is the folder that contains its file `gl2.m` (the folder `groups` of that repository).

When a script finishes, Magma stays open at its prompt, so you can keep working with its functions and data (for
example `DegNCM` for one image). Type `quit;` to leave. With `QUIT:=1` on the command line Magma exits by itself,
which is what you want when the output goes to a file. Instead of typing `GL2DIR:=...` and the other options, you
can set them in the SETTINGS block at the top of each script. Each script can also be run from inside Magma, with
`ChangeDirectory("<this folder>");` and then `load "<script>.m";`.

To print the tables from the saved data (a few seconds, only Magma needed), in this folder:

```
magma -b QUIT:=1 tables_cm.m > tables_cm_OUTPUT.txt
```

With `NMAX:=k` it prints all levels N ≤ k computed for every image, instead of N ≤ n^CM(Q,l). From another folder,
add `CMDIR:="/path/to/ell-primary/CM_results"`.

To recompute the data, run one prime at a time. The data files are written in the folder where Magma runs, so run
these commands in this folder to replace the files of the repository. These are the levels used in the paper:

```
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=2 NTARGET:=10 ellprimaryCM.m > ellprimaryCM_ell2_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=3 ellprimaryCM.m > ellprimaryCM_ell3_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=5 NMAX:=4 ellprimaryCM.m > ellprimaryCM_ell5_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=7 NMAX:=4 ellprimaryCM.m > ellprimaryCM_ell7_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=11 NMAX:=3 ellprimaryCM.m > ellprimaryCM_ell11_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=13 NMAX:=3 ellprimaryCM.m > ellprimaryCM_ell13_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=17 NMAX:=2 ellprimaryCM.m > ellprimaryCM_ell17_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=19 NMAX:=2 ellprimaryCM.m > ellprimaryCM_ell19_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=23 NMAX:=2 ellprimaryCM.m > ellprimaryCM_ell23_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ELL:=43 NMAX:=1 ellprimaryCM.m > ellprimaryCM_ell43_OUTPUT.txt
```

In Windows PowerShell 5.1, `>` writes UTF-16, which the verification files cannot read. There, write
`| Out-File -Encoding ascii ellprimaryCM_ell2_OUTPUT.txt` instead of `> ellprimaryCM_ell2_OUTPUT.txt`, and put the
whole `GL2DIR:="..."` argument in single quotes if the path has spaces: `'GL2DIR:="C:/My Folder/groups"'`.

The primes 67 and 163 need no computation (Proposition 5.22).

Levels: l = 2 up to N = 10, l = 3 up to the stabilization level (N ≤ 6, and N = 8 for Δ = −27), l = 5 and 7 up to
N = 4, l = 11 and 13 up to N = 3, l = 17, 19 and 23 up to N = 2, and l = 43 at N = 1.

Run times of the recomputation of 2026-12-10 with Magma V2.25-3 on a Windows desktop (6 threads, up to three runs
at the same time): l = 2 about 35 minutes, l = 3 about 23 minutes, l = 7 about 10 minutes, l = 13 about 5 minutes,
l = 43 about 4 minutes, l = 23 about 3 minutes, l = 11 about 2 minutes, l = 19 about 1 minute, l = 5 and 17 about
30 seconds. Each `_OUTPUT.txt` ends with the time of its run ("Total time"). `tables_cm.m` takes about 2 seconds.

The data files were recomputed with this script on 2026-12-10 and agree, degree set by degree set, with the data
of the earlier script `ellprimaryCM_gsN.m` (in the git history), which had the same degrees in another format.
