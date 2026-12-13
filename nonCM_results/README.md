# Non-CM results (Sections 1 to 3 of `main_v14.tex`)

The CM counterpart of this folder is `../CM_results`, with the same files and formats (`ellprimaryCM.m`,
`ellprimaryCM_Ss_ell<p>.txt`, ...).

| File | Content |
|---|---|
| `ellprimary.m` | For every RSZB l-adic image G of a non-CM E/Q (the `examples` list of RSZB, l ≤ 37), the surjective images (called `l.1.0.1` in the data; the RSZB label of GL_2(Z_l) is `1.1.0.1`), and the subgroups of the open cases `25.250.14.1`, `49.147.9.1`, `49.196.9.1`, `121.6655.511.1`: the sets of degrees [Q(T):Q] = \|G_N\|/\|H_T\| for T ≅ Z/l^s ⊕ Z/l^N and 0 ≤ s ≤ N ≤ n(Q,l) |
| `merge_parts.m` | puts the output of `ellprimary.m` together into the three data files below |
| `tables_noncm.m` | reads `ellprimary_Ss.txt` and prints m_{s,N}(Q,l) and g_{s,N}(Q,l) of Theorem 3.1 (Tables 1 to 4) and the images attaining them (the images of Corollary 3.3 and Theorem 3.5). The CM counterpart is `../CM_results/tables_cm.m`. With `UNKNOWN:=1` it also includes the open cases (Table 10). Its `Exceptional()` list is the images with finitely many non-CM points (marked T=0). It is not the set S_l of Theorem 3.5 (see Remark 3.2). |
| `ellprimary_Ss.txt` | `SS := < <label, data>, ... >`, where `data[s+1]` lists the degree sets over N (Magma can load it) |
| `ellprimary_Sslong.txt` | the same, with the generators of each group |
| `times_ellprimary_Ss.txt` | CPU time per image |
| `tables_noncm_OUTPUT.txt` | the tables of Theorem 3.1 (known images only) |
| `tables_noncm_UNKNOWN_OUTPUT.txt` | the same, including the subgroups of the open cases |

Order of the data: the RSZB images in `GL2SortLabels` order, then the eight surjective images, then the subgroups
of the open cases.

The checks of these files against the paper are in `../verification/verify_noncm.m`.

## How to run

When a script finishes, Magma stays open at its prompt, so you can keep working with its functions and data (for example to compute g_{s,N}(G) for one image). Type `quit;` to leave. With `QUIT:=1` on the command line Magma exits by itself, as in the commands below, which is what you want when the output goes to a file.

In Windows PowerShell 5.1, `>` writes UTF-16, which `../verification/verify_noncm.m` cannot read. There, write
`| Out-File -Encoding ascii tables_noncm_OUTPUT.txt` instead of `> tables_noncm_OUTPUT.txt`, and put the whole
`GL2DIR:="..."` argument in single quotes if the path has spaces: `'GL2DIR:="C:/My Folder/groups"'`.

The scripts need Sutherland's l-adic images code (https://github.com/AndrewVSutherland/ell-adic-galois-images).
`GL2DIR` is the folder that contains its files `gl2.m`, `gl2data.m`, `gl2_Qcheck.txt` and `examples.txt` (the
folder `groups` of that repository). `ellprimary.m` and `merge_parts.m` read and write their files in the folder where
Magma runs, so run them from this folder. `tables_noncm.m` can be run from any folder with
`NONCMDIR:="/path/to/ell-primary/nonCM_results"`.

Instead of typing `GL2DIR:=...` and the other options on the command line, you can set them in the SETTINGS block at the top of each script: remove the `//` in front of a line and fill in your value. Each script can also be run from inside Magma, with `ChangeDirectory("<this folder>");` and then `load "<script>.m";`.

**In one Magma session** (the simplest way, but it takes a long time, see below):

```
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" ellprimary.m
magma -b QUIT:=1 merge_parts.m
```

**In K Magma sessions at the same time** (faster on a machine with several cores). Open K + 1 terminals in this
folder. In terminal number c (c = 0, 1, ..., K−1) run the first command, and in the last terminal run the second:

```
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" CHUNK:=c NCHUNKS:=K ellprimary.m
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" CHUNK:=extra ellprimary.m
```

When all of them have finished, run

```
magma -b QUIT:=1 NCHUNKS:=K merge_parts.m
```

In both cases `ellprimary.m` writes its output to files ending in `_part...txt`, and `merge_parts.m` makes
`ellprimary_Ss.txt`, `ellprimary_Sslong.txt` and `times_ellprimary_Ss.txt` from them, with the labels in their
original order. Then print the tables:

```
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" tables_noncm.m > tables_noncm_OUTPUT.txt
magma -b QUIT:=1 GL2DIR:="/path/to/gl2" UNKNOWN:=1 tables_noncm.m > tables_noncm_UNKNOWN_OUTPUT.txt
```

Run times with Magma V2.25-3: the full computation takes several hours (the 2-adic images of level 32 take most of
the time). With 12 sessions it took about 4.5 hours. `tables_noncm.m` takes under a minute.

Changes to the scripts compared with the version used for the earlier draft:
- `GL2DIR` is now a required parameter, and nothing else is written into the scripts.
- The main loop ran over an undefined `Labels` (now `labels`) and used `t0` before assigning it.
- The parallel mode `CHUNK`/`NCHUNKS` and `merge_parts.m` are new.
- `tables_noncm.m` (called `Table1_Corollary3.4.m` before 2026-12-01) has the option `UNKNOWN` (the earlier draft had two copies of the folder, with and
  without the open cases).
- 2026-12-10: the setting `QUIT` (exit at the end), `NONCMDIR` for `tables_noncm.m`, a clear stop when `CHUNK` is
  given without `NCHUNKS`, and the references are to `main_v14.tex`.
