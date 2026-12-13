//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// verify_cm.m
//
// Checks every computational claim of the CM part of the paper (main_v14.tex, Sections 4 and 5).
//
// HOW TO RUN. Open a terminal in this folder (verification) and type
//
//     magma -b verify_cm.m
//
// or, from inside Magma:  ChangeDirectory("/path/to/ell-primary/verification");  load "verify_cm.m";
// To run it from another folder, set CMDIR (see the SETTINGS below).
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
//
// This file does NOT need Sutherland's l-adic images code. It uses only Magma itself and the data in
// ../CM_results (the files ellprimaryCM_Ss_ell<p>.txt and ellprimaryCM_Sslong_ell<p>.txt made by
// ../CM_results/ellprimaryCM.m, and tables_cm_OUTPUT.txt made by ../CM_results/tables_cm.m).
//
// WHAT IT PRINTS. One line per claim of the paper, of the form
//     PASS <result in the paper> : <what was computed>      or      FAIL <result> : <what was computed>
// and at the end the number of PASS and FAIL lines. A correct run ends with "0 failed".
// Numbers such as "Lemma 5.6" are the numbers in main_v14.pdf. The name in brackets is the LaTeX label.
// For the run time see README.md. Most of the time goes into Part A, which checks the lemmas of
// Section 5 by trying every matrix and every vector modulo l^n.
//
// -----------------------------------------------------------------------------------------------
// SETTINGS. You can give this on the command line (magma -b CMDIR:="/path/to/CM_results" verify_cm.m),
// or instead remove the // in front of the line below and fill in your value.
//
// CMDIR := "/path/to/ell-primary/CM_results";   // the folder with the CM data (default: ../CM_results)
// -----------------------------------------------------------------------------------------------
//
// CONVENTIONS. A 2x2 matrix [[a,b],[c,d]] modulo m is stored as the sequence [a, b, c, d], and it acts on
// column vectors v = [alpha, beta]. For an order of discriminant D and a prime l, the Cartan matrices are
// a Id + b J = [[a + b phi, b], [delta b, a]], and the other half of the normalizer consists of the matrices
// [[-a, b], [a phi - delta b, a]] (as in Lemmas 5.1 and 5.2), with a^2 + a b phi - delta b^2 a unit mod l.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////

SetColumns(0);
T0 := Realtime();
R := [];                       // the results, true or false, in order

procedure Report(~R, ok, name, detail)
    Append(~R, ok);
    if detail eq "" then
        printf "%o %o\n", ok select "PASS" else "FAIL", name;
    else
        printf "%o %o : %o\n", ok select "PASS" else "FAIL", name, detail;
    end if;
end procedure;

INF := -1;                     // stands for "infinity" (the value M = oo)
DISCS := [-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163];   // the 13 orders of class number one
FUND := [-3, -4, -7, -8, -11, -19, -43, -67, -163];                          // their fields
RAMIFIED := {7, 11, 19, 43, 67, 163};

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// Helper functions
//////////////////////////////////////////////////////////////////////////////////////////////////////////////

// delta and phi of the normalizer N_{delta,phi} for the order of discriminant D (Theorem 4.1), modulo m = l^n.
function DeltaPhi(D, l, m)
    f := D in {-12, -16, -28} select 2 else (D eq -27 select 3 else 1);
    DK := D div f^2;
    if D mod 4 eq 0 then return (D div 4) mod m, 0; end if;
    if l eq 2 then return (((DK - 1) * f^2) div 4) mod m, f mod m; end if;
    return (D * Modinv(4, m)) mod m, 0;
end function;

// Delta(alpha, beta) = beta^2 + alpha beta phi - delta alpha^2.
function Delta(al, be, de, ph) return be^2 + al*be*ph - de*al^2; end function;

// nu_l(x), but at most cap (so x = 0 gives cap).
function Nu(x, l, cap)
    k := 0;
    while k lt cap and x mod l eq 0 do x := x div l; k +:= 1; end while;
    return k;
end function;

function IsUnit(x, l) return x mod l ne 0; end function;
function Cartan(a, b, de, ph, m) return [(a + b*ph) mod m, b mod m, (de*b) mod m, a mod m]; end function;
function NonCartan(a, b, de, ph, m) return [(-a) mod m, b mod m, (a*ph - de*b) mod m, a mod m]; end function;
function Act(g, v, m) return [(g[1]*v[1] + g[2]*v[2]) mod m, (g[3]*v[1] + g[4]*v[2]) mod m]; end function;
function Mul(g, h, m)
    return [(g[1]*h[1] + g[2]*h[3]) mod m, (g[1]*h[2] + g[2]*h[4]) mod m,
            (g[3]*h[1] + g[4]*h[3]) mod m, (g[3]*h[2] + g[4]*h[4]) mod m];
end function;
function IsIdentityMod(g, k) return (g[1]-1) mod k eq 0 and g[2] mod k eq 0 and g[3] mod k eq 0 and (g[4]-1) mod k eq 0; end function;
function Primitive(l, m) return [[x, y] : x in [0..m-1], y in [0..m-1] | IsUnit(x, l) or IsUnit(y, l)]; end function;
function Legendre(a, l) return LegendreSymbol(a mod l, l); end function;

// The normalizer N_{delta,phi}(Z/l^n): the set of Cartan matrices and the set of the other matrices.
function Normalizer(D, l, n)
    m := l^n; de, ph := DeltaPhi(D, l, m);
    C := {}; NC := {};
    for a in [0..m-1] do
        for b in [0..m-1] do
            if IsUnit(a^2 + a*b*ph - de*b^2, l) then
                Include(~C, Cartan(a, b, de, ph, m)); Include(~NC, NonCartan(a, b, de, ph, m));
            end if;
        end for;
    end for;
    return C, NC;
end function;

// The image G_n (as a set of matrices mod l^n) of: the full normalizer (kind "N"), or, for l odd dividing D,
// the index 2 subgroups N_r^(2) (kind "r2") and N_r^(2)' (kind "r2p") of Proposition 5.22.
function Group(D, l, n, kind)
    m := l^n; de, ph := DeltaPhi(D, l, m);
    G := {};
    for a in [0..m-1] do
        for b in [0..m-1] do
            if not IsUnit(a^2 + a*b*ph - de*b^2, l) then continue; end if;
            if kind eq "N" then
                Include(~G, Cartan(a, b, de, ph, m)); Include(~G, NonCartan(a, b, de, ph, m));
            else
                if Legendre(a, l) eq 1 then Include(~G, Cartan(a, b, de, ph, m)); end if;
                if Legendre(kind eq "r2" select -a else a, l) eq 1 then Include(~G, NonCartan(a, b, de, ph, m)); end if;
            end if;
        end for;
    end for;
    return Setseq(G);
end function;

// For T = E[l^s] + <P>, the degree [F(T):F] = |G_n| / |H_T| for every point P of exact order l^n, returned as
// an associative array (coordinates of P) -> degree. H_T is the stabilizer of P inside the kernel K of reduction
// mod l^s, so |G_n|/|H_T| = [G_n : K] times the size of the orbit of P under K. We compute each orbit once.
function BruteDegreesCM(G, l, n, s)
    m := l^n;
    K := [g : g in G | IsIdentityMod(g, l^s)];
    idx := #G div #K;
    A := AssociativeArray();
    for v in Primitive(l, m) do
        if IsDefined(A, v) then continue; end if;
        O := {Act(g, v, m) : g in K};
        for w in O do A[w] := idx * #O; end for;
    end for;
    return A;
end function;

function Values(A) return {A[k] : k in Keys(A)}; end function;

function EndsWith(str, suf) return #str ge #suf and str[#str-#suf+1..#str] eq suf; end function;
function StartsWith(str, pre) return #str ge #pre and str[1..#pre] eq pre; end function;

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// PART A. The lemmas and examples of Sections 5.1 to 5.4, checked from the definitions by trying every
// matrix and every vector modulo l^n. Nothing in this part uses the results of the paper.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
print "==== Part A: lemmas and examples of Sections 5.1-5.4, from the definitions ====";

// ----------------------------------------------------------------------------------------------------------
// Lemma 5.1 (lem-cartanstabilizer) and Lemma 5.2 (lem-noncartanstabilizer). For every primitive v modulo
// m = l^n and every matrix of the normalizer, the matrix fixes v exactly when the conditions of the lemma
// hold. Also the number of fixing Cartan matrices (Lemma 5.1) and when a fixing non-Cartan matrix exists
// (Lemma 5.2). All l^n <= 49 with l <= 7, all 13 orders.
// ----------------------------------------------------------------------------------------------------------
nC := 0; nN := 0; bad := 0;
for l in [2, 3, 5, 7] do
    for n in [1..6] do
        m := l^n;
        if m gt 49 then break; end if;
        for D in DISCS do
            de, ph := DeltaPhi(D, l, m);
            AB := [[a, b] : a in [0..m-1], b in [0..m-1] | IsUnit(a^2 + a*b*ph - de*b^2, l)];
            ABALL := [[a, b] : a in [0..m-1], b in [0..m-1]];
            for v in Primitive(l, m) do
                al := v[1]; be := v[2];
                Dl := Delta(al, be, de, ph) mod m;
                nun := Nu(Dl, l, n);
                // the Cartan matrices a Id + b J
                count := 0;
                if IsUnit(be, l) then
                    bi := Modinv(be, m);
                    tw := (be*ph - 2*de*al) mod l eq 0;
                    for ab in AB do
                        a := ab[1]; b := ab[2];
                        fixes := ((a + b*ph)*al + b*be - al) mod m eq 0 and (de*b*al + a*be - be) mod m eq 0;
                        crit := (a - 1 + b*al*de*bi) mod m eq 0 and (b*Dl) mod m eq 0 and (b*(be*ph - 2*de*al) + be) mod l ne 0;
                        nC +:= 1;
                        if fixes ne crit then bad +:= 1; end if;
                        if fixes then count +:= 1; end if;
                    end for;
                else
                    ai := Modinv(al, m);
                    tw := (al*ph + 2*be) mod l eq 0;
                    for ab in AB do
                        a := ab[1]; b := ab[2];
                        fixes := ((a + b*ph)*al + b*be - al) mod m eq 0 and (de*b*al + a*be - be) mod m eq 0;
                        crit := (a - 1 + b*(al*ph + be)*ai) mod m eq 0 and (b*Dl) mod m eq 0 and (b*(al*ph + 2*be) - al) mod l ne 0;
                        nC +:= 1;
                        if fixes ne crit then bad +:= 1; end if;
                        if fixes then count +:= 1; end if;
                    end for;
                end if;
                expect := (tw or nun lt n) select l^nun else (l-1)*l^(n-1);
                if count ne expect then bad +:= 1; end if;
                // the other matrices [[-a, b], [a phi - delta b, a]], for ALL a, b: in main_v14 the unit
                // condition is not part of the "if and only if" of Lemma 5.2 (it follows, see below)
                found := false;
                for ab in ABALL do
                    a := ab[1]; b := ab[2];
                    fixes := (-a*al + b*be - al) mod m eq 0 and ((a*ph - de*b)*al + a*be - be) mod m eq 0;
                    if IsUnit(be, l) then
                        crit := (b - (a + 1)*al*Modinv(be, m)) mod m eq 0 and (a*Dl - (be^2 + de*al^2)) mod m eq 0;
                    else
                        crit := (a + 1 - b*be*Modinv(al, m)) mod m eq 0 and (b*Dl - al*(2*be + ph*al)) mod m eq 0;
                    end if;
                    nN +:= 1;
                    if fixes ne crit then bad +:= 1; end if;
                    if fixes then found := true; end if;
                end for;
                x := IsUnit(be, l) select be^2 + de*al^2 else 2*be + ph*al;
                if found ne (nun le Nu(x mod m, l, n)) then bad +:= 1; end if;
            end for;
        end for;
    end for;
end for;
Report(~R, bad eq 0, "Lemma 5.1 (lem-cartanstabilizer) and Lemma 5.2 (lem-noncartanstabilizer): which matrices fix v, how many, and when one exists",
    Sprintf("all l^n <= 49, l <= 7, 13 orders: %o Cartan and %o non-Cartan (matrix, v) pairs, %o failures", nC, nN, bad));

// ----------------------------------------------------------------------------------------------------------
// The last statement of Lemma 5.2: a matrix [[-a, b], [a phi - delta b, a]] that fixes a primitive v has
// a^2 + a b phi - delta b^2 = 1 mod l, that is, determinant -1 mod l. All a, b (no unit condition), l^n <= 27.
// ----------------------------------------------------------------------------------------------------------
cnt := 0; bad := 0;
for l in [2, 3, 5, 7] do
    for n in [1..5] do
        m := l^n;
        if m gt 27 then break; end if;
        for D in DISCS do
            de, ph := DeltaPhi(D, l, m);
            for v in Primitive(l, m) do
                for a in [0..m-1] do
                    for b in [0..m-1] do
                        h := NonCartan(a, b, de, ph, m);
                        if Act(h, v, m) eq v then
                            cnt +:= 1;
                            if (h[1]*h[4] - h[2]*h[3] + 1) mod l ne 0 then bad +:= 1; end if;
                            if (a^2 + a*b*ph - de*b^2 - 1) mod l ne 0 then bad +:= 1; end if;
                        end if;
                    end for;
                end for;
            end for;
        end for;
    end for;
end for;
Report(~R, bad eq 0 and cnt gt 0, "Lemma 5.2 (lem-noncartanstabilizer), last statement: a non-Cartan matrix fixing a primitive v has a^2+ab phi-delta b^2 = 1 and det = -1 mod l",
    Sprintf("l^n <= 27, 13 orders: %o (matrix, v) pairs, %o failures", cnt, bad));

// "Moreover" of Lemma 5.1: in the split cases Delta(1, r) = 0 has solutions r modulo every l^n.
ok := true;
for c in [<-7, 2>, <-28, 2>, <-8, 3>, <-11, 3>, <-3, 7>, <-4, 5>] do
    D, l := Explode(c);
    for n in [1..4] do
        m := l^n; de, ph := DeltaPhi(D, l, m);
        if #[r : r in [0..m-1] | (r^2 + ph*r - de) mod m eq 0] eq 0 then ok := false; end if;
    end for;
end for;
Report(~R, ok, "Lemma 5.1 (lem-cartanstabilizer), Moreover", "in the split cases Delta(1, r) = 0 has solutions modulo l^n, n <= 4");

// ----------------------------------------------------------------------------------------------------------
// Lemma 5.4 (lem-kernelcm): the kernel of reduction N(l^(n+1)) -> N(l^n) consists of Cartan matrices and is
// isomorphic to (Z/l)^2 when l^n >= 3. And Example 5.5 (ex-cmkernel2).
// ----------------------------------------------------------------------------------------------------------
bad := 0; tot := 0;
for l in [2, 3, 5, 7] do
    for n in [1..3] do
        if l^(n+1) gt 343 then break; end if;
        m := l^(n+1);
        for D in DISCS do
            C, NC := Normalizer(D, l, n+1);
            ker := [g : g in C join NC | IsIdentityMod(g, l^n)];
            tot +:= 1;
            if l^n ge 3 then
                ok := #ker eq l^2 and &and [g in C : g in ker]
                      and &and [Mul(g, h, m) eq Mul(h, g, m) : g, h in ker];
                for g in ker do
                    x := [1, 0, 0, 1];
                    for i in [1..l] do x := Mul(x, g, m); end for;
                    if x ne [1, 0, 0, 1] then ok := false; end if;
                end for;
                if not ok then bad +:= 1; end if;
            end if;
        end for;
    end for;
end for;
Report(~R, bad eq 0, "Lemma 5.4 (lem-kernelcm)", Sprintf("the kernel is Cartan and isomorphic to (Z/l)^2 when l^n >= 3; l <= 7, l^(n+1) <= 343, 13 orders: %o cases", tot));

C1, NC1 := Normalizer(-12, 2, 1);
C2, NC2 := Normalizer(-12, 2, 2);
G1 := C1 join NC1; G2 := C2 join NC2;
K := [g : g in G2 | IsIdentityMod(g, 2)];
gamma := [3, 0, 0, 1];
Report(~R, #G1 eq 2 and #G2 eq 16 and #K eq 8 and gamma in K and #C2 eq 8 and not gamma in C2, "Example 5.5 (ex-cmkernel2)",
    Sprintf("D = -12, l = 2: |G_1| = %o, |G_2| = %o, |ker| = %o, gamma in ker, |C(4)| = %o, gamma not Cartan", #G1, #G2, #K, #C2));
// the reason given in main_v14: a Cartan matrix = Id mod 2 has trace 2 mod 4, while gamma = Id mod 2 has trace 0
tr := {(g[1] + g[4]) mod 4 : g in C2 | IsIdentityMod(g, 2)};
Report(~R, tr eq {2} and (gamma[1] + gamma[4]) mod 4 eq 0 and IsIdentityMod(gamma, 2), "Example 5.5 (ex-cmkernel2), the trace argument",
    Sprintf("traces mod 4 of the Cartan matrices = Id mod 2: %o, trace of gamma = 0", tr));
// Proposition 5.21 (prop-cmsplit2), N = 1, and Theorem 5.30 (thm-cmmainp2), D = -16: the group N(Z/2Z)
C7, NC7 := Normalizer(-7, 2, 1);   de7, ph7 := DeltaPhi(-7, 2, 2);   g7 := NonCartan(1, 0, de7, ph7, 2);
C28, NC28 := Normalizer(-28, 2, 1); de28, ph28 := DeltaPhi(-28, 2, 2); J28 := Cartan(0, 1, de28, ph28, 2); g28 := NonCartan(1, 0, de28, ph28, 2);
C16, NC16 := Normalizer(-16, 2, 1); de16, ph16 := DeltaPhi(-16, 2, 2); J16 := Cartan(0, 1, de16, ph16, 2); g16 := NonCartan(1, 0, de16, ph16, 2);
ok7 := C7 eq {[1, 0, 0, 1]} and C7 join NC7 eq {[1, 0, 0, 1], g7} and g7 eq [1, 0, 1, 1] and Act(g7, [0, 1], 2) eq [0, 1];
ok28 := C28 eq {[1, 0, 0, 1], J28} and g28 eq [1, 0, 0, 1] and C28 join NC28 eq C28 and Act(J28, [1, 1], 2) eq [1, 1];
ok16 := C16 eq {[1, 0, 0, 1], [1, 1, 0, 1]} and g16 eq [1, 0, 0, 1] and #(C16 join NC16) eq 2;
Report(~R, ok7 and ok28, "Proposition 5.21 (prop-cmsplit2), N = 1",
    "N(Z/2Z) = {I, gamma} with gamma fixing (0,1) for D = -7, and {I, J} with J fixing (1,1) for D = -28");
Report(~R, ok16, "Theorem 5.30 (thm-cmmainp2), D = -16, s = N = 1", "N(Z/2Z) = {I, I+J} has order 2 (delta = -4, phi = 0, gamma = I mod 2)");

// ----------------------------------------------------------------------------------------------------------
// Lemma 5.6 (lem-kernelstabilizer): |K_{N,k}| = l^(2(N-k)), and exactly l^min(nu_N(v), N-k) elements of
// K_{N,k} fix v. All l^k >= 3, l <= 5, l^N <= 125, all 13 orders, every primitive v.
// ----------------------------------------------------------------------------------------------------------
bad := 0; tot := 0;
for l in [2, 3, 5] do
    for N in [2..4] do
        m := l^N;
        if m gt 125 then break; end if;
        for D in DISCS do
            de, ph := DeltaPhi(D, l, m);
            C, NC := Normalizer(D, l, N);
            G := Setseq(C join NC);
            for k in [1..N] do
                if l^k lt 3 then continue; end if;
                Kk := [g : g in G | IsIdentityMod(g, l^k)];
                if #Kk ne l^(2*(N-k)) then bad +:= 1; end if;
                orb := BruteDegreesCM(Kk, l, N, 0);            // orbit sizes under K_{N,k}
                for v in Primitive(l, m) do
                    tot +:= 1;
                    if #Kk div orb[v] ne l^Min(Nu(Delta(v[1], v[2], de, ph) mod m, l, N), N - k) then bad +:= 1; end if;
                end for;
            end for;
        end for;
    end for;
end for;
Report(~R, bad eq 0, "Lemma 5.6 (lem-kernelstabilizer)", Sprintf("l <= 5, l^N <= 125, 13 orders: %o (v, k) checks, %o failures", tot, bad));

// ----------------------------------------------------------------------------------------------------------
// Definition 5.8 and Lemmas 5.9, 5.10 (def-cmM, lem-maxelladicvaluation, lem-maxelladicvaluation2): the
// invariant M = max nu_l(Delta(v)). Computed by searching modulo l^12 (a value of 12 means M = oo), and
// compared with the value the lemmas give. Then Remark 5.20 (rem-cmcutoff) for l >= 5.
// ----------------------------------------------------------------------------------------------------------
function MBrute(D, l)
    K := 12; m := l^K; de, ph := DeltaPhi(D, l, m);
    // up to a unit, a primitive v is (1, y) or (x, 1) with l | x, and Delta(x, 1) is then a unit.
    cands := [0];
    for j in [1..K] do
        new := [y0 + t*l^(j-1) : y0 in cands, t in [0..l-1] | Delta(1, y0 + t*l^(j-1), de, ph) mod l^j eq 0];
        if #new eq 0 then return j - 1; end if;
        cands := new;
    end for;
    return INF;
end function;
function MLemma(D, l)
    f := D in {-12, -16, -28} select 2 else (D eq -27 select 3 else 1);
    DK := D div f^2;
    if D mod 4 eq 0 then num := D div 4; ph := 0;
    elif l eq 2 then num := ((DK - 1) * f^2) div 4; ph := f;
    else num := D; ph := 0;
    end if;
    if l eq 2 and ph ne 0 then return num mod 2 eq 1 select 0 else INF; end if;
    t := Valuation(num, l);
    if t mod 2 eq 1 then return t; end if;
    u := num div l^t;
    if l ne 2 then return Legendre(u, l) eq 1 select INF else t; end if;
    case u mod 8:
        when 3, 7: return t + 1;
        when 5: return t + 2;
        when 1: return INF;
    end case;
end function;
MTAB := AssociativeArray();
bad := [];
for l in [2, 3, 5, 7, 11, 13, 17, 19, 23, 43, 67, 163] do
    for D in DISCS do
        MTAB[<l, D>] := MBrute(D, l);
        if MTAB[<l, D>] ne MLemma(D, l) then Append(~bad, <l, D>); end if;
    end for;
end for;
Report(~R, IsEmpty(bad), "Lemmas 5.9, 5.10 (lem-maxelladicvaluation, lem-maxelladicvaluation2): the value of M",
    IsEmpty(bad) select "the lemmas agree with a search mod l^12 for 12 primes and 13 orders" else Sprintf("differ at %o", bad));
bad := [];
for l in [5, 7, 11, 13, 17, 19, 23, 43, 67, 163] do
    for D in DISCS do
        e := D mod l eq 0 select 1 else (Legendre(D, l) eq 1 select INF else 0);
        if MTAB[<l, D>] ne e then Append(~bad, <l, D>); end if;
    end for;
end for;
Report(~R, IsEmpty(bad), "Remark 5.20 (rem-cmcutoff): for l >= 5, M = 0, 1, oo according to the Legendre symbol (D/l)",
    IsEmpty(bad) select "10 primes, 13 orders" else Sprintf("differ at %o", bad));

// ----------------------------------------------------------------------------------------------------------
// Examples 5.7, 5.13, 5.14 (ex-cmavalues, ex-cmstrict, ex-cmavalues2).
// ----------------------------------------------------------------------------------------------------------
G3 := Group(-12, 3, 3, "N");
K31 := [g : g in G3 | IsIdentityMod(g, 3)];
c := #[g : g in K31 | Act(g, [1, 0], 27) eq [1, 0]];
Report(~R, c eq 3 and #Group(-12, 3, 1, "N") eq 12, "Example 5.7 (ex-cmavalues)", Sprintf("D = -12, l = 3, v = (1,0): |G_1| = 12, |K_{3,1} cap S_P| = %o", c));
d := BruteDegreesCM(G3, 3, 3, 1)[[1, 0]];
Report(~R, d eq 324, "Example 5.14 (ex-cmavalues2)", Sprintf("[Q(T):Q] = %o", d));
got := [[], [], []];
for N in [1..4] do
    A := BruteDegreesCM(Group(-8, 3, N, "N"), 3, N, 0);
    for i in [1..3] do Append(~got[i], A[[1, [1, 4, 22][i] mod 3^N]]); end for;
end for;
kap := [Valuation(b^2 + 2, 3) : b in [1, 4, 22]];
table := [[4, 24, 216, 1944], [4, 12, 72, 648], [4, 12, 36, 108]];
Report(~R, got eq table and kap eq [1, 2, 5] and &and [#Group(-8, 3, N, "N") eq 8*9^(N-1) : N in [1..3]],
    "Example 5.13 (ex-cmstrict), the table", Sprintf("degrees for N = 1..4: v=(1,1): %o, v=(1,4): %o, v=(1,22): %o, kappa = %o", got[1], got[2], got[3], kap));
Report(~R, &and [got[i][N] eq (N le kap[i] select 4*3^(N-1) else 8*3^(2*N-2-kap[i])) : i in [1..3], N in [1..4]],
    "Example 5.13 (ex-cmstrict), the formula", "4*3^(N-1) if N <= kappa and 8*3^(2N-2-kappa) if N > kappa");

// ----------------------------------------------------------------------------------------------------------
// Theorem 5.11 (thm-cmbounds), Lemma 5.12 (lem-cmlift) and Theorem 5.17 (thm-cmstab) for the full
// normalizer of each of the 13 orders, for every point P and every s:
//   (i)  if d <= s <= N, [F(T):F] = |G_d| l^(2(N-d) - min(nu_N, N-s));
//   (ii) if s <= d <= N, [F(T):F] is divisible by [F(T_d):F] l^(2(N-d) - min(nu_N, N-d));
//   Lemma 5.12: if nu_N(v) <= (N-1) - max(s,d), the degree at level N is l^2 times the degree at level N-1;
//   Theorem 5.17: if N-1 >= max(s,d) + M, the set of degrees at level N is l^2 times the set at level N-1.
// Here d = 1 for l odd and d = 2 for l = 2. Levels l^N <= 32, 27, 25.
// ----------------------------------------------------------------------------------------------------------
bad := 0; tot := 0;
for c in [<2, 5>, <3, 3>, <5, 2>] do
    l, Nmax := Explode(c);
    d := l eq 2 select 2 else 1;
    for D in DISCS do
        GN := [Group(D, l, N, "N") : N in [1..Nmax]];
        DEG := AssociativeArray();          // DEG[<N, s>] = the degrees at level N for this s
        for N in [1..Nmax] do for s in [0..N] do DEG[<N, s>] := BruteDegreesCM(GN[N], l, N, s); end for; end for;
        Mv := MTAB[<l, D>];
        for N in [1..Nmax] do
            m := l^N; de, ph := DeltaPhi(D, l, m);
            for v in Primitive(l, m) do
                nuN := Nu(Delta(v[1], v[2], de, ph) mod m, l, N);
                for s in [0..N] do
                    deg := DEG[<N, s>][v];
                    tot +:= 1;
                    if d le s and s le N then
                        if deg ne #GN[d] * l^(2*(N-d) - Min(nuN, N-s)) then bad +:= 1; end if;
                    elif s le d and d le N then
                        degd := DEG[<d, s>][[x mod l^d : x in v]];
                        if deg mod (degd * l^(2*(N-d) - Min(nuN, N-d))) ne 0 then bad +:= 1; end if;
                    end if;
                    if N ge 2 and s le N-1 and nuN le (N-1) - Max(s, d) then
                        if deg ne l^2 * DEG[<N-1, s>][[x mod l^(N-1) : x in v]] then bad +:= 1; end if;
                    end if;
                end for;
            end for;
            if Mv ne INF and N ge 2 then
                for s in [0..N-1] do
                    if N - 1 ge Max(s, d) + Mv then
                        tot +:= 1;
                        if Values(DEG[<N, s>]) ne {l^2 * x : x in Values(DEG[<N-1, s>])} then bad +:= 1; end if;
                    end if;
                end for;
            end if;
        end for;
    end for;
end for;
Report(~R, bad eq 0, "Theorem 5.11 (thm-cmbounds), Lemma 5.12 (lem-cmlift), Theorem 5.17 (thm-cmstab) on the full normalizers",
    Sprintf("l^N <= 32, 27, 25 and 13 orders: %o checks, %o failures", tot, bad));

// ----------------------------------------------------------------------------------------------------------
// Proposition 5.22 (prop-cmellodd) from the definitions: |G_1|, and g and m of the degrees, for the full
// normalizer and the index 2 groups N_r^(2), N_r^(2)'. l = 5 with N <= 2, and l = 7, 11 with N = 1.
// ----------------------------------------------------------------------------------------------------------
bad := [];
for l in [5, 7, 11] do
    for D in DISCS do
        kinds := ["N"] cat (D mod l eq 0 select ["r2", "r2p"] else []);
        for kind in kinds do
            for N in (l eq 5 select [1, 2] else [1]) do
                G := Group(D, l, N, kind);
                g1 := #Group(D, l, 1, kind);
                Mv := MTAB[<l, D>];
                leg := Legendre(D, l);
                for s in [0..N] do
                    degs := Values(BruteDegreesCM(G, l, N, s));
                    if s ge 1 then
                        eg := g1 * l^(2*N - 2 - Min(Mv eq INF select 10^6 else Mv, N - s)); em := eg;
                    elif kind eq "N" and leg eq 1 then eg := 2*(l-1)*l^(N-1); em := eg;
                    elif kind eq "N" and leg eq -1 then eg := (l^2-1)*l^(2*N-2); em := eg;
                    elif kind eq "N" then eg := (l-1)*l^(2*N-2); em := eg;
                    elif kind eq "r2" then eg := (l-1)*l^(2*N-2) div 2; em := eg;
                    else eg := (l-1)*l^(2*N-2) div 2; em := (l-1)*l^(2*N-2);
                    end if;
                    eG1 := kind eq "N" select (leg eq 1 select 2*(l-1)^2 else (leg eq -1 select 2*(l^2-1) else 2*l*(l-1))) else l*(l-1);
                    if <GCD(Setseq(degs)), Min(degs), g1> ne <eg, em, eG1> then Append(~bad, <l, D, kind, s, N>); end if;
                end for;
            end for;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Proposition 5.22 (prop-cmellodd), from the definitions",
    IsEmpty(bad) select "|G_1|, g and m for N_s, N_ns, N_r, N_r^(2), N_r^(2)': l = 5 with N <= 2, l = 7, 11 with N = 1" else Sprintf("differ at %o", bad));

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// The degree sets of the CM images for l >= 5, by type (Proposition 5.22). Used in Part B.
//   Ns / Nns: normalizer of a split / non-split Cartan; Ns3 / Nns3: their index 3 subgroups (j = 0);
//   Nr, Nr2A, Nr2B: the ramified normalizer and its two index 2 subgroups (l in {7, 11, 19, 43, 67, 163}).
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
function Types(l)
    T := {};
    for D in FUND do
        k := Legendre(D, l);
        if k eq 1 then Include(~T, "Ns"); elif k eq -1 then Include(~T, "Nns"); end if;
    end for;
    if l mod 9 in {4, 7} then Include(~T, "Ns3"); end if;
    if l mod 9 in {2, 5} then Include(~T, "Nns3"); end if;
    if l in RAMIFIED then T join:= {"Nr", "Nr2A", "Nr2B"}; end if;
    return T;
end function;

function TypeDegrees(l, typ, s, N)
    case typ:
        when "Ns": G1 := 2*(l-1)^2;          when "Ns3": G1 := 2*(l-1)^2 div 3;
        when "Nns": G1 := 2*(l^2-1);         when "Nns3": G1 := 2*(l^2-1) div 3;
        when "Nr": G1 := 2*(l-1)*l;          else G1 := (l-1)*l;
    end case;
    if s ge 1 then
        if StartsWith(typ, "Nns") then js := [0];
        elif StartsWith(typ, "Ns") then js := [0..N-s];
        else js := [0, Min(1, N-s)];
        end if;
        return {G1 * l^(2*N-2-j) : j in js};
    end if;
    q := l^(2*N-2);
    case typ:
        when "Ns":   return {(l-1)^2*q, 2*(l-1)*l^(N-1)} join {2*(l-1)^2*q div l^k : k in [1..N-1]};
        when "Ns3":  return {(l-1)^2*q div 3, 2*(l-1)^2*q div 3, 2*(l-1)*l^(N-1)} join {2*(l-1)^2*q div l^k div 3 : k in [1..N-1]};
        when "Nns":  return {(l^2-1)*q};
        when "Nns3": return {(l^2-1)*q div 3, 2*(l^2-1)*q div 3};
        when "Nr":   return {(l-1)*q*l, (l-1)*q};
        when "Nr2A": return {(l-1)*q*l div 2, (l-1)*q};
        when "Nr2B": return {(l-1)*q*l, (l-1)*q div 2};
    end case;
end function;

// g^CM_{s,N}(Q,l) and m^CM_{s,N}(Q,l) for l >= 5, over all types present at l.
function GM(l, s, N)
    alldeg := &join [TypeDegrees(l, t, s, N) : t in Types(l)];
    return GCD(Setseq(alldeg)), Min(alldeg);
end function;

function GMg(l, s, N) g, m := GM(l, s, N); return g; end function;
function GMm(l, s, N) g, m := GM(l, s, N); return m; end function;

// The same two numbers from the case-by-case closed forms of Theorem 5.24 and Table 14.
function ClosedGM(l, s, N)
    T := Types(l);
    a := "Ns3" in T select 1 else 0;
    b := "Nns3" in T select 1 else 0;
    if l in RAMIFIED then
        if s eq 0 then return (l-1)*l^(N-1) div 2, (N eq 1 select (l-1) div 2 else 2*(l-1)*l^(N-1)); end if;
        g := (l-1)*l^(N+s-2);
        if N eq s then
            if a eq 1 then m := 2*(l-1)^2*l^(2*s-2) div 3;
            elif b eq 1 then m := 2*(l^2-1)*l^(2*s-2) div 3;
            else m := (l-1)*l^(2*s-1);
            end if;
        elif a eq 1 then m := 2*(l-1)^2*l^(N+s-2) div 3;
        elif N eq s + 1 then m := (l-1)*l^(2*s);
        else m := 2*(l-1)^2*l^(N+s-2);
        end if;
        return g, m;
    end if;
    if not "Ns" in T then x := (l^2-1)*l^(2*N-2) div 3^b; return (s eq 0 select x else 2*x), (s eq 0 select x else 2*x); end if;
    if not "Nns" in T then
        if s eq 0 then return 2*(l-1)*l^(N-1), 2*(l-1)*l^(N-1); end if;
        x := 2*(l-1)^2*l^(N+s-2) div 3^a; return x, x;
    end if;
    if s eq 0 then return 2*(l-1)*l^(N-1), 2*(l-1)*l^(N-1); end if;
    g := 4*(l-1)*l^(N+s-2);
    m := (N eq s and b eq 1) select 2*(l^2-1)*l^(2*s-2) div 3 else 2*(l-1)^2*l^(N+s-2) div 3^a;
    return g, m;
end function;

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// PART B. The computed data in ../CM_results: for every CM image G at l, all degree sets [Q(T):Q].
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
print "==== Part B: the CM images and their degree data (../CM_results) ====";
HERE := GetCurrentDirectory();
ChangeDirectory(assigned CMDIR select Sprint(CMDIR) else "../CM_results");
try
  _ := Read("ellprimaryCM_Ss_ell2.txt");
catch err
  ChangeDirectory(HERE);
  error "STOPPED: the CM data files were not found. Run verify_cm.m from the folder verification, or set CMDIR to the folder CM_results (see the SETTINGS at the top).";
end try;
load "ellprimaryCM_Ss_ell2.txt";
load "ellprimaryCM_Ss_ell3.txt";
load "ellprimaryCM_Ss_ell5.txt";
load "ellprimaryCM_Ss_ell7.txt";
load "ellprimaryCM_Ss_ell11.txt";
load "ellprimaryCM_Ss_ell13.txt";
load "ellprimaryCM_Ss_ell17.txt";
load "ellprimaryCM_Ss_ell19.txt";
load "ellprimaryCM_Ss_ell23.txt";
load "ellprimaryCM_Ss_ell43.txt";
SSCM := AssociativeArray();
SSCM[2] := SSCM_2; SSCM[3] := SSCM_3; SSCM[5] := SSCM_5; SSCM[7] := SSCM_7; SSCM[11] := SSCM_11;
SSCM[13] := SSCM_13; SSCM[17] := SSCM_17; SSCM[19] := SSCM_19; SSCM[23] := SSCM_23; SSCM[43] := SSCM_43;
// The lines <"label",D,data,<t,d_0,Mdelta,e,stable,ratios>,<generators>>, of ellprimaryCM_Sslong_ell<p>.txt.
function ReadLongCM(file)
    return [* eval l[1..#l-1] : l in Split(Read(file), "\n") | #l gt 1 and l[1] eq "<" *];
end function;
// RAW[p] lists the images as <D, twist, label, d_0, M, e, stable, ratios, data> (M = Mdelta of Definition 5.8,
// -1 = INF), with data[s+1] the degree sets for N = max(s,1), ... (the layout of ellprimary_Ss.txt).
RAW := AssociativeArray();
for p in Sort(Setseq(Keys(SSCM))) do
    long := ReadLongCM(Sprintf("ellprimaryCM_Sslong_ell%o.txt", p));
    assert #long eq #SSCM[p] and &and [<long[i][1], long[i][2], long[i][3]> eq <SSCM[p][i][1], SSCM[p][i][2], SSCM[p][i][3]> : i in [1..#long]];
    RAW[p] := [* <x[2], x[4][1], x[1], x[4][2], x[4][3], x[4][4], x[4][5], x[4][6], x[3]> : x in long *];
end for;
TABLESCMTXT := Read("tables_cm_OUTPUT.txt");
ChangeDirectory(HERE);

// The degree sets of one data entry, as an associative array <s, N> -> set of degrees.
function DegreeSets(e)
    dat := e[9]; S := AssociativeArray();
    for N in [1..#dat[1]] do
        S[<0, N>] := Seqset(dat[1][N]);
        for s in [1..N] do S[<s, N>] := Seqset(dat[s+1][N-s+1]); end for;
    end for;
    return S, #dat[1];
end function;

// An image: <D, twist, label, d, M, degree sets, top level computed>. Here d = max(d_0, 2) for l = 2, and M is
// the invariant of Definition 5.8 stored in ellprimaryCM_Sslong_ell<p>.txt (INF = -1 means M = oo).
IMG := AssociativeArray();
for p in [2, 3] do
    imgs := [];
    for e in RAW[p] do
        S, Nmax := DegreeSets(e);
        Append(~imgs, <e[1], e[2], e[3], p eq 2 select Max(e[4], 2) else e[4], e[5], S, Nmax>);
    end for;
    IMG[p] := imgs;
end for;
// Lemmas 5.9, 5.10: the value M stored with every image (computed by ellprimaryCM.m) is the one of the lemmas.
bad := [];
for p in Sort(Setseq(Keys(RAW))) do
    for e in RAW[p] do
        if e[5] ne MLemma(e[1], p) then Append(~bad, <p, e[3], e[1]>); end if;
    end for;
end for;
Report(~R, IsEmpty(bad), "Lemmas 5.9, 5.10 (lem-maxelladicvaluation, lem-maxelladicvaluation2), the data",
    IsEmpty(bad) select "the value of M stored with every image of the data (10 primes) is the one the lemmas give" else Sprintf("differ at %o", bad));

// Degree sets beyond the computed levels.
// Split images (M = oo): the closed forms of Proposition 5.21 (l = 2) and of Proposition 5.22 (l = 3).
function SplitOdd(l, s, N)
    if s eq 0 then return {(l-1)^2*l^(2*N-2), 2*(l-1)*l^(N-1)} join {2*(l-1)^2*l^(2*N-2-k) : k in [1..N-1]}; end if;
    return {2*(l-1)^2*l^(2*N-2-j) : j in [0..N-s]};
end function;
function SplitM7(s, N)
    if s eq 0 then return N eq 1 select {1, 2} else {2^(2*N-2), 2^N} join {2^(2*N-1-k) : k in [1..N-1]}; end if;
    return {2^(2*N-1-j) : j in [0..N-s]};
end function;
function SplitM28(s, N)
    if s eq 0 then return N eq 1 select {1, 2} else {2^(2*N-1), 2^N} join {2^(2*N-k-1) : k in [2..N-1]}; end if;
    if s eq 1 then return N eq 1 select {2} else {2^(2*N-1), 2^(N+1)} join {2^(2*N-k-1) : k in [2..N-2]}; end if;
    return {2^(2*N)} join {2^(2*N - Min(nu, N-s)) : nu in [3..N+1]};
end function;
function SplitSet(p, img, s, N)
    if p ne 2 then return SplitOdd(p, s, N); end if;
    return img[1] eq -7 select SplitM7(s, N) else SplitM28(s, N);
end function;
// Other images: Corollaries 5.16 and 5.18 (cor-cmrows, cor-cmcutoff) rebuild every set from N <= n(G) = d + M.
function Extend(p, img, s, N)
    d := img[4];
    if s gt d then return {p^(2*(s-d)) * x : x in Extend(p, img, d, N - (s-d))}; end if;
    n0 := Max(s, d) + img[5];
    return N le n0 select img[6][<s, N>] else {p^(2*(N-n0)) * x : x in img[6][<s, n0>]};
end function;
function DegSetCM(p, img, s, N)
    if IsDefined(img[6], <s, N>) then return img[6][<s, N>]; end if;
    return img[5] ne INF select Extend(p, img, s, N) else SplitSet(p, img, s, N);
end function;
function gG(p, img, s, N) return GCD(Setseq(DegSetCM(p, img, s, N))); end function;
function mG(p, img, s, N) return Min(DegSetCM(p, img, s, N)); end function;
function Matches(lab, pat) return lab eq pat or (EndsWith(pat, "*") and StartsWith(lab, pat[1..#pat-1])); end function;

// Theorem 4.2 (thm-cmclass): 34 images at l = 2 and 28 at l = 3.
Report(~R, #IMG[2] eq 34 and #IMG[3] eq 28, "Theorem 4.2 (thm-cmclass), the number of CM images", Sprintf("%o for l = 2, %o for l = 3", #IMG[2], #IMG[3]));

// Table 11 (tab-cmimages): <discriminants, label pattern, d, M, |G_d|, n(G)> (M = oo is INF, then n(G) = INF too).
TABIMG := AssociativeArray();
TABIMG[2] := [<[-3], "2.0.ns5-1.1.1", 2, 0, 24, 2>, <[-3], "2.0.ns5-2.3.1", 2, 0, 8, 2>,
              <[-11, -19, -27, -43, -67, -163], "2.0.ns5-1.1.1", 2, 0, 24, 2>,
              <[-4], "2.2.ns7-1.1.1", 2, 1, 16, 3>, <[-4], "2.2.ns7-4.2.*", 2, 1, 8, 3>, <[-4], "2.2.ns7-8.2.*", 2, 1, 8, 3>,
              <[-4], "2.2.ns7-4.4.*", 2, 1, 4, 3>, <[-4], "2.2.ns7-16.4.*", 3, 1, 16, 4>, <[-8], "2.3.ns7-1.1.1", 2, 1, 16, 3>,
              <[-8], "2.3.ns7-16.2.*", 3, 1, 32, 4>, <[-12], "2.2.ns5-1.1.1", 2, 2, 16, 4>, <[-16], "2.4.ns7-1.1.1", 2, 3, 16, 5>,
              <[-16], "2.4.ns7-8.2.*", 2, 3, 8, 5>, <[-7], "2.0.s-1.1.1", 2, INF, 8, INF>, <[-28], "2.2.s-1.1.1", 2, INF, 16, INF>];
TABIMG[3] := [<[-3], "3.1.ns-1.1.1", 1, 1, 12, 2>, <[-3], "3.1.ns-3.3.1", 1, 1, 4, 2>, <[-3], "3.1.ns-9.2.*", 1, 1, 6, 2>,
              <[-3], "3.1.ns-9.6.*", 1, 1, 2, 2>, <[-3], "3.1.ns-27.3.*", 2, 1, 36, 3>, <[-3], "3.1.ns-27.6.*", 2, 1, 18, 3>,
              <[-12], "3.1.ns-1.1.1", 1, 1, 12, 2>, <[-12], "3.1.ns-3.2.*", 1, 1, 6, 2>, <[-27], "3.3.ns-1.1.1", 1, 3, 12, 4>,
              <[-27], "3.3.ns-3.2.*", 1, 3, 6, 4>, <[-4, -7, -16, -19, -28, -43, -67, -163], "3.0.ns-1.1.1", 1, 0, 16, 1>,
              <[-8, -11], "3.0.s-1.1.1", 1, INF, 8, INF>];
for p in [2, 3] do
    bad := []; covered := {};
    for row in TABIMG[p] do
        Ds, pat, d, M, Gd, n := Explode(row);
        imgs := [i : i in [1..#IMG[p]] | IMG[p][i][1] in Ds and Matches(IMG[p][i][3], pat)];
        if #imgs eq 0 then Append(~bad, <"no image", pat>); end if;
        for i in imgs do
            Include(~covered, i);
            img := IMG[p][i]; gd := img[6][<img[4], img[4]>];
            nG := img[5] eq INF select INF else img[4] + img[5];
            if <img[4], img[5], Min(gd), nG> ne <d, M, Gd, n> or #gd ne 1 then Append(~bad, <img[1], img[3]>); end if;
        end for;
    end for;
    Report(~R, IsEmpty(bad) and #covered eq #IMG[p], Sprintf("Table 11 (tab-cmimages), l = %o", p),
        IsEmpty(bad) select Sprintf("d, M, |G_d| and n(G) match for all %o images", #IMG[p]) else Sprintf("differ at %o", bad));
end for;

// Remark 5.20 and Definition 5.19 (rem-cmcutoff, def-ncm): n^CM(Q,2) = 5 and n^CM(Q,3) = 4.
for p in [2, 3] do
    n := Max([i[4] + i[5] : i in IMG[p] | i[5] ne INF]);
    Report(~R, n eq (p eq 2 select 5 else 4), Sprintf("Definition 5.19 (def-ncm), n^CM(Q,%o) = %o", p, p eq 2 select 5 else 4), Sprintf("computed %o", n));
end for;

// Corollary 5.16 (cor-cmrows), Theorem 5.17 (thm-cmstab) and Corollary 5.18 (cor-cmcutoff) on every computed set.
for p in [2, 3] do
    b1 := 0; b2 := 0; b3 := 0; t1 := 0; t2 := 0; t3 := 0; b4 := 0; t4 := 0;
    for img in IMG[p] do
        d := img[4]; M := img[5]; Gd := Min(img[6][<d, d>]);
        for key in Keys(img[6]) do
            s, N := Explode(key); S := img[6][key];
            if s ge d then
                t1 +:= 1;
                val := Gd * p^(2*(N-d) - Min(M eq INF select 10^6 else M, N-s));
                if not (GCD(Setseq(S)) eq val and Min(S) eq val) then b1 +:= 1; end if;
                // the last statement of Corollary 5.16: if M = 0, every T has the same degree
                if M eq 0 then
                    t4 +:= 1;
                    if S ne {Gd * p^(2*(N-d))} then b4 +:= 1; end if;
                end if;
            end if;
            if M ne INF and N lt img[7] and N ge Max(s, d) + M then
                t2 +:= 1;
                if {p^2 * x : x in S} ne img[6][<s, N+1>] then b2 +:= 1; end if;
            end if;
            if M ne INF then
                t3 +:= 1;
                if Extend(p, img, s, N) ne S then b3 +:= 1; end if;
            end if;
        end for;
    end for;
    Report(~R, b1 eq 0, Sprintf("Corollary 5.16 (cor-cmrows), l = %o", p), Sprintf("g = m = |G_d| l^(2(N-d)-min(M,N-s)) for s >= d: %o sets", t1));
    Report(~R, b4 eq 0 and t4 gt 0, Sprintf("Corollary 5.16 (cor-cmrows), M = 0, l = %o", p), Sprintf("every T with s >= d has degree |G_d| l^(2(N-d)): %o sets", t4));
    Report(~R, b2 eq 0, Sprintf("Theorem 5.17 (thm-cmstab), l = %o", p), Sprintf("the set at level N+1 is l^2 times the set at level N once N >= max(s,d)+M: %o steps", t2));
    Report(~R, b3 eq 0, Sprintf("Corollary 5.18 (cor-cmcutoff), l = %o", p), Sprintf("every computed set is rebuilt from the levels N <= n(G): %o sets", t3));
    Report(~R, Min([i[7] - (i[4] + i[5]) : i in IMG[p] | i[5] ne INF]) ge 1, Sprintf("the data for l = %o go beyond the cutoff n(G)", p),
        Sprintf("levels computed up to %o", Max([i[7] : i in IMG[p]])));
end for;

// Proposition 5.21 (prop-cmsplit2): the degree sets of 2.0.s-1.1.1 and 2.2.s-1.1.1, and g = m values.
bad := [];
for img in IMG[2] do
    if img[5] ne INF then continue; end if;
    for key in Keys(img[6]) do
        if img[6][key] ne SplitSet(2, img, key[1], key[2]) then Append(~bad, <img[3], key>); end if;
    end for;
    D := img[1];
    for N in [1..10] do
        for s in [0, 1] do
            if not IsDefined(img[6], <s, N>) then continue; end if;
            if N eq 1 then val := s eq 0 select 1 else 2;
            else val := (s eq 0 or D eq -7) select 2^N else 2^(N+1);
            end if;
            S := img[6][<s, N>];
            if not (GCD(Setseq(S)) eq val and Min(S) eq val) then Append(~bad, <"value", img[3], s, N>); end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Proposition 5.21 (prop-cmsplit2), the degree sets", IsEmpty(bad) select "all computed sets of 2.0.s-1.1.1 and 2.2.s-1.1.1 and the values g = m" else Sprintf("differ at %o", bad));
gp := [GCD(Setseq(i[6][<s, 2>])) : s in [0, 1], i in IMG[2] | i[5] eq INF];
Report(~R, gp eq [4, 4, 4, 8], "Proposition 5.21 (prop-cmsplit2), proof", Sprintf("g_{0,2} for D = -7, -28: %o, %o; g_{1,2}: %o, %o", gp[1], gp[2], gp[3], gp[4]));

// Proposition 5.22 (prop-cmellodd): the l = 3 images of Table 3 and all data for l >= 5 equal the closed forms.
bad := [];
for img in IMG[3] do
    if not StartsWith(img[3], "3.0.") then continue; end if;
    typ := Index(img[3], ".s-") gt 0 select "Ns" else "Nns";
    for key in Keys(img[6]) do
        if img[6][key] ne TypeDegrees(3, typ, key[1], key[2]) then Append(~bad, <img[3], key>); end if;
    end for;
end for;
Report(~R, IsEmpty(bad), "Proposition 5.22 (prop-cmellodd), l = 3, the images of Table 3", IsEmpty(bad) select "all computed sets equal the closed forms" else Sprintf("differ at %o", bad));
for p in [5, 7, 11, 13, 17, 19, 23, 43] do
    bad := []; types := {};
    for e in RAW[p] do
        lab := e[3];
        w := Split(lab, ".");
        c := w[3]; for i in [4..#w] do c cat:= "." cat w[i]; end for;     // the part after the second dot
        S, Nmax := DegreeSets(e);
        if w[2] eq "0" then
            typ := (StartsWith(c, "s-") select "Ns" else "Nns") cat (EndsWith(c, "-1.1.1") select "" else "3");
        elif EndsWith(c, "-1.1.1") then
            typ := "Nr";
        else
            typ := S[<0, 1>] eq TypeDegrees(p, "Nr2A", 0, 1) select "Nr2A" else "Nr2B";
            // Nr2B is the paper's N_r^(2) (label ending .2.1), Nr2A is N_r^(2)' (label ending .2.2)
            if (typ eq "Nr2B") ne EndsWith(lab, ".2.1") then Append(~bad, <"label and type", lab>); end if;
        end if;
        Include(~types, typ);
        if e[4] ne 1 then Append(~bad, <"d", lab>); end if;
        for key in Keys(S) do
            if S[key] ne TypeDegrees(p, typ, key[1], key[2]) then Append(~bad, <lab, key>); end if;
        end for;
    end for;
    Report(~R, IsEmpty(bad) and types eq Types(p), Sprintf("Proposition 5.22 (prop-cmellodd), l = %o", p),
        IsEmpty(bad) select Sprintf("d = 1 and every computed set equals the closed form, types %o", Sort(Setseq(types))) else Sprintf("differ at %o", bad));
end for;

// Tables 12 and 13 (tab-cm2, tab-cm3) and Theorem 5.24 (thm-cmmain), Theorem 1.5 (thm-mainintro3): the closed
// forms of g^CM_{s,N}(Q,l) for l = 2, 3 and every 0 <= s <= N <= 30.
NQ := 30;
gQ := AssociativeArray(); mQ := AssociativeArray();
for p in [2, 3] do
    for N in [1..NQ] do
        for s in [0..N] do
            gQ[<p, s, N>] := GCD([gG(p, i, s, N) : i in IMG[p]]);
            mQ[<p, s, N>] := Min([mG(p, i, s, N) : i in IMG[p]]);
        end for;
    end for;
end for;
TABCM2 := [<0,1,1>,<0,2,1>,<0,3,2^2>,<0,4,2^4>,<0,5,2^5>,<1,1,1>,<1,2,2>,<1,3,2^2>,<1,4,2^4>,<1,5,2^5>,
           <2,2,2^2>,<2,3,2^3>,<2,4,2^5>,<2,5,2^6>,<3,3,2^4>,<3,4,2^5>,<3,5,2^7>,<4,4,2^6>,<4,5,2^7>,<5,5,2^8>];
TABCM3 := [<0,1,1>,<0,2,3>,<0,3,3^2>,<0,4,3^3>,<1,1,2>,<1,2,2*3>,<1,3,2*3^2>,<1,4,2*3^3>,
           <2,2,2*3^2>,<2,3,2*3^3>,<2,4,2*3^4>,<3,3,2*3^4>,<3,4,2*3^5>,<4,4,2*3^6>];
for c in [<2, TABCM2, 12>, <3, TABCM3, 13>] do
    p, tab, num := Explode(c);
    bad := [t : t in tab | gQ[<p, t[1], t[2]>] ne t[3]];
    Report(~R, IsEmpty(bad), Sprintf("Table %o (tab-cm%o), g^CM_{s,N}(Q,%o)", num, p, p), IsEmpty(bad) select Sprintf("all %o entries match", #tab) else Sprintf("differ at %o", bad));
end for;
// Remark 5.27 (rem-mindeg): the tables of m^CM_{s,N}(Q,l) for l = 2 (N <= 5) and l = 3 (N <= 4), and the
// entries where m differs from g (marked * in the paper).
MINCM2 := [t : t in TABCM2];                                  // for l = 2 the minimum equals the gcd
MINCM3 := [<0,1,1>,<0,2,3>,<0,3,3^2>,<0,4,3^4>,<1,1,2>,<1,2,2*3>,<1,3,2*3^3>,<1,4,2*3^4>,
           <2,2,2*3^2>,<2,3,2*3^3>,<2,4,2*3^5>,<3,3,2*3^4>,<3,4,2*3^5>,<4,4,2*3^6>];
STAR3 := {<0,4>, <1,3>, <1,4>, <2,4>};
bad := [t : t in MINCM2 | mQ[<2, t[1], t[2]>] ne t[3]] cat [t : t in MINCM3 | mQ[<3, t[1], t[2]>] ne t[3]];
star := {<t[1], t[2]> : t in TABCM3 | mQ[<3, t[1], t[2]>] ne gQ[<3, t[1], t[2]>]};
Report(~R, IsEmpty(bad) and star eq STAR3, "Remark 5.27 (rem-mindeg), the CM tables",
    IsEmpty(bad) select "m^CM_{s,N}(Q,2), m^CM_{s,N}(Q,3) match, and m differs from g exactly at the starred entries" else Sprintf("differ at %o", bad));
function CF2(s, N)
    if s le 1 then
        if N le 3 then return [[1, 1, 4], [1, 2, 4]][s+1][N]; end if;
        return 2^N;
    end if;
    return N le s + 1 select 2^(2*N - 2 - Min(1, N-s)) else 2^(N+s-1);
end function;
function CF3(s, N) return s eq 0 select (N eq 1 select 1 else 3^(N-1)) else 2*3^(N+s-2); end function;
for p in [2, 3] do
    bad := [<s, N> : N in [1..NQ], s in [0..NQ] | s le N and gQ[<p, s, N>] ne (p eq 2 select CF2(s, N) else CF3(s, N))];
    Report(~R, IsEmpty(bad), Sprintf("Theorem 5.24 (thm-cmmain) and Theorem 1.5 (thm-mainintro3), l = %o: the closed forms", p),
        IsEmpty(bad) select Sprintf("g^CM_{s,N}(Q,%o) equals the closed form for all 0 <= s <= N <= %o", p, NQ) else Sprintf("differ at %o", bad));
end for;
// (5) (eq-cmlower) in the proof of Theorem 5.24, and Remark 5.25 (rem-cmgrowth).
for p in [2, 3] do
    n := p eq 2 select 5 else 4;
    bad := []; larger := [];
    for N in [n+1..NQ] do
        for s in [0..N] do
            b := s le n select gQ[<p, s, n>] * p^(N-n) else gQ[<p, n, n>] * p^(N+s-2*n);
            if gQ[<p, s, N>] mod b ne 0 then Append(~bad, <s, N>); elif gQ[<p, s, N>] ne b then Append(~larger, <s, N>); end if;
        end for;
    end for;
    Report(~R, IsEmpty(bad), Sprintf("Theorem 5.24 (thm-cmmain), proof, (5) (eq-cmlower), l = %o", p), Sprintf("the lower bound divides g^CM_{s,N}(Q,%o) for N <= %o", p, NQ));
    if p eq 3 then
        Report(~R, IsEmpty(larger), "Remark 5.25 (rem-cmgrowth), l = 3", "the three-case formula equals g^CM_{s,N}(Q,3) for all N <= 30");
    else
        claim := [<s, N> : N in [n+1..NQ], s in [0..NQ] | s le N and s ge 4 and N ge s + 2];
        Report(~R, Seqset(larger) eq Seqset(claim) and gQ[<2, 4, 6>] eq 2^9 and gQ[<2, 4, 5>] * 2 eq 2^8, "Remark 5.25 (rem-cmgrowth), l = 2",
            Sprintf("the three-case formula is strictly smaller exactly when s >= 4 and N >= s+2 (%o pairs); g^CM_{4,6} = 2^9, 2 g^CM_{4,5} = 2^8", #larger));
    end if;
end for;
// The proof of Theorem 5.24 for l = 2: every row of Table 11 has d <= 3 and a >= 2d-1 (|G_d| = 2^a), except
// 2.2.ns7-4.4.* and 2.2.ns7-16.4.*, which have a = 2d-2 and M = 1.
exc := [r[2] : r in TABIMG[2] | Valuation(r[5], 2) lt 2*r[3] - 1];
ok := Seqset(exc) eq {"2.2.ns7-16.4.*", "2.2.ns7-4.4.*"} and &and [Valuation(r[5], 2) eq 2*r[3] - 2 and r[4] eq 1 : r in TABIMG[2] | r[2] in exc]
      and &and [r[3] le 3 : r in TABIMG[2]];
Report(~R, ok, "Theorem 5.24 (thm-cmmain), proof for l = 2", "d <= 3 and a >= 2d-1 for every row of Table 11, except 2.2.ns7-4.4.* and 2.2.ns7-16.4.* (a = 2d-2, M = 1)");
Report(~R, &and [gQ[k] eq mQ[k] : k in Keys(gQ) | k[1] eq 2], "Theorem 5.24 (thm-cmmain), l = 2: attained", "m^CM_{s,N}(Q,2) = g^CM_{s,N}(Q,2) for all s <= N <= 30");

// Table 14 (tab-cmge5) and Remark 5.25 for l >= 5: all primes 5 <= l < 20000, all 0 <= s <= N <= 5.
function Kind(l)
    if l in RAMIFIED then return "ram"; end if;
    legs := {Legendre(D, l) : D in FUND};
    return legs eq {1, -1} select "generic" else (legs eq {-1} select "inert" else "split");
end function;
function Tab14(kind, l, s, N)
    c := l mod 9 in {1, 8} select 1 else 3;
    case kind:
        when "ram":     return s eq 0 select (l-1)*l^(N-1) div 2 else (l-1)*l^(N+s-2);
        when "generic": return s eq 0 select 2*(l-1)*l^(N-1) else 4*(l-1)*l^(N+s-2);
        when "inert":   return s eq 0 select (l^2-1)*l^(2*N-2) div c else 2*(l^2-1)*l^(2*N-2) div c;
        else            return s eq 0 select 2*(l-1)*l^(N-1) else 2*(l-1)^2*l^(N+s-2) div c;
    end case;
end function;
PR := PrimesInInterval(5, 20000);
KINDS := AssociativeArray();
for k in ["ram", "generic", "inert", "split"] do KINDS[k] := []; end for;
bad := []; growthbad := []; larger := {};
badclosed := 0;
for l in PR do
    kind := Kind(l); Append(~KINDS[kind], l);
    n := kind eq "ram" select 2 else 1;
    g := AssociativeArray();
    for N in [1..5] do
        for s in [0..N] do
            gg, mm := GM(l, s, N); g[<s, N>] := gg;
            if gg ne Tab14(kind, l, s, N) then Append(~bad, <l, s, N>); end if;
            cg, cm := ClosedGM(l, s, N);
            if <gg, mm> ne <cg, cm> then badclosed +:= 1; end if;
        end for;
    end for;
    for N in [n+1..5] do
        for s in [0..N] do
            b := s le n select g[<s, n>] * l^(N-n) else g[<n, n>] * l^(N+s-2*n);
            if g[<s, N>] mod b ne 0 then Append(~growthbad, l); elif g[<s, N>] ne b then Include(~larger, <kind, l>); end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Table 14 (tab-cmge5)", IsEmpty(bad) select Sprintf("all primes 5 <= l < 20000, all s <= N <= 5 (%o ramified, %o generic, %o all inert, %o all split)",
    #KINDS["ram"], #KINDS["generic"], #KINDS["inert"], #KINDS["split"]) else Sprintf("differ at %o", bad[1..Min(5, #bad)]));
Report(~R, badclosed eq 0, "Theorem 5.24 (thm-cmmain), l >= 5: the closed forms of g and m", "they equal the gcd and the minimum over all types, primes < 20000, N <= 5");
Report(~R, IsEmpty(growthbad) and {x[1] : x in larger} eq {"inert"} and {x[2] : x in larger} eq Seqset(KINDS["inert"]),
    "Remark 5.25 (rem-cmgrowth), l >= 5", "the three-case formula divides g^CM_{s,N}, and equals it exactly when l is not all inert (primes < 20000)");
Report(~R, KINDS["inert"][1..3] eq [3167, 8543, 14423] and KINDS["split"][1..2] eq [15073, 18313], "Table 14 (tab-cmge5), caption",
    Sprintf("smallest all inert primes %o, smallest all split primes %o", KINDS["inert"][1..3], KINDS["split"][1..2]));
Report(~R, &and [GMg(l, 0, N) eq 2*(l-1)*l^(N-1) and GMm(l, 0, N) eq 2*(l-1)*l^(N-1) : l in KINDS["generic"][1..200], N in [1..5]],
    "Theorem 1.5 (thm-mainintro3), the example for generic l", "g = m = 2(l-1)l^(N-1) for s = 0 (first 200 generic primes, N <= 5)");

// Table 15 (tab-cm9-6-1) and Remark 5.26 (rem-cmdata).
TAB961 := [<0,1,1>,<0,2,3>,<0,3,3^3>,<0,4,3^5>,<1,1,2>,<1,2,2*3>,<1,3,2*3^3>,<1,4,2*3^5>,
           <2,2,2*3^2>,<2,3,2*3^3>,<2,4,2*3^5>,<3,3,2*3^4>,<3,4,2*3^5>,<4,4,2*3^6>];
img := [i : i in IMG[3] | i[3] eq "3.1.ns-9.6.1"][1];
bad := [t : t in TAB961 | gG(3, img, t[1], t[2]) ne t[3]];
Report(~R, IsEmpty(bad), "Table 15 (tab-cm9-6-1)", IsEmpty(bad) select "all 14 entries match" else Sprintf("differ at %o", bad));
att := {<t[1], t[2]> : t in TABCM3 | gG(3, img, t[1], t[2]) eq t[3]};
claim := {<t[1], t[2]> : t in TABCM3 | t[2] le t[1] + 1 or <t[1], t[2]> eq <0, 2>};
Report(~R, att eq claim, "Remark 5.26 (rem-cmdata)", "3.1.ns-9.6.1 attains g^CM_{s,N}(Q,3) exactly when N <= s+1 or (s,N) = (0,2)");

// Corollary 5.28 (cor-cmpoints) and Corollary 5.29 (cor-cmfield).
m7 := [i : i in IMG[2] | i[3] eq "2.0.s-1.1.1"][1];
Report(~R, &and [gQ[<2, 0, N>] eq 2^N : N in [4..NQ]] and &and [mG(2, m7, 0, N) eq 2^N : N in [2..NQ]], "Corollary 5.28 (cor-cmpoints), l = 2",
    "b^CM = 2^N for N >= 4, attained by 2.0.s-1.1.1");
s3 := [i : i in IMG[3] | i[3] eq "3.0.s-1.1.1"]; r3 := [i : i in IMG[3] | StartsWith(i[3], "3.1.ns-3.2.")];
Report(~R, &and [gQ[<3, 0, N>] eq 3^(N-1) : N in [4..NQ]] and &and [gG(3, i, 0, N) eq 4*3^(N-1) : i in s3, N in [1..NQ]]
           and &and [gG(3, i, 0, N) eq 3^(2*N-2) : i in r3, N in [1..NQ]], "Corollary 5.28 (cor-cmpoints), l = 3",
    "b^CM = 3^(N-1), the gcd of 4*3^(N-1) (3.0.s-1.1.1) and 3^(2N-2) (3.1.ns-3.2.*)");
bad := [];
for kind in ["ram", "generic", "inert", "split"] do
    for l in KINDS[kind][1..Min(200, #KINDS[kind])] do
        c := l mod 9 in {1, 8} select 1 else 3;
        for N in [(kind eq "ram" select 2 else 1)..5] do
            g, m := GM(l, 0, N);
            e := kind eq "ram" select (l-1)*l^(N-1) div 2 else (kind eq "inert" select (l^2-1)*l^(2*N-2) div c else 2*(l-1)*l^(N-1));
            if g ne e or (kind ne "ram" and m ne g) then Append(~bad, <l, N>); end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Corollary 5.28 (cor-cmpoints), l >= 5", "b^CM by the type of l, attained when l divides no discriminant");
ok := &and [Valuation(gQ[<2, 0, N>], 2) eq N : N in [4..NQ]] and &and [Valuation(gQ[<3, 0, N>], 3) eq N - 1 : N in [1..NQ]];
for kind in ["ram", "generic", "inert", "split"] do
    for l in KINDS[kind][1..Min(200, #KINDS[kind])] do
        for N in [1..5] do
            if Valuation(GMg(l, 0, N), l) ne (kind eq "inert" select 2*N - 2 else N - 1) then ok := false; end if;
        end for;
    end for;
end for;
Report(~R, ok, "Corollary 5.29 (cor-cmfield)", "nu_l(g^CM_{0,N}) = N for l = 2 and N >= 4, 2N-2 for all inert l, N-1 otherwise");

// Theorem 5.30 (thm-cmmainp2) and Table 16 (tab-cmp2witness): l = 2, 3, every 1 <= s <= N <= 20.
function Bound2(D, s, N)
    if D in {-7, -28} then return 2^(N+s-1); end if;
    if D eq -16 then
        if s ge 2 then return 2^(2*N-1-Min(3, N-s)); end if;
        return N eq 1 select 2 else 2^(2*N-2-Min(2, N-1));       // main_v14: the bound is 2 for s = N = 1
    end if;
    return 2^(2*N-2-Min(1, N-s));
end function;
function Bound3(D, s, N)
    if D in {-8, -11} then return 2^3*3^(N+s-2); end if;
    if D eq -27 then return 2*3^(2*N-1-Min(3, N-s)); end if;
    return 2*3^(2*N-2-Min(1, N-s));
end function;
for p in [2, 3] do
    special := p eq 2 select [<"split", {-7, -28}, "2.0.s-1.1.1">, <"D = -16", {-16}, "2.4.ns7-8.2.2">]
                       else [<"split", {-8, -11}, "3.0.s-1.1.1">, <"D = -27", {-27}, "3.3.ns-3.2.1">];
    allspecial := &join [c[2] : c in special];
    cases := [<"other", [i : i in IMG[p] | not i[1] in allspecial], p eq 2 select "2.2.ns7-4.4.4" else "3.1.ns-9.6.1">]
             cat [<c[1], [i : i in IMG[p] | i[1] in c[2]], c[3]> : c in special];
    bad := []; wbad := [];
    for c in cases do
        name, imgs, wl := Explode(c);
        w := [i : i in imgs | i[3] eq wl];
        if #w eq 0 then Append(~wbad, <"missing", wl>); end if;
        for N in [1..20] do
            for s in [1..N] do
                g := GCD([gG(p, i, s, N) : i in imgs]);
                b := p eq 2 select Bound2(imgs[1][1], s, N) else Bound3(imgs[1][1], s, N);
                if g ne b then Append(~bad, <name, s, N>); end if;
                if #w gt 0 and not (gG(p, w[1], s, N) eq b and mG(p, w[1], s, N) eq b) then Append(~wbad, <wl, s, N>); end if;
            end for;
        end for;
    end for;
    Report(~R, IsEmpty(bad), Sprintf("Theorem 5.30 (thm-cmmainp2), l = %o", p), IsEmpty(bad) select "the gcd over each case equals the stated bound, 1 <= s <= N <= 20" else Sprintf("differ at %o", bad));
    Report(~R, IsEmpty(wbad), Sprintf("Table 16 (tab-cmp2witness), l = %o", p), IsEmpty(wbad) select "each listed image attains the bound (g = m = bound)" else Sprintf("differ at %o", wbad));
end for;
// l >= 5 (first 300 primes, N <= 5).
bad := [];
for l in PR[1..300] do
    for N in [1..5] do
        for s in [1..N] do
            q := AssociativeArray(); mm := AssociativeArray();
            for t in Types(l) do S := TypeDegrees(l, t, s, N); q[t] := GCD(Setseq(S)); mm[t] := Min(S); end for;
            if IsDefined(q, "Nns") and q["Nns"] ne 2*(l^2-1)*l^(2*N-2) then Append(~bad, <l, "Nns">); end if;
            if IsDefined(q, "Ns") and q["Ns"] ne 2*(l-1)^2*l^(N+s-2) then Append(~bad, <l, "Ns">); end if;
            if l in RAMIFIED then
                r := GCD([q["Nr"], q["Nr2A"], q["Nr2B"]]);
                if r ne (l-1)*l^(2*N-1-Min(1, N-s)) or q["Nr2A"] ne r or mm["Nr2A"] ne r then Append(~bad, <l, "ram">); end if;
            end if;
            if IsDefined(q, "Nns3") and q["Nns3"] ne 2*(l^2-1)*l^(2*N-2) div 3 then Append(~bad, <l, "Nns3">); end if;
            // (Delta_K f^2 / l) = -1: every T has the same degree (images Nns, Nns3)
            for t in ["Nns", "Nns3"] do
                if t in Types(l) and #TypeDegrees(l, t, s, N) ne 1 then Append(~bad, <l, t, "not one degree">); end if;
            end for;
            if IsDefined(q, "Ns3") and q["Ns3"] ne 2*(l-1)^2*l^(N+s-2) div 3 then Append(~bad, <l, "Ns3">); end if;
            for t in Keys(q) do if q[t] ne mm[t] then Append(~bad, <l, t, "g ne m">); end if; end for;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Theorem 5.30 (thm-cmmainp2), l >= 5", IsEmpty(bad) select "the bound for each Legendre symbol and the j = 0 exception, attained, and one degree when (D/l) = -1 (first 300 primes, N <= 5)" else Sprintf("differ at %o", bad));

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// PART C. The explicit CM curves of Sections 4 and 5.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
print "==== Part C: the explicit CM curves ====";
Qx<x> := PolynomialRing(Rationals());
function CMDisc(E)
    b, D := HasComplexMultiplication(E);
    return b select D else 0;
end function;
// The models and twists used in ../CM_results/ellprimaryCM.m.
function ModelInScript(D, t)
    case D:
        when -3:  return EllipticCurve([0, 16*t]);
        when -4:  return EllipticCurve([t, 0]);
        when -12: return QuadraticTwist(EllipticCurve([-15, 22]), t);
        when -27: return QuadraticTwist(EllipticCurve([-480, 4048]), t);
        when -16: return QuadraticTwist(EllipticCurve([-11, 14]), t);
        when -7:  return QuadraticTwist(EllipticCurve([-1715, 33614]), t);
        when -28: return QuadraticTwist(EllipticCurve([-29155, 1915998]), t);
        when -8:  return QuadraticTwist(EllipticCurve([-4320, 96768]), t);
        when -11: return QuadraticTwist(EllipticCurve([-9504, 365904]), t);
        when -19: return QuadraticTwist(EllipticCurve([-608, 5776]), t);
        when -43: return QuadraticTwist(EllipticCurve([-13760, 621264]), t);
        when -67: return QuadraticTwist(EllipticCurve([-117920, 15585808]), t);
        when -163: return QuadraticTwist(EllipticCurve([-34790720, 78984748304]), t);
    end case;
end function;
// The equation y^2 = x^3 + a x + b as text, for example "y^2 = x^3 - 15x + 22".
function Equation(ab)
    s := "y^2 = x^3";
    if ab[1] ne 0 then s cat:= (ab[1] gt 0 select " + " else " - ") cat (Abs(ab[1]) eq 1 select "" else Sprint(Abs(ab[1]))) cat "x"; end if;
    if ab[2] ne 0 then s cat:= (ab[2] gt 0 select " + " else " - ") cat Sprint(Abs(ab[2])); end if;
    return s;
end function;
CURVES := [<"Example 5.5 (ex-cmkernel2)", [-15, 22], -12, "2.2.ns5-1.1.1", 1>,
           <"Example 5.7 (ex-cmavalues)", [-15, -22], -12, "3.1.ns-1.1.1", -1>,
           <"Example 5.13 (ex-cmstrict)", [-4320, 96768], -8, "3.0.s-1.1.1", 1>,
           <"Table 16 (tab-cmp2witness), D = -7", [-1715, 33614], -7, "2.0.s-1.1.1", 1>,
           <"The model for D = -28 (ellprimaryCM.m)", [-29155, 1915998], -28, "2.2.s-1.1.1", 1>,
           <"Remark 5.26 (rem-cmdata) and Table 16", [0, 16], -3, "3.1.ns-9.6.1", 1>,
           <"Table 16 (tab-cmp2witness)", [-1, 0], -4, "2.2.ns7-4.4.4", -1>,
           <"Table 16 (tab-cmp2witness)", [-11, 14], -16, "2.4.ns7-8.2.2", 1>,
           <"Table 16 (tab-cmp2witness)", [-480, 4048], -27, "3.3.ns-3.2.1", 1>];
for c in CURVES do
    name, ab, D, lab, t := Explode(c);
    E := EllipticCurve(ab);
    // the image with this label in the data must come from the same (D, twist)
    p := StringToInteger(Split(lab, ".")[1]);
    indata := #[i : i in IMG[p] | i[1] eq D and i[2] eq t and i[3] eq lab] eq 1;
    Report(~R, CMDisc(E) eq D and IsIsomorphic(E, ModelInScript(D, t)) and indata, name,
        Sprintf("%o has CM discriminant %o and is the curve of image %o in the data", Equation(ab), CMDisc(E), lab));
end for;
bad := [r : r in [<-7, -3375>, <-28, 16581375>, <-16, 287496>, <-8, 8000>, <-11, -32768>, <-27, -12288000>] | CMDisc(EllipticCurveFromjInvariant(r[2])) ne r[1]];
Report(~R, IsEmpty(bad), "Theorem 5.30 (thm-cmmainp2), the j-invariants", "j = -3375, 16581375, 287496, 8000, -32768, -12288000 have CM discriminants -7, -28, -16, -8, -11, -27");
Report(~R, [D : D in [-200..-1] | D mod 4 in [0, 1] and IsDiscriminant(D) and ClassNumber(D) eq 1] eq Reverse(DISCS),
    "Theorem 4.2 (thm-cmclass), the 13 orders of class number one", "Delta_K f^2 = -3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163");

// Every image in the data, for every prime, comes from a curve with CM by its order D: the twist t of the model
// for D (the models of ellprimaryCM.m, listed at the end of ../CM_results/tables_cm_OUTPUT.txt).
bad := [];
for p in Sort(Setseq(Keys(RAW))) do
    for e in RAW[p] do
        if CMDisc(ModelInScript(e[1], e[2])) ne e[1] then Append(~bad, <p, e[3], e[1], e[2]>); end if;
    end for;
end for;
Report(~R, IsEmpty(bad), "The curves of all CM images", IsEmpty(bad) select "for every image in the data (10 primes) the twist t of the model for D has CM discriminant D" else Sprintf("differ at %o", bad));

// The tables printed by ../CM_results/tables_cm.m agree with the gcd and the minimum computed here from the data.
function ReadNested(txt, pos)      // the bracketed list starting at the first "[" after position pos
    i := Index(txt[pos..#txt], "[") + pos - 1;
    depth := 0; j := i;
    repeat
        if txt[j] eq "[" then depth +:= 1; elif txt[j] eq "]" then depth -:= 1; end if;
        j +:= 1;
    until depth eq 0;
    return eval txt[i..j-1];
end function;
txt := TABLESCMTXT;
bad := [];
for p in Sort(Setseq(Keys(RAW))) do
    hdr := Sprintf("============================ %o ============================", p);
    k := Index(txt, hdr);
    if k eq 0 then Append(~bad, <p, "missing">); continue; end if;
    blk := txt[k..#txt];
    Lmin := ReadNested(blk, Index(blk, Sprintf("Min %o-primary torsion", p)));
    Lgcd := ReadNested(blk, Index(blk, Sprintf("GCD  %o-primary torsion", p)));
    sets := [DegreeSets(e) : e in RAW[p]];
    for s in [0..#Lgcd - 1] do
        for j in [1..#Lgcd[s+1]] do
            N := s eq 0 select j else s + j - 1;
            if Lgcd[s+1][j] ne GCD([GCD(Setseq(S[<s, N>])) : S in sets]) or Lmin[s+1][j] ne Min([Min(S[<s, N>]) : S in sets]) then
                Append(~bad, <p, s, N>);
            end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "tables_cm_OUTPUT.txt", IsEmpty(bad) select "the printed tables of g and m agree with the ones computed here, all 10 primes" else Sprintf("differ at %o", bad));

printf "\nCM part of the paper: %o passed, %o failed (%o seconds)\n", #[r : r in R | r], #[r : r in R | not r], Round(Realtime(T0));

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
