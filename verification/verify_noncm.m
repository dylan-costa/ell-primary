//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// verify_noncm.m
//
// Checks every computational claim of the non-CM part of the paper (main_v14.tex, Sections 1 to 3 and the
// Appendix).
//
// REQUIREMENT. Sutherland's l-adic images code (Rouse, Sutherland, Zureick-Brown) must be on your computer:
//     https://github.com/AndrewVSutherland/ell-adic-galois-images
// GL2DIR is the folder that contains its files gl2.m, gl2data.m, gl2_Qcheck.txt and examples.txt (in that repository
// this is the folder "groups").
//
// HOW TO RUN. Open a terminal in this folder (verification) and type
//
//     magma -b GL2DIR:="/path/to/the/folder/with/gl2.m" verify_noncm.m
//
// or set GL2DIR in the SETTINGS below and type  magma -b verify_noncm.m
// To run it from another folder, also set NONCMDIR (see the SETTINGS below).
//
// WHAT IT PRINTS. One line per claim of the paper, of the form
//     PASS <result in the paper> : <what was computed>      or      FAIL <result> : <what was computed>
// and at the end the number of PASS and FAIL lines. A correct run ends with "0 failed". For the run time see README.md.
// Numbers such as "Corollary 3.3" are the numbers in main_v14.pdf. The name in brackets is the LaTeX label.
//
// Part A uses the degree data in ../nonCM_results (made by ../nonCM_results/ellprimary.m). Part B computes
// with explicit elliptic curves and needs Sutherland's code.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////

// -----------------------------------------------------------------------------------------------
// SETTINGS. Instead of typing GL2DIR:="..." on the command line, you can remove the // in front of
// the line below and fill in your path. A value set here replaces the one given on the command line.
//
// GL2DIR := "/path/to/ell-adic-galois-images/groups";   // the folder with Sutherland's gl2.m
// NONCMDIR := "/path/to/ell-primary/nonCM_results";     // the folder with the data (default: ../nonCM_results)
//
// To run it from inside Magma instead of from a terminal: start Magma, then type
//     ChangeDirectory("/path/to/ell-primary/verification");
//     load "verify_noncm.m";
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
// -----------------------------------------------------------------------------------------------

SetColumns(0);
if not assigned GL2DIR then
    error "STOPPED: set GL2DIR to the folder that contains Sutherland's gl2.m. See the SETTINGS at the top of verify_noncm.m.";
end if;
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

PRIMES := [2, 3, 5, 7, 11, 13, 17, 37];
function nQ(p) return p eq 2 select 5 else (p eq 3 select 3 else (p eq 5 select 2 else 1)); end function;   // n(Q,l)
function PrimeOf(label)        // the prime l of an l-adic label (the level is a power of l)
    lev := StringToInteger(Split(label, ".")[1]);
    return [p : p in PRIMES | lev mod p eq 0][1];
end function;

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// The data. ../nonCM_results/ellprimary_Ss.txt defines SS = < <label, rows>, ... >, where rows[s+1] lists,
// for N = max(s,1), ..., n(Q,l), the set of degrees [Q(T):Q] over all T = E[l^s] + <P> with P of exact order
// l^N. The list has three parts: the known images (RSZB), the eight surjective images l.1.0.1, and then the
// subgroups of the open cases 25.250.14.1, 49.147.9.1, 49.196.9.1, 121.6655.511.1 (Remark 3.6).
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
HERE := GetCurrentDirectory();
ChangeDirectory(assigned NONCMDIR select Sprint(NONCMDIR) else "../nonCM_results");
try
    _ := Read("ellprimary_Ss.txt");
catch err
    ChangeDirectory(HERE);
    error "STOPPED: ellprimary_Ss.txt was not found. Run verify_noncm.m from the folder verification, or set NONCMDIR to the folder nonCM_results (see the SETTINGS at the top).";
end try;
load "ellprimary_Ss.txt";
TABLESNONCMTXT := Read("tables_noncm_OUTPUT.txt");
ChangeDirectory(HERE);
cut := Max([i : i in [1..#SS] | SS[i][1] eq "37.1.0.1"]);      // the end of the known part
KNOWN := AssociativeArray(); OPEN := AssociativeArray();
for p in PRIMES do KNOWN[p] := AssociativeArray(); OPEN[p] := AssociativeArray(); end for;
for i in [1..#SS] do
    lab := SS[i][1]; rows := SS[i][2]; p := PrimeOf(lab);
    S := AssociativeArray();
    for s in [0..nQ(p)] do
        for j in [1..#rows[s+1]] do
            N := s eq 0 select j else s + j - 1;
            S[<s, N>] := Seqset(rows[s+1][j]);
        end for;
    end for;
    if i le cut then KNOWN[p][lab] := S; else OPEN[p][lab] := S; end if;
end for;

// The degree set at (s, N) for N > n(Q,l), from the level n data (Theorem 2.1 and equation (1)).
function Ext(S, p, s, N)
    n := nQ(p);
    if N le n then return S[<s, N>]; end if;
    if s le n then return {x * p^(2*(N-n)) : x in S[<s, n>]}; end if;
    return {x * p^(2*(N+s-2*n)) : x in S[<n, n>]};
end function;
// g_{s,N}(Q,l) and m_{s,N}(Q,l) over a collection of images (an associative array label -> degree sets).
function gQ(imgs, p, s, N) return GCD([GCD(Setseq(Ext(imgs[k], p, s, N))) : k in Keys(imgs)]); end function;
function mQ(imgs, p, s, N) return Min([Min(Ext(imgs[k], p, s, N)) : k in Keys(imgs)]); end function;
function Without(imgs, labs)   // the images whose label is not in labs
    A := AssociativeArray();
    for k in Keys(imgs) do if not k in labs then A[k] := imgs[k]; end if; end for;
    return A;
end function;
function With(imgs, more)      // the union of two collections
    A := AssociativeArray();
    for k in Keys(imgs) do A[k] := imgs[k]; end for;
    for k in Keys(more) do A[k] := more[k]; end for;
    return A;
end function;

// The general bound of Theorem 3.5 (thm-mainp2), for 1 <= s <= N.
function MainBound(p, s, N)
    case p:
        when 2:  return (s eq 2 and N eq 2) select 2 else (2*N + 2*s - 8 ge 0 select 2^(2*N+2*s-8) else 1);
        when 3:  return (s eq 1 and N eq 1) select 2 else 2*3^(2*N+2*s-5);
        when 5:  return 2^2*5^(2*N+2*s-4);
        when 7:  return 2*3*7^(2*N+2*s-3);
        when 11: return 2*5*11^(2*N+2*s-3);
        when 13: return 2^2*3*13^(2*N+2*s-3);
        when 17: return 2^6*17^(2*N+2*s-3);
        when 37: return 2^4*3^3*37^(2*N+2*s-3);
    end case;
end function;
// The bounds of Theorem 3.5 for the exceptional images (a list of possible values).
function ExcBounds(p, s, N)
    case p:
        when 2:  return [3*2^(2*N+2*s-9)];
        when 3:  return [2^4*3^(2*N+2*s-6)];
        when 5:  return [2^5*5^(2*N+2*s-5), 2^4*3*5^(2*N+2*s-5)];
        when 7:  return [2*3*7^(2*N+2*s-4)];
        when 11: return [2^4*3*5*11^(2*N+2*s-4)];
        when 13: return [2^5*3^2*13^(2*N+2*s-4)];
        else     return [];
    end case;
end function;
SL := AssociativeArray();      // the sets S_l of exceptional images in Theorem 3.5
SL[2] := {"16.64.2.1"}; SL[3] := {"9.27.0.1", "9.27.0.2"}; SL[5] := {"25.75.2.1", "25.50.2.1"};
SL[7] := {"7.112.1.2", "7.56.1.2", "7.28.0.1", "7.21.0.1"}; SL[11] := {"11.55.1.1"}; SL[13] := {"13.91.3.2"};
SL[17] := {"(none)"}; SL[37] := {"(none)"};

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// PART A. The degree data.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
print "==== Part A: the degree data (../nonCM_results) ====";

// Theorem 2.2 (thm-rzb) and Conjecture 2.3 (ellconj): a(Q,l) images for each l (with the surjective one).
cnt := [#Keys(KNOWN[p]) : p in PRIMES];
Report(~R, cnt eq [1208, 47, 25, 17, 8, 12, 3, 3], "Theorem 2.2 (thm-rzb), the numbers a(Q,l)", Sprintf("%o images for l = %o", cnt, PRIMES));

// Theorem 2.1 (oldmain1): the surjective image l.1.0.1.
ok := true;
for p in PRIMES do
    S := KNOWN[p][Sprintf("%o.1.0.1", p)];
    for k in Keys(S) do
        s, N := Explode(k);
        e := s eq 0 select (p^2-1)*p^(2*N-2) else (p-1)*(p^2-1)*p^(2*N+2*s-3);
        if S[k] ne {e} then ok := false; end if;
    end for;
end for;
Report(~R, ok, "Theorem 2.1 (oldmain1), the surjective image", "every degree is (l^2-1)l^(2N-2) if s = 0 and (l-1)(l^2-1)l^(2N+2s-3) if s >= 1, all 8 primes");

// Theorem 3.1 (newmain2), Tables 1 to 4 (ex2, ex3, ex5, exge7): g_{s,N}(Q,l).
EX2 := [<0,1,1>,<0,2,1>,<0,3,1>,<0,4,2>,<0,5,2^3>,<1,1,1>,<1,2,1>,<1,3,1>,<1,4,2^2>,<1,5,2^4>,<2,2,2>,<2,3,2^2>,
        <2,4,2^4>,<2,5,2^6>,<3,3,2^4>,<3,4,2^6>,<3,5,2^8>,<4,4,2^7>,<4,5,2^9>,<5,5,2^11>];
EX3 := [<0,1,1>,<0,2,1>,<0,3,3^2>,<1,1,2>,<1,2,2*3>,<1,3,2*3^3>,<2,2,2*3^2>,<2,3,2*3^4>,<3,3,2*3^6>];
EX5 := [<0,1,1>,<0,2,5>,<1,1,2^2>,<1,2,2^2*5^2>,<2,2,2^2*5^3>];
for c in [<2, EX2, 1, "ex2">, <3, EX3, 2, "ex3">, <5, EX5, 3, "ex5">] do
    p, tab, num, lab := Explode(c);
    bad := [t : t in tab | gQ(KNOWN[p], p, t[1], t[2]) ne t[3]];
    Report(~R, IsEmpty(bad), Sprintf("Theorem 3.1 (newmain2), Table %o (%o): g_{s,N}(Q,%o)", num, lab, p),
        IsEmpty(bad) select Sprintf("all %o entries match", #tab) else Sprintf("differ at %o", bad));
end for;
EXGE7 := [<7, 1, 2*3>, <11, 5, 2*5>, <13, 1, 2^2*3>, <17, 2^3, 2^6*17>, <37, 2^2*3, 2^4*3^3*37>];
bad := [c[1] : c in EXGE7 | <gQ(KNOWN[c[1]], c[1], 0, 1), gQ(KNOWN[c[1]], c[1], 1, 1)> ne <c[2], c[3]>];
Report(~R, IsEmpty(bad), "Theorem 3.1 (newmain2), Table 4 (exge7): g_{0,1} and g_{1,1} for l = 7, 11, 13, 17, 37",
    IsEmpty(bad) select "all 10 entries match" else Sprintf("differ at l = %o", bad));

// Table 5 (ex9-72-0-5): the degree sets of 9.72.0.5.
T5 := [<0,1,{1,6}>,<0,2,{1,6,54}>,<0,3,{9,54,486}>,<1,1,{6}>,<1,2,{6,54}>,<1,3,{54,486}>,<2,2,{54}>,<2,3,{486}>,<3,3,{4374}>];
bad := [<t[1], t[2]> : t in T5 | KNOWN[3]["9.72.0.5"][<t[1], t[2]>] ne t[3]];
Report(~R, IsEmpty(bad), "Table 5 (ex9-72-0-5)", IsEmpty(bad) select "all 9 degree sets of 9.72.0.5 match" else Sprintf("differ at %o", bad));

// Theorem 1.2 (ell3intro): every 3-adic image satisfies the bound (the exceptional bound for 9.27.0.1, 9.27.0.2
// when s >= 2), and 9.72.0.5 (s = 0) and 9.72.0.1 (s >= 1) attain it. N <= 8.
function B3(s, N) return s eq 0 select (2*N - 4 ge 0 select 3^(2*N-4) else 1) else 2*(2*N + 2*s - 5 ge 0 select 3^(2*N+2*s-5) else 1); end function;
bad := [];
for N in [1..8] do
    for s in [0..N] do
        for lab in Keys(KNOWN[3]) do
            g := GCD(Setseq(Ext(KNOWN[3][lab], 3, s, N)));
            b := (lab in SL[3] and s ge 2) select 2^4*3^(2*N+2*s-6) else B3(s, N);
            if g mod b ne 0 then Append(~bad, <lab, s, N>); end if;
        end for;
        w := KNOWN[3][s eq 0 select "9.72.0.5" else "9.72.0.1"];
        if Min(Ext(w, 3, s, N)) ne B3(s, N) then Append(~bad, <"attained", s, N>); end if;
    end for;
end for;
Report(~R, IsEmpty(bad), "Theorem 1.2 (ell3intro)", IsEmpty(bad) select "every 3-adic image satisfies the bound, with the exceptions 9.27.0.1, 9.27.0.2; attained by 9.72.0.5 and 9.72.0.1 (N <= 8)" else Sprintf("fails at %o", bad));

// Example 1.3 (example1, the chart): the least degrees <= 54 of Z/3^s + Z/3^N.
chart := [<0,1,1>, <0,2,1>, <1,1,2>, <1,2,6>, <0,3,9>, <1,3,54>, <2,2,54>];
ok := true;
for N in [1..6] do
    for s in [0..N] do
        m := mQ(KNOWN[3], 3, s, N);
        inchart := [t : t in chart | t[1] eq s and t[2] eq N];
        if #inchart eq 1 then ok := ok and m eq inchart[1][3]; else ok := ok and m gt 54; end if;
    end for;
end for;
Report(~R, ok, "Example 1.3 (example1), the chart", "the least degrees <= 54 are exactly 1 (Z/3, Z/9), 2 (Z/3+Z/3), 6 (Z/3+Z/9), 9 (Z/27), 54 (Z/3+Z/27, Z/9+Z/9)");

// Corollary 3.3 (thm-main1): b(l,N) = g_{0,N}(Q,l) for N = n..n+3, the images of the table attain it, and for
// l = 13 the least degrees of 13.42.0.1 and 13.56.0.1 are 4 and 3.
function BLN(p, N)
    case p:
        when 2: return 2^(2*N-7);   when 3: return 3^(2*N-4);   when 5: return 5^(2*N-3);   when 7: return 7^(2*N-2);
        when 11: return 5*11^(2*N-2); when 13: return 13^(2*N-2); when 17: return 2^3*17^(2*N-2); when 37: return 2^2*3*37^(2*N-2);
    end case;
end function;
WIT1 := [<2, "16.96.0.95">, <3, "9.72.0.5">, <5, "25.120.0.1">, <7, "7.48.0.1">, <11, "11.120.1.3">, <17, "17.72.1.2">, <37, "37.114.4.1">];
bad := [<p, N> : p in PRIMES, N in [1..8] | N ge nQ(p) and N le nQ(p) + 3 and gQ(KNOWN[p], p, 0, N) ne BLN(p, N)];
bad cat:= [<w[1], w[2]> : w in WIT1 | not IsDefined(KNOWN[w[1]], w[2]) or Min(KNOWN[w[1]][w[2]][<0, nQ(w[1])>]) ne gQ(KNOWN[w[1]], w[1], 0, nQ(w[1]))];
m13 := <Min(KNOWN[13]["13.42.0.1"][<0, 1>]), Min(KNOWN[13]["13.56.0.1"][<0, 1>])>;
Report(~R, IsEmpty(bad) and m13 eq <4, 3>, "Corollary 3.3 (thm-main1)",
    IsEmpty(bad) select "b(l,N) = g_{0,N}(Q,l) for N = n..n+3; the listed images attain it; for l = 13 the least degrees are 4 and 3" else Sprintf("fails at %o", bad));
att13 := [k : k in Keys(KNOWN[13]) | Min(KNOWN[13][k][<0, 1>]) eq 1];
Report(~R, IsEmpty(att13), "Corollary 3.3 (thm-main1), l = 13", "no single image attains g_{0,1}(Q,13) = 1");

// Theorem 3.5 (thm-mainp2): Tables 6 to 9 (ex2new, ex3new, ex5new, tab-gstar11), g*_{s,N} without S_l.
EX2NEW := [<1,1,1>,<1,2,1>,<1,3,1>,<1,4,2^2>,<1,5,2^4>,<2,2,2>,<2,3,2^2>,<2,4,2^4>,<2,5,2^6>,<3,3,2^4>,<3,4,2^6>,<3,5,2^8>,
           <4,4,2^8>,<4,5,2^10>,<5,5,2^12>];
EX3NEW := [<0,1,1>,<0,2,1>,<0,3,3^2>,<1,1,2>,<1,2,2*3>,<1,3,2*3^3>,<2,2,2*3^3>,<2,3,2*3^5>,<3,3,2*3^7>];
EX5NEW := [<0,1,1>,<0,2,5>,<1,1,2^2>,<1,2,2^2*5^2>,<2,2,2^2*5^4>];
for c in [<2, EX2NEW, 6, "ex2new">, <3, EX3NEW, 7, "ex3new">, <5, EX5NEW, 8, "ex5new">] do
    p, tab, num, lab := Explode(c);
    imgs := Without(KNOWN[p], SL[p]);
    bad := [t : t in tab | gQ(imgs, p, t[1], t[2]) ne t[3]];
    Report(~R, IsEmpty(bad), Sprintf("Theorem 3.5 (thm-mainp2), Table %o (%o): g*_{s,N}(Q,%o)", num, lab, p),
        IsEmpty(bad) select Sprintf("all %o entries match", #tab) else Sprintf("differ at %o", bad));
end for;
GS11 := [<7, 2*3*7>, <11, 2*5*11>, <13, 2^2*3*13>, <17, 2^6*17>, <37, 2^4*3^3*37>];
bad := [c[1] : c in GS11 | gQ(Without(KNOWN[c[1]], SL[c[1]]), c[1], 1, 1) ne c[2]];
Report(~R, IsEmpty(bad), "Theorem 3.5 (thm-mainp2), Table 9 (tab-gstar11): g*_{1,1}(Q,l)", IsEmpty(bad) select "all 5 entries match" else Sprintf("differ at l = %o", bad));

// Every image satisfies the general bound or one of the exceptional ones (N <= n+3). Record which need the latter.
bad := []; EXC := AssociativeArray(); MINS := AssociativeArray();
for p in PRIMES do
    EXC[p] := {};
    for lab in Keys(KNOWN[p]) do
        for N in [1..nQ(p)+3] do
            for s in [1..N] do
                g := GCD(Setseq(Ext(KNOWN[p][lab], p, s, N)));
                if g mod MainBound(p, s, N) eq 0 then continue; end if;
                if exists{a : a in ExcBounds(p, s, N) | g mod a eq 0} then
                    Include(~EXC[p], lab);
                    MINS[p] := IsDefined(MINS, p) select Min(MINS[p], s) else s;
                else
                    Append(~bad, <p, lab, s, N>);
                end if;
            end for;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Theorem 3.5 (thm-mainp2), the bounds", IsEmpty(bad) select "every image satisfies the general bound or an exceptional one (N <= n+3)" else Sprintf("fails at %o", bad[1..Min(4, #bad)]));
Report(~R, &and [EXC[p] subset SL[p] : p in [2, 3, 5, 7, 11, 13]], "Theorem 3.5 (thm-mainp2), the exceptions",
    "the images that need an exceptional bound lie in S_l for l = 2, 3, 5, 7, 11, 13");
// Remark 3.2 (rem-noncmdata): S_l is exactly the set of images violating the general bound for some 1 <= s <= N <= n.
ok := true;
for p in PRIMES do
    viol := {lab : lab in Keys(KNOWN[p]) | #[1 : N in [1..5], s in [1..5] | s le N and N le nQ(p) and GCD(Setseq(KNOWN[p][lab][<s, N>])) mod MainBound(p, s, N) ne 0] gt 0};
    if p in [17, 37] then ok := ok and #viol eq 0; else ok := ok and viol eq SL[p]; end if;
end for;
Report(~R, ok, "Remark 3.2 (rem-noncmdata)", "S_l is exactly the set of images that violate the general bound of Theorem 3.5");
// The proof for l = 2: 16.64.2.1 meets the general bound for s <= 3 and has g = 3*2^(2N+2s-9) for s >= 4.
S := KNOWN[2]["16.64.2.1"];
ok := &and [GCD(Setseq(S[<s, N>])) mod MainBound(2, s, N) eq 0 : N in [1..5], s in [1..3] | s le N]
      and &and [GCD(Setseq(S[<s, N>])) eq 3*2^(2*N+2*s-9) : N in [4..5], s in [4..5] | s le N];
Report(~R, ok, "Theorem 3.5 (thm-mainp2), proof for l = 2", "16.64.2.1 meets the general bound for s <= 3 and has g = 3*2^(2N+2s-9) for s >= 4");
Report(~R, (not IsDefined(MINS, 2) or MINS[2] ge 4) and &and [not IsDefined(MINS, p) or MINS[p] ge 2 : p in [3, 5]],
    "Theorem 3.5 (thm-mainp2), where the exceptions occur", "only for s >= 4 when l = 2 and s >= 2 when l = 3, 5");
ok := &and [GCD(Setseq(Ext(KNOWN[5]["25.75.2.1"], 5, s, N))) mod (2^5*5^(2*N+2*s-5)) eq 0
            and GCD(Setseq(Ext(KNOWN[5]["25.50.2.1"], 5, s, N))) mod (2^4*3*5^(2*N+2*s-5)) eq 0 : N in [2..5], s in [2..5] | s le N];
Report(~R, ok, "Theorem 3.5 (thm-mainp2), l = 5", "25.75.2.1 satisfies the bound 2^5*5^(2N+2s-5) and 25.50.2.1 the bound 2^4*3*5^(2N+2s-5) (s >= 2)");
// main_v14: every exceptional bound of Theorem 3.5 is attained by every T. A group G of S_l is defined modulo
// l^d with d <= s, so every degree is |G_d| l^(2(N+s-2d)) (equation (1)). For l = 7 the values are |G_1| 7^(2N+2s-4)
// with |G_1| = 96, 72, 36, 18. N <= n+2.
EXACT := [<2, "16.64.2.1", 4, func<s, N | 3*2^(2*N+2*s-9)>>, <3, "9.27.0.1", 2, func<s, N | 2^4*3^(2*N+2*s-6)>>,
          <3, "9.27.0.2", 2, func<s, N | 2^4*3^(2*N+2*s-6)>>, <5, "25.75.2.1", 2, func<s, N | 2^5*5^(2*N+2*s-5)>>,
          <5, "25.50.2.1", 2, func<s, N | 2^4*3*5^(2*N+2*s-5)>>, <7, "7.21.0.1", 1, func<s, N | 96*7^(2*N+2*s-4)>>,
          <7, "7.28.0.1", 1, func<s, N | 72*7^(2*N+2*s-4)>>, <7, "7.56.1.2", 1, func<s, N | 36*7^(2*N+2*s-4)>>,
          <7, "7.112.1.2", 1, func<s, N | 18*7^(2*N+2*s-4)>>, <11, "11.55.1.1", 1, func<s, N | 2^4*3*5*11^(2*N+2*s-4)>>,
          <13, "13.91.3.2", 1, func<s, N | 2^5*3^2*13^(2*N+2*s-4)>>];
bad := [];
for c in EXACT do
    p, lab, s0, F := Explode(c);
    for N in [s0..nQ(p)+2] do
        for s in [s0..N] do
            if Ext(KNOWN[p][lab], p, s, N) ne {F(s, N)} then Append(~bad, <lab, s, N>); end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Theorem 3.5 (thm-mainp2), the exceptional values", IsEmpty(bad) select "every T has the stated exceptional degree, for every group of S_l (l = 2, 3, 5, 7, 11, 13; N <= n+2)" else Sprintf("fails at %o", bad));
Report(~R, &and [KNOWN[7][c[1]][<1, 1>] eq {c[2]} : c in [<"7.21.0.1", 96>, <"7.28.0.1", 72>, <"7.56.1.2", 36>, <"7.112.1.2", 18>]]
           and KNOWN[11]["11.55.1.1"][<1, 1>] eq {240} and KNOWN[13]["13.91.3.2"][<1, 1>] eq {288},
    "Theorem 3.5 (thm-mainp2), proof: g_{1,1}(G) = |G_1| for G in S_7, S_11, S_13", "96, 72, 36, 18; 240; 288");
// Corollary 3.4 (cor-noncmfield): nu_l(b(l,N)) = nu_l(g_{0,n}(Q,l)) + 2N - 2n, which gives the bound on N.
ok := &and [Valuation(BLN(p, N), p) eq Valuation(gQ(KNOWN[p], p, 0, nQ(p)), p) + 2*N - 2*nQ(p) and BLN(p, N) eq gQ(KNOWN[p], p, 0, N) : p in PRIMES, N in [1..8] | N ge nQ(p)];
Report(~R, ok, "Corollary 3.4 (cor-noncmfield)", "b(l,N) = g_{0,N}(Q,l) and nu_l(b(l,N)) = nu_l(g_{0,n}(Q,l)) + 2N - 2n for N >= n, all 8 primes");

// Best possible: the images of Table 19 attain the bound (l not 13), N <= n+2.
bad := [];
for p in [2, 3, 5, 7, 11, 17, 37] do
    for N in [1..nQ(p)+2] do
        for s in [1..N] do
            lab := p eq 2 select (s eq 1 select "8.96.0.40" else "8.96.0.1") else
                   ["9.72.0.1", "5.120.0.1", "7.48.0.1", "11.120.1.3", "17.72.1.2", "37.114.4.1"][Index([3, 5, 7, 11, 17, 37], p)];
            if Min(Ext(KNOWN[p][lab], p, s, N)) ne MainBound(p, s, N) then Append(~bad, <lab, s, N>); end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "Theorem 3.5 (thm-mainp2), best possible", IsEmpty(bad) select "the listed images attain the bound for l = 2, 3, 5, 7, 11, 17, 37 (N <= n+2)" else Sprintf("fails at %o", bad));
// l = 13: the bound is the gcd of 13.42.0.1 (2^4*3*13^e) and 13.56.0.1 (2^2*3^2*13^e), and no single image attains it.
ok := true; single := [];
for N in [1..3] do
    for s in [1..N] do
        e := 2*N + 2*s - 3;
        a := Ext(KNOWN[13]["13.42.0.1"], 13, s, N); b := Ext(KNOWN[13]["13.56.0.1"], 13, s, N);
        ok := ok and a eq {2^4*3*13^e} and b eq {2^2*3^2*13^e} and GCD(Min(a), Min(b)) eq MainBound(13, s, N);
        single cat:= [k : k in Keys(KNOWN[13]) | not k in SL[13] and Min(Ext(KNOWN[13][k], 13, s, N)) eq MainBound(13, s, N)];
    end for;
end for;
Report(~R, ok and IsEmpty(single), "Theorem 3.5 (thm-mainp2), l = 13", "the bound is the gcd of the degrees of 13.42.0.1 and 13.56.0.1, and no single image attains it (N <= 3)");

// Remark 3.6 (rem-noncmopen) and Table 10 (ex5-unknown): the open cases.
EX5UNK := [<0,1,1>,<0,2,5>,<1,1,2^2>,<1,2,2^2*5>,<2,2,2^2*5>];
imgs5 := With(KNOWN[5], OPEN[5]);
bad := [t : t in EX5UNK | gQ(imgs5, 5, t[1], t[2]) ne t[3]];
Report(~R, IsEmpty(bad) and #Keys(OPEN[5]) gt 0, "Remark 3.6 (rem-noncmopen), Table 10 (ex5-unknown)",
    Sprintf("g_{s,N}(Q,5) with the %o subgroups of 25.250.14.1 added", #Keys(OPEN[5])));
imgs11 := With(KNOWN[11], OPEN[11]);
Report(~R, #Keys(OPEN[11]) gt 0 and &and [gQ(imgs11, 11, k[1], k[2]) eq gQ(KNOWN[11], 11, k[1], k[2]) : k in [<0, 1>, <1, 1>]],
    "Remark 3.6 (rem-noncmopen), l = 11", Sprintf("the %o subgroups of 121.6655.511.1 do not change Table 4", #Keys(OPEN[11])));
imgs7 := With(KNOWN[7], OPEN[7]);
Report(~R, #Keys(OPEN[7]) gt 0 and &and [gQ(imgs7, 7, k[1], k[2]) eq gQ(KNOWN[7], 7, k[1], k[2]) : k in [<0, 1>, <1, 1>]],
    "Remark 3.6 (rem-noncmopen) and Remark 2.4 (rem-preprints), l = 7", Sprintf("the %o subgroups of 49.147.9.1 and 49.196.9.1 do not change Table 4", #Keys(OPEN[7])));

// Remark 5.27 (rem-mindeg): the tables of m_{s,N}(Q,l) for l = 2 (N <= 5) and l = 3 (N <= 3), and the entries
// where m differs from g (marked * in the paper).
MIN2 := [<0,1,1>,<0,2,1>,<0,3,1>,<0,4,2>,<0,5,2^3>,<1,1,1>,<1,2,1>,<1,3,1>,<1,4,2^2>,<1,5,2^4>,<2,2,2>,<2,3,2^2>,
         <2,4,2^4>,<2,5,2^6>,<3,3,2^4>,<3,4,2^6>,<3,5,2^8>,<4,4,2^8>,<4,5,2^10>,<5,5,2^12>];
MIN3 := [<0,1,1>,<0,2,1>,<0,3,3^2>,<1,1,2>,<1,2,2*3>,<1,3,2*3^3>,<2,2,2*3^3>,<2,3,2*3^5>,<3,3,2*3^7>];
bad := [t : t in MIN2 | mQ(KNOWN[2], 2, t[1], t[2]) ne t[3]] cat [t : t in MIN3 | mQ(KNOWN[3], 3, t[1], t[2]) ne t[3]];
star := {<2, t[1], t[2]> : t in MIN2 | t[3] ne gQ(KNOWN[2], 2, t[1], t[2])} join {<3, t[1], t[2]> : t in MIN3 | t[3] ne gQ(KNOWN[3], 3, t[1], t[2])};
Report(~R, IsEmpty(bad) and star eq {<2,4,4>, <2,4,5>, <2,5,5>, <3,2,2>, <3,2,3>, <3,3,3>}, "Remark 5.27 (rem-mindeg), the non-CM tables",
    IsEmpty(bad) select "m_{s,N}(Q,2), m_{s,N}(Q,3) match, and m differs from g exactly at the starred entries" else Sprintf("differ at %o", bad));

// The printed tables in ../nonCM_results/tables_noncm_OUTPUT.txt agree with the tables computed here.
function ReadNested(txt, pos)      // the bracketed list starting at the first "[" after position pos
    i := Index(txt[pos..#txt], "[") + pos - 1;
    depth := 0; j := i;
    repeat
        if txt[j] eq "[" then depth +:= 1; elif txt[j] eq "]" then depth -:= 1; end if;
        j +:= 1;
    until depth eq 0;
    return eval txt[i..j-1];
end function;
txt := TABLESNONCMTXT;
bad := [];
for p in PRIMES do
    hdr := Sprintf("============================ %o ============================", p);
    k := Index(txt, hdr);
    if k eq 0 then Append(~bad, <p, "missing">); continue; end if;
    blk := txt[k..#txt];
    Lmin := ReadNested(blk, Index(blk, Sprintf("Min %o-primary torsion", p)));
    Lgcd := ReadNested(blk, Index(blk, Sprintf("GCD  %o-primary torsion", p)));
    for s in [0..nQ(p)] do
        for j in [1..#Lgcd[s+1]] do
            N := s eq 0 select j else s + j - 1;
            if Lgcd[s+1][j] ne gQ(KNOWN[p], p, s, N) or Lmin[s+1][j] ne mQ(KNOWN[p], p, s, N) then Append(~bad, <p, s, N>); end if;
        end for;
    end for;
end for;
Report(~R, IsEmpty(bad), "tables_noncm_OUTPUT.txt", IsEmpty(bad) select "the printed tables of g and m agree with the ones computed here, all 8 primes" else Sprintf("differ at %o", bad));

//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// PART B. Explicit curves, j-invariants and families. These use Sutherland's code.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////
print "==== Part B: explicit curves (loading Sutherland's code) ====";
HERE := GetCurrentDirectory();
ChangeDirectory(GL2DIR);
Attach("gl2.m");
load "gl2data.m";
X := GL2Load(0);
ChangeDirectory(HERE);
Qx<x> := PolynomialRing(Rationals());
Qt<t> := PolynomialRing(Rationals());

// The labels of the l-adic image of a non-CM curve E (empty if the image is all of GL_2(Z_l)).
function Images(E, p) return [s : s in GL2EllAdicImages(E, X) | PrimeOf(s) eq p]; end function;
function JoinStrings(S, sep)
    out := "";
    for i in [1..#S] do out cat:= (i gt 1 select sep else "") cat Sprint(S[i]); end for;
    return out;
end function;

// The degrees of the fields Q(R) for the points R with nR = P (n = 3 or 5, P rational): the x-coordinates are
// the roots of phi_n(x) - x(P) psi_n(x)^2, and y(R) is in Q(x(R)). Division polynomials of y^2 = x^3 + ax + b.
function DivisionDegrees(E, P, n)
    Ew, iso := WeierstrassModel(E);
    Pw := iso(P);
    a := Coefficients(Ew)[4]; b := Coefficients(Ew)[5];
    f := x^3 + a*x + b;
    psi3 := 3*x^4 + 6*a*x^2 + 12*b*x - a^2;
    P4 := x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - 8*b^2 - a^3;      // psi4 = 4 y P4
    if n eq 3 then
        psi := psi3; phi := x*psi3^2 - 8*f*P4;
    else
        psi := 32*f^2*P4 - psi3^3;
        phi := x*psi^2 - 8*f*psi3*P4*(psi - 4*P4^2);
    end if;
    g := phi - Pw[1]*psi^2;
    return Sort([Degree(h[1]) : h in Factorization(g)]), g;
end function;

// Example 1.1 (before Theorem 1.2): 54.b2 and 54.b3.
E := EllipticCurve([1, -1, 1, -14, 29]);
T, mT := TorsionSubgroup(E);
degs := DivisionDegrees(E, mT(T.1), 3);
E3 := TorsionSubgroup(BaseChange(E, QuadraticField(-3)));
Report(~R, Conductor(E) eq 54 and Invariants(T) eq [9] and degs eq [9] and Images(E, 3) eq ["9.72.0.5"]
           and #[i : i in Invariants(E3) | i mod 3 eq 0] le 1, "Example 1.1, the curve 54.b2",
    Sprintf("y^2+xy+y = x^3-x^2-14x+29: conductor 54, E(Q)_tors = Z/9, the points R with 3R = P have degree %o, 3-adic image %o, E[3] not over Q(sqrt(-3))", degs, JoinStrings(Images(E, 3), " ")));
E := EllipticCurve([1, -1, 1, 1, -1]);
T, mT := TorsionSubgroup(E);
degs, g := DivisionDegrees(E, mT(T.1), 3);
cbrt2 := exists{h : h in Factorization(g) | Degree(h[1]) eq 3 and IsIsomorphic(NumberField(h[1]), NumberField(x^3 - 2))};
TK := TorsionSubgroup(BaseChange(E, QuadraticField(-3)));
Report(~R, Conductor(E) eq 54 and Invariants(T) eq [3] and cbrt2 and #[i : i in Invariants(TK) | i mod 3 eq 0] eq 2 and Images(E, 3) eq ["9.72.0.1"],
    "Example 1.1, the curve 54.b3", Sprintf("y^2+xy+y = x^3-x^2+x-1: conductor 54, E(Q)_tors = Z/3, some R' with 3R' = P' has Q(R') = Q(cbrt 2), Z/3+Z/3 over Q(sqrt(-3)), 3-adic image %o", JoinStrings(Images(E, 3), " ")));

// Theorem 1.2 and Theorem 3.5: the j-maps j_1, j_2 (l = 3) and j_1, j_2 (l = 7), at several non-CM values of t.
function ImagesOfj(j, p) return Images(EllipticCurveFromjInvariant(j), p); end function;
Qu<u> := FunctionField(Rationals());
J3 := [<2187*(u-1)^3*(u+1)^3*(2*u^3+3*u^2-3*u-5)*(u^6+3*u^5+6*u^4+u^3-3*u^2+12*u+16)^3/(u^3-3*u-1)^9, "9.27.0.1", 3>,
       <-27*(u^3-3)^3*(u^3-9*u-12)^3*(5*u^3+18*u^2+18*u+3)^3/(u^3+3*u^2-3)^9, "9.27.0.2", 3>,
       <64*u^3*(u^2+7)^3*(u^2-7*u+14)^3*(5*u^2-14*u-7)^3/(u^3-7*u^2+7*u+7)^7, "7.21.0.1", 7>,
       <u*(u+1)^3*(u^2-5*u+1)^3*(u^2-5*u+8)^3*(u^4-5*u^3+8*u^2-7*u+7)^3/(u^3-4*u^2+3*u+1)^7, "7.28.0.1", 7>];
for c in J3 do
    J, lab, p := Explode(c);
    got := [];
    for t0 in [2, 5, 1/2, 5/3] do
        j := Evaluate(J, t0);
        if HasComplexMultiplication(EllipticCurveFromjInvariant(j)) then continue; end if;     // skip CM values
        Append(~got, <t0, ImagesOfj(j, p)>);
    end for;
    Report(~R, #got ge 2 and &and [lab in g[2] : g in got], Sprintf("Theorem %o, the j-map for %o", p eq 3 select "1.2 (ell3intro) and 3.5" else "3.5 (thm-mainp2)", lab),
        JoinStrings([Sprintf("t=%o: %o", g[1], JoinStrings(g[2], " ")) : g in got], ", "));
end for;

// Theorem 3.5 (thm-mainp2): the exceptional j-invariants.
ok := &and ["16.64.2.1" in ImagesOfj(j, 2) : j in [-3*18249920^3/17^16, -7*1723187806080^3/79^16]];
Report(~R, ok, "Theorem 3.5 (thm-mainp2), l = 2", "j = -3*18249920^3/17^16 and -7*1723187806080^3/79^16 have 2-adic image 16.64.2.1");
i5 := [ImagesOfj(2^12*3^3*5^7*29^3/7^5, 5), ImagesOfj(2^4*3^2*5^7*23^3, 5)];
Report(~R, "25.75.2.1" in i5[1] and "25.50.2.1" in i5[2], "Theorem 3.5 (thm-mainp2), l = 5",
    Sprintf("j = 2^12*3^3*5^7*29^3/7^5 has image %o and j = 2^4*3^2*5^7*23^3 has image %o", JoinStrings(i5[1], " "), JoinStrings(i5[2], " ")));
i7 := ImagesOfj(3^3*5*7^5/2^7, 7);
Report(~R, exists{s : s in i7 | s in ["7.56.1.2", "7.112.1.2"]}, "Theorem 3.5 (thm-mainp2), l = 7", Sprintf("j = 3^3*5*7^5/2^7 has 7-adic image %o", JoinStrings(i7, " ")));
ok := &and ["13.91.3.2" in ImagesOfj(j, 13) : j in [2^4*5*13^4*17^3/3^13, -2^12*5^3*11*13^4/3^13, 2^18*3^3*13^4*127^3*139^3*157^3*283^3*929/(5^13*61^13)]];
Report(~R, ok, "Theorem 3.5 (thm-mainp2), l = 13", "the three j-invariants have 13-adic image 13.91.3.2");
C := EllipticCurve([0, -1, 1, -7, 10]);
Report(~R, Rank(C) eq 1 and IsIsomorphic(C, EllipticCurve("121b1")) and X["11.55.1.1"]`genus eq 1, "Theorem 3.5 (thm-mainp2), l = 11",
    "X_ns^+(11): y^2 + y = x^3 - x^2 - 7x + 10 is 121b1 of rank 1, and 11.55.1.1 has genus 1");

// Theorems 1.2 and 3.5 state the exceptional bound for every curve whose j-invariant comes from an image G in
// S_l. Such a curve may have a smaller image H inside a conjugate of G. The known images H inside some G in S_l
// are 7.112.1.2 < 7.56.1.2 and 7.56.1.2, 7.112.1.2 < 7.28.0.1, all in S_7 with the same bound.
Ex := GL2LoadExamples(:filename:=GL2DIR cat "/examples.txt");
known := GL2SortLabels(Setseq(&join{Seqset(s) : s in Keys(Ex)}));
SLALL := ["16.64.2.1", "9.27.0.1", "9.27.0.2", "25.75.2.1", "25.50.2.1", "7.112.1.2", "7.56.1.2", "7.28.0.1", "7.21.0.1", "11.55.1.1", "13.91.3.2"];
lev := func<lab | StringToInteger(Split(lab, ".")[1])>;
ind := func<lab | StringToInteger(Split(lab, ".")[2])>;
inside := {};
for g in SLALL do
    for h in known do
        if h eq g or PrimeOf(h) ne PrimeOf(g) or ind(h) mod ind(g) ne 0 then continue; end if;
        M := LCM(lev(g), lev(h));
        if IsConjugateSubgroup(GL(2, Integers(M)), GL2Lift(X[g]`subgroup, M), GL2Lift(X[h]`subgroup, M)) then Include(~inside, <g, h>); end if;
    end for;
end for;
Report(~R, inside eq {<"7.56.1.2", "7.112.1.2">, <"7.28.0.1", "7.56.1.2">, <"7.28.0.1", "7.112.1.2">}, "Theorems 1.2 and 3.5, smaller images",
    "the known images inside a group of S_l are 7.112.1.2 < 7.56.1.2 and 7.56.1.2, 7.112.1.2 < 7.28.0.1, all in S_7 with the same bound");

// Tables 17 and 19 (cor3-2table1, thm35_emap): each family E_t : y^2 = x^3 + A(t)x + B(t) has the stated image.
FAM := [
 <17, "16.96.0.95", -27*t^16 + 216*t^14 - 324*t^12 -216*t^10 + 270*t^8 - 216*t^6 -324*t^4 + 216*t^2 - 27,
   54*t^24 - 648*t^22 + 2268*t^20 -1512*t^18 - 3078*t^16 + 3888*t^14 +1512*t^12 + 3888*t^10 - 3078*t^8 -1512*t^6 + 2268*t^4 - 648*t^2 + 54>,
 <17, "9.72.0.5", -27*t^12 + 324*t^10 + 756*t^9 +486*t^8 - 972*t^7 - 3078*t^6 -4860*t^5 - 5103*t^4 - 3456*t^3 -1458*t^2 - 324*t - 27,
   54*t^18 - 972*t^16 - 2268*t^15 +1458*t^14 + 16524*t^13 + 39690*t^12 +58320*t^11 + 73386*t^10 + 109728*t^9
   +174960*t^8 + 228420*t^7 + 222912*t^6 +160380*t^5 + 84078*t^4 + 30780*t^3 +7290*t^2 + 972*t + 54>,
 <17, "25.120.0.1", -27*t^20 + 324*t^15 - 378*t^10 - 324*t^5 - 27, 54*t^30 - 972*t^25 + 4050*t^20 +4050*t^10 + 972*t^5 + 54>,
 <17, "7.48.0.1", -27*t^8 + 108*t^7 + 378*t^6 - 945*t^4 -1512*t^3 - 1134*t^2 - 324*t - 27,
   54*t^12 - 324*t^11 - 810*t^10 + 2484*t^9 +9396*t^8 + 11988*t^7 + 14742*t^6 +26244*t^5 + 30780*t^4 + 19116*t^3 +6318*t^2 + 972*t + 54>,
 <17, "13.56.0.1", -27*t^20 + 216*t^19 - 1080*t^18 +3888*t^17 - 9936*t^16 + 20628*t^15 -30024*t^14 + 35208*t^13
   - 26352*t^12 +10800*t^11 - 13338*t^10 - 10800*t^9 -26352*t^8 - 35208*t^7 - 30024*t^6 -20628*t^5 - 9936*t^4 - 3888*t^3 -1080*t^2 - 216*t - 27,
   54*t^30 - 648*t^29 + 4536*t^28 -22896*t^27 + 88128*t^26 - 274428*t^25 +695304*t^24 - 1457352*t^23 + 2528496*t^22
   -3565296*t^21 + 4171986*t^20 - 3683880*t^19 +2946024*t^18 - 1375704*t^17 + 1493640*t^16 +1493640*t^14 + 1375704*t^13
   +2946024*t^12 +3683880*t^11 + 4171986*t^10 + 3565296*t^9 +2528496*t^8 + 1457352*t^7 + 695304*t^6 +274428*t^5 + 88128*t^4
   +22896*t^3 +4536*t^2 + 648*t + 54>,
 <19, "8.96.0.40", -1769472*t^16 + 3538944*t^14 - 1327104*t^12 - 221184*t^10 - 1589760*t^8 - 13824*t^6 - 5184*t^4 + 864*t^2 - 27,
   905969664*t^24 - 2717908992*t^22 + 2378170368*t^20 - 396361728*t^18 - 1985347584*t^16 + 1847328768*t^14
   + 229146624*t^12 + 115458048*t^10 - 7755264*t^8 - 96768*t^6 + 36288*t^4 - 2592*t^2 + 54>,
 <19, "8.96.0.1", -27*t^16 - 6048*t^8 - 6912, -54*t^24 + 28512*t^16 + 456192*t^8 - 221184>,
 <19, "9.72.0.1", -2187*t^12 - 8748*t^11 - 13122*t^10 - 25272*t^9 -69255*t^8 - 113724*t^7 - 102222*t^6
   - 49572*t^5 -9882*t^4 + 1764*t^3 + 1404*t^2 + 288*t + 21,
   39366*t^18 + 236196*t^17 + 590490*t^16 - 26244*t^15 - 4264650*t^14 - 12360924*t^13 - 18639072*t^12
   - 17854668*t^11 - 12766248*t^10 - 9195120*t^9 - 7885350*t^8 - 6283008*t^7 - 3772278*t^6 - 1604124*t^5
   - 473310*t^4 - 94284*t^3 - 11988*t^2 - 864*t - 26>,
 <19, "5.120.0.1", -27*t^20 - 6156*t^15 - 13338*t^10 + 6156*t^5 - 27, 54*t^30 - 28188*t^25 - 540270*t^20 - 540270*t^10 + 28188*t^5 + 54>
];
for fam in FAM do
    num, lab, A, B := Explode(fam);
    p := PrimeOf(lab);
    got := [];
    for t0 in [2, 3, 5] do
        a := Evaluate(A, t0); b := Evaluate(B, t0);
        if 4*a^3 + 27*b^2 eq 0 then continue; end if;
        Append(~got, <t0, Images(EllipticCurve([a, b]), p)>);
    end for;
    // lab is the image, and no image of larger index occurs (so lab is the generic image of the family)
    ok := &and [lab in g[2] and #[s : s in g[2] | X[s]`index gt X[lab]`index] eq 0 : g in got];
    Report(~R, ok, Sprintf("Table %o, the family for %o", num, lab), JoinStrings([Sprintf("t=%o: %o", g[1], JoinStrings(g[2], " ")) : g in got], ", "));
end for;

// The example after Table 17: A(1), B(1) of 25.120.0.1 give 11a3, with E(Q)_tors = Z/5 = <P> and a point R
// with 5R = P and [Q(R):Q] = 5.
a := Evaluate(FAM[3][3], 1); b := Evaluate(FAM[3][4], 1);
E := EllipticCurve([a, b]);
T, mT := TorsionSubgroup(E);
degs := DivisionDegrees(E, mT(T.1), 5);
Report(~R, a eq -432 and b eq 8208 and IsIsomorphic(E, EllipticCurve("11a3")) and Invariants(T) eq [5] and 5 in degs,
    "The example after Table 17 (l = 5)", Sprintf("A(1) = %o, B(1) = %o, the curve is 11.a3 (Cremona 11a3), E(Q)_tors = Z/5, the points R with 5R = P have degrees %o", a, b, degs));

// Table 18 (cor3-2table2): the models of the modular curves of genus > 0.
E := EllipticCurve([0, -1, 1, 0, 0]);
Report(~R, IsIsomorphic(E, EllipticCurve("11a3")) and Rank(E) eq 0 and X["11.120.1.3"]`genus eq 1, "Table 18 (cor3-2table2), 11.120.1.3",
    "y^2 + y = x^3 - x^2 is 11.a3 (Cremona 11a3), of rank 0, and the curve has genus 1");
E := EllipticCurve([1, -1, 1, -1, 0]);
Report(~R, IsIsomorphic(E, EllipticCurve("17a4")) and Rank(E) eq 0 and X["17.72.1.2"]`genus eq 1, "Table 18 (cor3-2table2), 17.72.1.2",
    "y^2 + xy + y = x^3 - x^2 - x is 17.a4 (Cremona 17a4), of rank 0, and the curve has genus 1");
P2<xx, yy, zz> := ProjectiveSpace(Rationals(), 2);
C := Curve(P2, xx^5*yy - xx^5*zz + xx^4*zz^2 - 5*xx^3*yy^2*zz + 2*xx^3*yy*zz^2 - xx^3*zz^3 + xx^2*yy^3*zz
               + 7*xx^2*yy^2*zz^2 - 3*xx^2*yy*zz^3 + xx^2*zz^4 - 6*xx*yy^2*zz^3 + 3*xx*yy*zz^4 - xx*zz^5 + yy^2*zz^4);
Report(~R, IsDefined(X, "37.114.4.1") and X["37.114.4.1"]`genus eq 4 and Genus(C) eq 4 and not IsDefined(X, "37.144.4.1"),
    "Table 18 (cor3-2table2), 37.114.4.1", "the label exists and has genus 4, the plane model has geometric genus 4 (and 37.144.4.1 is not a label)");

printf "\nNon-CM part of the paper: %o passed, %o failed (%o seconds)\n", #[r : r in R | r], #[r : r in R | not r], Round(Realtime(T0));

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
