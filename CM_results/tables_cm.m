//////////////////////////////////////////////////////////////////////////////////
// tables_cm.m
//
// The CM counterpart of ../nonCM_results/tables_noncm.m, with output in the same layout.
// Reads the degree data ellprimaryCM_Ss_ell<p>.txt and ellprimaryCM_Sslong_ell<p>.txt (made by ellprimaryCM.m,
// in the same format as ../nonCM_results/ellprimary_Ss.txt) and prints, for each prime
// l in {2, 3, 5, 7, 11, 13, 17, 19, 23, 43} and 0 <= s <= N <= n^CM(Q,l):
//   * m_{s,N}(Q,l), the least degree [Q(T):Q], and g_{s,N}(Q,l), the gcd of the degrees, over all CM
//     l-adic images (Theorem 5.24 of main_v14.tex: Tables 12 and 13 for l = 2, 3, and the values of Table 14,
//     and the minimal degrees of Remark 5.27);
//   * the images G whose g_{s,N}(G) is not divisible by the least of the g_{s,N}(G);
//   * the images attaining the minimal degrees, with the CM order and the twist that give the curve (see the end).
// Here n^CM(Q,l) = 5, 4 for l = 2, 3, n^CM = 2 for l in {7, 11, 19, 43} and n^CM = 1 otherwise (Definition 5.19 and Remark 5.20 of main_v14.tex).
// It needs only Magma (not Sutherland's code). Run it from this folder:
//     magma -b QUIT:=1 tables_cm.m > tables_cm_OUTPUT.txt
// or from any folder with CMDIR set to this folder (see the SETTINGS).
//////////////////////////////////////////////////////////////////////////////////

// -----------------------------------------------------------------------------------------------
// SETTINGS. You can give this on the command line (magma -b NMAX:=6 tables_cm.m), or instead
// remove the // in front of the line below and fill in your value.
//
// NMAX := 6;      // use all levels N <= NMAX computed for every image, instead of N <= n^CM(Q,l)
// CMDIR := "/path/to/ell-primary/CM_results";   // the folder with the data files (default: the current folder)
//
// To run it from inside Magma instead of from a terminal: start Magma, then type
//     ChangeDirectory("/path/to/ell-primary/CM_results");
//     load "tables_cm.m";
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
// -----------------------------------------------------------------------------------------------

SetColumns(80);

PRIMES := [2, 3, 5, 7, 11, 13, 17, 19, 23, 43];
HERE := GetCurrentDirectory();
if assigned CMDIR then ChangeDirectory(Sprint(CMDIR)); end if;
try
  _ := Read("ellprimaryCM_Ss_ell2.txt");
catch err
  ChangeDirectory(HERE);
  error "STOPPED: the data file ellprimaryCM_Ss_ell2.txt is not in the folder where Magma runs. Run tables_cm.m from the folder CM_results, or set CMDIR to it (see the SETTINGS).";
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
SS := AssociativeArray();
SS[2] := SSCM_2; SS[3] := SSCM_3; SS[5] := SSCM_5; SS[7] := SSCM_7; SS[11] := SSCM_11;
SS[13] := SSCM_13; SS[17] := SSCM_17; SS[19] := SSCM_19; SS[23] := SSCM_23; SS[43] := SSCM_43;

// The lines <"label",D,data,<t,d,Mdelta,e,stable,ratios>,<generators>>, of ellprimaryCM_Sslong_ell<p>.txt.
function ReadLongCM(file)
  return [* eval l[1..#l-1] : l in Split(Read(file), "\n") | #l gt 1 and l[1] eq "<" *];
end function;

// DATA[p] lists the images as <D, twist, label, d_0, Mdelta, e, stable, ratios, data>, where data[s+1] lists
// the degree sets [Q(T):Q] for N = max(s,1), max(s,1)+1, ... (the same layout as ellprimary_Ss.txt).
DATA := AssociativeArray();
for p in PRIMES do
  long := ReadLongCM(Sprintf("ellprimaryCM_Sslong_ell%o.txt", p));
  assert #long eq #SS[p] and &and[long[i][1] eq SS[p][i][1] and long[i][2] eq SS[p][i][2] and long[i][3] eq SS[p][i][3] : i in [1..#long]];
  DATA[p] := [* <x[2], x[4][1], x[1], x[4][2], x[4][3], x[4][4], x[4][5], x[4][6], x[3]> : x in long *];
end for;
ChangeDirectory(HERE);

function nCM(p)
  if p eq 2 then return 5; elif p eq 3 then return 4; elif p in {7, 11, 19, 43, 67, 163} then return 2; else return 1; end if;
end function;

// The number of levels N to use for p: n^CM(Q,p), or NMAX, but at most the levels computed for every image.
function Levels(p, NMAX)
  computed := Min([#e[9][1] : e in DATA[p]]);
  return Min(NMAX eq 0 select nCM(p) else NMAX, computed);
end function;
NMAXARG := not assigned NMAX select 0 else (Type(NMAX) eq RngIntElt select NMAX else StringToInteger(NMAX));

// The data of one image cut down to N <= np, in the layout of tables_noncm.m: data[s+1][i] is the
// degree set for N = max(s,1) + i - 1.
function Cut(e, np)
  return [[e[9][s+1][i] : i in [1..np - Max(s,1) + 1]] : s in [0..np]];
end function;

// An image: <label, D, twist> (the same label occurs for several orders D).
function Name(e) return <e[3], e[1], e[2]>; end function;

//////////////////////////////////////////////////////////////////////////////////

function DataMinGCDs(p, np)
  imgs := DATA[p];
  degmin := [[[Min(t) : t in tt] : tt in Cut(e, np)] : e in imgs];
  deggcd := [[[GCD(t) : t in tt] : tt in Cut(e, np)] : e in imgs];

  Lmin := [[Min([m[k][i] : m in degmin]) : i in [1..np - Max(k-1,1) + 1]] : k in [1..np+1]];
  Lgcd := [[GCD([m[k][i] : m in deggcd]) : i in [1..np - Max(k-1,1) + 1]] : k in [1..np+1]];
  Lgcds := [[Sort(Setseq({m[k][i] : m in deggcd})) : i in [1..np - Max(k-1,1) + 1]] : k in [1..np+1]];

  printf "m_{n,s}(Q): Min %o-primary torsion\n%o\n", p, Lmin;
  printf "g_{n,s}(Q): GCD  %o-primary torsion\n%o\n", p, Lgcd;

  Lgcd1 := [[tt[1] : tt in t] : t in Lgcds];
  if Lmin eq Lgcd1 then
    printf "\n --> g_{n,s}(G)=m_{n,s}(G) for almost all %o-adic images\n", p;
  else
    // In the CM case the least degree need not be the gcd of a single image.
    differ := [];
    for k in [1..np+1] do
      for i in [1..#Lmin[k]] do
        if Lmin[k][i] ne Lgcd1[k][i] then Append(~differ, <k-1, i + Max(k-1,1) - 1>); end if;
      end for;
    end for;
    printf "\n --> g_{n,s}(G)=m_{n,s}(G) for almost all %o-adic images, except that at (s,N) in %o\n     the least degree m_{n,s}(Q) is smaller than the gcd g_{n,s}(G) of every %o-adic image\n", p, differ, p;
  end if;

  return Lmin, Lgcd, Lgcds, [[[ss : ss in s | not IsDivisibleBy(ss, s[1])] : s in t] : t in Lgcds];
end function;

//////////////////////////////////////////////////////////////////////////////////

function CuentaBusqueda(p, np, s, N, MAL)
  return [Name(e) : e in DATA[p] | GCD(Cut(e, np)[s][N]) eq MAL];
end function;

procedure Cuenta(p, np)
  printf "%o\n","============================================================";
  printf "============================ %o ============================  \n",p;
  printf "%o\n\n","============================================================";
  Lmin,Lgcd,L,LL := DataMinGCDs(p, np);
  printf "\n\n Except for the following %o-primary torsion on the corresponding %o-adic images:\n where m_{n,s}(G) does not divide g_{n,s}(G) for the corresponding s,N \n\n",p,p;
  for k in [1..#LL] do
    for kk in [1..#LL[k]] do
      if #LL[k][kk] ne 0 then
        for s in LL[k][kk] do
          B := CuentaBusqueda(p, np, k, kk, s);
          printf "[%o^%o, %o^%o] - %o - %o\n", p, k-1, p, kk + Max(k-1,1) - 1, s, < b : b in B >;
        end for;
      end if;
    end for;
  end for;
  printf "\n%o\n\n", "-------------------------------------------------------------";
  printf "%o-adic images obtaining the minimal degrees \n\n",p;
  for s in [0..np] do
    Ls := [Name(e) : e in DATA[p] | Lmin[s+1] eq [GCD(d) : d in Cut(e, np)[s+1]]];
    printf "=========== s=%o -- %o =========== \n%o\n\n", s, Lmin[s+1], Ls;
  end for;
  printf "\n%o\n", "-------------------------------------------------------------";
end procedure;

//////////////////////////////////////////////////////////////////////////////////

for p in PRIMES do
  printf "Using %o images for l = %o, levels N <= %o\n", #DATA[p], p, Levels(p, NMAXARG);
end for;
for p in PRIMES do
  Cuenta(p, Levels(p, NMAXARG));
end for;

print "<H,D,t>:";
print "H = label of the CM l-adic image (as in GJLRY)";
print "D = discriminant of the CM order, t = twist";
print "The curve with image H is the twist t of the model for D:";
print "  D = -3:  y^2 = x^3 + 16t";
print "  D = -4:  y^2 = x^3 + t x";
print "  other D: the quadratic twist by t of";
print "     D = -7:   y^2 = x^3 - 1715x + 33614";
print "     D = -8:   y^2 = x^3 - 4320x + 96768";
print "     D = -11:  y^2 = x^3 - 9504x + 365904";
print "     D = -12:  y^2 = x^3 - 15x + 22";
print "     D = -16:  y^2 = x^3 - 11x + 14";
print "     D = -19:  y^2 = x^3 - 608x + 5776";
print "     D = -27:  y^2 = x^3 - 480x + 4048";
print "     D = -28:  y^2 = x^3 - 29155x + 1915998";
print "     D = -43:  y^2 = x^3 - 13760x + 621264";
print "     D = -67:  y^2 = x^3 - 117920x + 15585808";
print "     D = -163: y^2 = x^3 - 34790720x + 78984748304";
print "(the models of ellprimaryCM.m)";

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
