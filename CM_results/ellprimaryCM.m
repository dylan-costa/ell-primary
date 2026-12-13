//////////////////////////////////////////////////////////////////////////////////
// ellprimaryCM.m
//
// The CM counterpart of ../nonCM_results/ellprimary.m. For every l-adic image G of a CM elliptic curve over Q
// (orders of class number one, Tables 2, 3 and 4 of [GJLRY]) and 0 <= s <= N, it computes the set of degrees
// [Q(T):Q] = |G_N|/|H_T| for T = E[l^s] + <P>, P of exact order l^N. The gcd and the minimum of these sets are
// g_{s,N}(G) and m_{s,N}(G) (Definition 5.15 of main_v14.tex).
//
// The functions mirror those of ellprimary.m, with the suffix CM:
//
//     ellprimary.m (non-CM)      ellprimaryCM.m (CM)        what it computes
//     aux_Id(p,m,s)              aux_IdCM(p,m,s)            whether the matrix m is the identity mod p^s
//     aux_Deg(p,v,G,N,s)         aux_DegCM(p,v,G,D,N,s)     |G_N|/|H_T| for one vector v
//     DegN(p,G,N,s)              DegNCM(p,G,D,d,N,s)        the sorted set of degrees at level N, for one s
//     nQ(p)                      nCM(p)                     n(Q,l), resp. n^CM(Q,l) (Definition 5.19)
//     Degs(G,p,s)                DegsCM(G,p,D,d,s,Nmax)     <DegN(...) : N>, the row s of the data file
//
// The differences with the non-CM code:
//  * G lies in the normalizer N_{delta,phi}(Z_l) of a Cartan subgroup (Theorem 4.1). Above the level of G,
//    G_N is the full preimage of G in N_{delta,phi}(Z/l^N), not in GL(2,Z/l^N), so the kernel of reduction
//    has order l^2, not l^4 (Lemma 5.4). This is why the CM functions also take D (the discriminant of the
//    order, which gives delta and phi) and d (the level of definition of G).
//  * The non-CM code stops at n(Q,l). Here every image is computed until its degrees grow by a constant factor
//    from one level to the next (Theorem 5.17, Corollary 5.18), so the number of levels depends on the image.
//  * Degrees only depend on the G-orbit of P, so DegNCM runs over orbit representatives. It gives the same set
//    as aux_DegCM over all vectors (this is checked at the first levels of every run).
//  * Sutherland's matrices act on column vectors and Magma acts on row vectors from the right, so (as in the
//    non-CM code, and in gl2.m) we transpose.
//
// OUTPUT. Three files for the prime l, in the same format as the three non-CM files:
//     ellprimaryCM_Ss_ell<l>.txt        like ellprimary_Ss.txt: SSCM_<l>:=< ... >; with one line per image
//                                       <"label",D,<<row s=0>, <row s=1>, ...>>
//                                       where row s lists the degree sets for N = max(s,1), ..., Nmax.
//                                       D is the discriminant of the order, since one label can occur for
//                                       several orders.
//     ellprimaryCM_Sslong_ell<l>.txt    like ellprimary_Sslong.txt: one line per image
//                                       <"label",D,<<rows>>,<t,d,Mdelta,e,stable,ratios>,<generators>>,
//                                       t = twist of the model for D, d = d_0(G) (Section 5.1),
//                                       Mdelta = the invariant M of Definition 5.8 (-1 means infinity),
//                                       e = growth exponent (degrees grow by l^e per level once stable),
//                                       stable = whether every row reached constant growth, ratios = the
//                                       growth ratios of the rows s <= max(N0+1, d), generators of G at its level
//     times_ellprimaryCM_Ss_ell<l>.txt  like times_ellprimary_Ss.txt: <"label",D,seconds>
// The printed summary (the file ellprimaryCM_ell<l>_OUTPUT.txt of the repository) also checks the formulas of
// Theorem 5.11 for every image and prints g_{s,N}(Q,l), m_{s,N}(Q,l).
//
// REQUIREMENT. Sutherland's l-adic images code (Rouse, Sutherland, Zureick-Brown) must be on your computer:
//     https://github.com/AndrewVSutherland/ell-adic-galois-images
// GL2DIR is the folder that contains its file gl2.m (in that repository this is the folder "groups").
//////////////////////////////////////////////////////////////////////////////////

// -----------------------------------------------------------------------------------------------
// SETTINGS. You can give these on the command line, for example
//     magma -b QUIT:=1 GL2DIR:="/path/to/groups" ELL:=5 ellprimaryCM.m > ellprimaryCM_ell5_OUTPUT.txt
// or instead remove the // in front of a line below and fill in your value. A value set here
// replaces the one given on the command line.
//
// GL2DIR := "/path/to/ell-adic-galois-images/groups";   // the folder with Sutherland's gl2.m
// ELL := 5;                                              // the prime l (default 3)
// NMAX := 4;                                             // the largest level N (optional)
// NTARGET := 10;                                         // compute at least up to this level (optional)
// DISCS := "-27";                                        // only these discriminants, separated by commas (optional);
//                                                        // the output file names then end in _D27
//
// The three output files are written in the folder where Magma runs. Run it from this folder to replace the
// files of the repository, or from any other folder to keep them apart.
//
// To run it from inside Magma instead of from a terminal: start Magma, then type
//     ChangeDirectory("/path/to/ell-primary/CM_results");
//     load "ellprimaryCM.m";
// The printed summary then appears on the screen. The three data files are written either way.
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
// -----------------------------------------------------------------------------------------------

// A setting is a string when it comes from the command line and a number when it is set above.
function AsInteger(x) return Type(x) eq RngIntElt select x else StringToInteger(x); end function;

if not assigned GL2DIR then
  error "STOPPED: set GL2DIR to the folder that contains Sutherland's gl2.m. See the SETTINGS at the top of ellprimaryCM.m.";
end if;
HERE := GetCurrentDirectory();
ChangeDirectory(GL2DIR);
Attach("gl2.m");   // gl2data.m is not needed here
ChangeDirectory(HERE);
SetColumns(0);

// the prime to run (default 3; from the command line:  magma ELL:=2 ellprimaryCM.m)
if assigned ELL then ELL := AsInteger(ELL); else ELL := 3; end if;
EXTRA := 2;   // compute every image at least up to level max_G(M_G) + EXTRA
CAP   := 4;   // never go beyond level max(NTarget, M_G + CAP) for an image G
// optional hard cap on the level (l^(2N) vectors per level): magma NMAX:=3 ...
if assigned NMAX then NMAX := AsInteger(NMAX); else NMAX := 10^6; end if;

CMDiscs := [-3,-4,-7,-8,-11,-12,-16,-19,-27,-28,-43,-67,-163];
//////////////////////////////////////////////////////////////////////////////////
// Models and the list of images (Tables 2 and 4 of the ModelsCM paper, class number one)
//////////////////////////////////////////////////////////////////////////////////

function CM_EllipticCurve(Df2,d)
// Input: Df2=discriminant of the CM quadratic order and d=twist an integer
// return the d-twist of the elliptic curve E_cm
  case Df2:
    when -3:   s:=[ 0, 16 ]; E:=EllipticCurve([0,16*d]);
    when -12:  s:=[ -15, 22 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -27:  s:=[ -480, 4048 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -4:   s:=[ 1, 0 ]; E:=EllipticCurve([d,0]);
    when -16:  s:=[ -11, 14 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -7:   s:=[ -1715,33614 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -28:  s:=[ -29155,1915998 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -8:   s:=[ -4320, 96768 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -11:  s:=[ -9504, 365904 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -19:  s:=[ -608, 5776 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -43:  s:=[ -13760, 621264 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -67:  s:=[ -117920, 15585808 ]; E:=QuadraticTwist(EllipticCurve(s),d);
    when -163: s:=[ -34790720, 78984748304 ]; E:=QuadraticTwist(EllipticCurve(s),d);
  end case;
  return E;
end function;

// <Df2, twist, ell-adic Galois image label>  (Tables 2 and 4 of [GJLRY])
cmcurveselladicdata:=[
// Table 2: ell=2
	<-3, 1, "2.0.ns5-1.1.1">,
	<-3, 4, "2.0.ns5-2.3.1">,
	<-12,1, "2.2.ns5-1.1.1">,
	<-27,1, "2.0.ns5-1.1.1">,
	<-4, 3, "2.2.ns7-1.1.1">,
	<-4, 9, "2.2.ns7-4.2.1">,
	<-4, -9, "2.2.ns7-4.2.2">,
	<-4, 18, "2.2.ns7-8.2.1">,
	<-4, -18, "2.2.ns7-8.2.2">,
	<-4, 4, "2.2.ns7-4.4.1">,
	<-4, 1, "2.2.ns7-4.4.2">,
	<-4, -4, "2.2.ns7-4.4.3">,
	<-4, -1, "2.2.ns7-4.4.4">,
	<-4, 2, "2.2.ns7-16.4.1">,
	<-4, 8, "2.2.ns7-16.4.2">,
	<-4, -8, "2.2.ns7-16.4.3">,
	<-4, -2, "2.2.ns7-16.4.4">,
	<-16, 3, "2.4.ns7-1.1.1">,
	<-16, 2, "2.4.ns7-8.2.1">,
	<-16, 1, "2.4.ns7-8.2.2">,
	<-16, -1, "2.4.ns7-8.2.3">,
	<-16, -2, "2.4.ns7-8.2.4">,
	<-7, 1, "2.0.s-1.1.1">,
	<-28, 1, "2.2.s-1.1.1">,
	<-8, 3, "2.3.ns7-1.1.1">,
	<-8, 2, "2.3.ns7-16.2.1">,
	<-8, 1, "2.3.ns7-16.2.2">,
	<-8, -1, "2.3.ns7-16.2.3">,
	<-8, -2, "2.3.ns7-16.2.4">,
	<-11, 1, "2.0.ns5-1.1.1">,
	<-19, 1, "2.0.ns5-1.1.1">,
	<-43, 1, "2.0.ns5-1.1.1">,
	<-67, 1, "2.0.ns5-1.1.1">,
	<-163, 1, "2.0.ns5-1.1.1">,
// Table 4: ell\ne 2 & ell| Df2
	<-3, 2, "3.1.ns-1.1.1">,
	<-3, -1, "3.1.ns-3.3.1">,
	<-3, 4, "3.1.ns-9.2.1">,
	<-3, -12, "3.1.ns-9.2.2">,
	<-3, 3, "3.1.ns-27.3.1">,
	<-3, -9, "3.1.ns-27.3.2">,
	<-3, 1, "3.1.ns-9.6.1">,
	<-3, -27, "3.1.ns-9.6.2">,
	<-3, 81, "3.1.ns-27.6.1">,
	<-3, 9, "3.1.ns-27.6.2">,
	<-3, -3, "3.1.ns-27.6.3">,
	<-3, -243, "3.1.ns-27.6.4">,
	<-12, -1, "3.1.ns-1.1.1">,
	<-12, 1, "3.1.ns-3.2.1">,
	<-12, -3, "3.1.ns-3.2.2">,
	<-27, -1, "3.3.ns-1.1.1">,
	<-27, 1, "3.3.ns-3.2.1">,
	<-27, -3, "3.3.ns-3.2.2">,
	<-7, -1, "7.1.ns-1.1.1">,
	<-7, 1, "7.1.ns-7.2.1">,
	<-7, -7, "7.1.ns-7.2.2">,
	<-28, -1, "7.1.ns-1.1.1">,
	<-28, 1, "7.1.ns-7.2.1">,
	<-28, -7, "7.1.ns-7.2.2">,
	<-11, -1, "11.1.ns-1.1.1">,
	<-11, 1, "11.1.ns-11.2.1">,
	<-11, -11, "11.1.ns-11.2.2">,
	<-19, -1, "19.1.ns-1.1.1">,
	<-19, 1, "19.1.ns-19.2.1">,
	<-19, -19, "19.1.ns-19.2.2">,
	<-43, -1, "43.1.ns-1.1.1">,
	<-43, 1, "43.1.ns-43.2.1">,
	<-43, -43, "43.1.ns-43.2.2">,
	<-67, -1, "67.1.ns-1.1.1">,
	<-67, 1, "67.1.ns-67.2.1">,
	<-67, -67, "67.1.ns-67.2.2">,
	<-163, -1, "163.1.ns-1.1.1">,
	<-163, 1, "163.1.ns-163.2.1">,
	<-163, -163, "163.1.ns-163.2.2">
];

function LabelPrime(s)
  return StringToInteger(Split(s, ".")[1]);
end function;

function Table3Entries(ell)
// <Df2, twist, expected label or ""> for ell odd not dividing Df2 (Table 3 of the ModelsCM paper).
  if ell eq 2 then return []; end if;
  L := [];
  for D in CMDiscs do
    if IsDivisibleBy(D, ell) then continue; end if;
    if D ne -3 then
      c := KroneckerSymbol(D, ell) eq 1 select "s" else "ns";
      Append(~L, <D, 1, Sprintf("%o.0.%o-1.1.1", ell, c)>);
    else
      // j = 0 and ell > 3: the image depends on ell mod 9 and on a cubic twist by ell^r
      Append(~L, <D, 1, "">);
      if ell mod 9 in [4,7] then Append(~L, <D, ell^(((ell-1) div 3) mod 3), "">); end if;
      if ell mod 9 in [2,5] then Append(~L, <D, ell^((-((ell+1) div 3)) mod 3), "">); end if;
    end if;
  end for;
  return L;
end function;

//////////////////////////////////////////////////////////////////////////////////
// Groups inside the normalizer N_{delta,phi}
//////////////////////////////////////////////////////////////////////////////////

function CMParams(D)
// delta, phi exactly as in GL2Cartan (gl2.m): Cartan elements are [a+b*phi, b; delta*b, a].
// NB: for D = 1 mod 4 Sutherland uses delta=(D-f^2)/4, phi=f at every level (also odd ones).
  if D mod 4 eq 0 then return D div 4, 0; end if;
  DK := FundamentalDiscriminant(D); _, f := IsSquare(D div DK);
  return (D - f^2) div 4, f;
end function;

function LiftGens(G, D, ell, N)
// G a subgroup of N_{delta,phi}(Z/ell^e).  Returns integer generators (row-major 2x2) of G mod ell^N
// if N <= e, and otherwise of the full preimage of G inside N_{delta,phi}(Z/ell^N)
// (not inside GL(2,Z/ell^N)).
  e := Valuation(#BaseRing(G), ell);
  gens := [[Integers()!x : x in Eltseq(g)] : g in Generators(G)];
  if N le e then return gens; end if;
  delta, phi := CMParams(D);
  q := ell^e;
  lifted := [];
  for g in gens do
    b := g[2]; a := g[4];
    cartan := [a+b*phi, b, delta*b, a];            // c_{delta,phi}(a,b)
    other  := [-a, b, -delta*b+a*phi, a];          // c_{delta,phi}(a,b) * [-1,0;phi,1]
    if [x mod q : x in cartan] eq [x mod q : x in g] then
      Append(~lifted, cartan);
    else
      assert [x mod q : x in other] eq [x mod q : x in g];
      Append(~lifted, other);
    end if;
  end for;
  // kernel of N_{delta,phi}(Z/ell^N) -> N_{delta,phi}(Z/ell^e): Cartan elements = 1 mod ell^e
  kernel := &cat[ [[1+ell^k, 0, 0, 1+ell^k], [1+ell^k*phi, ell^k, delta*ell^k, 1]] : k in [e..N-1] ];
  return [[x mod ell^N : x in g] : g in lifted cat kernel];
end function;

function LiftToLevel(G, D, ell, N)
// The group generated by LiftGens (only used at small levels: Magma's group machinery on
// GL(2,Z/ell^N) needs the action on all ell^(2N) vectors, too much memory for 3^6 on 32-bit Magma).
  e := Valuation(#BaseRing(G), ell);
  H := sub<GL(2, Integers(ell^N)) | LiftGens(G, D, ell, N)>;
  if N gt e then assert #H eq #G * ell^(2*(N-e)); end if;
  return H;
end function;

function LevelOfDefinition(G, D, ell)
// smallest n >= 1 such that G is the full preimage of G mod ell^n inside N_{delta,phi}
  e := Valuation(#BaseRing(G), ell);
  NrmE := #GL2CartanNormalizer(D, ell^e);
  for n in [1..e] do
    Gn := LiftToLevel(G, D, ell, n);
    if #G * #GL2CartanNormalizer(D, ell^n) eq #Gn * NrmE then return n; end if;
  end for;
  error "LevelOfDefinition: unreachable";
end function;

function StabilizationData(D, ell)
// N0 and the growth exponent e (growth ell^e per level), from Lemmas 5.9 and 5.10 of main_v14.tex
// (N0 is the invariant M of Definition 5.8 when the growth is l^2). Uses the paper's delta, phi:
//   ell odd: delta = D/4, phi = 0;   ell = 2: delta = D/4, phi = 0 if 4 | D and
//   delta = (D_K-1)f^2/4, phi = f otherwise.
  if ell ne 2 then
    v := Valuation(D, ell); u := D div ell^v;
    if IsEven(v) and KroneckerSymbol(u, ell) eq 1 then return Max(1, v), 1; end if;   // delta a square
    return v, 2;                                                                      // N0 = nu(delta)
  end if;
  if D mod 4 eq 0 then
    delta := D div 4; phi := 0;
  else
    DK := FundamentalDiscriminant(D); _, f := IsSquare(D div DK);
    delta := ((DK-1) div 4)*f^2; phi := f;
  end if;
  v := Valuation(delta, 2); u := delta div 2^v;
  if (IsEven(v) and u mod 8 eq 1) or (IsOdd(phi) and IsEven(delta)) then
    return Max(1, D mod 4 eq 0 select Valuation(D div 4, 2) else 0), 1;
  end if;
  if phi eq 0 and u mod 8 eq 5 then return v+2, 2; end if;
  if phi eq 0 and u mod 8 in [3,7] then return v+1, 2; end if;
  return v, 2;
end function;

//////////////////////////////////////////////////////////////////////////////////
// Degrees
//////////////////////////////////////////////////////////////////////////////////

function NormValuation(v, delta, phi, ell, cap)
// min(nu_ell(Delta(v)), cap), where Delta(x,y) = y^2 + x*y*phi - delta*x^2 is the norm form:
// the column vector (x,y) corresponds to y + x*omega, omega^2 = phi*omega + delta.
  x := Integers()!v[1]; y := Integers()!v[2];
  n := y^2 + x*y*phi - delta*x^2;
  k := 0;
  while k lt cap and IsDivisibleBy(n, ell^(k+1)) do k +:= 1; end while;
  return k;
end function;

function DegreesAtLevel(G, ell, N, delta, phi, d, ordGd)
// G = G_N inside GL(2,Z/ell^N) (column-vector convention).  Returns
//  * S with S[s+1] = sorted set of [Q(T):Q], T = <E[ell^s],P>, P of order ell^N, 0 <= s <= N;
//  * the number of (T, s) violating the proposed formula (iii'):
//        [Q(T):Q] = |G_d| * ell^(2(N-d) - min(nu(Delta(P)), N-s))   for s >= d.
  Gt := GL2Transpose(G);
  ordG := #G;
  Ks := [* *];
  for s in [1..N-1] do
    _, pi := ChangeRing(Gt, Integers(ell^s));
    Append(~Ks, Kernel(pi));
  end for;
  reps := [o[1] : o in Orbits(Gt) | &or[not IsDivisibleBy(Integers()!x, ell) : x in Eltseq(o[1])]];
  S := [ {Integers()|} : s in [0..N] ];
  bad := 0;
  for v in reps do
    Hv := Stabiliser(Gt, v);
    nu := NormValuation(v, delta, phi, ell, N);
    for s in [0..N] do
      if s eq 0 then ord := #Hv;
      elif s eq N then ord := 1;
      else ord := #(Hv meet Ks[s]);
      end if;
      deg := ordG div ord;
      S[s+1] := Include(S[s+1], deg);
      if s ge Max(d,1) and (ell ne 2 or s ge 2) then
        if deg ne ordGd * ell^(2*(N-d) - Min(nu, N-s)) then bad +:= 1; end if;
      end if;
    end for;
  end for;
  return [Sort(Setseq(x)) : x in S], bad;
end function;

function PairOrbitSize(gens, v, ell, N, s)
// size of the orbit of (v, Id mod ell^s) under g : (w, m) -> (g w mod ell^N, g m mod ell^s);
// its stabilizer is H_T for T = <E[ell^s], v>.
  q := ell^N; r := ell^s; r4 := r^4;
  gr := [[x mod r : x in g] : g in gens];
  start := (v[1]*q + v[2])*r4 + ((1*r + 0)*r + 0)*r + 1;
  seen := {start}; queue := [start]; pos := 1;
  while pos le #queue do
    st := queue[pos]; pos +:= 1;
    w := st div r4; m := st mod r4;
    x := w div q; y := w mod q;
    m4 := m mod r; m := m div r; m3 := m mod r; m := m div r; m2 := m mod r; m1 := m div r;
    for i in [1..#gens] do
      g := gens[i]; h := gr[i];
      nx := (g[1]*x + g[2]*y) mod q;  ny := (g[3]*x + g[4]*y) mod q;
      n1 := (h[1]*m1 + h[2]*m3) mod r; n2 := (h[1]*m2 + h[2]*m4) mod r;
      n3 := (h[3]*m1 + h[4]*m3) mod r; n4 := (h[3]*m2 + h[4]*m4) mod r;
      nst := (nx*q + ny)*r4 + ((n1*r + n2)*r + n3)*r + n4;
      if not nst in seen then Include(~seen, nst); Append(~queue, nst); end if;
    end for;
  end while;
  return #queue;
end function;

function LeanDegreesAtLevel(gens, ordG, ell, N, delta, phi, d)
// Same output as DegreesAtLevel, but without Magma's matrix-group machinery:
//  * orbits of G_N on vectors of order ell^N by a breadth-first walk (degree for s = 0 = orbit size);
//  * for s >= d (and s >= 2 if ell = 2), H_T = {1 + ell^s x : x v = 0 mod ell^(N-s)} since G_N
//    contains the whole Cartan kernel mod ell^s, so |H_T| = kernel size over Z/ell^(N-s) of
//    (a,b) -> a v + b omega v, read off from the Smith form of the matrix with columns v, omega v;
//  * for 1 <= s < d, |G_N|/|H_T| = PairOrbitSize.
  q := ell^N;
  visited := [false : i in [1..q^2]];
  reps := []; sizes := [];
  for x in [0..q-1] do
    for y in [0..q-1] do
      if x mod ell eq 0 and y mod ell eq 0 then continue; end if;
      if visited[x*q + y + 1] then continue; end if;
      visited[x*q + y + 1] := true; queue := [x*q + y]; pos := 1;
      while pos le #queue do
        w := queue[pos]; pos +:= 1; a := w div q; b := w mod q;
        for g in gens do
          j := ((g[1]*a + g[2]*b) mod q)*q + ((g[3]*a + g[4]*b) mod q);
          if not visited[j+1] then visited[j+1] := true; Append(~queue, j); end if;
        end for;
      end while;
      Append(~reps, [x, y]); Append(~sizes, #queue);
    end for;
  end for;
  S := [ {Integers()|} : s in [0..N] ];
  bad := 0;
  for k in [1..#reps] do
    v := reps[k];
    nu := NormValuation(v, delta, phi, ell, N);
    A := Matrix(Integers(), 2, 2, [v[1], phi*v[1] + v[2], v[2], delta*v[1]]);   // columns v, omega*v
    SF := SmithForm(A);
    for s in [0..N] do
      if s eq 0 then deg := sizes[k];
      elif s eq N then deg := ordG;
      elif s ge d and (ell ne 2 or s ge 2) then
        deg := ordG div (GCD(SF[1,1], ell^(N-s)) * GCD(SF[2,2], ell^(N-s)));
      else
        deg := PairOrbitSize(gens, v, ell, N, s);
      end if;
      S[s+1] := Include(S[s+1], deg);
      if s ge Max(d,1) and (ell ne 2 or s ge 2) then
        if deg ne ordG div ell^(2*(N-d)) * ell^(2*(N-d) - Min(nu, N-s)) then bad +:= 1; end if;
      end if;
    end for;
  end for;
  return [Sort(Setseq(x)) : x in S], bad;
end function;

function NormMaxValuation(D, ell)
// M_delta = max nu_ell(Delta(v)) over primitive v (the invariant M of Definition 5.8 of main_v14.tex), or -1 if it is infinite.
// Up to units a primitive v is (1,y) or (ell*x,1), and Delta(ell*x,1) is a unit, so only (1,y) matters;
// we compute modulo ell^K and call M_delta infinite if the cap K is reached.
  delta, phi := CMParams(D);
  K := Max(2, Floor(Log(10^5) / Log(ell)));   // finite M_delta is <= 3 for ell <= 3 and <= 1 for ell >= 5
  m := Max([NormValuation([1,y], delta, phi, ell, K) : y in [0..ell^K-1]]);
  return m eq K select -1 else m;
end function;

function RowRatios(levels, M, Ncur, Mdel)
// For each s in [0..M]: the gcd and min growth ratios at the steps Ncur-2 -> Ncur-1 -> Ncur.
// By Theorem 5.17 (thm-cmstab) of main_v14.tex the ratio of row s changes from ell to ell^2 once
// N - s >= M_delta, so if M_delta = Mdel is finite (Mdel ne -1) a step N-1 -> N is only used when
// N-1 >= s + Mdel.  Returns (stable, R) where R[s+1] is the common ratio of row s
// (0 if not constant, -1 if no step of row s can be tested yet).
  if Ncur lt M+2 then return false, []; end if;
  R := [];
  for s in [0..M] do
    rs := {Rationals()|};
    for N in [Ncur-1, Ncur] do
      if Mdel ne -1 and N-1 lt s + Mdel then continue; end if;
      rs := Include(rs, GCD(levels[N][s+1]) / GCD(levels[N-1][s+1]));
      rs := Include(rs, Min(levels[N][s+1]) / Min(levels[N-1][s+1]));
    end for;
    Append(~R, #rs eq 0 select -1 else (#rs eq 1 select Rep(rs) else 0));
  end for;
  return &and[r gt 0 : r in R], R;
end function;

function DataRows(levels)
// Same layout as ellprimary_Ss.txt: row s=0 is N=1..Nmax, row s>=1 is N=s..Nmax.
  Nmax := #levels;
  return [ [levels[N][1] : N in [1..Nmax]] ] cat [ [levels[N][s+1] : N in [s..Nmax]] : s in [1..Nmax] ];
end function;

function FS(n)
// n as a product of prime powers, e.g. 2*3^4
  if n eq 1 then return "1"; end if;
  parts := [f[2] eq 1 select IntegerToString(f[1]) else Sprintf("%o^%o", f[1], f[2]) : f in Factorization(n)];
  str := parts[1];
  for i in [2..#parts] do str cat:= "*" cat parts[i]; end for;
  return str;
end function;

function Pad(str, w)
  return str cat &cat([" " : i in [1..w-#str]] cat [""]);
end function;

procedure PrintTable(title, T, Nq)
// T[s+1][N] for 1 <= N <= Nq, s <= N
  printf "%o\n", title;
  printf "  s\\N |%o\n", &cat[" " cat Pad(IntegerToString(N), 14) : N in [1..Nq]];
  for s in [0..Nq] do
    printf "  %o |%o\n", Pad(IntegerToString(s), 3),
           &cat[" " cat Pad(N ge Max(s,1) select FS(T[s+1][N]) else ".", 14) : N in [1..Nq]];
  end for;
end procedure;

//////////////////////////////////////////////////////////////////////////////////
// The functions that mirror ellprimary.m
//////////////////////////////////////////////////////////////////////////////////

function aux_IdCM(p, m, s)
// whether the matrix m (mod p^N) is congruent to the identity mod p^s (as aux_Id of ellprimary.m)
  return [Integers(p^s)!t : t in Eltseq(m)] eq [1,0,0,1];
end function;

function aux_DegCM(p, v, G, D, N, s)
// INPUT:
// * p a prime, N >= 1 and 0 <= s <= N integers, D the discriminant of the CM order
// * a vector v = [lambda,mu] mod p^N of order p^N, the coordinates of a point P
// * G the p-adic image, a subgroup of N_{delta,phi}(Z/p^e) as given by gl2.m
// OUTPUT: [Q(T):Q] = |G_N|/|H_T| for T = E[p^s] + <P>, computed from the definition, as aux_Deg of ellprimary.m.
// The difference: G_N is the full preimage of G in N_{delta,phi}(Z/p^N) (LiftToLevel), not in GL(2,Z/p^N).
  GN := GL2Transpose(LiftToLevel(G, D, p, N));
  V := RSpace(GN);
  Hv := Stabiliser(GN, V!v);
  ord := s eq 0 select #Hv else #[m : m in Hv | aux_IdCM(p, m, s)];
  return #GN div ord;
end function;

function LeanFrom(p)
// from this level on DegNAllCM uses LeanDegreesAtLevel only (levels below: both methods, compared). Magma's group
// machinery needs all p^(2N) vectors, so for p >= 5 the switch is already at level 3.
  return p le 3 select 5 else 3;
end function;

function DegNAllCM(p, G, D, d, N)
// The degree sets at level N for all s at once: S[s+1] = DegNCM(p,G,D,d,N,s) for 0 <= s <= N.
// Also returns the number of pairs (T,s) with s >= d for which the degree differs from Theorem 5.11(iii).
// The work is done by DegreesAtLevel and LeanDegreesAtLevel above, which loop over orbit representatives.
  delta, phi := CMParams(D);
  // For p = 2 the paper uses d(G) = max(d_0(G), 2) (Section 5.1, Lemma 5.4 and Example 5.5).
  dd := p eq 2 select Max(d, 2) else d;
  ordGd := #LiftToLevel(G, D, p, dd);
  eG := Valuation(#BaseRing(G), p);
  gens := LiftGens(G, D, p, N);
  if N lt LeanFrom(p) then
    GN := LiftToLevel(G, D, p, N);
    S, b := DegreesAtLevel(GN, p, N, delta, phi, dd, ordGd);
    S2, b2 := LeanDegreesAtLevel(gens, #GN, p, N, delta, phi, dd);   // cross-check of the lean method
    assert S2 eq S and b2 eq b;
  else
    S, b := LeanDegreesAtLevel(gens, #G * p^(2*(N-eG)), p, N, delta, phi, dd);
  end if;
  return S, b;
end function;

function DegNCM(p, G, D, d, N, s)
// OUTPUT: the sorted set of degrees [Q(T):Q] at level N for one s, as DegN of ellprimary.m.
// Its gcd is g_{s,N}(G) and its least element is m_{s,N}(G).
  S := DegNAllCM(p, G, D, d, N);
  return S[s+1];
end function;

function nCM(p)
// n^CM(Q,p) of Definition 5.19 and Remark 5.20, as nQ(p) = n(Q,p) of ellprimary.m.
  if p eq 2 then return 5; elif p eq 3 then return 4; elif p in {7, 11, 19, 43, 67, 163} then return 2; else return 1; end if;
end function;

function DegsCM(G, p, D, d, s, Nmax)
// the row s of the data file: <DegNCM(p,G,D,d,N,s) : N in [max(s,1)..Nmax]>, as Degs of ellprimary.m
// (which stops at Nmax = nQ(p); here Nmax is the last level computed for G).
  return <DegNCM(p, G, D, d, N, s) : N in [Max(s,1)..Nmax]>;
end function;

function DataCM(levels)
// The same tuple as <DegsCM(G,p,D,d,s,Nmax) : s in [0..Nmax]>, built from the degree sets levels[N] = S of
// DegNAllCM that the main loop has already computed (so nothing is computed twice).
  Nmax := #levels;
  return < <levels[N][s+1] : N in [Max(s,1)..Nmax]> : s in [0..Nmax] >;
end function;

procedure WriteLinesCM(file, lines)
// writes the lines to file, replacing it
  text := lines[1];
  for l in lines[2..#lines] do text cat:= "\n" cat l; end for;
  Write(file, text : Overwrite := true);     // Write adds the final newline
end procedure;

//////////////////////////////////////////////////////////////////////////////////
// Main
//////////////////////////////////////////////////////////////////////////////////

t00 := Cputime();
ImageList := [<S[1], S[2], S[3]> : S in cmcurveselladicdata | LabelPrime(S[3]) eq ELL] cat Table3Entries(ELL);
// Optional restriction to some discriminants, e.g.  magma DISCS:="-27" ...
// (useful to run the large cases in separate processes); TAG is appended to the output file names.
TAG := "";
if assigned DISCS then
  DL := [StringToInteger(x) : x in Split(Sprint(DISCS), ",")];
  ImageList := [x : x in ImageList | x[1] in DL];
  TAG := "_D" cat &cat[IntegerToString(Abs(x)) : x in DL];
end if;

// First pass: images, level of definition d, and the stopping level M = max{N0+1, d}
Info := [* *];
for x in ImageList do
  D := x[1]; t := x[2];
  E := CM_EllipticCurve(D, t);
  b, DD := HasComplexMultiplication(E);
  assert b and DD eq D;
  G := GL2CMEllAdicImage(E, ELL);
  label := GL2CMEllAdicLabel(D, G);
  if x[3] ne "" then assert label eq x[3]; end if;
  assert G subset GL2CartanNormalizer(D, #BaseRing(G));
  d := LevelOfDefinition(G, D, ELL);
  lev := StringToInteger(Split(Split(label, "-")[2], ".")[1]);
  // the level in Sutherland's label is where the image is determined up to conjugacy among
  // the twists, which can exceed the level d at which G is the full preimage inside N_{delta,phi}
  assert d le Max(1, Valuation(lev, ELL));
  N0, e := StabilizationData(D, ELL);
  M := Max(N0+1, d);
  Mdel := NormMaxValuation(D, ELL);
  // M_delta infinite iff growth ell (split case); for ell = 2 only warn
  if ELL ne 2 then
    assert (Mdel eq -1) eq (e eq 1);
    if e eq 2 then assert Mdel eq N0; end if;
  elif (Mdel eq -1) ne (e eq 1) then
    printf "  WARNING: M_delta=%o but StabilizationData predicts growth 2^%o\n", Mdel, e;
  end if;
  printf "%o : %o --- %o   d=%o (label level %o)  N0=%o  M=%o  M_delta=%o  predicted growth %o^%o\n",
         D, t, label, d, lev, N0, M, Mdel eq -1 select "oo" else IntegerToString(Mdel), ELL, e;
  Append(~Info, <D, t, label, G, d, N0, e, M, Mdel>);
end for;
NTarget := Max([r[8] : r in Info]) + EXTRA;
if assigned NTARGET then NTarget := Max(NTarget, AsInteger(NTARGET)); end if;
NTarget := Min(NTarget, NMAX);
printf "\nAll %o-adic images computed at least up to level %o^%o (n^CM(Q,%o) = %o).\n\n", ELL, ELL, NTarget, ELL, nCM(ELL);

// Second pass: degrees level by level until each image has stabilized
fileSs   := Sprintf("ellprimaryCM_Ss_ell%o%o.txt", ELL, TAG);
filelong := Sprintf("ellprimaryCM_Sslong_ell%o%o.txt", ELL, TAG);
filetime := Sprintf("times_ellprimaryCM_Ss_ell%o%o.txt", ELL, TAG);
LinesSs := []; LinesLong := []; LinesTime := [];
Results := [* *];
for i in [1..#Info] do
  D, t, label, G, d, N0, e, M, Mdel := Explode(Info[i]);
  t0 := Cputime();
  printf "%o (D=%o) - ", label, D;
  dd := ELL eq 2 select Max(d, 2) else d;
  levels := [];
  bad := 0;
  // row M needs a step N-1 -> N with N-1 >= M + M_delta
  Ncap := Max(NTarget, M + (Mdel eq -1 select CAP else Max(CAP, Mdel + 1)));
  N := 0;
  repeat
    N +:= 1;
    S, b := DegNAllCM(ELL, G, D, d, N);
    Append(~levels, S);
    bad +:= b;
    stable, R := RowRatios(levels, M, N, Mdel);
  until (N ge NTarget and stable) or N ge Ncap or N ge NMAX;
  // check the fast method against the definition (aux_DegCM over all vectors) at the first levels
  for N in [1..Min(#levels, ELL le 3 select 2 else 1)] do
    V := [[x, y] : x, y in [0..ELL^N-1] | x mod ELL ne 0 or y mod ELL ne 0];
    for s in [0..N] do
      assert Sort(Setseq({aux_DegCM(ELL, v, G, D, N, s) : v in V})) eq levels[N][s+1];
    end for;
  end for;
  data := DataCM(levels);
  secs := Cputime(t0);
  printf "%o\n", secs;
  Append(~Results, <D, t, label, d, M, e, stable, R, levels, bad>);
  Append(~LinesSs, Sprintf("<\"%o\",%o,%o>", label, D, data));
  Append(~LinesLong, Sprintf("<\"%o\",%o,%o,<%o,%o,%o,%o,%o,%o>,%o>,", label, D, data, t, d, Mdel, e, stable, R,
                             <Eltseq(g) : g in Generators(G)>));
  Append(~LinesTime, Sprintf("<\"%o\",%o,%o>,", label, D, secs));
  // the data files are rewritten after every image, so a long run leaves the finished images on disk
  WriteLinesCM(fileSs, [Sprintf("SSCM_%o:=<", ELL)] cat [l cat "," : l in LinesSs[1..#LinesSs-1]]
                       cat [LinesSs[#LinesSs], ">;"]);
  WriteLinesCM(filelong, LinesLong);
  WriteLinesCM(filetime, LinesTime);

  printf "=== %o : %o --- %o  (d=%o, M=%o, levels 1..%o, %o s) ===\n", D, t, label, d, M, #levels, secs;
  printf "  stable: %o   row ratios for s=0..M: %o   (predicted %o)\n", stable, R, ELL^e;
  printf "  Theorem 5.11(iii) for s >= d: %o\n", bad eq 0 select "OK" else Sprintf("%o FAILURES", bad);
  // Theorem 5.11(ii): g_{s,N} divisible by g_{s,d} * ell^(N-d) for s <= d <= N
  ok2 := true;
  for N in [dd..#levels] do
    for s in [0..dd] do
      if not IsDivisibleBy(GCD(levels[N][s+1]), GCD(levels[dd][s+1]) * ELL^(N-dd)) then ok2 := false; end if;
    end for;
  end for;
  printf "  Theorem 5.11(ii), g_{s,d}*ell^(N-d) | g_{s,N}: %o\n", ok2 select "OK" else "FAILS";
  // closed forms for the unramified full normalizers (Proposition 5.22, ell odd)
  if ELL ne 2 and (label eq Sprintf("%o.0.s-1.1.1", ELL) or label eq Sprintf("%o.0.ns-1.1.1", ELL)) then
    l := ELL;
    if label eq Sprintf("%o.0.s-1.1.1", l) then
      F := func<s,N | s eq 0 select 2*(l-1)*l^(N-1) else 2*(l-1)^2*l^(N+s-2)>;
    else
      F := func<s,N | s eq 0 select (l^2-1)*l^(2*N-2) else 2*(l^2-1)*l^(2*N-2)>;
    end if;
    okF := true;
    for N in [1..#levels] do
      for s in [0..N] do
        if GCD(levels[N][s+1]) ne F(s,N) or Min(levels[N][s+1]) ne F(s,N) then okF := false; end if;
      end for;
    end for;
    printf "  closed form for %o : %o\n", label, okF select "OK" else "MISMATCH";
  end if;
  printf "  g_{s,N}(G):\n";
  for s in [0..#levels] do
    printf "    s=%o: %o\n", s, [FS(GCD(levels[N][s+1])) : N in [Max(s,1)..#levels]];
  end for;
end for;
printf "\nWrote %o, %o and %o.\n", fileSs, filelong, filetime;

//////////////////////////////////////////////////////////////////////////////////
// g_{s,N}(Q,ell) and m_{s,N}(Q,ell) for CM images
//////////////////////////////////////////////////////////////////////////////////

Nq := Min([#r[9] : r in Results]);
gQ := [ [ N ge Max(s,1) select GCD([GCD(r[9][N][s+1]) : r in Results]) else 0 : N in [1..Nq]] : s in [0..Nq] ];
mQ := [ [ N ge Max(s,1) select Min([Min(r[9][N][s+1]) : r in Results]) else 0 : N in [1..Nq]] : s in [0..Nq] ];

printf "\n============ CM, ell = %o ============\n", ELL;
PrintTable(Sprintf("g_{s,N}(Q,%o), CM:", ELL), gQ, Nq);
PrintTable(Sprintf("m_{s,N}(Q,%o), CM:", ELL), mQ, Nq);
printf "\nGrowth of g_{s,N}(Q,%o) in N:\n", ELL;
for s in [0..Nq-1] do
  printf "  s=%o: %o\n", s, [gQ[s+1][N+1] / gQ[s+1][N] : N in [Max(s,1)..Nq-1]];
end for;
printf "Growth of g_{s,N}(Q,%o) in s (N fixed = %o): %o\n", ELL, Nq, [gQ[s+2][Nq] / gQ[s+1][Nq] : s in [0..Nq-1]];

printf "\nImages whose g_{s,N}(G) is not divisible by m_{s,N}(Q):\n";
for s in [0..Nq] do
  for N in [Max(s,1)..Nq] do
    B := [r[3] cat Sprintf(" (D=%o,t=%o): %o", r[1], r[2], FS(GCD(r[9][N][s+1]))) : r in Results |
          not IsDivisibleBy(GCD(r[9][N][s+1]), mQ[s+1][N])];
    if #B gt 0 then printf "  [%o^%o, %o^%o]: %o\n", ELL, s, ELL, N, B; end if;
  end for;
end for;

printf "\nImages attaining m_{s,N}(Q) for every N (row s):\n";
for s in [0..Nq] do
  A := [r[3] cat Sprintf(" (D=%o,t=%o)", r[1], r[2]) : r in Results |
        &and[GCD(r[9][N][s+1]) eq mQ[s+1][N] : N in [Max(s,1)..Nq]]];
  printf "  s=%o: %o\n", s, A;
end for;

printf "\nTotal time: %o s\n", Cputime(t00);

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
