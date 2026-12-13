//////////////////////////////////////////////////////////////////////////////////
// ellprimary.m
//
// For every l-adic image G of a non-CM elliptic curve over Q (the RSZB images, the surjective images
// l.1.0.1 and the subgroups of the open cases) and 0 <= s <= N <= n(Q,l), computes the set of degrees
// [Q(T):Q] = |G_N|/|H_T| for T = E[l^s] + <P> with P of exact order l^N. See README.md.
// The surjective image GL_2(Z_l) is called l.1.0.1 in the data (its RSZB label is 1.1.0.1).
// The CM counterpart is ../CM_results/ellprimaryCM.m, with the functions aux_IdCM, aux_DegCM, DegNCM, nCM, DegsCM
// that mirror aux_Id, aux_Deg, DegN, nQ, Degs below.
//////////////////////////////////////////////////////////////////////////////////

// REQUIREMENT. Sutherland's l-adic images code (Rouse, Sutherland, Zureick-Brown) must be on your computer:
//     https://github.com/AndrewVSutherland/ell-adic-galois-images
// GL2DIR is the folder that contains its files gl2.m, gl2data.m, gl2_Qcheck.txt and examples.txt
// (in that repository this is the folder "groups").

// -----------------------------------------------------------------------------------------------
// SETTINGS. You can give these on the command line, for example
//     magma -b GL2DIR:="/path/to/groups" CHUNK:=0 NCHUNKS:=12 ellprimary.m
// or instead remove the // in front of a line below and fill in your value. A value set here
// replaces the one given on the command line.
//
// GL2DIR := "/path/to/ell-adic-galois-images/groups";   // the folder with Sutherland's gl2.m
// CHUNK := 0;          // for a parallel run: this part (0, 1, ..., NCHUNKS-1, or "extra"); leave out for one run
// NCHUNKS := 12;       // for a parallel run: the number of parts
//
// To run it from inside Magma instead of from a terminal: start Magma, then type
//     ChangeDirectory("/path/to/ell-primary/nonCM_results");
//     load "ellprimary.m";
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
// -----------------------------------------------------------------------------------------------

// A setting is a string when it comes from the command line and a number when it is set above.
function AsInteger(x) return Type(x) eq RngIntElt select x else StringToInteger(x); end function;

if not assigned GL2DIR then
  error "STOPPED: set GL2DIR to the folder that contains Sutherland's gl2.m. See the SETTINGS at the top of ellprimary.m.";
end if;
HERE := GetCurrentDirectory();
ChangeDirectory(GL2DIR);
Attach("gl2.m");
load "gl2data.m";
ChangeDirectory(HERE);

X:=GL2Load(GL2DIR cat "/gl2_Qcheck.txt");   // = GL2Load(0) without the similarity-set precomputation
E:=GL2LoadExamples(:filename:=GL2DIR cat "/examples.txt");
labels:=GL2SortLabels(Setseq(&join{Seqset(s) : s in Keys(E)}));

//////////////////////////////////////////////////////////////////////////////////



function aux_Id(p,m,s)
// return true if Matrix m (mod p^s) is congruence to the identity
  if [Integers(p^s)!t : t in Eltseq(m)] eq [1,0,0,1] then return true; else return false; end if;
end function;


function aux_Deg(p,v,G,N,s) 
// INPUT:
// * p is a prime
// * N and s positive integers
// * a vector v=[lambda,mu] mod p^N ---> v corresponds to the bases of T'
// * a group G of Level G >= p^N
// OUTPUT: |GG|/ord_s
// where GG=G_M   and   ord_s=|H_{T'}|
// see Section 2 of main_v14.tex (the definition of g_{s,N}(G)) for T', G_M and H_{T'}.

    M:=Characteristic(BaseRing(G));
    GG:=sub<GL(2,Integers(p^N))|Generators(G),[[1,M,0,1],[1,0,M,1],[1+M,0,0,1],[1,0,0,1+M]]>;
    V := RSpace(GG);
    Hv := Stabiliser(GG,V!v);
    if s eq 0 then 
      ord_s:=Order(Hv); 
     else 
      Hvmodps:=[m : m in Hv | aux_Id(p,m,s)]; 
      ord_s:=#Hvmodps;
    end if;
    return Integers()!(Order(GG)/ord_s);    

end function;

function DegN(p,G,N,s)
// OUTPUT: the sorted set of degrees; its gcd is g_{s,N}(G) and its minimum m_{s,N}(G) (Section 2 of main_v14.tex).
// Level G >= p^N

   orderpN:=[[i,j] : i in [0..p^N-1], j in [0..p^N-1] | (not IsDivisibleBy(i,p)) or (not IsDivisibleBy(j,p))]; 
   deg:={aux_Deg(p,v,G,N,s) : v in orderpN};
 //  m:=Min(deg); 
 //  gcd:=GCD(deg);
 //  if m eq gcd then return m; else return "ERROR"; end if;
  return Sort(Setseq(deg));
end function;

function nQ(p)
  case p:
   when 2: return 5;
   when 3: return 3;
   when 5: return 2;
   else : return 1;
  end case;
end function;

function Degs(G,p,s)
  Sp:=nQ(p);
  if s eq 0 then 
    return <DegN(p,G,N,0) : N in [1..Sp]>; 
   else
    return <DegN(p,G,N,s) : N in [s..Sp]>;
  end if;
end function;



//////////////////////////////////////////////////////////////////////////////////

// The output is written to ellprimary_Ss_part<X>.txt, ellprimary_Sslong_part<X>.txt, times_ellprimary_Ss_part<X>.txt,
// and merge_parts.m then makes ellprimary_Ss.txt, ellprimary_Sslong.txt and times_ellprimary_Ss.txt (see README.md).
//   One run:       magma -b GL2DIR:="..." ellprimary.m                 (X = all)
//   K parallel runs (in K terminals, c = 0, 1, ..., K-1, and one more run with CHUNK:=extra):
//                  magma -b GL2DIR:="..." CHUNK:=c NCHUNKS:=K ellprimary.m   computes the labels with index = c mod K
//                  magma -b GL2DIR:="..." CHUNK:=extra ellprimary.m          the surjective images and the open cases
if assigned CHUNK then
  CHUNK := Sprint(CHUNK);      // "0", "1", ... or "extra"
  suffix := "_part" cat CHUNK;
  DOLABELS := CHUNK ne "extra";
  DOEXTRA := CHUNK eq "extra";
  c := 0; K := 1;
  if DOLABELS then
    if not assigned NCHUNKS then
      error "STOPPED: CHUNK is set but NCHUNKS is not. Give both, for example CHUNK:=0 NCHUNKS:=12 (see the SETTINGS).";
    end if;
    c := StringToInteger(CHUNK); K := AsInteger(NCHUNKS);
  end if;
else
  suffix := "_partall"; DOLABELS := true; DOEXTRA := true; c := 0; K := 1;
end if;
file:="ellprimary_Ss" cat suffix cat ".txt";
filelong:="ellprimary_Sslong" cat suffix cat ".txt";
filetime:="times_ellprimary_Ss" cat suffix cat ".txt";
// start the three output files empty (fprintf below appends to them)
for f in [file, filelong, filetime] do Write(f, "" : Overwrite := true); end for;
t00:=Cputime();
for ss in (DOLABELS select [labels[i] : i in [1..#labels] | (i-1) mod K eq c] else []) do 
  t0:=Cputime();
  S:=X[ss]; 
  G:=S`subgroup;  
  Gt:=sub<GL(Degree(G),BaseRing(G))|[Transpose(g):g in Generators(G)]>;
  printf "%o - ", S`label;
  p:=PrimeFactors(StringToInteger((Split(S`label,"."))[1]))[1];
  degs:=<Degs(Gt,p,s) : s in [0..nQ(p)]>;
  t1:=Cputime()-t0;
  printf "%o  \n",t1;
  fprintf filetime, "<\"%o\",%o>,\n",S`label,t1;
  fprintf filelong, "<\"%o\",%o,%o>,\n",S`label,degs,<Eltseq(g) : g in Generators(G)>;
  fprintf file, "<\"%o\",%o>,\n",S`label,degs;
end for; 

//////////////////////////////////////////////////////////////////////////////////

// Surjective case

// GL2Z:=GL(2,Integers());                                                
// T:=  Generators(GL2Z);
for p in (DOEXTRA select [2,3,5,7,11,13,17,37] else []) do 
  label:=IntegerToString(p) cat ".1.0.1";
  // G:=sub<GL(2,Integers(p)) | T >;
  G:=GL(2,Integers(p));
  Gt:=sub<GL(Degree(G),BaseRing(G))|[Transpose(g):g in Generators(G)]>;
  printf "%o - ", label;
  //p:=PrimeFactors(StringToInteger((Split(S`label,"."))[1]))[1];
  degs:=<Degs(Gt,p,s) : s in [0..nQ(p)]>;
  t1:=Cputime()-t00;
  printf "%o  \n",t1;
  fprintf filetime, "<\"%o\",%o>,\n",label,t1;
  fprintf filelong, "<\"%o\",%o,%o>,\n",label,degs,<Eltseq(g) : g in Generators(G)>;
  fprintf file, "<\"%o\",%o>,\n",label,degs;
end for;


////////////////////////////////////////////////////////////

// (Some) Unknown cases
function IsApplicableSubgroup(H,p,N)
//  p:=Characteristic(BaseRing(G));
//  N:=Valuation(p,Modulus(BaseRing(G)));
//  assert Modulus(BaseRing(G)) eq p^N;

  if not GL(2,BaseRing(H))![-1,0,0,-1] in H then return false; end if;

  if #{Determinant(h): h in H} ne EulerPhi(p^N) then return false; end if;
  
  SH:={h: h in H | Determinant(h) eq -1 and Trace(h) eq 0 };
  if #SH eq 0 then return false; end if;

  V := RSpace(H);
  orderpN:=[V![i,j] : i in [0..p^N-1], j in [0..p^N-1] | (not IsDivisibleBy(i,p)) or (not IsDivisibleBy(j,p))]; 
  for v in orderpN do
    for M in SH do
      if v*M eq v then return true; end if;
    end for;
  end for;
  return false;
end function;


function ApplicableSubgroups(G,p,N)
// N:=Modulus(BaseRing(G));
 M:=[H`subgroup: H in Subgroups(G)];
 S:={{H1: H1 in M | IsConjugate(GL(2,BaseRing(G)),H1,H2)}: H2 in M};
 M:=[Random(s): s in S];   // list of subgroups of G up to conjugacy in GL_2(Z/p^NZ)
 M:=[H: H in M | IsApplicableSubgroup(H,p,N)];
 return M;
end function;

procedure Cuenta(labelG,p,N)
G:=X[labelG]`subgroup;
L:=<>;
for H in ApplicableSubgroups(G,p,N) do
  Ht:=sub<GL(Degree(H),BaseRing(H))|[Transpose(g):g in Generators(H)]>;
  //GL2Label(Ht);
  degs:=<Degs(Ht,p,s) : s in [0..nQ(p)]>;
  //L:=Append(L,degs);
  label:=GL2Label(H);
  printf "%o - ", label;
  t1:=Cputime()-t00;
  printf "%o  \n",t1;
  fprintf filetime, "<\"%o\",%o>,\n",label,t1;
  fprintf filelong, "<\"%o\",%o,%o>,\n",label,degs,<Eltseq(g) : g in Generators(H)>;
  fprintf file, "<\"%o\",%o>,\n",label,degs;
end for;
end procedure;  
  
Data:=[<"25.250.14.1",5,2>,<"49.147.9.1",7,2>,<"49.196.9.1",7,2>,<"121.6655.511.1",11,2>];

for data in (DOEXTRA select Data else []) do
  label:=data[1];
  p:=data[2];
  N:=data[3];
  Cuenta(label,p,N);
end for;

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
