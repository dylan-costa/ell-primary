//////////////////////////////////////////////////////////////////////////////////
// tables_noncm.m
//
// Reads the degree data ellprimary_Ss.txt (made by ellprimary.m) and prints, for each prime
// l in {2, 3, 5, 7, 11, 13, 17, 37} and 0 <= s <= N <= n(Q,l):
//   * m_{s,N}(Q,l), the least degree [Q(T):Q], and g_{s,N}(Q,l), the gcd of the degrees,
//     over all non-CM l-adic images (Theorem 3.1 of main_v14.tex, Tables 1 to 4, and Remark 5.27);
//   * the images G whose g_{s,N}(G) is not divisible by m_{s,N}(Q,l);
//   * the images attaining the minimal degrees (the images of Corollary 3.3 and Theorem 3.5),
//     with T telling whether a j-map or a universal curve (E-map) is available (see the end).
// With UNKNOWN:=1 it also uses the subgroups of the open cases (Remark 3.6, Table 10).
//
//     magma -b QUIT:=1 GL2DIR:="/path/to/the/folder/with/gl2.m" tables_noncm.m > tables_noncm_OUTPUT.txt
//     magma -b QUIT:=1 GL2DIR:="/path/to/the/folder/with/gl2.m" UNKNOWN:=1 tables_noncm.m > tables_noncm_UNKNOWN_OUTPUT.txt
//
// The CM counterpart is ../CM_results/tables_cm.m.
//////////////////////////////////////////////////////////////////////////////////

// REQUIREMENT. Sutherland's l-adic images code (Rouse, Sutherland, Zureick-Brown) must be on your computer:
//     https://github.com/AndrewVSutherland/ell-adic-galois-images
// GL2DIR is the folder that contains its files gl2.m, gl2data.m, gl2_Qcheck.txt and examples.txt
// (in that repository this is the folder "groups").

// -----------------------------------------------------------------------------------------------
// SETTINGS. You can give these on the command line, for example
//     magma -b QUIT:=1 GL2DIR:="/path/to/groups" UNKNOWN:=1 tables_noncm.m > tables_noncm_UNKNOWN_OUTPUT.txt
// or instead remove the // in front of a line below and fill in your value. A value set here
// replaces the one given on the command line.
//
// GL2DIR := "/path/to/ell-adic-galois-images/groups";   // the folder with Sutherland's gl2.m
// UNKNOWN := 1;        // also use the subgroups of the open cases (Remark 3.6, Table 10); leave out otherwise
// NONCMDIR := "/path/to/ell-primary/nonCM_results";   // the folder with ellprimary_Ss.txt (default: the current folder)
//
// To run it from inside Magma instead of from a terminal: start Magma, then type
//     ChangeDirectory("/path/to/ell-primary/nonCM_results");
//     load "tables_noncm.m";
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
// -----------------------------------------------------------------------------------------------

if not assigned GL2DIR then
  error "STOPPED: set GL2DIR to the folder that contains Sutherland's gl2.m. See the SETTINGS at the top of tables_noncm.m.";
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

// Exceptional(p): the images whose modular curve has only finitely many non-CM rational points (no one-parameter
// family); they are marked T=0 in the witness tables below. This is NOT the set S_ell of Theorem 3.5 (thm-mainp2)
// of main_v14.tex (the images violating the general bound of that theorem); see Remark 3.2 (rem-noncmdata).
function Exceptional(p)

  assert p in {2,3,5,7,11,13,17,37};

 case p:
    when 2: return ["16.64.2.1","16.96.3.335","16.96.3.343","16.96.3.346","16.96.3.338","32.96.3.230","32.96.3.82"];
    when 3: return [];
    when 5: return ["25.50.2.1","25.75.2.1"];
    when 7: return ["7.56.1.2","7.112.1.2"];
    when 11: return ["11.60.1.3","11.120.1.8","11.120.1.9","11.60.1.4","11.120.1.3","11.120.1.4"];
    when 13: return ["13.91.3.2"];
    when 17: return ["17.72.1.2","17.72.1.4"];
    when 37: return ["37.114.4.1","37.114.4.2"];
  end case;
end function;


function nQ(p)
  case p:
   when 2: return 5;
   when 3: return 3;
   when 5: return 2;
   else : return 1;
  end case;
end function;

//////////////////////////////////////////////////////////////////////////////////


if assigned NONCMDIR then ChangeDirectory(Sprint(NONCMDIR)); end if;
try
  _ := Read("ellprimary_Ss.txt");
catch err
  ChangeDirectory(HERE);
  error "STOPPED: ellprimary_Ss.txt is not in the folder where Magma runs. Run tables_noncm.m from the folder nonCM_results, or set NONCMDIR to it (see the SETTINGS).";
end try;
load "ellprimary_Ss.txt"; // ---> SS data
ChangeDirectory(HERE);
// By default only the known (RSZB) images and the surjective images are used (Tables 1 to 4). In the data the
// surjective image GL_2(Z_p) has the name p.1.0.1 (its RSZB label is 1.1.0.1).
// Run with  magma UNKNOWN:=1 tables_noncm.m  to also include the subgroups of the open cases
// 25.250.14.1, 49.147.9.1, 49.196.9.1, 121.6655.511.1 (Remark 3.6 and Table 10 of main_v14.tex).
SURJ:={IntegerToString(p) cat ".1.0.1" : p in [2,3,5,7,11,13,17,37]};
if not (assigned UNKNOWN and Sprint(UNKNOWN) notin {"0", "false"}) then
  SS:=<s : s in SS | s[1] in Seqset(labels) or s[1] in SURJ>;
  printf "Using %o images (known images and surjective images only)\n", #SS;
else
  printf "Using %o images (including subgroups of the open cases)\n", #SS;
end if;


function ExtraData(s,p)
  if s in Exceptional(p) then return []; 
    else
      x:=X[s];
      H:=x`subgroup;
      if (-Identity(H) in H) then return [x`jmap]; else return x`Emap; end if;
  end if;
end function;

datarec := recformat<
    label:MonStgElt,        // label of the form N.i.g.n or N.i.g.d.n
    data:Tup,               // data for the p-primary torsion
    exceptional:BoolElt,    // Exceptional subgroup
    prime:RngIntElt,         // N is a power of prime
    extradata:SeqEnum        // BoolElt:=true then j-map if -I in H otherwise universal elliptic curve if -I not in H. H = p-adic image
>;


pPrimaryTorsion := AssociativeArray();

for s in SS do
    p:=PrimeFactors(StringToInteger((Split(s[1],"."))[1]))[1];
	if not s[1] in {s[1] : s in SS} diff Seqset(labels) then  
        pPrimaryTorsion[s[1]]:=rec<
 	 		datarec|label:=s[1],
 			data:=s[2],
 			exceptional:=(s[1] in Exceptional(p)),
 			prime:=p,
 			extradata:=ExtraData(s[1],p)
 		   >;
 	  else 
 	   pPrimaryTorsion[s[1]]:=rec<
 	 		datarec|label:=s[1],
 			data:=s[2],
 			exceptional:=false,
 			prime:=p,
 			extradata:=[]
 	       >;
   end if;
end for;



//////////////////////////////////////////////////////////////////////////////////

function DataMinGCDs(p)
  Sp:=GL2SortLabels([s : s in Keys(pPrimaryTorsion) | p eq pPrimaryTorsion[s]`prime]);
  degmin:=<[[Min(t) : t in tt] : tt in pPrimaryTorsion[s]`data] : s in Sp>;
  deggcd:=<[[GCD(t) : t in tt] : tt in pPrimaryTorsion[s]`data] : s in Sp>;
  np:=nQ(p);
  Lmin:=[[Min([m[1][i] : m in degmin]) : i in [1..np]], [Min([m[2][i] : m in degmin]) : i in [1..np]]];
  for k in [3..np+1] do
   Lmin:=Append(Lmin,[Min([m[k][i] : m in degmin]) : i in [1..np-k+2]]);
  end for;

  Lgcd:=[[GCD([m[1][i] : m in deggcd]) : i in [1..np]], [GCD([m[2][i] : m in deggcd]) : i in [1..np]]];
  for k in [3..np+1] do 
   Lgcd:=Append(Lgcd,[GCD([m[k][i] : m in deggcd]) : i in [1..np-k+2]]);  
  end for;
  
  Lgcds:=<[{m[1][i] : m in deggcd} : i in [1..np]], [{m[2][i] : m in deggcd} : i in [1..np]]>;
  for k in [3..np+1] do 
    Lgcds:=Append(Lgcds,[{m[k][i] : m in deggcd} : i in [1..np-k+2]]);  
  end for; 
  
  Lgcds:=<[Sort(Setseq(tt)) : tt in t] : t in Lgcds>;

  printf "m_{n,s}(Q): Min %o-primary torsion\n%o\n",p,Lmin;
  printf "g_{n,s}(Q): GCD  %o-primary torsion\n%o\n",p,Lgcd;

  Lgcd1:=[[tt[1] : tt in t] : t in Lgcds];
  assert Lmin eq Lgcd1;  // the least gcd over the images equals the least degree
  printf "\n --> g_{n,s}(G)=m_{n,s}(G) for almost all %o-adic images\n", p;

  return Lmin, Lgcd, Lgcds,<[[ss : ss in s | not IsDivisibleBy(ss,s[1])] : s in t] : t in Lgcds>;

end function;


//////////////////////////////////////////////////////////////////////////////////

function CuentaBusqueda(p,s,N,MAL)
  Sp:=GL2SortLabels([s : s in Keys(pPrimaryTorsion) | p eq pPrimaryTorsion[s]`prime]);
  L:=[];
  for S in Sp do
    dat:=pPrimaryTorsion[S]`data;
    if GCD(dat[s,N]) eq MAL then 
      L:=Append(L,pPrimaryTorsion[S]`label);
    end if;
  end for;
  return L;
end function;

procedure Cuenta(p)
 printf "%o\n","============================================================";
  printf "============================ %o ============================  \n",p; 
  printf "%o\n\n","============================================================";
  Sp:=GL2SortLabels([s : s in Keys(pPrimaryTorsion) | p eq pPrimaryTorsion[s]`prime]);
  Lmin,Lgcd,L,LL:=DataMinGCDs(p);
  printf "\n\n Except for the following %o-primary torsion on the corresponding %o-adic images:\n where m_{n,s}(G) does not divide g_{n,s}(G) for the corresponding s,N \n\n",p,p ;   
  for k in [1..#LL] do
    for kk in [1..#LL[k]] do
      if #LL[k][kk] ne 0 then
        for s in LL[k][kk] do
          B:=CuentaBusqueda(p,k,kk,s);
          printf "[%o^%o, %o^%o] - %o - %o\n", p,k-1,p,(kk+k-1)-1, s, < <t,#pPrimaryTorsion[t]`extradata>  :t in B>;
        end for;
      end if;
    end for;
  end for;
  printf "\n%o\n\n", "-------------------------------------------------------------";   
  LLL:=<>;
  for s in [0..nQ(p)] do
    Ls:=[];
    for S in Sp do
      dat:=pPrimaryTorsion[S]`data;
      if Lmin[s+1] eq [GCD(d) : d in dat[s+1]] then 
        Ls:=Append(Ls,<pPrimaryTorsion[S]`label,#pPrimaryTorsion[S]`extradata>);
       end if;
    end for;
   LLL:=Append(LLL,<s,Ls>);
  end for;
   printf "%o-adic images obtaining the minimal degrees \n\n",p; 
  for r in [1..#LLL] do
    t:=LLL[r];
    printf "=========== s=%o -- %o =========== \n%o\n\n",t[1],Lmin[r],t[2]; 
  end for;
  printf "\n%o\n", "-------------------------------------------------------------";   
end procedure;



//////////////////////////////////////////////////////////////////////////////////


for p in [2,3,5,7,11,13,17,37] do 
  Cuenta(p);
end for;

 print "<H,T>:";
 print "H = label of p-adic image";
 print "T=0 --> Exceptional or GL(2,p)";
 print "T=1 --> j-map (-I in H)";
 print "T=2 --> Universal elliptic curve (-I notin H)";

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
