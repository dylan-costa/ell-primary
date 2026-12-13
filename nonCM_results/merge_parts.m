//////////////////////////////////////////////////////////////////////////////////////////////////////////////
// merge_parts.m
//
// Makes the three data files ellprimary_Ss.txt, ellprimary_Sslong.txt and times_ellprimary_Ss.txt from the
// output of ellprimary.m. Run it from this folder, after ellprimary.m has finished:
//
//   after one run of ellprimary.m (files *_partall.txt):
//       magma -b merge_parts.m
//   after K parallel runs CHUNK:=0, ..., CHUNK:=K-1 and the run CHUNK:=extra (files *_part0.txt, ..., *_partextra.txt):
//       magma -b NCHUNKS:=K merge_parts.m
//
// With K parts, label number i (counting from 1) was computed by the part (i-1) mod K. So the merged file takes
// the first line of each part in turn, then the second line of each part, and so on, and ends with the extra part.
// This gives the labels in their original order. The file ellprimary_Ss.txt gets the lines  SS:=<  and  >;
// around the data, so that Magma can load it.
//////////////////////////////////////////////////////////////////////////////////////////////////////////////

// -----------------------------------------------------------------------------------------------
// SETTINGS. You can give this on the command line (magma -b NCHUNKS:=12 merge_parts.m), or instead
// remove the // in front of the line below and fill in your value.
//
// NCHUNKS := 12;       // the number of parallel parts of ellprimary.m; leave out after one run
//
// To run it from inside Magma instead of from a terminal: start Magma, then type
//     ChangeDirectory("/path/to/ell-primary/nonCM_results");
//     load "merge_parts.m";
//
// When the script finishes, Magma stays open at its prompt, so you can keep using its functions and data
// (type quit; to leave). To make Magma exit by itself, for example when you save the output to a file,
// give QUIT:=1 on the command line (or remove the // in front of the line  // QUIT := 1;  at the end of this file).
// -----------------------------------------------------------------------------------------------

SetColumns(0);    // never break long lines

function NonEmptyLines(file)
    return [l : l in Split(Read(file), "\n") | #[c : c in Eltseq(l) | c notin {" ", "\r", "\t"}] gt 0];
end function;

function MergedLines(base, K)      // K = 0 means one run
    if K eq 0 then return NonEmptyLines(base cat "_partall.txt"); end if;
    parts := [NonEmptyLines(base cat "_part" cat IntegerToString(c) cat ".txt") : c in [0..K-1]];
    out := [];
    for i in [1..Max([#p : p in parts])] do
        for c in [1..K] do
            if i le #parts[c] then Append(~out, parts[c][i]); end if;
        end for;
    end for;
    return out cat NonEmptyLines(base cat "_partextra.txt");
end function;

procedure WriteLines(file, lines)
    text := lines[1];
    for l in lines[2..#lines] do text cat:= "\n" cat l; end for;
    Write(file, text : Overwrite := true);     // Write adds the final newline
end procedure;

K := not assigned NCHUNKS select 0 else (Type(NCHUNKS) eq RngIntElt select NCHUNKS else StringToInteger(NCHUNKS));
for base in ["ellprimary_Ss", "ellprimary_Sslong", "times_ellprimary_Ss"] do
    lines := MergedLines(base, K);
    if base eq "ellprimary_Ss" then
        last := lines[#lines];
        if last[#last] eq "," then lines[#lines] := last[1..#last-1]; end if;     // no comma after the last entry
        lines := ["SS:=<"] cat lines cat [">;"];
    end if;
    WriteLines(base cat ".txt", lines);
    printf "wrote %o.txt (%o lines)\n", base, #lines;
end for;

// QUIT := 1;   // uncomment to make Magma exit when the script ends
if assigned QUIT then quit; end if;
