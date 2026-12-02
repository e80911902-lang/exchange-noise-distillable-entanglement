(* Exact checks of the Haar normalization in the variable-degree proof.
   A nonunit cancellation, a root density above 24 r^2, or use of
   the wrong Laplacian null vector would invalidate the respective step. *)
ClearAll[k, r, moment, prefactor];
moment[k_] := Factorial[k]/Pochhammer[5/2, k];
prefactor[k_] := Binomial[2 k + 3, 3] moment[k] CatalanNumber[k]/4^k;
ratio = FullSimplify[FunctionExpand[prefactor[k+1]/prefactor[k]],
  Assumptions -> Element[k, Integers] && k >= 0];
radial = Factor[D[(2 r/(1+r^2))^3,r]];
densityBound = Resolve[ForAll[r, 0 <= r <= 1,
  0 <= Evaluate[radial] <= 24 r^2], Reals];

adjacency = {{2,2,1},{2,0,1},{1,1,4}};
degree = Total /@ adjacency;
diag = DiagonalMatrix[degree];
norm = DiagonalMatrix[1/Sqrt[degree]];
normalized = norm.adjacency.norm;
lap = diag-adjacency;
ray = ConstantArray[1,Length[degree]];
checks = <|"unit_base" -> TrueQ[prefactor[0] == 1],
  "unit_ratio_for_all_integers" -> TrueQ[ratio == 1],
  "radial_density_upper_bound" -> TrueQ[densityBound],
  "ordinary_null_vector" -> TrueQ[lap.ray == 0 ray],
  "normalized_null_vector" ->
    TrueQ[FullSimplify[(IdentityMatrix[3]-normalized).Sqrt[degree]] == 0 ray],
  "null_vectors_distinct" -> TrueQ[lap.Sqrt[degree] != 0 ray]|>;
If[!TrueQ[And @@ Values[checks]], Print[checks]; Exit[1]];
(* Compute multiplicities by spin addition, independently of the binomial
   expression in the proof. Labels in the association are twice the spin. *)
mult = <|0 -> 1|>;
Do[
  If[Total[Values[mult]] != Binomial[n,Floor[n/2]] ||
     Total[KeyValueMap[(#1+1) #2 &,mult]] != 2^n, Exit[3]];
  mult = Merge[Flatten[KeyValueMap[
     Function[{j,m},If[j==0,{1->m},{(j-1)->m,(j+1)->m}]],mult]],Total],
  {n,0,128}];
report = <|"version" -> $Version, "catalan_haar_ratio" -> ratio,
  "root_radial_density" -> ToString[radial,InputForm],
  "test_graph_degrees" -> degree, "checks" -> checks,
  "spin_reciprocal" -> <|"k_min"->0,"k_max"->128,"passed"->129|>|>;
out = Check[Export["root_checks.json",report,"RawJSON"],$Failed];
If[!StringQ[out] || !AssociationQ[Import[out,"RawJSON"]], Exit[2]];
Print["PASS ",Length[checks]," exact checks"]; Exit[0];
