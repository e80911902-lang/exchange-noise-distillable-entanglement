(* Real open Poisson chain. All times below are dimensionless, all entropies in nats. *)
ClearAll["Global`*"];
check[cond_,msg_] := If[!TrueQ[cond],Print["FAILED ",msg];Exit[1]];
jsonNumber[x_] := If[TrueQ[x==0],0,SetPrecision[x,MachinePrecision]];
key[x_] := ToString[x,InputForm];
matchings[{}]={{}};
matchings[sites_List] := matchings[sites]=Flatten[Table[
  Prepend[#,{First[sites],sites[[j]]}]& /@ matchings[Delete[Rest[sites],j-1]],
  {j,2,Length[sites]}],1];
relabel[x_,i_] := x/.{i->i+1,i+1->i};
sortedMatching[x_] := Sort[Sort /@ x];
transition[states_,n_,move_] := Module[{index,edges},
  index=AssociationThread[key /@ states,Range[Length[states]]];
  edges=Flatten[Table[{index[key[move[states[[a]],i]]],a},{a,Length[states]},{i,n-1}],1];
  SparseArray[KeyValueMap[Rule,Counts[edges]],{Length[states],Length[states]}]/(n-1)];
advance[p_,rate_,tim_,x_] := Module[{mu=rate tim,k=0,w,z,y,tail},
  w=N[Exp[-mu],42]; y=N[x,42]; z=w y;
  While[True,
    If[k+2>mu,tail=w mu/(k+1)/(1-mu/(k+2));If[tail<10^-36,Break[]]];
    k++; y=p.y; w=w mu/k; z+=w y];z];
group[parts_,n_] := (ReplacePart[Range[n],Thread[Flatten[parts]->Flatten[#]]]& /@
    Tuples[Permutations /@ parts]);
purityCases={}; graphCases={}; chainCases={}; cutCases={}; maxPair=0;maxTwo=0;maxRestart=0;
t[d_] := Binomial[d+3,3];
spinVector[mat_,words_] := Table[
    Times@@((w[[#[[2]]]]-w[[#[[1]]]])& /@ mat)/2^(Length[First[words]]/4),{w,words}];
entropy[x_] := -Total[If[#>10^-31,# Log[#],0]& /@ Eigenvalues[(x+Transpose[x])/2]];
run[n_] := Module[{sites=Range[n],cov,idx,base,p,v0,p0,p1,pr,words,vec,basis,amps,
    events,ord,mask,pt,marked,er,r,groups,allparts,pa,qavg,twirl,spin,rr,loss,
    sgaps={},src,dst,one,ny,zz0,pr2},
  cov=matchings[sites]; idx=AssociationThread[key /@ cov,Range[Length[cov]]];
  base=Partition[sites,2];v0=UnitVector[Length[cov],idx[key[base]]];
  p=transition[cov,n,Function[{m,i},sortedMatching[relabel[m,i]]]];
  check[p==Transpose[p],"matching reversibility"];
  words=Select[Tuples[{0,1},n],Total[#]==n/2&];
  vec=spinVector[#,words]& /@ cov;
  basis=Orthogonalize[Select[RowReduce[vec],Total[Abs[#]]!=0&]];
  amps=N[Map[RootReduce,vec.Transpose[basis],{2}],40];
  spin[prob_]:=Transpose[amps].MapThread[Times,{prob,amps}];
  twirl[prob_,parts_]:=Module[{fullGroup,branches},
    fullGroup=group[Select[parts,Length[#]>1&],n];
    branches=Table[prob[[idx[key[sortedMatching[#/.Thread[sites->Ordering[g]]]]]& /@ cov]],
      {g,fullGroup}];Mean[branches]];
  Do[
   ord=Flatten[Permutations /@ Subsets[sites,{2r}],1];
   pt=transition[ord,n,relabel];check[pt==Transpose[pt],"ordered tag reversibility"];
   mask=Boole[And@@(MemberQ[base,Sort[#]]& /@ Partition[#,2])]& /@ ord;
   events=SparseArray[Table[Boole[And@@(MemberQ[m,Sort[#]]& /@ Partition[a,2])],
        {a,ord},{m,cov}]];
   Do[pr=advance[p,n-1,tm,v0];marked=advance[pt,n-1,tm,mask];
     er=Max[Abs[events.pr-marked]];
     check[er<10^-32,{"ordered tags vs exact physical covers",n,r,tm,er}];
     If[r==1,maxPair=Max[maxPair,er],maxTwo=Max[maxTwo,er]];
     AppendTo[chainCases,<|"N"->n,"specified_pairs"->r,"time"->N[tm],
        "ordered_starting_points"->Length[ord],"max_abs_error"->jsonNumber[er]|>],
       {tm,{1/4,1,3}}],{r,1,2}];
  p0=advance[p,n-1,1,v0];p1=advance[p,n-1,1/4,p0];
  er=Max[Abs[p1-advance[p,n-1,5/4,v0]]];maxRestart=Max[er,maxRestart];
  check[er<10^-32,"semigroup restart"];
  allparts=Partition[sites,UpTo[3]];rr=spin[p0];qavg=entropy[spin[twirl[p0,allparts]]]-entropy[rr];
  Do[groups=Flatten[(Function[z,{Intersection[z,pa],Complement[z,pa]}]/@ allparts),1];
    loss=entropy[spin[twirl[p0,groups]]]-entropy[rr];AppendTo[sgaps,qavg-loss];
    check[loss>=-10^-29 && loss<=qavg+10^-29,{"nested colored twirl",n,pa}],
      {pa,Subsets[sites,{n/2}]}];
  AppendTo[cutCases,<|"N"->n,"tested_back_cuts"->Length[sgaps],
    "full_bin_entropy_gain"->jsonNumber[qavg],"minimum_nesting_slack"->jsonNumber[Min[sgaps]]|>];
  (* Independently test the two-time color construction by tracking just two marked sites.
     The tagged ancestors end at the two members of the same initial singlet. *)
  src=Select[Take[sites,Ceiling[n/2]],OddQ];dst=Take[sites,-2];
  pr2=advance[p,n-1,5/4,v0];
  one=Total[MapThread[Times,{pr2,(Count[#, {a_,b_}/;MemberQ[src,a]&&MemberQ[dst,b]]& /@ cov)}]];
  ord=Flatten[Permutations /@ Subsets[sites,{2}],1];
  pt=transition[ord,n,relabel];
  mask=Boole[MemberQ[src,First[#]]&&MemberQ[dst,Last[#]]]& /@ord;
  ny=advance[pt,n-1,1/4,mask];
  zz0=Table[Total[Pick[p0,Boole[MemberQ[#,Sort[a]]]& /@ cov,1]],{a,ord}];
  er=Abs[ny.zz0-one];check[er<10^-31,"two-time tagged color expectation"];
  AppendTo[cutCases,<|"N"->n,"sparse_source"->src,"destination"->dst,
    "expected_true_links"->jsonNumber[one],"two_time_error"->jsonNumber[er]|>]];
Do[run[n],{n,{6,8}}];
Do[Module[{n=8,base=Partition[Range[8],2],words,x,g,pr,ha,dd},
  words=Select[Tuples[{0,1},8],Total[#]==4&];x=spinVector[base,words];
  g=group[parts,n];pr=Mean[((x.spinVector[sortedMatching[base/.Thread[Range[8]->#]],words])^2)& /@ g];
  dd=Length /@ parts;
  ha=t[dd[[1]]]t[dd[[2]]]/(2^8 t[2]) 1/Pochhammer[5/2,1];
  check[pr==ha,{"single leaf, root loop, two parallel edges",dd,pr,ha}];
  AppendTo[purityCases,<|"degrees"->dd,"spin_purity"->ToString[pr,InputForm],
    "Haar_purity"->ToString[ha,InputForm]|>]],
  {parts,{{{1,2,3,5,7},{4,6},{8}},{{1,2,3,5},{4,6,7},{8}}}}];
(* Integrate an arbitrary covering graph by independent complex-sphere monomial moments.
   The exponent multiplicities follow from expanding the polynomial before its square. *)
wickPurity[edges_,degrees_] := Module[{signatures,hist},
  signatures=Table[Table[Total[Table[Boole[col[[e]]==c] Count[edges[[e]],v],
     {e,Length[edges]}]],{v,Length[degrees]},{c,4}],{col,Tuples[Range[4],Length[edges]]}];
  hist=Counts[signatures];
  Total[KeyValueMap[Function[{counts,mult},mult^2 Times@@
       MapThread[(Times@@Factorial[#1])/Factorial[#2]&,{counts,degrees}]],hist]]/2^Total[degrees]];
Do[Module[{sites=Range[8],base=Partition[Range[8],2],words,vec,g,spinP,wickP,edges,dd,
      vertex,aa,ds,lap,pl,detCoef,poly,lambda,product,normal},
   words=Select[Tuples[{0,1},8],Total[#]==4&];vec=spinVector[base,words];
   g=group[parts,8];spinP=Mean[(vec.spinVector[sortedMatching[base/.Thread[sites->#]],words])^2& /@ g];
   vertex=Association[Flatten[MapIndexed[Function[{set,id},Thread[set->First[id]]],parts]]];
   edges=Map[vertex,base,{2}];dd=Length /@ parts;wickP=wickPurity[edges,dd];
   check[spinP==wickP,{"Haar Wick/physical spin",parts,spinP,wickP}];
   aa=Table[Count[edges,{i,j}]+Count[edges,{j,i}],{i,Length[dd]},{j,Length[dd]}];
   ds=DiagonalMatrix[dd];check[Total[aa]==dd,"loops have degree two"];
   lap=ds-aa;pl=ds+aa;detCoef=Det[lap[[2;;,2;;]]] Det[pl];
   (* Product over the entire spectrum except for one copy of +1. *)
   poly=Cancel[Det[lambda ds-aa]/(Det[ds](lambda-1))];
   product=(-1)^(Length[dd]-1) (poly/.lambda->1) (poly/.lambda->-1);
   normal=2 (Times@@dd)^2 product/Total[dd];check[normal==detCoef,"cofactor normalization"];
   AppendTo[graphCases,<|"vertex_sizes"->dd,"internal_edges"->edges,"spin_purity"->ToString[spinP,InputForm],
       "Wick_purity"->ToString[wickP,InputForm],"determinant_product"->detCoef|>]],
  {parts,{{{1,2,3,8},{4,5},{6,7}},{{1,4},{2,5},{3,6,7},{8}},
     {{1,3},{2,5},{4,7},{6,8}},{{1,2,3,5,7},{4,6},{8}}}}];
report=<|"software"->$Version,"probability_tail"->"less than 1e-36",
  "tagged_chain"->chainCases,"physical_cuts"->cutCases,"exact_purity"->purityCases,
  "exact_graphs"->graphCases,"max_restart_error"->jsonNumber[maxRestart]|>;
(* Preserve exact results as rational strings. Machine reals only at serialization
   avoid nonstandard zero-with-precision literals in the JSON writer of version 14. *)
file=Check[Export["mma_checks.json",report,"RawJSON"],$Failed];
check[StringQ[file] && AssociationQ[Import[file,"RawJSON"]],"JSON round trip"];
Print["PASS ordered tagged checks ",Total[Lookup[chainCases,"ordered_starting_points"]],
   ", physical cuts ",Total[Cases[Lookup[cutCases,"tested_back_cuts",0],_Integer]],
   ", exact Haar cases ",Length[purityCases]+Length[graphCases]];Exit[0];
