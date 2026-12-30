import SparseGramCorrectness
import TagMask09
import TagMask10
import TagMask11
import TagMask12
import TagMask13
import TagMask14
import TagMask17
import TagMask18
import TagMask19
import TagMask20
import TagMask21
import TagMask22
import TagMask25
import TagMask26
import TagMask27
import TagMask28
import TagMask29
import TagMask30
import TagMask33
import TagMask34
import TagMask35
import TagMask36
import TagMask37
import TagMask38
import TagMask41
import TagMask42
import TagMask43
import TagMask44
import TagMask45
import TagMask46
import TagMask49
import TagMask50
import TagMask51
import TagMask52
import TagMask53
import TagMask54
namespace LedgerCircuit
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
theorem crossingMasks_exact : crossingMasks=[9,10,11,12,13,14,17,18,19,20,21,22,25,26,27,28,29,30,33,34,35,36,37,38,41,42,43,44,45,46,49,50,51,52,53,54]:=by decide
theorem all_tag_gram_outcomes : (crossingMasks.map (fun m=>(gramTrace m,gramPurity m)))=[(112,848),(112,896),(112,928),(112,896),(112,928),(112,1024),(112,896),(112,848),(112,928),(112,896),(112,1024),(112,928),(112,928),(112,928),(112,848),(112,1024),(112,896),(112,896),(112,896),(112,896),(112,1024),(112,848),(112,928),(112,928),(112,928),(112,1024),(112,896),(112,928),(112,848),(112,896),(112,1024),(112,928),(112,896),(112,928),(112,896),(112,848)]:=by
  rw [crossingMasks_exact]
  simp only [List.map_cons,List.map_nil,tag9_trace_purity.1,tag9_trace_purity.2,tag10_trace_purity.1,tag10_trace_purity.2,tag11_trace_purity.1,tag11_trace_purity.2,tag12_trace_purity.1,tag12_trace_purity.2,tag13_trace_purity.1,tag13_trace_purity.2,tag14_trace_purity.1,tag14_trace_purity.2,tag17_trace_purity.1,tag17_trace_purity.2,tag18_trace_purity.1,tag18_trace_purity.2,tag19_trace_purity.1,tag19_trace_purity.2,tag20_trace_purity.1,tag20_trace_purity.2,tag21_trace_purity.1,tag21_trace_purity.2,tag22_trace_purity.1,tag22_trace_purity.2,tag25_trace_purity.1,tag25_trace_purity.2,tag26_trace_purity.1,tag26_trace_purity.2,tag27_trace_purity.1,tag27_trace_purity.2,tag28_trace_purity.1,tag28_trace_purity.2,tag29_trace_purity.1,tag29_trace_purity.2,tag30_trace_purity.1,tag30_trace_purity.2,tag33_trace_purity.1,tag33_trace_purity.2,tag34_trace_purity.1,tag34_trace_purity.2,tag35_trace_purity.1,tag35_trace_purity.2,tag36_trace_purity.1,tag36_trace_purity.2,tag37_trace_purity.1,tag37_trace_purity.2,tag38_trace_purity.1,tag38_trace_purity.2,tag41_trace_purity.1,tag41_trace_purity.2,tag42_trace_purity.1,tag42_trace_purity.2,tag43_trace_purity.1,tag43_trace_purity.2,tag44_trace_purity.1,tag44_trace_purity.2,tag45_trace_purity.1,tag45_trace_purity.2,tag46_trace_purity.1,tag46_trace_purity.2,tag49_trace_purity.1,tag49_trace_purity.2,tag50_trace_purity.1,tag50_trace_purity.2,tag51_trace_purity.1,tag51_trace_purity.2,tag52_trace_purity.1,tag52_trace_purity.2,tag53_trace_purity.1,tag53_trace_purity.2,tag54_trace_purity.1,tag54_trace_purity.2]
theorem all_tag_pair_keys_covered : (crossingMasks.all (fun m=>(pairEntries m).all (fun p=>p.1/4096<nShards m)))=true:=by
  rw [crossingMasks_exact]
  simp only [List.all_cons,List.all_nil,tag9_pairs_eq,tag10_pairs_eq,tag11_pairs_eq,tag12_pairs_eq,tag13_pairs_eq,tag14_pairs_eq,tag17_pairs_eq,tag18_pairs_eq,tag19_pairs_eq,tag20_pairs_eq,tag21_pairs_eq,tag22_pairs_eq,tag25_pairs_eq,tag26_pairs_eq,tag27_pairs_eq,tag28_pairs_eq,tag29_pairs_eq,tag30_pairs_eq,tag33_pairs_eq,tag34_pairs_eq,tag35_pairs_eq,tag36_pairs_eq,tag37_pairs_eq,tag38_pairs_eq,tag41_pairs_eq,tag42_pairs_eq,tag43_pairs_eq,tag44_pairs_eq,tag45_pairs_eq,tag46_pairs_eq,tag49_pairs_eq,tag50_pairs_eq,tag51_pairs_eq,tag52_pairs_eq,tag53_pairs_eq,tag54_pairs_eq,tag9_coverage,tag10_coverage,tag11_coverage,tag12_coverage,tag13_coverage,tag14_coverage,tag17_coverage,tag18_coverage,tag19_coverage,tag20_coverage,tag21_coverage,tag22_coverage,tag25_coverage,tag26_coverage,tag27_coverage,tag28_coverage,tag29_coverage,tag30_coverage,tag33_coverage,tag34_coverage,tag35_coverage,tag36_coverage,tag37_coverage,tag38_coverage,tag41_coverage,tag42_coverage,tag43_coverage,tag44_coverage,tag45_coverage,tag46_coverage,tag49_coverage,tag50_coverage,tag51_coverage,tag52_coverage,tag53_coverage,tag54_coverage,Bool.and_true]
def outcomeList : List (Int×Int):=crossingMasks.map (fun m=>(gramTrace m,gramPurity m))
theorem exact_purity_histogram :
    outcomeList.countP (fun q=>q.2==848)=6 ∧
    outcomeList.countP (fun q=>q.2==896)=12 ∧
    outcomeList.countP (fun q=>q.2==928)=12 ∧
    outcomeList.countP (fun q=>q.2==1024)=6:=by
  rw [outcomeList,all_tag_gram_outcomes]
  decide
theorem tag_uniform_exact_bound :
    outcomeList.all (fun q=>q.1==112 && decide (q.2≤1024) && decide (q.2^2*128<112^4))=true:=by
  rw [outcomeList,all_tag_gram_outcomes]
  decide

theorem all_crossing_tag_bound (m:Nat) (hm:m∈crossingMasks):
    gramTrace m=112 ∧ gramPurity m≤1024 ∧ gramPurity m^2*128<112^4:=by
  have hmem:(gramTrace m,gramPurity m)∈outcomeList:=List.mem_map.mpr ⟨m,hm,rfl⟩
  have h:=List.all_eq_true.mp tag_uniform_exact_bound _ hmem
  simpa [and_assoc] using h

#print axioms crossingMasks_exact
#print axioms all_tag_gram_outcomes
#print axioms all_tag_pair_keys_covered
#print axioms exact_purity_histogram
#print axioms tag_uniform_exact_bound
#print axioms all_crossing_tag_bound
end LedgerCircuit
