import scripts.DefectActualRestoreRootWard
import LocalLaw.NeighborhoodDeletionComparison
/-! Deleting a retained root from the actual old principal graph equals
deleting the union in the original adjacency, entry for entry. In the
two-star case the union is exactly the range of both marked roots. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualRemoteRemainderMoment
namespace Vu.DefectActualNestedRootMinor
variable {V:Type*} [Fintype V] [DecidableEq V]
def order (T:Set V) (w:(Tᶜ:Set V)):
    (({w}:Set (Tᶜ:Set V))ᶜ:Set (Tᶜ:Set V)) ≃ ((insert w.val T)ᶜ:Set V) where
  toFun x:=⟨x.val.val,by
    change x.val.val∉insert w.val T
    rw [Set.mem_insert_iff];push_neg
    exact ⟨fun he=>x.property (show x.val=w from Subtype.ext he),x.val.property⟩⟩
  invFun x:=⟨⟨x.val,fun hx=>x.property (Set.mem_insert_of_mem _ hx)⟩,by
    change (⟨x.val,_⟩:(Tᶜ:Set V))≠w
    intro h;exact x.property (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩
  left_inv _:=rfl
  right_inv _:=rfl
omit [Fintype V] [DecidableEq V] in
theorem kernel_instance {W:Type*} {F F':Fintype W} {D D':DecidableEq W} (M:Matrix W W ℂ) (z:ℂ) (x y:W):
    @green W F D M z x y=@green W F' D' M z x y:=by
  have hF:F=F':=Subsingleton.elim _ _
  have hD:D=D':=Subsingleton.elim _ _
  subst F';subst D';rfl
set_option maxHeartbeats 850000 in
theorem physical (H:M V) (T:Set V) (w x y:(Tᶜ:Set V)) (hx:x≠w) (hy:y≠w) (z:ℂ):
    let w':=order T w
    let q:=fun a:(Tᶜ:Set V)=>a.val
    let s:=fun a:((insert w.val T)ᶜ:Set V)=>a.val
    maskedDeletedGreen (H.submatrix q q) ({w}:Set _) z x y=
        green (H.submatrix s s) z (w' ⟨x,hx⟩) (w' ⟨y,hy⟩):=by
  intro e q s
  let t:=fun p:(({w}:Set (Tᶜ:Set V))ᶜ:Set (Tᶜ:Set V))=>p.val
  have h1:x∉({w}:Set (Tᶜ:Set V)):=hx
  have h2:y∉({w}:Set (Tᶜ:Set V)):=hy
  simp only [maskedDeletedGreen,dif_pos h1,dif_pos h2]
  have he:(H.submatrix q q).submatrix t t=(H.submatrix s s).submatrix e e:=rfl
  let a:(({w}:Set (Tᶜ:Set V))ᶜ:Set (Tᶜ:Set V)):=⟨x,h1⟩
  let b:(({w}:Set (Tᶜ:Set V))ᶜ:Set (Tᶜ:Set V)):=⟨y,h2⟩
  have hw:=green_reindex_equiv (H.submatrix s s) e z
  have hev:=congrArg (fun A:M (({w}:Set (Tᶜ:Set V))ᶜ:Set (Tᶜ:Set V))=>A a b) hw
  have hsrc:=congrArg (fun A:M (({w}:Set (Tᶜ:Set V))ᶜ:Set (Tᶜ:Set V))=>green A z a b) he
  calc
    _=green ((H.submatrix q q).submatrix t t) z a b:=kernel_instance _ z a b
    _=(green (H.submatrix s s) z) (e a) (e b):=hsrc.trans hev
    _=_:=kernel_instance _ z _ _
omit [Fintype V] [DecidableEq V] in
theorem root_pair (u:Fin 2→V):Set.range u=insert (u 1) {u 0}:=by
  ext v;constructor
  · rintro ⟨i,rfl⟩;fin_cases i <;> simp
  · intro hv;rcases Set.mem_insert_iff.mp hv with h|h
    · exact ⟨1,h.symm⟩
    · exact ⟨0,h.symm⟩
#print axioms physical
#print axioms root_pair
end Vu.DefectActualNestedRootMinor
