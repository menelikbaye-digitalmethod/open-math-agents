import OMAStatements.S_mo_143127
import Mathlib
open OMA.S_mo_143127 OMA.S_mo_143127.Mat
namespace Counter
abbrev F := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev A := M F
def K : Finset A := { (1,0,0,1), (4,0,0,4), (2,0,0,3), (3,0,0,2), (0,1,4,0), (0,4,1,0), (0,2,2,0), (0,3,3,0), (1,1,2,3), (1,4,3,3), (1,2,1,3), (1,3,4,3), (3,1,2,1), (3,4,3,1), (3,2,1,1), (3,3,4,1), (4,4,3,2), (4,1,2,2), (4,3,4,2), (4,2,1,2), (2,4,3,4), (2,1,2,4), (2,3,4,4), (2,2,1,4) }
end Counter
open Counter
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143127.main) := by
  intro h
  obtain ⟨t, ht, hn⟩ := h F 5 (by decide) (by decide) (by decide) K (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad : ∀ v ∈ (Finset.univ : Finset A), reg v → ¬ (∀ x ∈ K, Mat.comm v (mul (mul x v) (adj x))) := by
    unfold reg Mat.comm
    decide
  exact bad t (Finset.mem_univ _) ht (fun x hx => hn x hx _ ht.1 rfl)
