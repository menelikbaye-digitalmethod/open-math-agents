import OMAStatements.S_oeis_a194435
import Mathlib

-- Credit: @JohannesDav
namespace OMA.R_oeis_a194435_R1
open OMA.S_oeis_a194435

/-- Exactly sixteen newly added segments extend outside the previous bounding square. -/
def H1 : Prop := ∀ k : ℕ,
  let t : ℕ := 2^(k+1)
  let inside := fun v : Point => |v.1| ≤ (t:ℤ) ∧ |v.2| ≤ (t:ℤ)
  ((addedEdges (structureAt t)).filter fun e => ¬ (inside e.1 ∧ inside e.2)).card = 16

/-- Every new segment at a dyadic stage extends outside the previous bounding square. -/
def H2 : Prop := ∀ k : ℕ,
  let t : ℕ := 2^(k+1)
  let inside := fun v : Point => |v.1| ≤ (t:ℤ) ∧ |v.2| ≤ (t:ℤ)
  ∀ e ∈ addedEdges (structureAt t), ¬ (inside e.1 ∧ inside e.2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194435.main := by
  rintro h₁ h₂ (_|k) hk
  · omega
  · have he {t : ℕ} (ht : 0 < t) : a (t+1) = (addedEdges (structureAt t)).card := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rfl
    rw [he (by positivity)]
    simpa only [Finset.filter_true_of_mem (h₂ k)] using h₁ k

end OMA.R_oeis_a194435_R1
