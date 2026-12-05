import Mathlib

namespace OMA.S_mo_31560

/-- Source: https://mathoverflow.net/questions/31560
In complex dimension one, every hyperplane with nonzero normal is {0}.
Thus an arbitrary nonempty family of such hyperplanes has union {0} and
complement the punctured line. The result holds over every field; the de Rham
cohomology claim for that complement is not formalized. -/
theorem main : ∀ (K : Type) [Field K] (A : Set K), A.Nonempty →
    (∀ a ∈ A, a ≠ 0) →
    {z : K | ∃ a ∈ A, a*z = 0} = {0} ∧
    {z : K | ∃ a ∈ A, a*z = 0}ᶜ = {z : K | z ≠ 0} := by
  sorry

end OMA.S_mo_31560