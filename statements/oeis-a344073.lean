import Mathlib

namespace OMA.S_oeis_a344073

open Filter Topology

/-- The positive absolute discriminants of imaginary quadratic fields
whose ideal class groups are cyclic of order `n`. -/
def CyclicDiscriminant (n k : ℕ) : Prop :=
  0 < k ∧ ∃ (K : Type) (field : Field K),
    letI := field
    ∃ numberField : NumberField K,
      letI := numberField
      Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(k : ℤ) ∧
      IsCyclic (ClassGroup (NumberField.RingOfIntegers K)) ∧
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) = n

noncomputable def leastDiscriminant (n : ℕ) : ℕ :=
  sInf {k | CyclicDiscriminant n k}

/-- Both conjectures of A344073. Each positive order occurs, and the
least absolute discriminant grows subquadratically in that order.
Source: https://oeis.org/A344073 -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, CyclicDiscriminant n k) ∧
    Tendsto (fun n : ℕ => (leastDiscriminant n : ℝ) / (n : ℝ)^2)
      atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a344073
