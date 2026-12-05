import Mathlib

namespace OMA.S_mo_210153

open scoped RealInnerProductSpace

noncomputable def momentScore {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) : ℝ :=
  (S.card : ℝ) * (∑ i ∈ S, ‖X i‖ ^ 2) - ‖∑ i ∈ S, X i‖ ^ 2

noncomputable def select {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : Option (Finset (Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powersetCard n).toList.argmax (momentScore X)

theorem main : ∀ (N d n : ℕ), n ≤ N → ∀ X : Fin N → EuclideanSpace ℝ (Fin d),
    ∃ S : Finset (Fin N), select X n = some S ∧ S.card = n ∧
      ∀ T : Finset (Fin N), T.card = n →
        (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) ≤
        (∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖ ^ 2) := by
  sorry

end OMA.S_mo_210153
