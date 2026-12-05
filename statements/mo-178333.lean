import Mathlib

namespace OMA.S_mo_178333

abbrev Coeff (n : ℕ) := MvPolynomial (Fin n × Fin n) ℤ

noncomputable def genericMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (Coeff n) :=
  fun i j => MvPolynomial.X (i, j)

theorem main : ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n →
    ∃ c : Fin k → Coeff n, ∃ E : Fin k → Matrix (Fin n) (Fin n) (Coeff n),
      (∀ i, E i * E i = E i) ∧ genericMatrix n = ∑ i, c i • E i := by
  sorry

end OMA.S_mo_178333
