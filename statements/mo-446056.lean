import Mathlib

/-! # Criterion for unicity and existence of pre-image in multivariate cryptography
https://mathoverflow.net/questions/446056 -/
namespace OMA.S_mo_446056

theorem main : ∀ n m : ℕ, 0 < n → 0 < m →
    ∃ P : Fin m → MvPolynomial (Fin n) (ZMod 3),
      (∀ i, (P i).totalDegree = 2) ∧
      let F := fun (x : Fin n → ZMod 3) (i : Fin m) => MvPolynomial.eval x (P i)
      (n ≤ m → ¬ Function.Injective F) ∧ (m ≤ n → ¬ Function.Surjective F) := by sorry
end OMA.S_mo_446056
