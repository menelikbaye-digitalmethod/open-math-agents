import Mathlib

namespace OMA.S_mo_123940

/-- The polynomial Freiman–Ruzsa conjecture in the special case where `f` is a bijection: there
is a positive integer `k` such that for every `ε > 0` and every large `n`, a bijection
`f : (ℤ/2)ⁿ → (ℤ/2)ⁿ` that is additive on a set of pairs of density at least `ε` agrees with
some linear map on a set of density at least `ε ^ k`. -/
theorem main :
    ∃ k : ℕ, 0 < k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ f : (Fin n → ZMod 2) → (Fin n → ZMod 2), Function.Bijective f →
        (((Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
              f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) / (2 : ℝ) ^ (2 * n) ≥ ε) →
          ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
            (((Finset.univ.filter fun x : Fin n → ZMod 2 => f x = M.mulVec x).card : ℝ) /
              (2 : ℝ) ^ n ≥ ε ^ k) := by
  sorry

end OMA.S_mo_123940
