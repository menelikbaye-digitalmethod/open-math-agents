import Mathlib

namespace OMA.S_arxiv_2509_02319

/-- The exponents in the Veronese map of a weighted projective space. -/
def exponent {d : ℕ} (weight : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℕ :=
  (Finset.univ.lcm weight) / weight i

/--
Tanush Shaska, *Arithmetic Sparsity and Obstructions in Weighted Projective
Spaces*, arXiv:2509.02319v4, Corollary 1 (https://arxiv.org/abs/2509.02319).

The Veronese map is surjective on rational points exactly when its
exponents are pairwise coprime. A rational projective point is represented
by a nonzero coordinate tuple, up to a single nonzero rational scalar.
-/
theorem main : ∀ (d : ℕ) (weight : Fin (d + 1) → ℕ), (∀ i, 0 < weight i) →
    ((∀ y : Fin (d + 1) → ℚ, (∃ i, y i ≠ 0) →
      ∃ (c : ℚ) (x : Fin (d + 1) → ℚ), c ≠ 0 ∧
        ∀ i, x i ^ exponent weight i = c * y i) ↔
      Pairwise (fun i j => Nat.Coprime (exponent weight i) (exponent weight j))) := by sorry

end OMA.S_arxiv_2509_02319
