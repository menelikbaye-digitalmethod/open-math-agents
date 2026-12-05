import Mathlib

/-!
# Divisibility by the largest Smith invariant factor

Pierre L. L. Morain, *Geometric families of multiple elliptic Gamma functions
and arithmetic applications, III*, Lemma 13(i).
https://arxiv.org/abs/2610.12169

The matrix A in equation (31) has Smith normal form with elementary divisors
in descending divisibility order, from t down to 1. If an integral matrix B
satisfies AB = dI for an integer d, then t divides d.
-/

namespace OMA.S_arxiv_2610_12169

theorem main : ∀ (r : ℕ) (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)
    (U V : (Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ˣ)
    (factors : Fin (r + 1) → ℤ) (d : ℤ),
    (∀ i, 0 < factors i) →
    factors (Fin.last r) = 1 →
    (∀ i j, i ≤ j → factors j ∣ factors i) →
    U.val * A * V.val = Matrix.diagonal factors →
    A * B = Matrix.diagonal (fun _ => d) →
    factors 0 ∣ d := by
  sorry

end OMA.S_arxiv_2610_12169
