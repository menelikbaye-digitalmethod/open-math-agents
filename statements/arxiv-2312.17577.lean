import Mathlib

/-!
# Forward and backward stochastic difference equations

Juanjuan Xu and Huanshui Zhang, *Exact Controllability of Discrete-Time Stochastic
System with Multiplicative Noise*, Lemma 1, equations (1) and (7).
https://arxiv.org/abs/2312.17577

The invertible control coordinates M satisfy the full-row-rank normal form
in Section III. In those coordinates the change z = Abar x + q turns the forward
update into the stated backward update, at every time and for every noise sample.
-/

namespace OMA.S_arxiv_2312_17577

theorem main : ∀ (n m r N : ℕ) (Ω : Type)
    (A Abar : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B Bbar : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (M : ((Fin n → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ))
    (hM : ∀ q v, Bbar (M (q, v)) = q)
    (C : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hC : ∀ x, C.symm x = A x - B (M (Abar x, 0)))
    (x : ℕ → Ω → Fin n → ℝ) (w : ℕ → Ω → ℝ)
    (z : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin r → ℝ),
    (∀ k ≤ N, ∀ ω, let u := M (z k ω - Abar (x k ω), v k ω)
      x (k + 1) ω = A (x k ω) + B u + w k ω • (Abar (x k ω) + Bbar u)) ↔
    (∀ k ≤ N, ∀ ω,
      x k ω = C (x (k + 1) ω) - C (B (M (z k ω, 0))) -
        C (B (M (0, v k ω))) - w k ω • C (z k ω)) := by
  sorry

end OMA.S_arxiv_2312_17577
