import Mathlib

/-!
# Pathwise equivalence of the two coordinate descent implementations

Richard Cole and Yixin Tao, *An Analysis of Asynchronous Stochastic
Accelerated Coordinate Descent*, Theorem 5.
https://arxiv.org/abs/1808.05156

Fix a path of coordinate selections and the increments determined by the
shared read gradients and quadratic step sizes. From the same starting
point the basic iteration and the decoded asynchronous iteration have
the same four iterates at every time. Conditioning on the increments
allows the equivalence to be stated for arbitrary increments.
-/

namespace OMA.S_arxiv_1808_05156
open Matrix

def mix (a x z : ℝ) : ℝ := a * x + (1 - a) * z

def transition (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - q * (1 - p), q * (1 - p); 1 - q, q]

def basis (ψ ϕ : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | t + 1 => transition (ψ (t + 1)) (ϕ t) * basis ψ ϕ t

def basic (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ)
    (s : Fin n → ℝ) (j : Fin n) : ℕ → ℝ × ℝ
  | 0 => (s j, s j)
  | t + 1 =>
    let b := basic n ψ ϕ φ k d s j t
    let y := mix (ψ t) b.1 b.2
    let Δ := if j = k t then d t else 0
    (y + n * φ t * Δ, mix (ϕ t) b.2 y + Δ)

noncomputable def stored (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ)
    (s : Fin n → ℝ) (j : Fin n) : ℕ → Fin 2 → ℝ
  | 0 => ![s j, s j]
  | t + 1 => stored n ψ ϕ φ k d s j t + (basis ψ ϕ (t + 1))⁻¹ *ᵥ
    ![(1 - ψ (t + 1) * (1 - n * φ t)) * (if j = k t then d t else 0),
      if j = k t then d t else 0]

theorem main : ∀ (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ)
    (s : Fin n → ℝ), (∀ t, ψ t ≠ 0) → (∀ t, ϕ t ≠ 0) →
    ∀ (t : ℕ) (j : Fin n),
      let b := basic n ψ ϕ φ k d s j t
      let y := mix (ψ t) b.1 b.2
      let r := basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t
      (r 0 - (1 - ψ t) * r 1) / ψ t = b.1 ∧
      r 0 = y ∧ r 1 = b.2 ∧ mix (ϕ t) (r 1) (r 0) = mix (ϕ t) b.2 y := by
  sorry

end OMA.S_arxiv_1808_05156
