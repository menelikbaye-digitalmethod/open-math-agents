import Mathlib

/-!
# Quadratic-over-linear response of a grounded hitting system

Source: https://arxiv.org/abs/2608.27474

Ian Meng Si, *Nonlocality of Cover-Time Changes Under Edge Addition*,
Theorem 4.1 (v1). We state the response in terms of the grounded hitting
system used in its proof. `L` is the grounded Laplacian, `K` its inverse,
`b` the restricted endpoint difference, `a` the restricted endpoint sum,
and `d` the original vector of degrees. Grounded positivity gives the
assumed nonnegativity of `b ⬝ᵥ (K *ᵥ b)`.
-/

namespace OMA.S_arxiv_2608_27474

open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n : ℕ) (L K : Mat n) (a b d : Vec n) (s : Fin n) (lam : ℝ),
    K * L = 1 → L * K = 1 → 0 ≤ lam → (b = 0 → a = 0) →
    let ρ := b ⬝ᵥ (K *ᵥ b)
    let η := (K *ᵥ a) s
    let α := (K *ᵥ b) s
    let β := b ⬝ᵥ (K *ᵥ d)
    let γ := b ⬝ᵥ (K *ᵥ a)
    0 ≤ ρ →
    (∃! h : Vec n, (L + lam • vecMulVec b b) *ᵥ h = d + lam • a) ∧
    ∀ h : Vec n, (L + lam • vecMulVec b b) *ᵥ h = d + lam • a →
      h s - (K *ᵥ d) s =
        lam * ((η - α * β) + lam * (ρ * η - α * γ)) / (1 + lam * ρ) ∧
      (b = 0 → h s - (K *ᵥ d) s = 0) := by sorry

end OMA.S_arxiv_2608_27474
