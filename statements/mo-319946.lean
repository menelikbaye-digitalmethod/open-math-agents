import Mathlib

/-!
# Do the gradient of convex (Fenchel) conjugates preserve the "distance" between two uniformly convex functions?

Source: https://mathoverflow.net/questions/319946
Credit: @jwr404

Let `f₁, f₂ : ℝᵈ → ℝ` be uniformly convex with parameters `q ≥ 2` and `β > 0`:
`f_j(α x + (1 - α) x') ≤ α f_j(x) + (1 - α) f_j(x') - β (α (1 - α) / q) ‖x - x'‖₂^q`
for all `x, x' ∈ ℝᵈ` and `α ∈ [0, 1]`. Let `f*(y) = sup_x (⟨x, y⟩ - f(x))` be the Fenchel
conjugate. The question asks whether `|f₁(x) - f₂(x)| ≤ ε ‖x‖₂` for all `x ∈ ℝᵈ` implies
`‖∇f₁*(y) - ∇f₂*(y)‖₂ ≤ c ε ‖y‖₂` for all `y ∈ ℝᵈ` and some constant `c > 0` (depending
only on `d, q, β`).
-/

namespace OMA.S_mo_319946

/-- Uniform convexity of `f : ℝᵈ → ℝ` with exponent `q` and modulus `β`. -/
def IsUniformlyConvex {d : ℕ} (q β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x x' : EuclideanSpace ℝ (Fin d)) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    f (α • x + (1 - α) • x') ≤
      α * f x + (1 - α) * f x' - β * (α * (1 - α) / q) * ‖x - x'‖ ^ q

/-- The Fenchel conjugate `f*(y) = sup_x (⟨x, y⟩ - f(x))` on `ℝᵈ`. -/
noncomputable def fenchelConjugate {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x y - f x)

theorem main :
    ∀ (d : ℕ) (q β : ℝ), 2 ≤ q → 0 < β →
      ∃ c : ℝ, 0 < c ∧
        ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ),
          IsUniformlyConvex q β f₁ →
          IsUniformlyConvex q β f₂ →
          0 < ε →
          (∀ x : EuclideanSpace ℝ (Fin d), |f₁ x - f₂ x| ≤ ε * ‖x‖) →
          ∀ y : EuclideanSpace ℝ (Fin d),
            ‖gradient (fenchelConjugate f₁) y - gradient (fenchelConjugate f₂) y‖ ≤
              c * ε * ‖y‖ := by
  sorry

end OMA.S_mo_319946
