import Mathlib

/-!
Source: https://mathoverflow.net/questions/386644 (malodei).
An elementary entire function is entire and has an elementary expression
locally on a nonempty disk. The constructors allow arithmetic, exponentials,
local logarithms and local algebraic branches. Cosine is also listed since it
is elementary by Euler's formula.
-/

namespace OMA.S_mo_386644

inductive ElementaryOn (D : Set ℂ) : (ℂ → ℂ) → Prop where
  | const (c : ℂ) : ElementaryOn D (fun _ => c)
  | var : ElementaryOn D id
  | add {f g} : ElementaryOn D f → ElementaryOn D g → ElementaryOn D (fun z => f z + g z)
  | mul {f g} : ElementaryOn D f → ElementaryOn D g → ElementaryOn D (fun z => f z * g z)
  | inv {f} : ElementaryOn D f → (∀ z ∈ D, f z ≠ 0) → ElementaryOn D (fun z => (f z)⁻¹)
  | exp {f} : ElementaryOn D f → ElementaryOn D (fun z => Complex.exp (f z))
  | cos {f} : ElementaryOn D f → ElementaryOn D (fun z => Complex.cos (f z))
  | logBranch {f g} : ElementaryOn D f → DifferentiableOn ℂ g D →
      (∀ z ∈ D, Complex.exp (g z) = f z) → ElementaryOn D g
  | algebraic {g} (n : ℕ) (a : Fin n → ℂ → ℂ) : 0 < n →
      (∀ i, ElementaryOn D (a i)) → DifferentiableOn ℂ g D →
      (∀ z ∈ D, g z ^ n + ∑ i, a i z * g z ^ (i : ℕ) = 0) → ElementaryOn D g

theorem main : ∀ (f : ℕ → ℕ) (g : ℂ → ℂ), Differentiable ℂ g →
    (∃ (c : ℂ) (r : ℝ), 0 < r ∧ ElementaryOn (Metric.ball c r) g) →
    (∀ n : ℕ, g n = (f n : ℂ)) → (∀ n : ℕ, ∃ k : ℕ, f^[k] 0 = n) →
    ∀ n, f n = n + 1 := by sorry

end OMA.S_mo_386644
