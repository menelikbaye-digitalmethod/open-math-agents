import Mathlib

/-!
# Two-sided Fourier support of a skew-Hermitian field

Shubham R. Jathar, Manas Kar, and Jesse Railo,
*Loop group factorization method for the magnetic and thermostatic nonabelian ray transforms*,
Lemma 4.1.
https://arxiv.org/abs/2312.06023

Write the vertical Fourier coefficients entrywise in an angular parametrization of each
unit tangent circle. If the coefficients of a skew-Hermitian matrix field vanish below
mode `-m` on every fiber, then they vanish outside the band from `-m` to `m`.
-/

open scoped Matrix

namespace OMA.S_arxiv_2312_06023

abbrev Fiber := AddCircle (2 * Real.pi)

instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

noncomputable def coefficient {X : Type*} {n : ℕ}
    (B : X → Fiber → Matrix (Fin n) (Fin n) ℂ) (x : X) (k : ℤ) (i j : Fin n) : ℂ :=
  fourierCoeff (fun θ => B x θ i j) k

theorem main : ∀ {X : Type*} {n : ℕ} (m : ℕ) (B : X → Fiber → Matrix (Fin n) (Fin n) ℂ),
    (∀ x i j, Continuous (fun θ => B x θ i j)) →
    (∀ x θ, (B x θ)ᴴ = -B x θ) →
    (∀ x k i j, k < -(m : ℤ) → coefficient B x k i j = 0) →
    ∀ x k i j, k < -(m : ℤ) ∨ (m : ℤ) < k → coefficient B x k i j = 0 := by
  sorry

end OMA.S_arxiv_2312_06023
