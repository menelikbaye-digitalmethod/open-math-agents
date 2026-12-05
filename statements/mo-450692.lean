import Mathlib

/-!
# Exponential map for the conjugation semidirect product of SL(2, ℂ)

Source: https://mathoverflow.net/questions/450692
Credit: @Aryan-Poonacha

The question asks: Is it possible to calculate the map φ explicitly in
this case? No ask is omitted. There was no accepted answer on 2026-11-29
UTC. Kenta Suzuki suggested the direct-product isomorphism in a comment
on 2023-07-13. The Lean formalization is this submission's own.

The exponential is the time-one point of the one-parameter subgroup
with the given tangent. For its second component b, determinant one,
the tangent y and the group law below express exactly this definition
with the prescribed first component t ↦ exp(t x).
-/

namespace OMA.S_mo_450692

open scoped Matrix.Norms.Operator
open NormedSpace

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def E (z : M) (t : ℝ) : M := exp (t • z)

theorem main : ∀ (x y : M), x.trace = 0 → y.trace = 0 →
    {v : M | ∃ b : ℝ → M, b 0 = 1 ∧ (∀ t, (b t).det = 1) ∧
      HasDerivAt b y 0 ∧
      (∀ s t, b (s+t) = b s * E x s * b t * E x (-s)) ∧ b 1 = v} =
      {exp (x+y) * exp (-x)} := by
  sorry

end OMA.S_mo_450692
