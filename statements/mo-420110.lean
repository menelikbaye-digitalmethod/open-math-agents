import Mathlib

namespace OMA.S_mo_420110

/-- https://mathoverflow.net/questions/420110
Every measurable finite matrix-valued function is exactly a finite sum of
measurable scalar functions times constant matrix units. Thus finite-dimensional
matrix coefficients require no approximation. This does not identify the
von Neumann tensor product or prove the general infinite-dimensional claim.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (F : Ω → Matrix (Fin n) (Fin n) ℂ), (∀ i j, Measurable (fun x => F x i j)) →
    ∃ c : Fin n → Fin n → Ω → ℂ, (∀ i j, Measurable (c i j)) ∧
      ∀ x, F x = ∑ i, ∑ j, c i j x • Matrix.single i j (1 : ℂ) := by
  sorry

end OMA.S_mo_420110