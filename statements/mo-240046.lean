import Mathlib

/-!
# Dual space of vector fields with null divergence

Source: https://mathoverflow.net/questions/240046
Credit: @Aryan-Poonacha

Question 1: is it true that $\widetilde{\mathscr D}=\text{curl }\mathscr D(\mathbb R^3;\mathbb R^3)$?

Yes. Thomas Rot and Jochen Wengenroth identified the compactly supported
de Rham cohomology argument in comments on 2016-05-30. Only the Lean
formalization is this submission's own. The question and its displayed
comments were read on 2026-11-29 UTC. There was no accepted answer.
Question 2, on the topological dual, is left out. Coordinates use the
standard ordered basis of real three-dimensional space.
-/

namespace OMA.S_mo_240046

open scoped ContDiff

noncomputable def pd (i j : Fin 3) (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i (1 : ℝ)) j

noncomputable def fieldCurl (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![pd 1 2 u x - pd 2 1 u x, pd 2 0 u x - pd 0 2 u x,
    pd 0 1 u x - pd 1 0 u x]

theorem main :
    {u : (Fin 3 → ℝ) → Fin 3 → ℝ |
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0} =
    fieldCurl '' {u : (Fin 3 → ℝ) → Fin 3 → ℝ |
      ContDiff ℝ ∞ u ∧ HasCompactSupport u} := by
  sorry

end OMA.S_mo_240046
