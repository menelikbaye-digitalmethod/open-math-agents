import Mathlib

/-!
# Projective group of Plucker quadric over the reals

Source: https://mathoverflow.net/questions/362948
Credit: @Aryan-Poonacha

Is it true that $\mathscr G = G/Z$ where $Z$ denotes the center of
$GL(6,\mathbb R)$? Since the center is taken in the ambient GL, we read
G/Z as the image of G modulo that center. Coordinates are in the order
12, 13, 14, 23, 24, 34. A linear representative preserves the projective
quadric exactly when it carries its affine cone onto itself.
The question had no accepted answer on 2026-11-29. The disproof is our
own. The full group description, rational case, and references are left out.
-/

namespace OMA.S_mo_362948

open scoped Matrix

abbrev GL6 := Matrix.GeneralLinearGroup (Fin 6) ℝ

def q (v : Fin 6 → ℝ) : ℝ := v 0 * v 5 - v 1 * v 4 + v 2 * v 3

def G : Set GL6 := {A | ∀ v, q (A.val *ᵥ v) = q v}

def preserves : Set GL6 := {A | ∀ v, q (A.val *ᵥ v) = 0 ↔ q v = 0}

theorem main : Matrix.ProjGenLinGroup.mk '' preserves = Matrix.ProjGenLinGroup.mk '' G := by
  sorry

end OMA.S_mo_362948
