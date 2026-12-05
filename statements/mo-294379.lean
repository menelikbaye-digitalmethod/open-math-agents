import Mathlib

/-!
# Homogeneity of the pointwise space of semicontinuous functions (question 3)

Alexander Osipov, MathOverflow 294379 (4 March 2018),
https://mathoverflow.net/questions/294379, CC BY-SA 3.0. Formalization: @AndrewG179.
Osipov asks separately whether `USC(X,[0,1])` is topologically homogeneous
for Tychonoff `X` and specifies pointwise convergence in the comments. This
file states that third question, not the questions with real or nonnegative
real codomain. The function space inherits the subspace topology of the
product of copies of the unit interval. Banakh's comment concerns countable
spaces containing a nontrivial convergent sequence, not all Tychonoff spaces.
-/

namespace OMA.S_mo_294379

abbrev Space (X : Type) [TopologicalSpace X] :=
  {f : X → Set.Icc (0 : ℝ) 1 // UpperSemicontinuous f}

theorem main : ∀ (X : Type) [TopologicalSpace X] [T35Space X],
    ∀ f g : Space X, ∃ h : Space X ≃ₜ Space X, h f = g := by
  sorry

end OMA.S_mo_294379
