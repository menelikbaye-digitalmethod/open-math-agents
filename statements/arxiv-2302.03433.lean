import Mathlib

/-!
# Regularity from truncation in a self-adjoint function algebra

S. R. Patel, *Equivalency of the Corona problem and Gleason problem in the
theory of SCV*, Proposition 3.6 (attributed there to J. Lindberg).
https://arxiv.org/abs/2302.03433

A conjugation-closed unital subalgebra of continuous complex functions on a
compact Hausdorff space is regular if it separates points and admits
truncation at one of every real-valued member. Regularity here means
separating each point from each closed set that omits it by a function
equal to one at the point and zero on the set.
-/

namespace OMA.S_arxiv_2302_03433

noncomputable def truncate {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) : C(X, ℂ) :=
  ⟨fun x => ((min (f x).re 1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((Complex.continuous_re.comp f.continuous).min
      continuous_const)⟩

theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : StarSubalgebra ℂ C(X, ℂ)),
    A.SeparatesPoints →
    (∀ f ∈ A, (∀ x, (f x).im = 0) → truncate f ∈ A) →
    ∀ (F : Set X), IsClosed F → ∀ x ∉ F,
      ∃ f ∈ A, f x = 1 ∧ ∀ y ∈ F, f y = 0 := by
  sorry

end OMA.S_arxiv_2302_03433
