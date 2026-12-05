import Mathlib

/-!
# A tensor equation related to an invariant of a diffeomorphism
Source: https://mathoverflow.net/questions/204080
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Ehm Wronski asks whether a nowhere-zero pullback difference of R equal to the
prescribed contraction of an invariant S with T forces T to be a pullback difference.
The answer is negative. The existential statement supplies a global smooth counterexample
on the real plane with p=1 and q=0. In this bidegree there is one contraction,
T(S,·). A linear involution is its own smooth inverse and derivative. The
contravariant output therefore also transforms by f. Smoothness and symmetry of T
are explicit. The obstruction rules out every vector-valued bilinear tensor field Q
even if no regularity is imposed on its coefficients.
-/

namespace OMA.S_mo_204080
open scoped ContDiff

abbrev E := ℝ × ℝ
abbrev VectorField := E → E
abbrev OneField := E → (E →L[ℝ] E)
abbrev TwoField := E → (E →L[ℝ] E →L[ℝ] E)

/-- A linear involution is its own inverse and derivative, so these are tensor pullbacks. -/
noncomputable def pullVector (f : E →L[ℝ] E) (S : VectorField) (x : E) := f (S (f x))
noncomputable def pullOne (f : E →L[ℝ] E) (R : OneField) (x a : E) := f (R (f x) (f a))
noncomputable def pullTwo (f : E →L[ℝ] E) (Q : TwoField) (x a b : E) := f (Q (f x) (f a) (f b))

theorem main : ∃ (f : E →L[ℝ] E) (S : VectorField) (R : OneField) (T : TwoField),
    Function.Involutive f ∧ f 0 = 0 ∧ ContDiff ℝ ∞ f ∧
    ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ T ∧
    (∀ x, pullVector f S x = S x) ∧ (∀ x a b, T x a b = T x b a) ∧
    (∀ x a, pullOne f R x a - R x a = T x (S x) a) ∧
    (∀ x, ∃ a, pullOne f R x a - R x a ≠ 0) ∧
    ¬ ∃ Q : TwoField, ∀ x a b, pullTwo f Q x a b - Q x a b = T x a b := by
  sorry

end OMA.S_mo_204080
