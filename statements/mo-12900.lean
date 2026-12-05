import Mathlib

/-! # Surjectivity of the normal exponential map
Source: https://mathoverflow.net/questions/12900

A sufficient condition in Euclidean space is a unit-speed curve with a double point.
Its normal vectors are the pairs (t,v) with v perpendicular to its velocity,
and their normal exponential is translation by the foot point f t.
-/
namespace OMA.S_mo_12900

universe u

theorem main : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ℝ → E), ContDiff ℝ ⊤ f →
    (∀ t, ‖deriv f t‖ = 1) → ∀ {a b : ℝ}, a < b → f a = f b →
    Function.Surjective (fun p : {p : ℝ × E // inner ℝ p.2 (deriv f p.1) = 0} =>
      f p.val.1 + p.val.2) := by sorry

end OMA.S_mo_12900
