import Mathlib

/-! # Is the L² metric on unit volume surface metrics Kähler?
Source: https://mathoverflow.net/questions/162753

The proposed Hodge-star construction fails already on the unit-area flat
oriented torus ℝ²/ℤ². In its global parallel coframe, tensors are smooth
1-periodic coefficient functions on the covering plane. The divergence
and integrated trace conditions below are precisely the horizontal
unit-volume tangent conditions at this metric. Hodge star in the first
slot has ⋆dx = dy and ⋆dy = -dx. The assertion below is the necessary
well-definedness of the proposed almost-complex structure. Its failure
precludes the stated Kähler construction, independently of topology.
-/
namespace OMA.S_mo_162753
abbrev Tensor := Fin 2 → Fin 2 → ℝ × ℝ → ℝ

def FlatUnitVolumeTangent (h : Tensor) : Prop :=
  (∀ i j, ContDiff ℝ (⊤ : WithTop ℕ∞) (h i j)) ∧
  (∀ i j x y, h i j (x + 1, y) = h i j (x, y) ∧
             h i j (x, y + 1) = h i j (x, y)) ∧
  (∀ i j p, h i j p = h j i p) ∧
  (∀ j x y, deriv (fun t => h 0 j (t, y)) x +
            deriv (fun t => h 1 j (x, t)) y = 0) ∧
  (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h 0 0 (x, y) + h 1 1 (x, y)) = 0

def starFirst (h : Tensor) : Tensor :=
  fun i j p => if i = 0 then -h 1 j p else h 0 j p

theorem main : ∀ h : Tensor, FlatUnitVolumeTangent h → FlatUnitVolumeTangent (starFirst h) := by
  sorry
end OMA.S_mo_162753
