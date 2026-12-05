import Mathlib

/-!
# OEIS A276096: minimum number of convex 5-holes among n points in general position

Source: https://oeis.org/A276096
Credit: Sudharsan Rajendiran

A276096(n) is the least number of empty convex pentagons (convex 5-holes) spanned by a set of `n`
points in the Euclidean plane in general position (no three points on a line). The entry states
the conjecture `a(n) = Theta(n^2)`, which we state as `Asymptotics.IsTheta` along `Filter.atTop`
between `a n` and `n^2` (as real numbers).

Conventions: points are elements of `ℝ × ℝ`; a point set is a `Finset`. General position means no
three distinct points of the set are collinear. A convex 5-hole of `P` is a 5-element subset `S`
of `P` in convex position (`ConvexIndependent`) whose convex hull contains no other point of `P`
(in general position, no other point can lie on an edge, so this is the same as having no point of
`P` in the interior of the pentagon). The number of 5-holes is counted with `Set.ncard`.
-/

namespace OMA.S_oeis_a276096

/-- No three distinct points of `P` are collinear. -/
def GenPos (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ S ⊆ P, S.card = 3 → ¬ Collinear ℝ (S : Set (ℝ × ℝ))

/-- `S` is a convex 5-hole of `P`. -/
def IsHole5 (P S : Finset (ℝ × ℝ)) : Prop :=
  S ⊆ P ∧ S.card = 5 ∧ ConvexIndependent ℝ (fun x : S => (x : ℝ × ℝ)) ∧
    ∀ x ∈ P, x ∉ S → x ∉ convexHull ℝ (S : Set (ℝ × ℝ))

/-- The number of convex 5-holes of `P`. -/
noncomputable def holes (P : Finset (ℝ × ℝ)) : ℕ :=
  Set.ncard {S : Finset (ℝ × ℝ) | IsHole5 P S}

/-- A276096(n): the least number of convex 5-holes of an `n`-point set in general position. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ GenPos P ∧ holes P = k}

theorem main :
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a276096
