import Mathlib

/-!
# Geometric Proof that Fubini-Study Metric is Round

Source: https://mathoverflow.net/questions/41739
Credit: @zarnab222-dev

The source defines the Fubini-Study metric on CP^1 by d(x,y) = 2 arccos ⟨v,w⟩ for unit vectors v, w in C^2
representing x, y (the modulus |⟨v,w⟩| is meant, as the value must not depend on the representatives), takes
the round metric on S^2 to be the angle between two points, and states: under stereographic projection the
round metric corresponds to the Fubini-Study metric.
Here a unit vector v = (v₀, v₁) is sent to the point of S^2 ⊂ ℝ^3 obtained from v₁/v₀ ∈ ℂ ∪ {∞} by inverse
stereographic projection from the north pole, which in coordinates is
(2 Re(conj v₀ · v₁), 2 Im(conj v₀ · v₁), |v₁|^2 - |v₀|^2) (the north pole when v₀ = 0).
The angle between unit vectors p, q of ℝ^3 is arccos(p · q). The statement: for all unit vectors v, w of C^2,
the angle between their images equals 2 arccos |conj v₀ w₀ + conj v₁ w₁|.
-/

namespace OMA.S_mo_41739

/-- The Hermitian inner product on C^2, conjugate linear in the first argument. -/
def inner2 (v w : Fin 2 → ℂ) : ℂ := star (v 0) * w 0 + star (v 1) * w 1

/-- The Fubini-Study distance between the points of CP^1 represented by unit vectors v and w. -/
noncomputable def dFS (v w : Fin 2 → ℂ) : ℝ := 2 * Real.arccos ‖inner2 v w‖

/-- The point of S^2 corresponding to [v₀ : v₁] under the identification CP^1 ≅ ℂ ∪ {∞} ≅ S^2,
v₁/v₀ followed by inverse stereographic projection from the north pole (v assumed of norm 1). -/
noncomputable def toSphere (v : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (star (v 0) * v 1).re, 2 * (star (v 0) * v 1).im, Complex.normSq (v 1) - Complex.normSq (v 0)]

/-- The round metric on the unit sphere: the angle between two unit vectors. -/
noncomputable def roundDist (p q : Fin 3 → ℝ) : ℝ := Real.arccos (∑ i, p i * q i)

theorem main : ∀ v w : Fin 2 → ℂ,
    Complex.normSq (v 0) + Complex.normSq (v 1) = 1 →
    Complex.normSq (w 0) + Complex.normSq (w 1) = 1 →
    roundDist (toSphere v) (toSphere w) = dFS v w := by
  sorry

end OMA.S_mo_41739
