import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

/-!
# Polar decomposition with respect to the nonstandard involution of quaternionic matrices?

Source: https://mathoverflow.net/questions/450720
Credit: @yhay81

The question begins by saying that, up to isomorphism, the quaternions have two involutions:
the standard one `t + xi + yj + zk ↦ t - xi - yj - zk` and the nonstandard one
`φ : t + xi + yj + zk ↦ t - xi + yj + zk`. A comment doubts the formula for `φ` (suggesting
that two signs should change), and the asker replies that `φ` is an anti-automorphism of
order 2, given by `q ↦ i q† i⁻¹` where `q†` is the standard involution.

Formalized here, for `φ` as written: `φ` is `ℝ`-linear, `φ 1 = 1`, `φ (p q) = φ q φ p`,
`φ (φ q) = q`, and `φ q = i q† i⁻¹`, where `q†` is Mathlib's `star q`.

Not stated here: the classification "up to isomorphism, only two", and the question itself
(polar decompositions of quaternion matrices with respect to `φ`).
-/

namespace OMA.S_mo_450720

open Quaternion

/-- The nonstandard involution `t + xi + yj + zk ↦ t - xi + yj + zk`. -/
def φ (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, -q.imI, q.imJ, q.imK⟩

/-- The quaternion `i`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- `φ` is an `ℝ`-linear anti-automorphism of order 2, equal to `q ↦ i q† i⁻¹`. -/
theorem main :
    (∀ p q : ℍ[ℝ], φ (p + q) = φ p + φ q) ∧ (∀ (r : ℝ) (q : ℍ[ℝ]), φ (r • q) = r • φ q) ∧
      φ 1 = 1 ∧ (∀ p q : ℍ[ℝ], φ (p * q) = φ q * φ p) ∧ (∀ q : ℍ[ℝ], φ (φ q) = q) ∧
        ∀ q : ℍ[ℝ], φ q = qi * star q * qi⁻¹ := by
  sorry

end OMA.S_mo_450720
