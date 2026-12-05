import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic

/-!
# `S^3`-valued harmonic analysis

Source: https://mathoverflow.net/questions/179414
Credit: @yhay81

The question studies the space of homomorphisms from a locally compact abelian group `Γ` to
the group `S³` of unit quaternions. In a comment (nsrt) it is said: "If we choose real numbers
`b, c, d` satisfying `b² + c² + d² = 1` and form the quaternion `q = bi + cj + dk`, then
`q² = -1`, and `φ(x + iy) = x + yq` is a homomorphism of `S¹` into `S³`."

Stated here: that remark. For real `b, c, d` with `b² + c² + d² = 1` and `q = bi + cj + dk`,
`q² = -1`, and the map `φ : ℂ → ℍ`, `φ(x + iy) = x + yq`, satisfies `φ(zw) = φ(z)φ(w)` and
`φ(1) = 1`, and it maps every complex number of absolute value `1` to a quaternion of norm `1`
(`Quaternion.normSq` is the squared norm). So `φ` restricts to a group homomorphism `S¹ → S³`.

Not stated here: the questions on the topology of the space of homomorphisms, on
connectedness, and on operator-algebra analogues, and the other comments' claims (for example
that these maps and their compositions with `S¹ → S¹` give all homomorphisms `S¹ → S³`).
-/

namespace OMA.S_mo_179414

/-- The quaternion `q = bi + cj + dk`. -/
def q (b c d : ℝ) : Quaternion ℝ := ⟨0, b, c, d⟩

/-- The map `φ(x + iy) = x + yq`. -/
noncomputable def φ (b c d : ℝ) (z : ℂ) : Quaternion ℝ :=
  (z.re : Quaternion ℝ) + z.im • q b c d

/-- `q² = -1`, and `φ` is multiplicative, unital and maps `S¹` into `S³`. -/
theorem main :
    ∀ b c d : ℝ, b ^ 2 + c ^ 2 + d ^ 2 = 1 →
      q b c d * q b c d = -1 ∧ (∀ z w : ℂ, φ b c d (z * w) = φ b c d z * φ b c d w) ∧
        φ b c d 1 = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → Quaternion.normSq (φ b c d z) = 1 := by
  sorry

end OMA.S_mo_179414
