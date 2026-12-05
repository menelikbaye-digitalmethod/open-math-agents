import Mathlib

/-!
# Real zeros of the circuit polynomials of Example 4.11

Source: https://arxiv.org/abs/1909.06707, Example 4.11 (i)-(iii) (Seidler and de Wolff, "Real Zeros of
SONC Polynomials")

The example lists the real zeros of three nonnegative circuit polynomials and of their homogenizations
`f̄`: (i) `1/2 + x₁⁴ + x₂⁴ - 2x₁x₂`, (ii) `1/3 + x₁⁶/6 + x₁²x₂⁴/2 - x₁²x₂²`, and (iii) the Motzkin
polynomial `1 + x₁⁴x₂² + x₁²x₂⁴ - 3x₁²x₂²`. The zeros of `f` are respectively `±(1/√2, 1/√2)`, `(±1, ±1)`,
`(±1, ±1)`; the homogenization has the zeros `[1 : 1/√2 : 1/√2]` and `[1 : -1/√2 : -1/√2]` in (i), and
additionally `[0 : 0 : 1]` in (ii), and `[0 : 1 : 0]`, `[0 : 0 : 1]` in (iii).

Modelling: the SONC / circuit-number theory of the paper is not formalized; only the explicit
zero-set computations are stated. Coordinates are `x 0, x 1, ...` (so `x₁ = x 0`, `x₂ = x 1` for `f`,
and `x₀, x₁, x₂ = x 0, x 1, x 2` for `f̄`). A projective point is encoded as its cone: a nonzero
`x : Fin 3 → ℝ` with `f̄ x = 0` is the same as a nonzero multiple of one of the listed points.
Part (iv) of the example is not stated here.
-/

namespace OMA.S_arxiv_1909_06707

/-- The nonzero multiples of the points of `P`, i.e. the cone over the projective points `P`. -/
def cone (P : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) := {x | ∃ t : ℝ, t ≠ 0 ∧ ∃ p ∈ P, x = t • p}

/-- Example 4.11 (i): `f`. -/
noncomputable def f1 (x : Fin 2 → ℝ) : ℝ := 1 / 2 + x 0 ^ 4 + x 1 ^ 4 - 2 * x 0 * x 1
/-- Example 4.11 (i): the homogenization `f̄`. -/
noncomputable def g1 (x : Fin 3 → ℝ) : ℝ := 1 / 2 * x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 - 2 * x 1 * x 2 * x 0 ^ 2
/-- Example 4.11 (ii): `f`. -/
noncomputable def f2 (x : Fin 2 → ℝ) : ℝ := 1 / 3 + 1 / 6 * x 0 ^ 6 + 1 / 2 * x 0 ^ 2 * x 1 ^ 4 - x 0 ^ 2 * x 1 ^ 2
/-- Example 4.11 (ii): the homogenization `f̄`. -/
noncomputable def g2 (x : Fin 3 → ℝ) : ℝ :=
  1 / 3 * x 0 ^ 6 + 1 / 6 * x 1 ^ 6 + 1 / 2 * x 1 ^ 2 * x 2 ^ 4 - x 1 ^ 2 * x 2 ^ 2 * x 0 ^ 2
/-- Example 4.11 (iii): the Motzkin polynomial. -/
noncomputable def f3 (x : Fin 2 → ℝ) : ℝ := 1 + x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * x 0 ^ 2 * x 1 ^ 2
/-- Example 4.11 (iii): its homogenization. -/
noncomputable def g3 (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 6 + x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4 - 3 * x 1 ^ 2 * x 2 ^ 2 * x 0 ^ 2

theorem main :
    ({x | f1 x = 0} = {![1 / √2, 1 / √2], ![-(1 / √2), -(1 / √2)]} ∧
      {x | x ≠ 0 ∧ g1 x = 0} =
        cone {![1, 1 / √2, 1 / √2], ![1, -(1 / √2), -(1 / √2)]}) ∧
    ({x | f2 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} ∧
      {x | x ≠ 0 ∧ g2 x = 0} =
        cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 0, 1]}) ∧
    ({x | f3 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} ∧
      {x | x ≠ 0 ∧ g3 x = 0} =
        cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 1, 0], ![0, 0, 1]}) := by
  sorry

end OMA.S_arxiv_1909_06707
