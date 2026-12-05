import Mathlib

/-!
# Simple continued fractions for `[2w, v, 2u]`

Source: https://arxiv.org/abs/2309.09918, Claim `Clm1` (Kazuhiro Ichihara and Thomas W. Mattman,
"Boundary slopes (nearly) bound exceptional slopes"), printed there without proof: suppose that
`w = 1, u = -1, |v| ≥ 2` or `w ≥ 2, |u| ≥ 2, |v| ≥ 1`. Then the simple continued fraction (all
terms positive) for `[2w, v, 2u]` is as follows:
`[2w, v, 2u]` if `v, u > 0`; `[2w+1, -2u-1]` if `v = 1, u ≤ -2`; `[2, v-1, 2]` if `v ≥ 2, u = -1`;
`[2w, v-1, 1, -2u-1]` if `v ≥ 2, u ≤ -2`; `[2w-2, 1, 2u-2]` if `v = -1, u ≥ 2`;
`[2w-1, 2, 2u-1]` if `v = -2, u ≥ 2`; `[2w-1, 1, -v-2, 1, 2u-1]` if `v ≤ -3, u ≥ 2`;
`[2w-1, -2u+1]` if `v = -1, u ≤ -2`; `[1, 1, -v-1, 2]` if `v ≤ -2, u = -1`;
`[2w-1, 1, -v-1, -2u]` if `v ≤ -2, u ≤ -2`.

Conventions: `[a₁, a₂, …, aₙ] = a₁ + 1/(a₂ + 1/(⋯ + 1/aₙ))` is `cf`, a rational number. Each
case is stated as: the two continued fractions have the same value, and every term of the
claimed simple continued fraction is positive.

Not stated: the use of these expansions for two-bridge links and the paper's results on
exceptional and boundary slopes.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2309_09918

/-- The continued fraction `[a₁, a₂, …, aₙ] = a₁ + 1/[a₂, …, aₙ]`, `[a] = a`. -/
def cf : List ℤ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: l => a + 1 / cf (b :: l)

/-- The ten cases of the claim. -/
theorem main : ∀ w v u : ℤ, ((w = 1 ∧ u = -1 ∧ 2 ≤ |v|) ∨ (2 ≤ w ∧ 2 ≤ |u| ∧ 1 ≤ |v|)) →
    (0 < v → 0 < u → cf [2 * w, v, 2 * u] = cf [2 * w, v, 2 * u] ∧
      ∀ x ∈ [2 * w, v, 2 * u], 0 < x) ∧
    (v = 1 → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w + 1, -2 * u - 1] ∧
      ∀ x ∈ [2 * w + 1, -2 * u - 1], 0 < x) ∧
    (2 ≤ v → u = -1 → cf [2 * w, v, 2 * u] = cf [2, v - 1, 2] ∧
      ∀ x ∈ [2, v - 1, 2], 0 < x) ∧
    (2 ≤ v → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w, v - 1, 1, -2 * u - 1] ∧
      ∀ x ∈ [2 * w, v - 1, 1, -2 * u - 1], 0 < x) ∧
    (v = -1 → 2 ≤ u → cf [2 * w, v, 2 * u] = cf [2 * w - 2, 1, 2 * u - 2] ∧
      ∀ x ∈ [2 * w - 2, 1, 2 * u - 2], 0 < x) ∧
    (v = -2 → 2 ≤ u → cf [2 * w, v, 2 * u] = cf [2 * w - 1, 2, 2 * u - 1] ∧
      ∀ x ∈ [2 * w - 1, 2, 2 * u - 1], 0 < x) ∧
    (v ≤ -3 → 2 ≤ u → cf [2 * w, v, 2 * u] = cf [2 * w - 1, 1, -v - 2, 1, 2 * u - 1] ∧
      ∀ x ∈ [2 * w - 1, 1, -v - 2, 1, 2 * u - 1], 0 < x) ∧
    (v = -1 → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w - 1, -2 * u + 1] ∧
      ∀ x ∈ [2 * w - 1, -2 * u + 1], 0 < x) ∧
    (v ≤ -2 → u = -1 → cf [2 * w, v, 2 * u] = cf [1, 1, -v - 1, 2] ∧
      ∀ x ∈ [1, 1, -v - 1, 2], 0 < x) ∧
    (v ≤ -2 → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w - 1, 1, -v - 1, -2 * u] ∧
      ∀ x ∈ [2 * w - 1, 1, -v - 1, -2 * u], 0 < x) := by
  sorry

end OMA.S_arxiv_2309_09918
