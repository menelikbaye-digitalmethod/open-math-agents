import Mathlib

/-!
# Partitions of unity with arbitrary Lip-constants

Source: https://mathoverflow.net/questions/347833
Credit: @yhay81

The question asks whether a Lipschitz partition of unity subordinate to an open cover of a
compact metric space, with largest Lipschitz constant `L`, can always be replaced by one
subordinate to the same cover with Lipschitz constant `L / c`, for any given `c > 0`. The
answer says no: on `X = [-1, 1]` with the cover `U₁ = [-1, ε)`, `U₂ = (-ε, 1]`, every
subordinate partition of unity `φ₁ + φ₂ = 1` has `φ₁(-ε) = 1` and `φ₁(ε) = 0`, which forces
the Lipschitz constant of `φ₁` to be at least `1/(2ε)`.

That claim is stated here, with "subordinate" in its weakest form: `φᵢ` vanishes at the points
of `[-1, 1]` outside `Uᵢ`. For `0 < ε < 1`, if `φ₁ + φ₂ = 1` on `[-1, 1]` and `φ₁` is
`K`-Lipschitz on `[-1, 1]`, then `K ≥ 1/(2ε)`. Since `ε` can be small and some partition of
unity subordinate to this cover exists, the Lipschitz constant cannot be divided by an
arbitrary `c`.

Not stated here: the answer's remark that splitting `φ₁` into `N` copies of `φ₁ / N` lowers
the constant when several functions may share one member of the cover.
-/

namespace OMA.S_mo_347833

theorem main :
    ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (φ₁ φ₂ : ℝ → ℝ) (K : NNReal),
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, φ₁ x + φ₂ x = 1) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ε ≤ x → φ₁ x = 0) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, x ≤ -ε → φ₂ x = 0) →
      LipschitzOnWith K φ₁ (Set.Icc (-1 : ℝ) 1) →
      1 / (2 * ε) ≤ (K : ℝ) := by
  sorry

end OMA.S_mo_347833
