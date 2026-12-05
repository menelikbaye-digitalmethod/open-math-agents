import Mathlib

/-!
Mayank Pandey asks whether intervals of length `1 / |B|` contain uniformly
`o(log X)` elements of `B`, the fractions in `(0,1)` with prime denominator at most `X`.

Source: https://mathoverflow.net/questions/304687
Credit: @i-kacba
-/

namespace OMA.S_mo_304687

/-- For prime `p`, every numerator in `[1,p)` is automatically coprime to `p`. -/
noncomputable def fractions (X : ℝ) : Finset ℚ :=
  ((Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime).biUnion fun p =>
    (Finset.Ico 1 p).image fun (a : ℕ) => (a : ℚ) / (p : ℚ)

/-- The threshold in `X` is uniform over the locations of the intervals in `[0,1]`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      let B := fractions X
      let L := (B.card : ℝ)⁻¹
      ∀ t : ℝ, 0 ≤ t → t + L ≤ 1 →
        (((B.filter fun (q : ℚ) => t ≤ (q : ℝ) ∧ (q : ℝ) ≤ t + L).card : ℝ) ≤ ε * Real.log X) := by
  sorry

end OMA.S_mo_304687
