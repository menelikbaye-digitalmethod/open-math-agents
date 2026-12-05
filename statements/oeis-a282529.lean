import Mathlib

/-!
# OEIS A282529: Irrationality, transcendence, and decimal normality of a factorial product

Source: https://oeis.org/A282529

Take the product of 1-1/n! over n≥2. The conjecture asks whether
the value is irrational, transcendental, and normal. Normality is
stated in base ten, the expansion in this entry. Leading zeros in
a block are represented by its width and its integer value.
-/

namespace OMA.S_oeis_a282529

noncomputable def value : ℝ :=
  tprod (fun n : ℕ => 1 - (1 : ℝ) / ((n + 2).factorial : ℝ))

noncomputable def block (x : ℝ) (start width : ℕ) : ℕ :=
  ⌊(10 : ℝ) ^ (start + width) * x⌋₊ % 10 ^ width

noncomputable def occurrences (x : ℝ) (width digits N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun j => block x j width = digits).card

def DecimalNormal (x : ℝ) : Prop :=
  ∀ width digits : ℕ, 0 < width → digits < 10 ^ width →
    Filter.Tendsto (fun N : ℕ => (occurrences x width digits N : ℝ) / N)
      Filter.atTop (nhds (1 / (10 : ℝ) ^ width))

theorem main : Irrational value ∧ Transcendental ℚ value ∧ DecimalNormal value := by
  sorry

end OMA.S_oeis_a282529
