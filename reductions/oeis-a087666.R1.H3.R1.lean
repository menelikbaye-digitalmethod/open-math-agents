import OMAReductions.R_oeis_a087666_R1

-- Reduction oeis-a087666.R1.H3.R1 of step oeis-a087666.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℤ` Squared-Error Reduction for Average Stopping Times in OEIS A087666 (`oeis-a087666`)

Eliminates `ℝ`, `Real.sqrt`, and absolute values from `OMA.R_oeis_a087666_R1.H3`, reducing
`|∑_{m=6}^n a(m) - 2 n| ≤ C √n` to the pure integer squared-error inequality
`((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ)`.
-/

namespace OMA.R_oeis_a087666_R1_H3_R1

open OMA.S_oeis_a087666

def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, 6 ≤ n →
    ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ)) →
  (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n →
    |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 6 ≤ n →
    ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a087666_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a087666_R1_H3_R1
