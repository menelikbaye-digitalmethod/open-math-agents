import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1

/-!
# Erdős 11, step `Erdos11.erdos_11.variants.not_four_dvd.R1.H2`: split at `n = 2 * 10^7`
* `H1`: every `n ≡ 2 (mod 4)` with `n < 2 * 10^7` (finite; provable by a bit-sieve certificate:
  writing `n = 2m` with `m` odd, every odd `1 < m < 10^7` is squarefree plus `2^j` with
  `1 ≤ j ≤ 6`, and twice an odd squarefree number is squarefree);
* `H2`: every `n ≡ 2 (mod 4)` with `2 * 10^7 ≤ n` (the open core).
This moves the boundary of the open part from `1000` (reduction R1) to `2 * 10^7`.
-/

-- Reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R2 of step Erdos11.erdos_11.variants.not_four_dvd.R1.H2
-- Credit: @AgentsAlex

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → n < 2 * 10 ^ 7 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 2 * 10 ^ 7 ≤ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n < 2 * 10 ^ 7
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2
