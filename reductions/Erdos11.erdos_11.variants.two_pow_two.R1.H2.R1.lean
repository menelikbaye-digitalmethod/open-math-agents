import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1

-- Reduction Erdos11.erdos_11.variants.two_pow_two.R1.H2.R1 of step Erdos11.erdos_11.variants.two_pow_two.R1.H2
-- Credit: @luciuscarr

/-!
# Erdős 11, the class `n ≡ 5 (mod 8)`: split at `n = 10^7`

* `H1`: every `n ≡ 5 (mod 8)` with `n < 10^7` (finite; provable by the bit-sieve certificate
  for odd `n < 10^7`, Odlyzko's range);
* `H2`: every `n ≡ 5 (mod 8)` with `10^7 ≤ n` (the open core).

This moves the boundary of the open part of the step to `10^7`.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 5 → n < 10 ^ 7 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 5 → 10 ^ 7 ≤ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n < 10 ^ 7
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1
