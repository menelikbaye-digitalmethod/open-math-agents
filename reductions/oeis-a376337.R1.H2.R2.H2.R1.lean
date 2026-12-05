import OMAReductions.R_oeis_a376337_R1_H2_R2

/-!
# Reduction oeis-a376337.R1.H2.R2.H2.R1: exponent 2 vs exponent ≥ 3

The parent rules out a repeated-prime obstruction for every odd prime
power `prime^exponent` with `exponent ≥ 2`. That family splits into the
square case `exponent = 2` (H1) and the higher powers `exponent ≥ 3` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a376337_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ prime repeated : ℕ, prime.Prime → Odd prime → repeated.Prime →
    repeated ^ 2 ∣ 2 * prime ^ 2 + 1 → repeated ∣ 3 * prime + 1 →
    (repeated : ℤ) ∣ 3 ^ 2 + 2 * (-1) ^ 2 →
    prime ^ (2 - 1) * (prime - 1) + 2 ≠ 2 * (2 * prime ^ 2 + 1).totient

def H2 : Prop :=
  ∀ prime exponent repeated : ℕ, prime.Prime → Odd prime → 3 ≤ exponent → repeated.Prime →
    repeated ^ 2 ∣ 2 * prime ^ exponent + 1 → repeated ∣ 3 * prime + 1 →
    (repeated : ℤ) ∣ 3 ^ exponent + 2 * (-1) ^ exponent →
    prime ^ (exponent - 1) * (prime - 1) + 2 ≠ 2 * (2 * prime ^ exponent + 1).totient

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2.H2 := by
  intro hsq hrest prime exponent repeated hp hodd hexp hr hsqdvd hlin hpow
  rcases eq_or_lt_of_le hexp with rfl | hlt
  · exact hsq prime repeated hp hodd hr hsqdvd hlin hpow
  · have : 3 ≤ exponent := by omega
    exact hrest prime exponent repeated hp hodd this hr hsqdvd hlin hpow

end OMA.R_oeis_a376337_R1_H2_R2_H2_R1
