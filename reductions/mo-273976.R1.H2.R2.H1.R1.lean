import OMAReductions.R_mo_273976_R1_H2_R2

/-!
# Reduction mo-273976.R1.H2.R2.H1.R1: even-prime vs odd-prime exponents
in the signed Mersenne-divisor obstruction

The parent excludes a signed divisor relation among prime factors of
`2^exp - 1` for every prime exponent. That family splits into the unique
even prime exponent `exp = 2` (H1) and the odd prime exponents `exp ≥ 3`
(H2).
-/

-- Credit: @josephabickel

namespace OMA.R_mo_273976_R1_H2_R2_H1_R1

/-- The signed divisor obstruction at the even prime exponent `exp = 2`. -/
def H1 : Prop :=
  ∀ exp divisor factor : ℕ, exp.Prime → exp = 2 → divisor.Prime → factor.Prime →
    divisor < factor → divisor ∣ 2 ^ exp - 1 → factor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    ¬ (divisor ∣ factor - 1 ∨ (factor ^ 2 ∣ 2 ^ exp - 1 ∧ divisor ∣ factor + 1))

/-- The signed divisor obstruction at every odd prime exponent `exp ≥ 3`. -/
def H2 : Prop :=
  ∀ exp divisor factor : ℕ, exp.Prime → 3 ≤ exp → divisor.Prime → factor.Prime →
    divisor < factor → divisor ∣ 2 ^ exp - 1 → factor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    ¬ (divisor ∣ factor - 1 ∨ (factor ^ 2 ∣ 2 ^ exp - 1 ∧ divisor ∣ factor + 1))

theorem main : H1 → H2 → OMA.R_mo_273976_R1_H2_R2.H1 := by
  intro h2 hge exp divisor factor hpe hpd hpf hlt hdvd hfvd hbound
  rcases le_or_gt exp 2 with hle | hgt
  · have : exp = 2 := by
      have := hpe.two_le
      omega
    exact h2 exp divisor factor hpe this hpd hpf hlt hdvd hfvd hbound
  · have : 3 ≤ exp := by omega
    exact hge exp divisor factor hpe this hpd hpf hlt hdvd hfvd hbound

end OMA.R_mo_273976_R1_H2_R2_H1_R1
