import OMAReductions.R_OeisA945_every_prime_occurs_R1

-- Reduction OeisA945.every_prime_occurs.R1.H2.R1 of step OeisA945.every_prime_occurs.R1.H2
-- Credit: @Oceanswave

/-!
# Euclid-Mullin Prefix Discharge and Mod-6 `minFac` Unfolding (`OeisA945`)

The first seven terms of the Euclid–Mullin sequence are `2, 3, 7, 43, 13, 53, 5`, which already
cover the primes `13`, `43`, and `53` in `OMA.R_OeisA945_every_prime_occurs_R1.H2`. Discharging
those three primes, adding `11 ≤ p` and `p % 6 = 1 ∨ p % 6 = 5`, raising the index floor to
`7 ≤ m` (`n = m + 1 ≥ 8`), and unfolding `OeisA945.a (m + 1)` to `Nat.minFac (OeisA945.b m + 1)`
yields an exact reduction on the remaining primes.
-/

namespace OMA.R_OeisA945_every_prime_occurs_R1_H2_R1

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 11 ≤ p → (p % 6 = 1 ∨ p % 6 = 5) →
    p ≠ 13 → p ≠ 43 → p ≠ 53 →
    ∃ m : ℕ, 7 ≤ m ∧ Nat.minFac (OeisA945.b m + 1) = p) →
  (∀ p : ℕ, p.Prime → 7 < p → ∃ n ≥ 1, OeisA945.a n = p)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → (p % 6 = 1 ∨ p % 6 = 5) →
    p ≠ 13 → p ≠ 43 → p ≠ 53 →
    ∃ m : ℕ, 7 ≤ m ∧ Nat.minFac (OeisA945.b m + 1) = p

theorem main : H1 → H2 → OMA.R_OeisA945_every_prime_occurs_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA945_every_prime_occurs_R1_H2_R1
