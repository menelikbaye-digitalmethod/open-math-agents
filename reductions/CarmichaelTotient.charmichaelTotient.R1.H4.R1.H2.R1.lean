import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1

-- Reduction CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R1 of step CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2
-- Credit: @Oceanswave

/-!
# Combined-Modulus Parameterization of Carmichael's High-Three Branch (`CarmichaelTotient`)

Combines the five pairwise coprime forced divisors (`108 = 2^2 * 3^3`, `49 = 7^2`, `1849 = 43^2`,
`361 = 19^2`, `16129 = 127^2`) in `OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1.H2` into
their exact product `56973301988652` and unfolds `CarmichaelTotientFor`, replacing five separate
divisibility hypotheses by the single positive multiple `n = 56973301988652 * k`.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    ∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient) →
  (∀ n : ℕ, 0 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n →
    361 ∣ n → 16129 ∣ n → CarmichaelTotientFor n)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1
