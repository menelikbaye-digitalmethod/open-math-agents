import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1

-- Reduction Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1 of step Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Trailing-Digit-Five Step Reduction and Even-Product Discharge (`MultiplicativePersistence`)

Every integer `m = 3 ^ b * 5 ^ (c + 1) * 7 ^ d` is an odd multiple of `5`, hence ends in base-10
digit `5`. Discharging the single-digit case `(b, c, d) = (0, 0, 0)` (`m = 5`), peeling the units
digit `5` advances `digitProduct^[10] m` to `digitProduct^[9] (5 * digitProduct (m / 10))`, and
whenever `digitProduct (m / 10)` is even we have `10 ∣ 5 * digitProduct (m / 10)` so the next step
collapses to `0 < 10`. This reduces the step to odd `digitProduct (m / 10)` and `9` iterations.
-/

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1

open Arxiv.«2110.04263»

def H1 : Prop :=
  (∀ b c d : ℕ, (1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) →
    Odd (digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) →
    (digitProduct^[9]) (5 * digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) < 10) →
  (∀ b c d : ℕ, (digitProduct^[10]) (3^b * 5^(c+1) * 7^d) < 10)

def H2 : Prop :=
  ∀ b c d : ℕ, (1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) →
    Odd (digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) →
    (digitProduct^[9]) (5 * digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) < 10

theorem main : H1 → H2 → OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1
