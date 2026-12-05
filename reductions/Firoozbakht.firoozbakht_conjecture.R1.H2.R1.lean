import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1

-- Reduction Firoozbakht.firoozbakht_conjecture.R1.H2.R1 of step Firoozbakht.firoozbakht_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Power-Inequality Reduction of Firoozbakht's Conjecture (`Firoozbakht`)

Eliminates `ℝ`, `Real.rpow`, division, and generic `Prime` from
`OMA.R_Firoozbakht_firoozbakht_conjecture_R1.H2`, reducing the open tail `50 ≤ n` equivalently
to the pure natural-number power inequality
`((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 50 ≤ n → ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)) →
  (∀ n : ℕ, 50 ≤ n → Firoozbakht.firoozbakhtSeq (n + 1) < Firoozbakht.firoozbakhtSeq n)

def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n → ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1
