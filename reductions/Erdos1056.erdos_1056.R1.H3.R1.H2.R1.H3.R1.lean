import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1

/-!
Reduction of the step `Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H3` (`k ≥ 15`) into
`H1` (the case `k = 15`) and `H2` (the remaining range `k ≥ 16`).

The case `k = 15` has an explicit finite witness at `p = 34614961` (OEIS A060427,
`a(15)`); the range `k ≥ 16` remains open.
-/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1

open Erdos1056

/-- The case `k = 15`, witnessed at `p = 34614961`. -/
def H1 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (b : Fin (15 + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

/-- The remaining open range `k ≥ 16`. -/
def H2 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

theorem main : H1 → H2 → OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 16 with h | h
  · obtain rfl : k = 15 := by omega
    exact h1
  · exact h2 k h

end OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1
