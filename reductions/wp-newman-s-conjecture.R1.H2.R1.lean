import OMAReductions.R_wp_newman_s_conjecture_R1

/-!
# Reduction wp-newman-s-conjecture.R1.H2.R1: even vs odd non-prime-power moduli

The parent asks that every residue class modulo an integer `M > 1` that is
not a prime power is attained by the partition function. That family
splits into the even moduli (H1) and the odd moduli (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_wp_newman_s_conjecture_R1_H2_R1

/-- Every residue modulo an even non-prime-power `M > 1`. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 < M → Even M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

/-- Every residue modulo an odd non-prime-power `M > 1`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 < M → Odd M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1.H2 := by
  intro heven hodd M hM hpow r hr
  rcases Nat.even_or_odd M with h | h
  · exact heven M hM h hpow r hr
  · exact hodd M hM h hpow r hr

end OMA.R_wp_newman_s_conjecture_R1_H2_R1
