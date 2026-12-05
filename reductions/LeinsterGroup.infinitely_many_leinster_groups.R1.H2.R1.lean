import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1

-- Reduction LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1 of step LeinsterGroup.infinitely_many_leinster_groups.R1.H2
-- Credit: @Oceanswave

/-!
# Odd-Prime-Exponent Unbounded Reduction of the Mersenne Prime Step (`LeinsterGroup`)

Eliminates `Set.Infinite` from `OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1.H2` and
restricts the exponent `p` to odd primes `p ≥ 3`: every exponent `p > 2` with `(2 ^ p - 1).Prime`
is necessarily an odd prime, so unbounded existence of odd primes `p` with `(2 ^ p - 1).Prime`
is equivalent to `{p : ℕ | (2 ^ p - 1).Prime}.Infinite`.
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ Odd p ∧ (2 ^ p - 1).Prime) →
  ({p : ℕ | (2 ^ p - 1).Prime}.Infinite)

def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ Odd p ∧ (2 ^ p - 1).Prime

theorem main : H1 → H2 → OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1
