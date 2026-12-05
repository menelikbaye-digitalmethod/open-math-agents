import OMAReductions.R_OeisA218656_conjecture_3_R1

-- Reduction OeisA218656.conjecture_3.R1.H2.R1 of step
-- OeisA218656.conjecture_3.R1.H2
-- Credit: @PetrouilFan

/-!
# Quartic-threshold splits via prime eighth-power sums

The step asks that every large odd total admits a primitive split whose least
prime factor exceeds the quartic threshold `(2n+1)^4`. The parent reduction
already proves the bridge `prime_iff_threshold`: primality of `x^8+y^8` (with
`y = 2n+1-x`) is equivalent to exactly that threshold condition.

`H1` is the separable open core: a primitive split with prime eighth-power sum.
`H2` packages the upstream-proved iff bridge. The glue applies the core and
transports its prime witness across the bridge with `.mp`.
-/

namespace OMA.R_OeisA218656_conjecture_3_R1_H2_R1

open Classical

/-- Open core: a large odd total admits a primitive split whose eighth-power sum is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 64 < n →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧
      Nat.Prime (x^8+(2*n+1-x)^8)

/-- Upstream-proved bridge: primality is equivalent to exceeding the quartic threshold. -/
def H2 : Prop :=
  ∀ n x : ℕ, 1 ≤ x → x ≤ n →
    (Nat.Prime (x^8+(2*n+1-x)^8) ↔
      (2*n+1)^4 < Nat.minFac (x^8+(2*n+1-x)^8))

/-- The bridge hypothesis is already proved by the parent reduction. -/
theorem bridge_from_parent : H2 := by
  intro n x hx hxn
  exact OMA.R_OeisA218656_conjecture_3_R1.prime_iff_threshold n x hx hxn

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_3_R1.H2 := by
  intro hcore hbridge n hn
  obtain ⟨x, hx, hxn, hcop, hprime⟩ := hcore n hn
  exact ⟨x, hx, hxn, hcop, (hbridge n x hx hxn).mp hprime⟩

end OMA.R_OeisA218656_conjecture_3_R1_H2_R1
