import OMAReductions.R_oeis_a376338_R1_H2_R4

/-!
For odd exponents the parent only requires the base three.  For even
exponents the prime is either three or seven modulo eight.  The first
branch has an elementary obstruction using elements of order three and
four in residue-class unit groups.  The second branch remains open.
-/
namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1

open OMA.S_oeis_a376338

def H1 : Prop :=
  (∀ a : ℕ, 3 ≤ a → Odd a → ¬ IsTerm (3^a)) ∧
  (∀ p a : ℕ, p.Prime → p%8=3 → 3 ≤ a → Even a → ¬ IsTerm (p^a))

def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p%8=7 → 3 ≤ a → Even a → ¬ IsTerm (p^a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4.H1 := by
  intro small rest p a hp hp4 ha hcase ht
  by_cases even : Even a
  · rcases (show p%8=3 ∨ p%8=7 by omega) with H | H
    · exact small.2 p a hp H ha even ht
    · exact rest p a hp H ha even ht
  · have h3 := hcase.resolve_left even
    subst p
    exact small.1 a ha (Nat.not_even_iff_odd.mp even) ht

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1
