import OMAStatements.S_oeis_a330288

/-!
# Parity reduction for the merging process in OEIS A330288

Source: https://oeis.org/A330288

The sum of the list is invariant under a merge. Each nonterminal merge strictly
shortens the list, so after n steps the list has only one parity. Consequently,
an odd initial sum forces every final element, including the maximum, to be odd.
For the initial list 1,...,n this settles n congruent to 1 or 2 modulo 4.

H1 records that proved half of the conjecture; its complete proof accompanies
this reduction. H2 retains the two residue classes with even initial sum and
excludes the exceptional input 4. No claim is made that H2 has been proved.
-/

namespace OMA.R_oeis_a330288_R1

open OMA.S_oeis_a330288

/-- Odd initial triangular sum forces an odd final maximum. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n % 4 = 1 ∨ n % 4 = 2) → a n % 2 = 1

/-- The remaining two residue classes, apart from the known exception. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 4 → (n % 4 = 0 ∨ n % 4 = 3) → a n % 2 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330288.main := by
  intro h1 h2 n hn
  by_cases h4 : n = 4
  · subst n
    decide
  · have hm := Nat.mod_lt n (by decide : 0 < 4)
    have hp : a n % 2 = 1 := by
      by_cases h : n % 4 = 1 ∨ n % 4 = 2
      · exact h1 n hn h
      · exact h2 n hn h4 (by omega)
    constructor
    · intro he
      omega
    · intro he
      exact False.elim (h4 he)

end OMA.R_oeis_a330288_R1
