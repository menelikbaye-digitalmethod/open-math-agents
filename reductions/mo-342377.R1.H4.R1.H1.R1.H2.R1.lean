import OMAReductions.R_mo_342377_R1_H4_R1_H1_R1

/-!
# Reduction mo-342377.R1.H4.R1.H1.R1.H2.R1: length 7 vs odd lengths ≥ 9

The parent asks that `z² = 4 (k)_l + 9` has only finitely many solutions
for every odd length `l ≥ 7`. That family splits into the seed length
`l = 7` (H1) and the remaining odd lengths `l ≥ 9` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 7 + 9}

def H2 : Prop :=
  ∀ l : ℕ, 9 ≤ l → Odd l →
    Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9}

theorem main : H1 → H2 → OMA.R_mo_342377_R1_H4_R1_H1_R1.H2 := by
  intro h7 hrest l hl hodd
  rcases eq_or_lt_of_le hl with h | h
  · subst l
    exact h7
  · have h9 : 9 ≤ l := by
      have : l % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    exact hrest l h9 hodd

end OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1
