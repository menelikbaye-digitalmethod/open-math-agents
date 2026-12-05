import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4
-- Credit: @Anthial
-- Apache-2.0

/-! After the elementary mod 16, mod 5 and mod 13 filters, the remaining
signature (4,4,p) with p an odd prime is the Darmon–Merel modular theorem
("Winding quotients and some variants of Fermat's Last Theorem", J. Reine
Angew. Math. 490 (1997), 81-100): A^4 + B^4 = C^p has no non-trivial
primitive solutions for p >= 3. We split this published theorem by the
residue class p mod 4 into two separate statements; each branch is a
different Frey-curve/level situation in the modular proof. Everything else
is proved here: an odd prime p satisfies p % 4 = 1 or p % 4 = 3, and each
case is discharged by the corresponding hypothesis. The three residue
conditions of the step are not needed for these stronger hypotheses. -/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → p % 4 = 1 → A^4 + B^4 ≠ C^p

def H2 : Prop := ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → p % 4 = 3 → A^4 + B^4 ≠ C^p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 A B C p hA hB hC hp hprime hcop hC16 hmod5 hmod13 heq
  have hpne2 : p ≠ 2 := by omega
  have hpmod2 : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hpne2
  have hpmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hpmod4 with hp1 | hp3
  · exact h1 A B C p hA hB hC hp hprime hcop hp1 heq
  · exact h2 A B C p hA hB hC hp hprime hcop hp3 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1
