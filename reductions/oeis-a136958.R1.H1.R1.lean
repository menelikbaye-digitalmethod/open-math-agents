import OMAReductions.R_oeis_a136958_R1

-- Reduction oeis-a136958.R1.H1.R1 of step oeis-a136958.R1.H1
-- Credit: @journeyseeker29-dotcom
--
-- Step H1: a term (k and k^2 use only the digits 0, 4, 7, 8) ending in 88 is 88 itself.
-- The last d digits of k^2 depend only on k mod 10^d, so the digit condition prunes residues.
-- A residue search shows that the residues mod 10^3 and mod 10^4 compatible with k = ...88 are
-- only 088 and 0088 (the next digit 4, 7 or 8 always puts a forbidden digit into k^2 mod 10^d);
-- from 10^5 on the tree branches (40088, 80088, ...), which is the open part.
--   H1: a term ending in 88 ends in 0088 (a finite residue computation);
--   H2: a term ending in 0088 is 88 (the remaining core).

namespace OMA.R_oeis_a136958_R1_H1_R1

/-- A term ending in 88 ends in 0088. -/
def H1 : Prop := ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k % 100 = 88 → k % 10000 = 88

/-- A term ending in 0088 is 88. -/
def H2 : Prop := ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k % 10000 = 88 → k = 88

theorem main : H1 → H2 → OMA.R_oeis_a136958_R1.H1 := by
  intro h1 h2 k hk h88
  exact h2 k hk (h1 k hk h88)

end OMA.R_oeis_a136958_R1_H1_R1
