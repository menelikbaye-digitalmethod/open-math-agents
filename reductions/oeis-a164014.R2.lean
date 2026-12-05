import OMAStatements.S_oeis_a164014

-- Reduction oeis-a164014.R2 of A164014: Numbers k for which the Hurwitz equation (x1)^2 + (x2)^2 + ... + (xn)^2 = z * x1 * x2 * ... * xk has solutions only for z = k.
-- Credit: @zangetsu787
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Why this split: a fixed tuple of non-one entries v_1..v_m padded with k-m ones has
-- sum k-m+sum v_i^2 and product prod v_i, so it witnesses z != k exactly on one residue
-- class of k modulo prod v_i.  Earlier analysis killed every class except the multiples
-- of 12 (with k-1 prime).  Factoring the conjecture through the residue k mod 12 isolates
-- that remaining hard case (H1) from the classes already covered by small tuples (H2).
-- This is a different split from R1 (which splits by 2-adic classes modulo 16/64 and 9).

namespace OMA.R_oeis_a164014_R2

open OMA.S_oeis_a164014

/-- Terms divisible by 12: the residue class left open by the small-tuple covering argument. -/
def H1 : Prop :=
  {k : ℕ | IsTerm k ∧ k % 12 = 0}.Finite

/-- Terms not divisible by 12: the classes killed by small fixed tuples. -/
def H2 : Prop :=
  {k : ℕ | IsTerm k ∧ k % 12 ≠ 0}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164014.main := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  intro k hk
  by_cases h : k % 12 = 0
  · exact Or.inl ⟨hk, h⟩
  · exact Or.inr ⟨hk, h⟩

end OMA.R_oeis_a164014_R2
