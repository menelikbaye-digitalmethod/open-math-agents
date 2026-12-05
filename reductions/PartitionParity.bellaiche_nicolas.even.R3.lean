import FormalConjectures.Paper.PartitionParity

-- Reduction PartitionParity.bellaiche_nicolas.even.R3 of Parities of partition numbers — even
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Wang (arXiv:2611.10899, Theorem 1.1) proves that for every `ε > 0` both parity counts are
`≫ X ^ (3 / 4 - ε)`. Taking `ε = 1 / 8` gives H1: the even count dominates `X ^ (5 / 8)`.
Since `log log X = o(X ^ (1 / 8))`, the factor `√X * log log X` is `O(X ^ (5 / 8))`, which is H2.
Chaining H2 with H1 gives the Bellaïche–Nicolas Big-O statement.

H1 is the mathematical content (the Wang bound, inclusive count through `⌊X⌋₊`; the set and
Finset counts coincide). H2 is elementary asymptotics. The main theorem is pure assembly.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_R3

open Filter Asymptotics

/-- The number of `n ≤ X` with `p(n)` even dominates `X ^ (5 / 8)` (Wang, `ε = 1 / 8`). -/
def H1 : Prop :=
  (fun X : ℝ => X ^ (5 / 8 : ℝ)) =O[atTop]
    fun X : ℝ => ({n : ℕ | n ≤ X ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)

/-- The weight `√X * log log X` is `O(X ^ (5 / 8))`, since `log log X = o(X ^ (1 / 8))`. -/
def H2 : Prop :=
  (fun X : ℝ => Real.sqrt X * Real.log (Real.log X)) =O[atTop] fun X : ℝ => X ^ (5 / 8 : ℝ)

theorem main : H1 → H2 → type_of% @PartitionParity.bellaiche_nicolas.even := by
  intro h1 h2
  exact h2.trans h1

end OMA.R_PartitionParity_bellaiche_nicolas_even_R3
