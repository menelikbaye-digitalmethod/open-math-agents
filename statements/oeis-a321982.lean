import Mathlib

/-!
# A321982: e-positivity of the chromatic symmetric function of the n-ladder

Source: https://oeis.org/A321982
Credit: @max-otc

Claim: for every n ≥ 1, the chromatic symmetric function of the n-ladder (2n vertices) has all coefficients nonnegative when expanded in the elementary symmetric function basis e_λ.
Conventions: the chromatic symmetric function is modelled in 2n variables (enough, since the degree is 2n, so the e_λ for λ ⊢ 2n are linearly independent). The claim is that there exist rational coefficients c_λ ≥ 0 (λ a partition of 2n) with X_G = ∑ c_λ e_λ.
Not stated here: the Heinz-number ordering of the rows (irrelevant to the sign claim).
-/

namespace OMA.S_oeis_a321982

/-- Adjacency in the n-ladder on vertex set `Fin n × Fin 2`: rungs and rails. -/
def ladderAdj (n : ℕ) (a b : Fin n × Fin 2) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

open scoped Classical in
/-- Chromatic symmetric function of the n-ladder in 2n variables: sum over proper colorings
of the product of the variables of the colors. -/
noncomputable def chromSym (n : ℕ) : MvPolynomial (Fin (2 * n)) ℚ :=
  ∑ f ∈ (Finset.univ : Finset ((Fin n × Fin 2) → Fin (2 * n))).filter
      (fun f => ∀ u v, ladderAdj n u v → f u ≠ f v),
    ∏ v, MvPolynomial.X (f v)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ c : Nat.Partition (2 * n) → ℚ, (∀ p, 0 ≤ c p) ∧
    chromSym n = ∑ p : Nat.Partition (2 * n), MvPolynomial.C (c p) *
      (p.parts.map (fun i => MvPolynomial.esymm (Fin (2 * n)) ℚ i)).prod := by
  sorry

end OMA.S_oeis_a321982
