import Mathlib

/-!
# A321981: e-positivity of the chromatic symmetric function of the n-girder

Source: https://oeis.org/A321981

The entry records the open claim that every term is nonnegative: for every n ≥ 1, the
chromatic symmetric function of the n-girder, expanded in the elementary symmetric
basis, has only nonnegative coefficients (checked in the source through n = 10). The
Heinz-number ordering of the listed rows is only a display convention and is not part
of the sign claim.

The n-girder is read from the source diagram as the graph on vertices 1, …, n with an
edge between distinct vertices whose labels differ by 1 or by 2 (the square of the
path on n vertices). The chromatic symmetric function is modelled in n variables
(enough, since the degree is n, so the e_λ for λ ⊢ n are linearly independent). The
claim is that there exist rational coefficients c_λ ≥ 0 with X_G = ∑ c_λ e_λ. A paper
proof of a broader e-positivity theorem is not a substitute for a Lean statement of
this claim.
-/

namespace OMA.S_oeis_a321981

/-- Adjacency in the n-girder on vertex set `Fin n`: distinct vertices at distance
at most 2 along the path. -/
def girderAdj (n : ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ a.val - b.val ≤ 2 ∧ b.val - a.val ≤ 2

open scoped Classical in
/-- Chromatic symmetric function of the n-girder in n variables: the sum over proper
colorings of the product of the variables of the colors. -/
noncomputable def chromSym (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ f ∈ (Finset.univ : Finset (Fin n → Fin n)).filter
      (fun f => ∀ u v, girderAdj n u v → f u ≠ f v),
    ∏ v, MvPolynomial.X (f v)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ c : Nat.Partition n → ℚ, (∀ p, 0 ≤ c p) ∧
    chromSym n = ∑ p : Nat.Partition n, MvPolynomial.C (c p) *
      (p.parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod := by
  sorry

end OMA.S_oeis_a321981
