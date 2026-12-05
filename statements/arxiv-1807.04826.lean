import Mathlib

/-!
# Covering number of r-segment hypergraphs

Source: https://arxiv.org/abs/1807.04826
Credit: @max-otc

Conjecture: for r ≥ 3, every r-segment hypergraph H satisfies τ(H) ≤ (r - 1) ν(H),
where τ is the covering (transversal) number and ν is the matching number.
Conventions: an edge is a set of r consecutive lattice points on a line, i.e.
{p + i d : 0 ≤ i < r} with d a primitive integer vector (gcd of coordinates is 1).
A hypergraph is any finite family of such edges; the vertex set is the union of the edges.
Not stated here: the paper's results for ν(H) = 1, r ≤ 5, and the fractional versions.
-/

namespace OMA.S_arxiv_1807_04826

/-- `e` is a set of `r` consecutive integer points on a line. -/
def IsSeg (r : ℕ) (e : Finset (ℤ × ℤ)) : Prop :=
  ∃ p d : ℤ × ℤ, Int.gcd d.1 d.2 = 1 ∧
    e = (Finset.range r).image (fun i : ℕ => p + (i : ℤ) • d)

/-- Covering number: the least size of a vertex set meeting every edge. -/
noncomputable def tau (E : Finset (Finset (ℤ × ℤ))) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset (ℤ × ℤ), T.card = k ∧ ∀ e ∈ E, ∃ v ∈ T, v ∈ e}

/-- Matching number: the largest size of a family of pairwise disjoint edges. -/
noncomputable def nu (E : Finset (Finset (ℤ × ℤ))) : ℕ :=
  sSup {k : ℕ | ∃ M ⊆ E, M.card = k ∧ Set.PairwiseDisjoint (M : Set (Finset (ℤ × ℤ))) id}

theorem main : ∀ r : ℕ, 3 ≤ r → ∀ E : Finset (Finset (ℤ × ℤ)),
    (∀ e ∈ E, IsSeg r e) → tau E ≤ (r - 1) * nu E := by
  sorry

end OMA.S_arxiv_1807_04826
