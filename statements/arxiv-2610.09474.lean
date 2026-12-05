import Mathlib

/-!
# Monomial Cayley graphs of a transcendental direction parameter

Source: https://arxiv.org/abs/2610.09474 (Coloring Monomial Cayley Graphs: The One-Parameter
Case), Definition 1.1 and Theorem 3.1.

For a complex number α of modulus one, the monomial Cayley graph Γα = MonCay(α) is the Cayley
graph of the additive group of the ring ℤ[α] with respect to the signed monomials ±αⁿ (n ≥ 0):
its vertices are the elements of ℤ[α], and u, v are adjacent when v − u = ±αⁿ for some n ≥ 0.
The abstract states that transcendental parameters give bipartite graphs; Theorem 3.1 states
precisely: if α is transcendental with |α| = 1, then χ(Γα) = χc(Γα) = 2.

Here ℤ[α] is the subring `Algebra.adjoin ℤ {α}` of ℂ, transcendence is over ℤ (no nonzero
integer polynomial vanishes at α, as in the paper's proof), and the circular chromatic number
is defined in the standard way (Zhu): χc(G) is the infimum of p/q over all pairs of positive
integers p, q for which G has a (p, q)-coloring, that is, a map c : V → ℤ/pℤ such that the
residue of c u − c v in {0, …, p − 1} lies between q and p − q for every edge uv.
-/

namespace OMA.S_arxiv_2610_09474

/-- The monomial Cayley graph Γα on ℤ[α]: u and v are adjacent when v − u = ±αⁿ, n ≥ 0. -/
def monCay (α : ℂ) : SimpleGraph (Algebra.adjoin ℤ ({α} : Set ℂ)) :=
  SimpleGraph.fromRel fun u v => ∃ n : ℕ, (v : ℂ) - u = α ^ n ∨ (v : ℂ) - u = -α ^ n

/-- `c` is a (p, q)-coloring of `G`: for every edge uv the residue of c u − c v in
{0, …, p − 1} lies between q and p − q. -/
def IsCircularColoring {V : Type*} (G : SimpleGraph V) (p q : ℕ) (c : V → ZMod p) : Prop :=
  ∀ u v, G.Adj u v → q ≤ (c u - c v).val ∧ (c u - c v).val ≤ p - q

/-- The circular chromatic number: the infimum of p/q over all (p, q)-colorings. -/
noncomputable def circularChromaticNumber {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ r = (p : ℝ) / q ∧ ∃ c : V → ZMod p,
    IsCircularColoring G p q c}

theorem main : ∀ α : ℂ, Transcendental ℤ α → ‖α‖ = 1 →
    (monCay α).chromaticNumber = 2 ∧ circularChromaticNumber (monCay α) = 2
 := by
  sorry

end OMA.S_arxiv_2610_09474
