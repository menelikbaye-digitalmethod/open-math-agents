import Mathlib

/-!
# Alon–Tarsi number of balanced complete multipartite graphs

Source: https://mathoverflow.net/questions/468040
Credit: @lightsmite

vidyarthi (MathOverflow question 468040, March 2024): let `G` be the complete multipartite graph with
`k ≥ 2` parts, each of the same even size `n`. For `k = 2` it is well known that the Alon–Tarsi
number of `G` equals `n/2 + 1`, which is the lower bound coming from the average degree
`|E(G)|/|V(G)|`; for complete bipartite graphs this bound is always achieved. The question is
whether the same holds for complete multipartite graphs, i.e. whether `AT(G) = (k-1)n/2 + 1`
(here `|E(G)|/|V(G)| = (k-1)n/2`). We state the affirmative answer.

Formalization notes.
* The graph polynomial of a graph `G` on a linearly ordered finite vertex set is
  `P_G = ∏_{v < w, v ~ w} (x_v - x_w)` over `ℤ`. The Alon–Tarsi number `AT(G)` is the least `m`
  such that `P_G` has a monomial with nonzero coefficient in which every exponent is `< m`
  (i.e. one plus the least possible maximum exponent). This is the standard definition; the
  source's parenthetical description of it is garbled (all monomials of `P_G` have the same
  degree), and the value `n/2 + 1` it quotes for `K_{n,n}` agrees with the standard one.
  The support of `P_G` does not depend on the chosen order of the vertices.
* The vertices are `Fin k ×ₗ Fin n` (lexicographic order), part `i` being `{i} × Fin n`;
  two vertices are adjacent iff they lie in different parts.
* The parts are nonempty (`0 < n`) and `n` is even, as in the source.
* Validation: for `(k, n) = (2,2), (3,2), (4,2), (5,2), (2,4), (2,6)` the coefficient of
  `∏ x_v^((k-1)n/2)` in `P_G` is nonzero (computed by the coefficient formula of the
  Combinatorial Nullstellensatz, modulo a large prime), so `AT(G) = (k-1)n/2 + 1` there; the
  lower bound `AT(G) ≥ (k-1)n/2 + 1` holds because `P_G` is homogeneous of degree
  `|E(G)| = |V(G)| (k-1)n/2`.
-/

namespace OMA.S_mo_468040

open MvPolynomial

open Classical in
/-- The graph polynomial `∏_{v < w, v ~ w} (x_v - x_w)`. -/
noncomputable def graphPolynomial {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    MvPolynomial V ℤ :=
  ∏ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2),
    (X p.1 - X p.2)

/-- The Alon–Tarsi number: the least `m` such that the graph polynomial has a monomial with
nonzero coefficient all of whose exponents are `< m`. -/
noncomputable def alonTarsi {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ d ∈ (graphPolynomial G).support, ∀ v, d v < m}

/-- The complete `k`-partite graph with all parts of size `n`: vertices `(i, j)`, adjacent iff
their parts `i` differ. -/
def completeMultipartite (k n : ℕ) : SimpleGraph (Fin k ×ₗ Fin n) :=
  SimpleGraph.fromRel fun v w => (ofLex v).1 ≠ (ofLex w).1

theorem main :
    ∀ k n : ℕ, 2 ≤ k → 0 < n → Even n →
      alonTarsi (completeMultipartite k n) = (k - 1) * n / 2 + 1 := by
  sorry

end OMA.S_mo_468040
