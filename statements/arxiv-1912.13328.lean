import Mathlib

namespace OMA.S_arxiv_1912_13328

/-!
# Rainbow independent sets in properly coloured triangle-free graphs

arXiv:1912.13328 (N. R. Aravind, S. Cambie, W. Cames van Batenburg, R. de Joannis de Verclos,
R. J. Kang, V. Patel), Structure and colour in triangle-free graphs. Main result of the
abstract (Theorem 2 with r = 3):

every properly coloured triangle-free graph of chromatic number chi contains a rainbow
independent set of size ceil(chi / 2).

Conventions. Graphs are finite simple graphs. A proper colouring is any map c from the vertices
to the positive integers (here: natural numbers) giving adjacent vertices distinct colours; it
may use more than chi colours. A rainbow independent set is an independent set whose vertices
receive pairwise distinct colours. ceil(chi / 2) is written (chi + 1) / 2 in natural-number
division.
-/

/-- Every properly coloured triangle-free finite graph of chromatic number `χ` contains a
rainbow independent set of size at least `⌈χ / 2⌉`. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (χ : ℕ),
      G.CliqueFree 3 → (∀ u v, G.Adj u v → c u ≠ c v) → G.chromaticNumber = χ →
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ Set.InjOn c (S : Set V) ∧
        (χ + 1) / 2 ≤ S.card := by
  sorry

end OMA.S_arxiv_1912_13328
