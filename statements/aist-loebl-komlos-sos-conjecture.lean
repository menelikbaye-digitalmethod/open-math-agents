import Mathlib

/-!
# Loebl-Komlos-Sos conjecture

Source: https://arxiv.org/abs/1211.3050 (posed by Martin Loebl, Janos Komlos, Vera T. Sos)
Credit: @Rickxscz

Conjecture (Loebl-Komlos-Sos): If at least half of the vertices of an n-vertex simple
graph G have degree at least k, then G contains every tree with k edges as a subgraph.

Conventions:
* A nonempty n-vertex graph is represented on `Fin n` with `1 ≤ n` (excluding the
  vacuous n = 0, k = 0 case where the 1-vertex tree cannot embed).
* At least half of the vertices having degree at least `k` is expressed in natural
  numbers as `n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card`,
  which is equivalent to `⌈n / 2⌉ ≤ |{v | deg(v) ≥ k}|`.
* A tree with `k` edges has `k + 1` vertices and is represented as
  `T : SimpleGraph (Fin (k + 1))` satisfying `T.IsTree`.
* Containing `T` as a (not necessarily induced) subgraph is `Nonempty (T.Copy G)`.
-/

namespace OMA.S_aist_loebl_komlos_sos_conjecture

/-- Loebl-Komlos-Sos conjecture: every nonempty `n`-vertex simple graph in which at least
half of the vertices have degree at least `k` contains every tree with `k` edges as a
subgraph. -/
theorem main :
    ∀ (n k : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
        ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G) := by
  sorry

end OMA.S_aist_loebl_komlos_sos_conjecture
