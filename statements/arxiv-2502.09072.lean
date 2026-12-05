import Mathlib

/-!
# Ascent counts under refinement of packed words

Jean-Christophe Novelli and Jean-Yves Thibon,
*Noncommutative chromatic quasi-symmetric functions, Macdonald polynomials,
and the Yang-Baxter equation*, Lemma 2.3, equation (6).
https://arxiv.org/abs/2502.09072

Packed words are surjective colorings by consecutive colors, indexed here from zero.
The ascent count of a finer word is the ascent count of the coarser word plus the
ascent counts of the finer word on the induced subgraphs of the coarser color classes.
-/

namespace OMA.S_arxiv_2502_09072

open scoped BigOperators

theorem main : ∀ (n r s : ℕ) (E : Finset (Fin n × Fin n))
    (_hE : ∀ e ∈ E, e.1 < e.2) (u : Fin n → Fin r) (v : Fin n → Fin s)
    (_hu : Function.Surjective u) (_hv : Function.Surjective v)
    (hrefine : ∀ i j, v i < v j → u i < u j),
    (E.filter (fun e => u e.1 < u e.2)).card =
      (E.filter (fun e => v e.1 < v e.2)).card +
      ∑ c : Fin s, (E.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card := by
  sorry

end OMA.S_arxiv_2502_09072
