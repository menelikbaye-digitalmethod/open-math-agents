import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic

namespace OMA.S_arxiv_1902_10378

open scoped BigOperators

/-- The endpoint data of an oriented planar arc diagram with k inner discs.
Every interval arc contributes its initial and terminal endpoints and circles
contribute none. The sign is true at a terminal endpoint. -/
structure EndpointData (k : ℕ) (Arc Endpoint : Type*) where
  ends : Arc × Bool ≃ Endpoint
  boundary : Endpoint → Fin (k + 1)

noncomputable def colorCount {k : ℕ} {Arc Endpoint : Type*} [Fintype Endpoint]
    (T : EndpointData k Arc Endpoint) (sign : Bool) : ℕ := by
  classical
  exact ∑ j : Fin (k + 1), (Finset.univ.filter fun e : Endpoint =>
    (T.ends.symm e).2 = sign ∧ T.boundary e = j).card

/-- Schäfer and Yonezawa, arXiv:1902.10378v2, Lemma 4.3.
The total number of plus signs among the boundary colors equals the total
number of minus signs. Disjointness of the decorated arcs gives the endpoint
bijection, and the cyclic reading order does not affect the counts. -/
theorem main : ∀ {k : ℕ} {Arc Endpoint : Type*} [Fintype Endpoint]
    (T : EndpointData k Arc Endpoint), colorCount T true = colorCount T false := by
  sorry

end OMA.S_arxiv_1902_10378
