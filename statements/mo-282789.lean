import Mathlib

/-!
# An incidence constraint for regular uniform hypergraphs

For the n-vertex, k-uniform, r-regular hypergraphs in the question, counting
vertex-edge incidences in two ways gives k times the number of edges = nr.
In particular, k divides nr. Hyperedges are represented as finite sets.

Source: https://mathoverflow.net/questions/282789
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_282789

theorem main : ∀ n k r : ℕ, ∀ E : Finset (Finset (Fin n)),
    (∀ e ∈ E, e.card = k) →
    (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card = r) →
    n * r = E.card * k ∧ k ∣ n * r := by sorry

end OMA.S_mo_282789