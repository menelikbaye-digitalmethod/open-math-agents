import Mathlib

/-!
# Bounded-indegree mappings with bound one

In the m = 1 case of the question, a self-map of a finite n-element set has
all fibers of size at most one exactly when it is a permutation. This reduces
the corresponding random-mapping model to uniformly random permutations.
The component-size asymptotics are not formalized here.

Source: https://mathoverflow.net/questions/343379
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_343379

theorem main : ∀ (n : ℕ) (f : Fin n → Fin n),
  (∀ y, ((Finset.univ : Finset (Fin n)).filter (fun x => f x = y)).card ≤ 1) ↔
  Function.Bijective f := by sorry

end OMA.S_mo_343379