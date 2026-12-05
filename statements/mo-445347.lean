import Mathlib

/-!
# Which cellular embeddings of Eulerian graphs have bipartite duals?

Source: https://mathoverflow.net/questions/445347
Credit: @marcusbuffett

A cellular embedding in an orientable surface is encoded by its darts, edge
reversal, and the cyclic successor at vertices. The faces are the orbits of
the face successor. Its geometric dual is bipartite exactly when the primal
edges can be oriented with incoming and outgoing darts alternating at every
vertex. This criterion applies in particular to cellular Eulerian embeddings.
-/

namespace OMA.S_mo_445347

/-- Darts in the same face belong to the same orbit of the face successor. -/
abbrev Face {D : Type*} (rev next : Equiv.Perm D) :=
  Quot (fun a b : D => b = next (rev a))

theorem main :
  ∀ {D : Type*} (rev next : Equiv.Perm D)
    (_hrev : ∀ d, rev (rev d) = d),
    (∃ color : Face rev next → Bool, ∀ d : D,
      color (Quot.mk _ (rev d)) = !(color (Quot.mk _ d))) ↔
    (∃ outgoing : D → Bool, (∀ d, outgoing (rev d) = !(outgoing d)) ∧
      (∀ d, outgoing (next d) = !(outgoing d))) := by
  sorry

end OMA.S_mo_445347
