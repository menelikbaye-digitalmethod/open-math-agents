import Mathlib

/-!
# A three-colour edge version of Sperner's lemma

Erel Segal-Halevi, [MathOverflow 419675](https://mathoverflow.net/questions/419675),
asks for an edge-colouring lemma forcing a vertex incident with all colours.
Here is a boundary-winding version. Model an embedded graph by its oriented
edge ends (darts). `flip` reverses an edge, `rot` cycles around its vertex,
and `rot ∘ flip` walks a face. The colour is constant across each edge.
The sum of signed colour increments around the outer face is nonzero;
on every other face it is zero (e.g. if the face uses at most two colours).
Then some vertex is incident with edges of all three colours.
The argument works even without a genus or connectedness restriction.
-/

namespace OMA.S_mo_419675

/-- Signed increment around the colour triangle 0 → 1 → 2 → 0. -/
def inc (a b : Fin 3) : ℤ := if a = b then 0 else if b = a + 1 then 1 else -1

theorem main : ∀ (D V F : Type) [Fintype D] [Fintype F] [DecidableEq F]
    (flip rot : Equiv.Perm D) (vertex : D → V) (face : D → F)
    (c : D → Fin 3) (outer : F),
    (∀ d, flip (flip d) = d) → (∀ d, flip d ≠ d) →
    (∀ d, vertex (rot d) = vertex d) →
    (∀ d, face (rot (flip d)) = face d) →
    (∀ d, c (flip d) = c d) →
    (∑ d, if face d = outer then inc (c d) (c (rot (flip d))) else 0) ≠ 0 →
    (∀ f, f ≠ outer → (∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0) = 0) →
    ∃ v, ∀ k : Fin 3, ∃ d, vertex d = v ∧ c d = k := by
  sorry

end OMA.S_mo_419675
