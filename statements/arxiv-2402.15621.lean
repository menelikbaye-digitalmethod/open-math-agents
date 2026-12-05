import Mathlib

/-!
# The difference of adjacent rows of a contracted Steiner distance tensor

Joshua Cooper and Gabrielle Tauscheck, *A Generalization of the
Graham-Pollak Tree Theorem to Even-Order Steiner Distance*,
Proposition 2.1. https://arxiv.org/abs/2402.15621

Encode each edge cut of a tree by a Boolean function on the vertices.
Steiner distance counts the cuts split by the tuple. If u and w are
the endpoints of edge e, their cut labels agree except at e.
In the difference of the two contracted rows, the entry at v is the
power of the sum of weights on v's side of e, with a negative sign
on u's side and a positive sign on w's side.
-/

namespace OMA.S_arxiv_2402_15621

def cutDistance {E V K : Type} [Fintype E] [CommRing K] {k : ℕ}
    (c : E → V → Bool) (u v : V) (z : Fin k → V) : K :=
  ∑ e : E, if c e u = c e v ∧ (∀ i, c e (z i) = c e v) then 0 else 1

noncomputable def contracted {E V K : Type} [Fintype E] [Fintype V] [CommRing K] (k : ℕ)
    (c : E → V → Bool) (x : V → K) (u v : V) : K :=
  ∑ z : Fin k → V, cutDistance c u v z * ∏ i, x (z i)

theorem main : ∀ (E V K : Type) [Fintype E] [Fintype V] [CommRing K],
    ∀ (k : ℕ) (c : E → V → Bool) (x : V → K) (e : E) (u w : V),
      c e u ≠ c e w → (∀ f : E, f ≠ e → c f u = c f w) →
      ∀ v : V, contracted k c x u v - contracted k c x w v =
        (if c e u = c e v then -1 else 1) *
          (∑ a : V, if c e a = c e v then x a else 0) ^ k := by
  sorry

end OMA.S_arxiv_2402_15621
