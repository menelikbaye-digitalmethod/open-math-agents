import Mathlib

/-!
# Monochrome-edge-only monochromatic graphs have at most two colours (n ≥ 6)

Source: https://mathoverflow.net/questions/423223
Credit: Sudharsan Rajendiran

Krenn's question concerns edge-weighted, edge-bicoloured multigraphs on n vertices: an edge {v, w}
carries a colour a at v and a colour b at w and a complex weight. A perfect matching induces a vertex
colouring, and the weight of a vertex colouring is the sum, over the perfect matchings inducing it, of
the products of their edge weights. A graph is monochromatic with c colours if each of the c
monochromatic vertex colourings has weight 1 and every other colouring has weight 0. It is
monochrome-edge-only if every edge has the same colour at both ends. C(n) is the maximum number of
colours of a monochrome-edge-only monochromatic graph on n vertices. The question states that it is
conjectured that C(n) = 2 for each even n ≥ 6 (known: C(4) = 3, C(6) = 2). We state this conjecture.

Formalisation conventions:
* n = 2m with m ≥ 3, vertices Fin (m * 2), colours Fin c, weights ω v w a b ∈ ℂ for the edge {v, w}
  coloured a at v and b at w, with the symmetry ω w v b a = ω v w a b; monochrome-edge-only means
  ω v w a b = 0 whenever a ≠ b.
* The sum over perfect matchings is written as a sum over permutations σ of the vertices, pairing
  σ(2j) with σ(2j+1): each perfect matching arises from exactly m! * 2^m permutations, with the same
  product by the symmetry of ω. Hence the perfect-matching weight of a colouring is 1 exactly when the
  permutation sum equals m! * 2^m.
* C(n) = 2 is stated as: 2 is the greatest element of the set of c for which such a graph exists.
-/

namespace OMA.S_mo_423223

/-- The j-th vertex pair (j, b) with b ∈ {0, 1}, i.e. vertex 2j + b of Fin (m * 2). -/
def pairVertex (m : ℕ) (j : Fin m) (b : Fin 2) : Fin (m * 2) :=
  finProdFinEquiv (j, b)

/-- ω is a monochrome-edge-only weighted colouring of the complete multigraph: symmetric under
swapping the two ends, and zero on edges whose two ends have different colours. -/
def MonoEdgeOnly (m c : ℕ) (ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ) : Prop :=
  (∀ v w a b, ω w v b a = ω v w a b) ∧ (∀ v w a b, a ≠ b → ω v w a b = 0)

/-- ω is monochromatic: every vertex colouring x has perfect-matching weight 1 if x is constant and
0 otherwise (the permutation sum counts each perfect matching m! * 2^m times). -/
def Monochromatic (m c : ℕ) (ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ) : Prop :=
  ∀ x : Fin (m * 2) → Fin c,
    (∑ σ : Equiv.Perm (Fin (m * 2)), ∏ j : Fin m,
        ω (σ (pairVertex m j 0)) (σ (pairVertex m j 1))
          (x (σ (pairVertex m j 0))) (x (σ (pairVertex m j 1)))) =
      if ∀ i k, x i = x k then ((Nat.factorial m * 2 ^ m : ℕ) : ℂ) else 0

/-- The set of colour counts c for which a monochrome-edge-only monochromatic graph on 2m vertices
exists. -/
def colourCounts (m : ℕ) : Set ℕ :=
  {c | ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ, MonoEdgeOnly m c ω ∧ Monochromatic m c ω}

/-- Conjecture quoted in the question: C(n) = 2 for every even n = 2m ≥ 6. -/
theorem main : ∀ m : ℕ, 3 ≤ m → IsGreatest (colourCounts m) 2 := by
  sorry

end OMA.S_mo_423223
