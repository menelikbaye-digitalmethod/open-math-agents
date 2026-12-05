import Mathlib

/-!
# Counting subgraphs of coloring graphs: Conjecture 6.1

Source: https://arxiv.org/abs/2401.12883 (v2, final version accepted in Graphs and Combinatorics)
Authors: Shamil Asgarli, Sara Krehbiel, Howard W. Levinson, Heather M. Russell.

Conjecture 6.1. "If two graphs G1 and G2 satisfy π_{G1}^{(P2)}(k) = π_{G2}^{(P2)}(k), then
π_{G1}(k) = π_{G2}(k)."

Here π_G(k) is the chromatic polynomial (the number of proper k-colorings of G) and
π_G^{(P2)}(k) is the chromatic pairs polynomial: the number of edges of the k-coloring graph
C_k(G), whose vertices are the proper k-colorings of G, two colorings being adjacent when one
is obtained from the other by changing the color of a single vertex (Section 1.1).

Formalization notes.
* A graph is a `SimpleGraph (Fin n)`; the two graphs may have different numbers of vertices.
* Colors are `Fin k` = {0, ..., k-1}, which only relabels {1, ..., k}.
* `chromCount G k` is the number of proper k-colorings and `pairsCount G k` the number of
  edges of `coloringGraph G k`, both as `Nat.card`.
* Both counts are polynomials in k (classical for π_G; Theorem 3.1 with Remark 3.2 of the
  paper for π_G^{(P2)}). Two polynomials are equal exactly when they agree at every natural
  number k, so equality of polynomials is stated as equality of the counts for all k : ℕ.
  (At k = 0 both counts are the values of the polynomials at 0.)
-/

namespace OMA.S_arxiv_2401_12883

/-- Proper k-colorings of `G`. -/
abbrev ProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Type :=
  {c : Fin n → Fin k // ∀ i j, G.Adj i j → c i ≠ c j}

/-- The k-coloring graph C_k(G): two proper colorings are adjacent when they differ at exactly
one vertex. -/
def coloringGraph {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    SimpleGraph (ProperColoring G k) where
  Adj c d := Set.ncard {i : Fin n | c.1 i ≠ d.1 i} = 1
  symm := ⟨fun (c d : ProperColoring G k) h => by
    have e : {i : Fin n | d.1 i ≠ c.1 i} = {i : Fin n | c.1 i ≠ d.1 i} := by
      ext i; exact ne_comm
    simpa [e] using h⟩
  loopless := ⟨fun c h => by simp at h⟩

/-- π_G(k): the number of proper k-colorings of `G`. -/
noncomputable def chromCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Nat.card (ProperColoring G k)

/-- π_G^{(P2)}(k): the number of edges of the k-coloring graph of `G`. -/
noncomputable def pairsCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Nat.card (coloringGraph G k).edgeSet

theorem main : ∀ (n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)),
    (∀ k : ℕ, pairsCount G₁ k = pairsCount G₂ k) → ∀ k : ℕ, chromCount G₁ k = chromCount G₂ k := by
  sorry

end OMA.S_arxiv_2401_12883
