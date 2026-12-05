import Mathlib

namespace OMA.S_arxiv_2210_10135

/-!
# Monochromatic non-nested matchings in ordered complete graphs

arXiv:2210.10135 (J. Barát, A. Gyárfás, G. Tóth), Monochromatic spanning trees and matchings
in ordered complete graphs, Conjecture 4.1:

Assume that t, n are positive integers and m = (t-1)(n-1)+2n. Then in every t-coloring of the
edges of the ordered complete graph K_m there is
(i) a monochromatic non-nested matching with n edges, and
(ii) a monochromatic non-separated matching with n edges.

(By Cockayne and Lorimer, m is the least number of vertices forcing a monochromatic matching
with n edges in every t-coloring of K_m; the conjecture asks that the order-restricted versions
are forced at the same threshold.)

Conventions. The vertices are `Fin m` with their natural order. A t-coloring of the edges is a
function `c : Fin m → Fin m → Fin t`: the edge {a, b} with a < b gets the color `c a b` (the
values `c a b` with b ≤ a play no role). A matching with n edges is a family
`e : Fin n → Fin m × Fin m` of edges `(e k).1 < (e k).2` whose endpoint sets are pairwise
disjoint. Two independent edges (a, b) and (a', b') with a < b and a' < b' are nested if one
lies inside the other (a < a' and b' < b, or a' < a and b < b'), and separated if both
endpoints of one precede both endpoints of the other (b < a', or b' < a).

The conjecture is false: for t = n = 3 (so m = 10) there is a 3-coloring of the ordered K_10
in which every monochromatic matching with 3 edges contains a nested pair (P. M. M. de Castro,
Counterexamples to the multicolor nonnested matching conjecture, Hexagon preprint
2610.00329, 2026). We state the negation of Conjecture 4.1.
-/

/-- `e` is a matching: every `e k` is an edge `(a, b)` with `a < b`, and edges with different
indices have no common endpoint. -/
def IsMatching {m n : ℕ} (e : Fin n → Fin m × Fin m) : Prop :=
  (∀ k, (e k).1 < (e k).2) ∧
    ∀ k l, k ≠ l →
      (e k).1 ≠ (e l).1 ∧ (e k).1 ≠ (e l).2 ∧ (e k).2 ≠ (e l).1 ∧ (e k).2 ≠ (e l).2

/-- Every edge of `e` has color `i` under the coloring `c`. -/
def IsMonochromatic {m n t : ℕ} (c : Fin m → Fin m → Fin t) (e : Fin n → Fin m × Fin m)
    (i : Fin t) : Prop :=
  ∀ k, c (e k).1 (e k).2 = i

/-- No two edges of `e` are nested. -/
def NonNested {m n : ℕ} (e : Fin n → Fin m × Fin m) : Prop :=
  ∀ k l, ¬ ((e k).1 < (e l).1 ∧ (e l).2 < (e k).2)

/-- No two edges of `e` are separated. -/
def NonSeparated {m n : ℕ} (e : Fin n → Fin m × Fin m) : Prop :=
  ∀ k l, ¬ ((e k).2 < (e l).1)

/-- Conjecture 4.1 of Barát, Gyárfás and Tóth, with m = (t-1)(n-1)+2n. -/
def Conjecture41 : Prop :=
  ∀ t n : ℕ, 0 < t → 0 < n →
    ∀ c : Fin ((t - 1) * (n - 1) + 2 * n) → Fin ((t - 1) * (n - 1) + 2 * n) → Fin t,
      (∃ e : Fin n → Fin ((t - 1) * (n - 1) + 2 * n) × Fin ((t - 1) * (n - 1) + 2 * n),
          ∃ i, IsMatching e ∧ IsMonochromatic c e i ∧ NonNested e) ∧
        (∃ e : Fin n → Fin ((t - 1) * (n - 1) + 2 * n) × Fin ((t - 1) * (n - 1) + 2 * n),
          ∃ i, IsMatching e ∧ IsMonochromatic c e i ∧ NonSeparated e)

/-- Conjecture 4.1 of arXiv:2210.10135 is false. -/
theorem main : ¬ Conjecture41 := by
  sorry

end OMA.S_arxiv_2210_10135
