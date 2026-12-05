import Mathlib

/-!
# Does any long path in a planar graph contain one of O(n) k-tuple of vertices?

Source: https://mathoverflow.net/questions/325977
Credit: @pankajarm

What is stated:
Refutation of the asker's yes/no question asking whether for every k one can select O(n)
k-tuples of vertices in any n-vertex planar graph so that every path on 2k - 2 vertices
contains one of the selected k-tuples among its vertices (with the hidden constant allowed to
depend on k).

Reading choices:
Following the asker's explicit convention, a path of length m means a simple path on m
vertices, formalized as an injective map p : Fin m -> Fin n such that consecutive vertices are
adjacent in G. Planarity of a finite simple graph G on Fin n is formalized via the existence of
a straight-line planar embedding into R x R (injective vertex placement whose open edge segments
are pairwise disjoint and contain no vertices), which is equivalent to topological planarity by
Fary's theorem; since we prove the negation of a universal claim over planar graphs, requiring a
straight-line embedding makes the counterexample a fortiori topologically planar. The O(n) bound
allows both an arbitrary multiplicative constant C and an arbitrary threshold N on n, both
depending on k, and we restrict to k >= 2 (since k = 1 gives 2k - 2 = 0).

Asks left out:
The weaker companion question asking whether the claim holds with some other function f(k) in
place of 2k - 2 (settled in the posted answer with exact threshold f(k) = 2^(k - 1)), and the
positive special case k = 3.

How it is settled:
Disproved at k = 4 (where 2k - 2 = 6) using the planar graph G_t = D_2(t) - u from the posted
answer, which has n = 1 + t + 2t^2 vertices: a root v, t vertices w_i, t^2 vertices y_{i,l}
adjacent to v and w_i, and t^2 leaves x_{i,j} adjacent to w_i. An explicit straight-line
embedding into four vertical layers x = 0, 1, 2, 3 verifies planarity. Double counting over
the t^4 (t - 1) six-vertex paths x_{i1,j1} - w_{i1} - y_{i1,l1} - v - y_{i2,l2} - w_{i2}
(i1 != i2) shows each 4-set hits at most 2t^2 paths, forcing |F| >= t^2 (t - 1) / 2, which
exceeds C * (1 + t + 2t^2) for large t.
-/

namespace OMA.S_mo_325977

def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ,
    Function.Injective pos ∧
    (∀ u v w : Fin n, G.Adj u v → pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ u v a b : Fin n, G.Adj u v → G.Adj a b → s(u, v) ≠ s(a, b) →
      Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos a) (pos b)))

def IsVertexPath {n m : ℕ} (G : SimpleGraph (Fin n)) (p : Fin m → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ (i : ℕ) (h : i + 1 < m), G.Adj (p ⟨i, Nat.lt_of_succ_lt h⟩) (p ⟨i + 1, h⟩)

theorem main :
    ¬ (∀ k : ℕ, 2 ≤ k → ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n), IsPlanar G →
        ∃ F : Finset (Finset (Fin n)),
          F.card ≤ C * n ∧
          (∀ Q ∈ F, Q.card = k) ∧
          ∀ p : Fin (2 * k - 2) → Fin n,
            IsVertexPath G p →
            ∃ Q ∈ F, Q ⊆ Finset.univ.image p) := by
  sorry

end OMA.S_mo_325977
