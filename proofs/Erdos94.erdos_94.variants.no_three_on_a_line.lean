import FormalConjectures.ErdosProblems.«94»

/-! The constant is 3. By Cauchy-Schwarz over the points `p`, the square of each distance multiplicity
is at most `#P` times the sum over `p` of the squared number of points at that distance from `p`.
Summing over distances counts triples `(p, q, r)` with `dist p q = dist p r`. For `q ≠ r` at most two
`p` qualify: three would be affinely independent, so span the plane, and the perpendicular bisector of
`q` and `r` would be everything. For `q = r` the bound is `#P`.

Reused from the incumbent (namespace ErdosDistanceMoment): the constant 3, the bound of the multiplicity
by the ordered incidence count (dropping the halving, enlarging `offDiag` to the product), Cauchy-Schwarz
over the centers, expansion of the squared incidences into equal-distance triples with the interchange of
sums, the at-most-two-centers bound via the perpendicular bisector and `two_lt_card`, and the diagonal /
off-diagonal split giving `3 * #P` per point. New: bounding by affine independence rather than by the
dimension of the orthogonal complement, an `if` bound in place of the erase split, and rewriting the
distance sum with `sum_ite_eq`; the helper definitions and lemmas are removed. -/

open Finset EuclideanGeometry AffineSubspace

theorem OMA.solution : type_of% @Erdos94.erdos_94.variants.no_three_on_a_line := by
  refine ⟨3, by simp, fun P h => ?_⟩
  norm_cast
  refine (sum_le_sum fun u _ => .trans (pow_le_pow_left' (?_ : _ ≤ ∑ p ∈ P, ∑ q ∈ P, if dist p q = u then 1 else 0) 2) sq_sum_le_card_mul_sum_sq).trans ?_
  · grw [distanceMultiplicity, Nat.div_le_self, card_filter, show P.offDiag ⊆ P ×ˢ P by grind, sum_product]
  simp_rw [← mul_sum, sq, sum_mul_sum, sum_comm (s := distanceSet P), boole_mul, sum_ite_eq, ← ite_and]
  rw [sum_comm]
  grw [sum_le_card_nsmul _ _ (#P * 2 + #P)]
  · simp
    linarith
  intro q Q
  rw [sum_comm]
  trans ∑ r ∈ P, (2 + if q = r then #P else 0)
  · gcongr
    rw [← card_filter]
    split_ifs with e
    · grw [card_filter_le]
      simp
    by_contra! z
    obtain ⟨a, A, b, B, c, C, x, y, z⟩ := two_lt_card.1 z
    simp at A B C
    exact e (perpBisector_eq_top.1 (eq_top_mono (affineSpan_le.2 (by
      simp [Set.insert_subset_iff, mem_perpBisector_iff_dist_eq, *])) (Affine.Simplex.span_eq_top ⟨_, affineIndependent_iff_not_collinear_set.2 (h A.1 B.1 C.1 x z y)⟩ Fact.out)))
  · simp [sum_add_distrib, Q]
