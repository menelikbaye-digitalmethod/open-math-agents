import Mathlib

/-!
# A problem on configuration of Dao's theorem on six circumcenters

Source: https://mathoverflow.net/questions/393669
Credit: Sudharsan Rajendiran

The asker (who observed it on 25 May 2021) asks for a proof of the following claim. Let
L_1, ..., L_6 be six lines with P_ij = L_i ∩ L_j, such that P_12, P_23, P_34, P_45, P_56, P_61 lie
on a circle Ω. Let O_ijk be the center of the inverse in Ω of the circle (P_ij P_jk P_ik)
(indices mod 6). Then the lines O_126 O_453, O_231 O_564 and O_342 O_651 are concurrent.

Formalisation conventions (plane = EuclideanSpace ℝ (Fin 2), lines indexed by Fin 6, so the
asker's L_1, ..., L_6 are L 0, ..., L 5 and index arithmetic is mod 6):
* V k is the intersection point of L k and L (k+1) (the six points on Ω, center c, radius R > 0);
  W k is the intersection point of L (k-1) and L (k+1).
* The triangle formed by the three consecutive lines L (k-1), L k, L (k+1) has vertices
  V (k-1), V k, W k; it is assumed nondegenerate (affinely independent vertices), so that its
  circumcircle exists and is unique. O k is the center of the image of that circumcircle under
  Mathlib's inversion in Ω (EuclideanGeometry.inversion c R), i.e. the image is a circle with
  center O k. Thus O 0, ..., O 5 are the asker's O_126, O_231, O_342, O_453, O_564, O_651.
* Nondegeneracy assumptions added so that the three lines are defined: O 0 ≠ O 3, O 1 ≠ O 4,
  O 2 ≠ O 5. Distinct indices give distinct lines.
* Concurrent is read projectively: the three lines have a common point, or they are pairwise
  parallel (meeting at infinity).
-/

namespace OMA.S_mo_393669

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (L : Fin 6 → AffineSubspace ℝ Pl) (V W O : Fin 6 → Pl) (c : Pl) (R : ℝ),
      (∀ k, Module.finrank ℝ (L k).direction = 1) →
      (∀ i j, i ≠ j → L i ≠ L j) →
      (∀ k, V k ∈ L k ∧ V k ∈ L (k + 1)) →
      (∀ k, W k ∈ L (k - 1) ∧ W k ∈ L (k + 1)) →
      0 < R → (∀ k, dist (V k) c = R) →
      (∀ k, AffineIndependent ℝ ![V (k - 1), V k, W k]) →
      (∀ k, ∃ (o : Pl) (r : ℝ), dist (V (k - 1)) o = r ∧ dist (V k) o = r ∧ dist (W k) o = r ∧
        ∃ s : ℝ, inversion c R '' Metric.sphere o r = Metric.sphere (O k) s) →
      O 0 ≠ O 3 → O 1 ≠ O 4 → O 2 ≠ O 5 →
      (∃ X : Pl, X ∈ line[ℝ, O 0, O 3] ∧ X ∈ line[ℝ, O 1, O 4] ∧ X ∈ line[ℝ, O 2, O 5]) ∨
        ((line[ℝ, O 0, O 3]).Parallel (line[ℝ, O 1, O 4]) ∧
          (line[ℝ, O 0, O 3]).Parallel (line[ℝ, O 2, O 5])) := by
  sorry

end OMA.S_mo_393669
