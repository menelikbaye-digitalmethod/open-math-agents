import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Choose a projective chart sending the pencil center to vertical infinity.
The line at infinity of the new chart can avoid every other input point.
Record each transversal by its slope and intercept. -/
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (p : ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (V : Set ℝ²) → p ∈ V →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ p ∉ L ∧
      2 ≤ (V.filter (fun q => q ∈ L ∧
        line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card) →
    ∃ W T : Finset (ℝ × ℝ), W.card + 1 = V.card ∧ B.card ≤ T.card ∧
      (∀ x : ℝ, (W.filter (fun z => z.1 = x)).card ≤ 3) ∧
      (∀ a b : ℝ, (W.filter (fun z => z.2 = a * z.1 + b)).card ≤ 4) ∧
      ∀ t ∈ T, (W.filter (fun z => z.2 = t.1 * z.1 + t.2)).card = 4 ∧
        2 ≤ (W.filter (fun z => z.2 = t.1 * z.1 + t.2 ∧
          (W.filter (fun u => u.1 = z.1)).card = 3)).card

/-- Count affine functions interpolating four data points, with two
interpolation nodes drawn from full three-valued vertical fibers. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ W T : Finset (ℝ × ℝ), N ≤ W.card →
    (∀ x : ℝ, (W.filter (fun z => z.1 = x)).card ≤ 3) →
    (∀ a b : ℝ, (W.filter (fun z => z.2 = a * z.1 + b)).card ≤ 4) →
    (∀ t ∈ T, (W.filter (fun z => z.2 = t.1 * z.1 + t.2)).card = 4 ∧
      2 ≤ (W.filter (fun z => z.2 = t.1 * z.1 + t.2 ∧
        (W.filter (fun u => u.1 = z.1)).card = 3)).card) →
    (T.card : ℝ) < δ * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1.H2 := by
  intro chart count δ hδ
  obtain ⟨N, bound⟩ := count δ hδ
  refine ⟨N + 1, ?_⟩
  intro V p A hN hV hp hA
  let B := A.filter (fun L => p ∉ L ∧ 2 ≤ (V.filter (fun q =>
    q ∈ L ∧ line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card)
  obtain ⟨W, T, size, cover, vert, graph, interp⟩ := chart V p B hV hp (by
    intro L hL
    obtain ⟨hLA, hgood⟩ := Finset.mem_filter.mp hL
    exact ⟨hA L hLA, hgood⟩)
  have h := bound W T (by omega) vert graph interp
  change (B.card : ℝ) < _
  apply lt_of_le_of_lt (Nat.cast_le.mpr cover)
  apply lt_of_lt_of_le h
  have small : (W.card : ℝ) ≤ V.card := by exact_mod_cast (show W.card ≤ V.card by omega)
  gcongr

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1
