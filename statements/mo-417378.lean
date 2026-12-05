import Mathlib

/-!
# Maximum cuts in planar graphs and triangulations

Source: https://mathoverflow.net/questions/417378
Credit: Licheng Zhang (MathOverflow question).

A four-coloring yields three cuts by partitioning the colors into two
pairs. Each edge crosses exactly two of those cuts. Thus some cut
contains at least two thirds of the edges. If the drawing has a list
of triangular faces in which each edge occurs twice, any cut crosses
at most two of the three edges of each face. The same fraction is
then an upper bound and is attained.
-/

namespace OMA.S_mo_417378

abbrev Point := ℝ × ℝ

def HasPlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → Point, Function.Injective pos ∧
    ∃ arc : Fin n → Fin n → ℝ → Point,
      (∀ i j, i < j → G.Adj i j →
        ContinuousOn (arc i j) (Set.Icc 0 1) ∧ Set.InjOn (arc i j) (Set.Icc 0 1) ∧
        arc i j 0 = pos i ∧ arc i j 1 = pos j ∧
        ∀ v, v ≠ i → v ≠ j → pos v ∉ (arc i j '' Set.Icc 0 1)) ∧
      (∀ i j k l, i < j → k < l → G.Adj i j → G.Adj k l → (i, j) ≠ (k, l) →
        Disjoint (arc i j '' Set.Ioo 0 1) (arc k l '' Set.Ioo 0 1))

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

noncomputable def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) : ℕ :=
  ((edges G).filter fun e => side e.1 ≠ side e.2).card

def HasTriangularFaceList {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (faces : Fin m → Finset (Fin n)),
    (∀ f, (faces f).card = 3 ∧
      ∀ u ∈ faces f, ∀ v ∈ faces f, u ≠ v → G.Adj u v) ∧
    (∀ u v, G.Adj u v →
      (Finset.univ.filter fun f => u ∈ faces f ∧ v ∈ faces f).card = 2)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G →
      (∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side) ∧
      (HasTriangularFaceList G →
        (∀ side : Fin n → Bool, 3 * cutSize G side ≤ 2 * (edges G).card) ∧
        ∃ side : Fin n → Bool, 3 * cutSize G side = 2 * (edges G).card) := by
  sorry

end OMA.S_mo_417378
