import Mathlib

/-! # Expected degree of a vertex in a tetrahedralization?
https://mathoverflow.net/questions/26663 -/
namespace OMA.S_mo_26663

abbrev Point := Fin 3 → ℝ
abbrev Cells := Finset (Finset Point)

/-- A face-to-face mesh of the convex hull with vertex set `S`. The last clause
records the manifold incidence condition: a triangular face has at most two
incident tetrahedra (one on each side of its plane). The candidate cells
are restricted to four sites in `triangulations`. -/
noncomputable def IsMesh (S : Finset Point) (t : Cells) : Prop := by
  classical
  exact (∀ v ∈ S, ∃ c ∈ t, v ∈ c) ∧
    (⋃ c ∈ t, convexHull ℝ (c : Set Point)) = convexHull ℝ (S : Set Point) ∧
    (∀ c ∈ t, ∀ d ∈ t, convexHull ℝ (c : Set Point) ∩ convexHull ℝ (d : Set Point) =
      convexHull ℝ ((c : Set Point) ∩ (d : Set Point))) ∧
    ∀ f ∈ S.powersetCard 3, (t.filter (fun c => f ⊆ c)).card ≤ 2

noncomputable def triangulations (S : Finset Point) : Finset Cells := by
  classical
  exact (S.powersetCard 4).powerset.filter (IsMesh S)

noncomputable def degree (v : Point) (t : Cells) : ℕ := by
  classical
  exact (t.filter (fun c => v ∈ c)).card

theorem main : ∀ (S : Finset Point), 4 ≤ S.card →
    (∀ c ∈ S.powersetCard 4, AffineIndependent ℝ ((↑) : c → Point)) →
    (triangulations S).Nonempty →
    ((∑ t ∈ triangulations S, ∑ v ∈ S, degree v t : ℕ) : ℝ) /
      ((triangulations S).card * (S.card : ℝ)) ≤
      2 * (S.card.choose 3 : ℝ) / S.card := by sorry

end OMA.S_mo_26663
