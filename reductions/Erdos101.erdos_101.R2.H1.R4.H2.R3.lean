import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Lift each vertex to at most m points on its homogeneous ray. On a dense
family, some lifts of the three incident vertices satisfy A + B = C.
The last coordinate of this equation is expressed separately. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ U ⊆ T, η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∃ s : V → Fin m → ℝˣ, ∀ e ∈ U, ∃ i j k : Fin m,
            let a := (s e.1 i : ℝ)
            let b := (s e.2.1 j : ℝ)
            let c := (s e.2.2 k : ℝ)
            a + b = c ∧ a • (e.1 : ℝ²) + b • (e.2.1 : ℝ²) = c • (e.2.2 : ℝ²)

/-- A dense family with three local witness indices has a dense subfamily
with a common index in each position. -/
def H2 : Prop :=
  ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (V : Finset ℝ²) (U : Finset (V × V × V))
      (P : (V × V × V) → Fin m → Fin m → Fin m → Prop),
      0 < V.card → δ * (V.card : ℝ)^2 ≤ U.card →
      (∀ e ∈ U, ∃ i j k, P e i j k) →
      ∃ i j k, ∃ W ⊆ U, η * (V.card : ℝ)^2 ≤ W.card ∧ ∀ e ∈ W, P e i j k

lemma coefficients {x y z : ℝ²} (hxy : x ≠ y) {a b c t : ℝ}
    (hs : a + b = c) (hv : a • x + b • y = c • z)
    (ht : z = (1-t) • x + t • y) : a = c*(1-t) ∧ b = c*t := by
  have hz : (b-c*t) • (y-x) = 0 := by
    rw [ht, smul_add, smul_smul, smul_smul] at hv
    have he : a - c * (1-t) = -(b-c*t) := by linarith
    calc
      (b-c*t) • (y-x) = (a-c*(1-t)) • x + (b-c*t) • y := by rw [he, smul_sub, neg_smul]; abel
      _ = 0 := by rw [sub_smul, sub_smul]; abel_nf at hv ⊢; linear_combination (norm := abel) hv
  have hb := (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy.symm)
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4.H2 := by
  classical
  intro hLift hChoose ρ hρ
  obtain ⟨m, δ, hδ, N, h⟩ := hLift ρ hρ
  obtain ⟨η, hη, pick⟩ := hChoose m δ hδ
  refine ⟨1, η, hη, max 1 N, ?_⟩
  intro V hN nc X Y Z hX hY hZ dXY dXZ dYZ T hsize hinj hgeom
  obtain ⟨U, hUT, hU, s, hs⟩ := h V ((le_max_right _ _).trans hN) nc X Y Z
    hX hY hZ dXY dXZ dYZ T hsize hinj hgeom
  obtain ⟨i,j,k,W,hWU,hW,hw⟩ := pick V U _ (by omega) hU hs
  refine ⟨W,hWU.trans hUT,hW,(fun v => (s v i)⁻¹),(fun v => (s v j)⁻¹),
    (fun v => (s v k)⁻¹),{1},by simp,?_⟩
  intro e he t ht
  obtain ⟨hx,hy,_⟩ := hgeom e (hUT (hWU he))
  have hne : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun eq =>
    Finset.disjoint_left.mp dXY hx (eq ▸ hy)
  obtain ⟨ha,hb⟩ := coefficients hne (hw e he).1 (hw e he).2 ht
  refine ⟨1,by simp,1,by simp,?_,?_⟩ <;> simp only [Units.val_one, Units.val_inv_eq_inv_val] <;>
    field_simp <;> linarith

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3
