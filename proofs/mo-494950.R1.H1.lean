import OMAReductions.R_mo_494950_R1

namespace CubeAreaProof
open OMA.S_mo_494950
open MeasureTheory Set Finset
open scoped ENNReal MeasureTheory
noncomputable section

private theorem isoSubset (g : Plane → Space) (A : Set Plane)
    (hg : ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y)=dist x y) :
    μHE[2] (g '' A)=volume A := by
  have iso : Isometry (fun x : A => g x.val) :=
    Isometry.of_dist_eq (fun x y => hg x x.property y y.property)
  have h1 := iso.euclideanHausdorffMeasure_image (d:=2) (univ : Set A)
  have h2 := (isometry_subtype_coe : Isometry ((↑) : A → Plane)).euclideanHausdorffMeasure_image
    (d:=2) (univ : Set A)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h2
  have im : (fun x : A => g x.val) '' univ = g '' A := by ext y; simp
  rw [im] at h1
  simpa using h1.trans h2.symm

private theorem panels_bound (g : Plane → Space) (P : Finset (Set Plane))
    (hp : ∀ C ∈ P, IsClosed C ∧ ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y)=dist x y)
    (A : Set Plane) (hA : A ⊆ ⋃ C ∈ P,C) : μHE[2] (g '' A) ≤ volume A := by
  classical
  induction P using Finset.induction_on generalizing A with
  | empty =>
    have he : A=∅ := by simpa using hA
    simp [he]
  | @insert C P hC ih =>
    have hc := hp C (Finset.mem_insert_self _ _)
    have hrest : A \ C ⊆ ⋃ D ∈ P,D := by
      intro x hx
      have := hA hx.1
      simpa [Finset.mem_insert,hx.2] using this
    have hr := ih (fun D hD => hp D (Finset.mem_insert_of_mem hD)) _ hrest
    have hi := isoSubset g (A ∩ C) (fun x hx y hy => hc.2 x hx.2 y hy.2)
    have he : A = A ∩ C ∪ (A \ C) := by ext; tauto_set
    calc
      _ = μHE[2] (g '' (A ∩ C) ∪ g '' (A \ C)) := by conv_lhs => rw [he,Set.image_union]
      _ ≤ _ := measure_union_le _ _
      _ ≤ volume (A ∩ C)+volume (A \ C) := add_le_add hi.le hr
      _ = _ := measure_inter_add_sdiff A hc.1.measurableSet

private theorem folded_area (S : Set Plane) (g : Plane → Space) (hg : Fold S g) :
    μHE[2] (g '' S) ≤ volume S := by
  obtain ⟨_,P,hp,hg⟩ := hg
  exact panels_bound g P (fun C hC => ⟨(hg C hC).1,(hg C hC).2.2⟩) _ hp.subset

private def openSquare : Set Plane := WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 => Ioo (0:ℝ) 1)

private theorem sqMem (x : Plane) : x ∈ openSquare ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  simp [openSquare,Set.mem_pi]

private theorem square_meas : MeasurableSet openSquare :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).preimage
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private theorem square_area : volume openSquare=1 := by
  unfold openSquare
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    ((MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).nullMeasurableSet)]
  simp [MeasureTheory.volume_pi_pi,Real.volume_Ioo]

private def faceMap (i : Fin 3) (t : ℝ) (p : Plane) : Space :=
  WithLp.toLp 2 (i.insertNth t (WithLp.ofLp p))

private theorem faceIso (i : Fin 3) (t : ℝ) : Isometry (faceMap i t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_succAbove _ i]
  simp [faceMap,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

private def face (a : Fin 3 × Bool) : Set Space :=
  faceMap a.1 (if a.2 then 1 else 0) '' openSquare

private theorem face_area (a : Fin 3 × Bool) : μHE[2] (face a)=1 := by
  unfold face
  rw [(faceIso a.1 (if a.2 then 1 else 0)).euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,square_area]

private theorem face_meas (a : Fin 3 × Bool) : MeasurableSet (face a) :=
  (faceIso a.1 _).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr square_meas

private theorem face_coord (a : Fin 3 × Bool) {y : Space} (hy : y ∈ face a) :
    y a.1=(if a.2 then 1 else 0) ∧ ∀ j, j ≠ a.1 → 0 < y j ∧ y j < 1 := by
  obtain ⟨x,hx,rfl⟩ := hy
  constructor
  · simp [faceMap]
  · intro j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    simpa [faceMap] using (sqMem x).mp hx l

private theorem disj_faces : Pairwise (fun a b => Disjoint (face a) (face b)) := by
  intro a b hab
  refine Set.disjoint_left.mpr (fun y ha hb => ?_)
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  obtain ⟨ha,hA⟩ := face_coord _ ha
  obtain ⟨hb,hB⟩ := face_coord _ hb
  dsimp only at *
  by_cases h : a=b
  · subst b;cases u <;> cases v <;> simp_all
  · have hY := hB a h
    cases u <;> simp_all

private theorem surface_area_lower : 6 ≤ μHE[2] surface := by
  have sub : (⋃ a, face a) ⊆ surface := by
    intro y hy
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ht,ho⟩ := face_coord _ ha
    constructor
    · intro j
      by_cases eq : j=a.1
      · rw [eq,ht];split <;> norm_num
      · exact ⟨(ho j eq).1.le,(ho j eq).2.le⟩
    · exact ⟨a.1,by rw [ht];split <;> simp⟩
  have h := measure_mono (μ:=μHE[2]) sub
  rw [measure_iUnion disj_faces face_meas] at h
  simpa [face_area] using h

theorem lower_bound (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ∈ feasible n) :
    6/(n:ℝ) ≤ a := by
  obtain ⟨S,hS,_,_,rfl,g,hg,hcover⟩ := ha
  have sub : surface ⊆ ⋃ j, g j '' S := by
    intro y hy
    obtain ⟨j,x,hx,rfl⟩ := hcover y hy
    exact Set.mem_iUnion.mpr ⟨j,x,hx,rfl⟩
  have bound : (6:ℝ≥0∞) ≤ (n:ℝ≥0∞)*volume S := calc
    _ ≤ μHE[2] surface := surface_area_lower
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' _ : Fin n, volume S := ENNReal.tsum_le_tsum (fun j => folded_area S (g j) (hg j))
    _ = _ := by simp
  have hfinite : (n:ℝ≥0∞)*volume S ≠ ⊤ := ENNReal.mul_ne_top (by simp) hS.measure_ne_top
  have hr := ENNReal.toReal_mono hfinite bound
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  simpa [ENNReal.toReal_mul,mul_comm] using hr

end
end CubeAreaProof

theorem OMA.solution : OMA.R_mo_494950_R1.H1 := CubeAreaProof.lower_bound
