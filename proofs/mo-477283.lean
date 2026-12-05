import OMAStatements.S_mo_477283
import Mathlib

namespace OMA.MO477283

private noncomputable def e3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private noncomputable def v : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => e3 (3 / 5) 0 (4 / 5)
  | 1 => e3 (-3 / 5) 0 (4 / 5)
  | 2 => e3 0 (3 / 5) (4 / 5)

private lemma inner_e3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private lemma v_norm (i : Fin 3) : ‖v i‖ = 1 := by
  have hsq : ‖v i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_e3]
    fin_cases i <;> simp [v, e3] <;> norm_num
  nlinarith [norm_nonneg (v i)]

private lemma v_affineIndependent : AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  have hlin : ∑ i : Fin 3, w i • v i = 0 := by
    rwa [Finset.univ.weightedVSub_eq_linear_combination hw] at hsum
  have h0 : (∑ i : Fin 3, w i • v i) 0 = 0 := by rw [hlin]; rfl
  have h1 : (∑ i : Fin 3, w i • v i) 1 = 0 := by rw [hlin]; rfl
  have h2 : (∑ i : Fin 3, w i • v i) 2 = 0 := by rw [hlin]; rfl
  rw [Fin.sum_univ_three] at h0 h1 h2
  simp [v, e3] at h0 h1 h2
  intro i
  fin_cases i <;> dsimp <;> linarith

private lemma mem_affineSpan_v_coord2 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ affineSpan ℝ (Set.range v)) : x 2 = 4 / 5 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {y | y 2 = 4 / 5}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        change c * (p₁ 2 - p₂ 2) + p₃ 2 = 4 / 5
        change p₁ 2 = 4 / 5 at hp₁
        change p₂ 2 = 4 / 5 at hp₂
        change p₃ 2 = 4 / 5 at hp₃
        rw [hp₁, hp₂, hp₃]
        ring }
  have hle : affineSpan ℝ (Set.range v) ≤ H := by
    rw [affineSpan_le]
    rintro _ ⟨i, rfl⟩
    change (v i) 2 = 4 / 5
    fin_cases i <;> simp [v, e3]
  exact hle hx

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_477283.main) := by
  intro hmain
  obtain ⟨s, hs⟩ := hmain 3 (by omega) v v_norm v_affineIndependent
  set H0 : Set (EuclideanSpace ℝ (Fin 3)) :=
    (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin 3)))
  set T : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun i => OMA.S_mo_477283.tangentHyperplane (v i)
  have hH0 : H0 ∈ Set.range (OMA.S_mo_477283.facetHyperplane s) := by
    rw [hs]; exact Set.mem_insert _ _
  have hT0 : T 0 ∈ Set.range (OMA.S_mo_477283.facetHyperplane s) := by
    rw [hs]; exact Set.mem_insert_of_mem _ ⟨0, rfl⟩
  have hT1 : T 1 ∈ Set.range (OMA.S_mo_477283.facetHyperplane s) := by
    rw [hs]; exact Set.mem_insert_of_mem _ ⟨1, rfl⟩
  have hT2 : T 2 ∈ Set.range (OMA.S_mo_477283.facetHyperplane s) := by
    rw [hs]; exact Set.mem_insert_of_mem _ ⟨2, rfl⟩
  obtain ⟨j0, hj0⟩ := hH0
  obtain ⟨j1, hj1⟩ := hT0
  obtain ⟨j2, hj2⟩ := hT1
  obtain ⟨j3, hj3⟩ := hT2
  have hv0_H0 : v 0 ∈ H0 := subset_affineSpan ℝ (Set.range v) ⟨0, rfl⟩
  have hv0_T0 : v 0 ∈ T 0 := by simp [T, OMA.S_mo_477283.tangentHyperplane]
  have hv1_T1 : v 1 ∈ T 1 := by simp [T, OMA.S_mo_477283.tangentHyperplane]
  have hv0_not_T2 : v 0 ∉ T 2 := by
    change inner ℝ (v 0 - v 2) (v 2) ≠ 0
    rw [inner_e3]
    simp [v, e3]
  have hv1_not_T2 : v 1 ∉ T 2 := by
    change inner ℝ (v 1 - v 2) (v 2) ≠ 0
    rw [inner_e3]
    simp [v, e3]
  have hj30 : j3 ≠ j0 := by
    intro h
    have heq : T 2 = H0 := by rw [← hj3, h, hj0]
    exact hv0_not_T2 (heq ▸ hv0_H0)
  have hj31 : j3 ≠ j1 := by
    intro h
    have heq : T 2 = T 0 := by rw [← hj3, h, hj1]
    exact hv0_not_T2 (heq ▸ hv0_T0)
  have hj32 : j3 ≠ j2 := by
    intro h
    have heq : T 2 = T 1 := by rw [← hj3, h, hj2]
    exact hv1_not_T2 (heq ▸ hv1_T1)
  have mem_facet : ∀ j : Fin 4, j3 ≠ j → s.points j3 ∈ OMA.S_mo_477283.facetHyperplane s j := by
    intro j hj
    exact subset_affineSpan ℝ _ ⟨j3, hj, rfl⟩
  set p := s.points j3
  have hp0 : p ∈ H0 := hj0 ▸ mem_facet j0 hj30
  have hp1 : p ∈ T 0 := hj1 ▸ mem_facet j1 hj31
  have hp2 : p ∈ T 1 := hj2 ▸ mem_facet j2 hj32
  have hpz : p 2 = 4 / 5 := mem_affineSpan_v_coord2 hp0
  have heq1 : inner ℝ (p - v 0) (v 0) = 0 := hp1
  have heq2 : inner ℝ (p - v 1) (v 1) = 0 := hp2
  rw [inner_e3] at heq1 heq2
  simp [v, e3] at heq1 heq2
  linarith

end OMA.MO477283

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477283.main) :=
  OMA.MO477283.main_disproof
