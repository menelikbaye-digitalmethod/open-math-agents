import OMAStatements.S_mo_468803
import Mathlib

open OMA.S_mo_468803

open scoped Topology

abbrev mo468803_G := Multiplicative ℝ

noncomputable def mo468803_u1 : UniformSpace mo468803_G :=
  UniformSpace.comap (fun x : mo468803_G => Multiplicative.toAdd x) inferInstance

noncomputable def mo468803_u2 : UniformSpace mo468803_G :=
  UniformSpace.comap (fun x : mo468803_G => (Multiplicative.toAdd x) ^ 2) inferInstance

theorem mo468803_compat :
    (mo468803_u1 ⊓ mo468803_u2).toTopologicalSpace = (inferInstance : TopologicalSpace mo468803_G) := by
  show mo468803_u1.toTopologicalSpace ⊓ mo468803_u2.toTopologicalSpace = _
  have h1 : mo468803_u1.toTopologicalSpace = (inferInstance : TopologicalSpace mo468803_G) := by
    rw [mo468803_u1, UniformSpace.toTopologicalSpace_comap]
    show TopologicalSpace.induced (id : ℝ → ℝ) (inferInstance : TopologicalSpace ℝ) = _
    exact induced_id
  have h2 : (inferInstance : TopologicalSpace mo468803_G) ≤ mo468803_u2.toTopologicalSpace := by
    rw [mo468803_u2, UniformSpace.toTopologicalSpace_comap]
    rw [← continuous_iff_le_induced]
    exact (continuous_pow 2).comp (continuous_id : Continuous fun x : ℝ => x)
  rw [h1]
  exact inf_of_le_left h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468803.main) := by
  intro H
  have hb := H mo468803_G
  let t : Set (mo468803_G × mo468803_G) :=
    {p | dist ((Multiplicative.toAdd p.1) ^ 2) ((Multiplicative.toAdd p.2) ^ 2) < 1}
  have hle : fineUniformity mo468803_G ≤ mo468803_u1 ⊓ mo468803_u2 :=
    sInf_le mo468803_compat
  have ht2 : t ∈ @uniformity mo468803_G mo468803_u2 := by
    show t ∈ Filter.comap (Prod.map (fun x : mo468803_G => (Multiplicative.toAdd x) ^ 2)
      (fun x : mo468803_G => (Multiplicative.toAdd x) ^ 2)) (uniformity ℝ)
    exact Filter.preimage_mem_comap (Metric.dist_mem_uniformity one_pos)
  have ht : t ∈ @uniformity mo468803_G (fineUniformity mo468803_G) := by
    have : @uniformity mo468803_G (fineUniformity mo468803_G) ≤
        @uniformity mo468803_G (mo468803_u1 ⊓ mo468803_u2) := hle
    exact this (Filter.mem_inf_of_right ht2 :
      t ∈ (@uniformity mo468803_G mo468803_u1 ⊓ @uniformity mo468803_G mo468803_u2))
  obtain ⟨U, hU, hsub⟩ := (hb.mem_iff).1 ht
  have hU' : U ∈ 𝓝 (Multiplicative.ofAdd (0 : ℝ)) := hU
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z : ℝ, |z| < δ → Multiplicative.ofAdd z ∈ U := by
    have : (fun z : ℝ => Multiplicative.ofAdd z) ⁻¹' U ∈ 𝓝 (0 : ℝ) := hU'
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨δ, hδ, fun z hz => h (show z ∈ Metric.ball (0 : ℝ) δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hz)⟩
  let x0 : ℝ := 1 / δ
  let a : mo468803_G := Multiplicative.ofAdd x0
  let b : mo468803_G := Multiplicative.ofAdd (x0 + δ / 2)
  have hab : (a, b) ∈ {p : mo468803_G × mo468803_G | p.1⁻¹ * p.2 ∈ U ∧ p.1 * p.2⁻¹ ∈ U} := by
    constructor
    · have := hball (δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
      convert this using 1
      show Multiplicative.ofAdd (-x0 + (x0 + δ / 2)) = _
      congr 1; ring
    · have := hball (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
      convert this using 1
      show Multiplicative.ofAdd (x0 + -(x0 + δ / 2)) = _
      congr 1; ring
  have := hsub hab
  simp only [t, Set.mem_ofPred_eq, Real.dist_eq] at this
  have e : (Multiplicative.toAdd a) ^ 2 - (Multiplicative.toAdd b) ^ 2 = -(1 + δ ^ 2 / 4) := by
    show x0 ^ 2 - (x0 + δ / 2) ^ 2 = _
    have : x0 * δ = 1 := by simp only [x0]; field_simp
    nlinarith
  rw [e, abs_neg, abs_of_pos (by positivity)] at this
  nlinarith
