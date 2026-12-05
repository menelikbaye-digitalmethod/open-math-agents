import OMAStatements.S_arxiv_1901_08393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial x d c C hc hC hsym henergy hload hdiscrete hex hgal
  obtain ⟨w, hw, hlw⟩ := hload
  have hd0 : d ≠ 0 := by
    intro h
    apply hlw
    rw [← hgal w hw, h]
    simp
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hdd : energy d d = load d := hgal d hdiscrete
  have hloadpos : 0 < load d := by
    have := (henergy d).1
    have : 0 < c * ‖d‖ ^ 2 := by positivity
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : energy (x - d) (x - d) = load x - load d := by
    have h1 : energy x x = load x := hex x
    have h2 : energy x d = load d := hex d
    have h3 : energy d x = load d := by rw [hsym]; exact h2
    simp only [map_sub, LinearMap.sub_apply]
    rw [h1, h2, h3, hdd]
    ring
  have hnn : 0 ≤ energy (x - d) (x - d) := by
    have := (henergy (x - d)).1
    have : 0 ≤ c * ‖x - d‖ ^ 2 := by positivity
    linarith
  unfold OMA.S_arxiv_1901_08393.capacity
  refine ⟨by positivity, ?_, ?_, (henergy (x - d)).1, (henergy (x - d)).2⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · rw [key]
    field_simp
