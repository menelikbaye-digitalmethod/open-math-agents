import OMAStatements.S_mo_348289
import Mathlib
theorem OMA.S_mo_348289.aux_chord (a b : ℝ) :
    (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

theorem OMA.S_mo_348289.aux_dist (s t : ℝ) :
    dist (OMA.S_mo_348289.γ s) (OMA.S_mo_348289.γ t) =
      Real.sqrt (54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [OMA.S_mo_348289.γ, Fin.sum_univ_four, Real.dist_eq, sq_abs]
  simp
  have h1 := OMA.S_mo_348289.aux_chord s t
  have h2 := OMA.S_mo_348289.aux_chord (2 * s) (2 * t)
  have h3 : Real.cos (2 * s - 2 * t) = 2 * Real.cos (s - t) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  rw [h3] at h2
  linear_combination 25 * h1 + h2

theorem OMA.solution : type_of% @OMA.S_mo_348289.main := by
  constructor
  · intro s t s' t'
    rw [OMA.S_mo_348289.aux_dist, OMA.S_mo_348289.aux_dist]
    unfold OMA.S_mo_348289.dγ
    have hc1 := Real.neg_one_le_cos (s - t)
    have hc2 := Real.cos_le_one (s - t)
    have hc3 := Real.neg_one_le_cos (s' - t')
    have hc4 := Real.cos_le_one (s' - t')
    set c := Real.cos (s - t)
    set c' := Real.cos (s' - t')
    have h29 : Real.sqrt 29 ≠ 0 := by positivity
    rw [Real.sqrt_inj (by nlinarith) (by nlinarith), mul_right_inj' h29]
    constructor
    · intro h
      have : c = c' := by
        have : (c - c') * (50 + 4 * (c + c')) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · nlinarith
      rw [this]
    · intro h
      have : c = c' := by
        rw [← Real.cos_arccos hc1 hc2, ← Real.cos_arccos hc3 hc4, h]
      rw [this]
  · rintro ⟨P, hdim, hP⟩
    set γ := OMA.S_mo_348289.γ
    let w : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
      ![γ Real.pi -ᵥ γ 0, γ (Real.pi / 2) -ᵥ γ (-(Real.pi / 2)), γ (Real.pi / 2) -ᵥ γ 0]
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hg
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hg
      have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hg
      have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
      simp [w, γ, OMA.S_mo_348289.γ, Fin.sum_univ_three, hpi] at e0 e1 e3
      have e3' : g 2 = 0 := by
        rcases e3 with h | h
        · exact h
        · norm_num at h
      intro i
      fin_cases i <;> simp <;> linarith
    have hspan : Submodule.span ℝ (Set.range w) ≤ P.direction := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact AffineSubspace.vsub_mem_direction (hP _) (hP _)
    have h3 := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at h3
    simp at h3
    omega

