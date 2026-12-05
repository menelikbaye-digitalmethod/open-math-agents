import OMAStatements.S_mo_248809
import Mathlib
open OMA.S_mo_248809 MeasureTheory
private theorem conserved {n : ℕ} {H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {q p : ℝ → Fin n → ℝ} (h : Traj H q p) (t : ℝ) : H (q t) (p t) = H (q 0) (p 0) := by
  have dh : ∀ s, HasDerivAt (fun r => H (q r) (p r)) 0 s := by
    intro s
    obtain ⟨u,v,D,hd,hD,hq,hp⟩ := h s
    have hh := hd.comp_hasDerivAt s (hq.prodMk hp)
    have hz : D (v,-u) = 0 := by
      rw [hD]
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Pi.neg_apply]
      ring
    rw [hz] at hh
    exact hh
  exact is_const_of_deriv_eq_zero (fun s => (dh s).differentiableAt) (fun s => (dh s).deriv) t 0
theorem OMA.solution : type_of% @OMA.S_mo_248809.main := by
  intro n hn ω K hw hc hp hh q p tr a ha hne
  dsimp only
  have law (t : ℝ) : avg ω K (q t) (a • p t) = a * avg ω K (q 0) (p 0) + (a-1)/ω (q t) := by
    rw [← conserved tr t]
    unfold avg
    have hf : Continuous (fun φ => (K (q t) φ (p t) 0 - 1) / ω (q t)) := ((hc _ _ _).sub continuous_const).div_const _
    have eqf : (fun φ => (K (q t) φ (a • p t) 0 - 1) / ω (q t)) = fun φ => a * ((K (q t) φ (p t) 0 - 1) / ω (q t)) + (a-1)/ω (q t) := by
      funext φ
      have h := hh (q t) φ (p t) 0 a ha
      rw [mul_zero] at h
      rw [h]
      ring
    have hc1 : Continuous (fun φ => a * ((K (q t) φ (p t) 0 - 1) / ω (q t))) := continuous_const.mul hf
    have hc2 : Continuous (fun _ : ℝ => (a-1)/ω (q t)) := continuous_const
    rw [eqf, intervalIntegral.integral_add (hc1.intervalIntegrable 0 (2*Real.pi)) (hc2.intervalIntegrable 0 (2*Real.pi)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hw]
    <;> ring
  refine ⟨law, ?_, ?_⟩
  · constructor
    · rintro ⟨e,he⟩ t
      have h := (he t).trans (he 0).symm
      rw [law t, law 0] at h
      have hd := add_left_cancel h
      field_simp [hw] at hd
      exact hd.symm
    · intro h
      exact ⟨_, fun t => by rw [law t,h t]⟩
  · rintro ⟨t,ht⟩ tr'
    have h := conserved tr' t
    change avg ω K (q t) (a • p t) = avg ω K (q 0) (a • p 0) at h
    rw [law t, law 0] at h
    have hd := add_left_cancel h
    field_simp [hw] at hd
    exact ht hd.symm
