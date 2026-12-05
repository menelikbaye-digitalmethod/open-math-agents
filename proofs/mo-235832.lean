import OMAStatements.S_mo_235832
import Mathlib
open OMA.S_mo_235832

private theorem en_rot {n : ℕ} (b : Fin n → ℕ) (t : ℂ) (ht : ‖t‖ = 1) (w : V n) :
    energy b (fun i => t ^ b i * w i) = energy b w := by
  simp [energy, ← Complex.sq_norm, norm_mul, norm_pow, ht]

theorem OMA.solution : type_of% @OMA.S_mo_235832.main := by
  intro n a hn ha b hb c hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  constructor
  · intro p hp hp0
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (p.1 / (‖p.1‖ : ℂ)) ha
    have hpN : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
    have htN : ‖t‖ ^ a = 1 := by rw [← norm_pow, ht, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpN, div_self hpN.ne']
    have htu : ‖t‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one ha.ne').mp (by simpa using htN)
    let w : V n := fun i => t⁻¹ ^ b i * p.2 i
    have he : energy b w = energy b p.2 := en_rot b t⁻¹ (by simp [htu]) _
    have hsq := Complex.sq_norm p.1
    unfold moment at hp
    have hh : (c - energy b w) / a = ‖p.1‖ ^ 2 := by rw [he]; apply (div_eq_iff ha'.ne').2; nlinarith
    refine ⟨t,w,htu,by rw [he]; nlinarith [mul_pos ha' (sq_pos_of_pos hpN)], ?_⟩
    apply Prod.ext
    · change t^a * ↑(Real.sqrt _) = p.1
      rw [hh, Real.sqrt_sq (norm_nonneg _), ht, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpN.ne')]
    · funext i
      have ht0 : t ≠ 0 := by intro e; simp [e] at htu
      simp [rotate, slice, w, inv_pow, ← mul_assoc, ht0]
  constructor
  · intro w hw
    have hh := div_pos (sub_pos.mpr hw) ha'
    constructor
    · simp only [moment, slice, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hh.le]; field_simp; ring
    · intro u v
      have he : DifferentiableAt ℝ (energy b) w := by unfold energy; simp only [Complex.normSq_apply]; fun_prop
      have hd : DifferentiableAt ℝ (fun x : V n => Real.sqrt ((c - energy b x) / a)) w := by fun_prop (disch := exact hh.ne')
      have h := (Complex.ofRealCLM.hasFDerivAt.comp w hd.hasFDerivAt).prodMk (hasFDerivAt_id w)
      rw [show fderiv ℝ (slice a b c) w = _ from h.fderiv]
      simp [ambient, Complex.mul_im]
  · intro w w' t hw hw' ht
    have hh := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hw) ha')
    have hh' := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hw') ha')
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change t^a * ↑(Real.sqrt ((c-energy b w)/a)) = ↑(Real.sqrt ((c-energy b w')/a)) at h1
      have e := congrArg norm h1
      simp only [norm_mul, norm_pow, ht, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, abs_of_pos hh'] at e
      rw [← e] at h1
      refine ⟨(mul_eq_right₀ (Complex.ofReal_ne_zero.mpr hh.ne')).1 h1, fun i => (congrFun h2 i).symm⟩
    · rintro ⟨h1,h2⟩
      have he : energy b w' = energy b w := by rw [show w' = _ from funext h2]; exact en_rot b t ht w
      exact Prod.ext (by simp [rotate,slice,h1,he]) (funext fun i => (h2 i).symm)
