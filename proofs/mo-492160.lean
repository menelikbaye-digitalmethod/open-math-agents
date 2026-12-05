import OMAStatements.S_mo_492160
import Mathlib
open MeasureTheory OMA.S_mo_492160
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_492160.main := by
  classical
  intro n d hn hd ρ
  constructor
  · rintro ⟨ψ, hL, hp, ha, hρ⟩
    have hi := hL.integrable_sq
    have he : ρ = fun x => ψ x ^ 2 / (∫ y, ψ y ^ 2) := funext hρ
    refine ⟨he ▸ hi.div_const _, ?_, ?_, ?_, ?_⟩
    · rw [he, integral_div, div_self hp.ne']
    · intro x; rw [hρ]; positivity
    · intro s x; rw [hρ, hρ, ha]; rcases Int.units_eq_one_or s.sign with h|h <;> simp [h]
    · intro x hx
      obtain ⟨i,j,hij,hnij⟩ := Function.not_injective_iff.mp hx
      have heq : x ∘ Equiv.swap i j = x := by
        funext k; by_cases a : k = i <;> by_cases b : k = j <;> simp_all [Equiv.swap_apply_def, Function.comp_def]
      have h := ha (Equiv.swap i j) x
      rw [heq, Equiv.Perm.sign_swap hnij] at h
      simp at h
      simp [hρ, show ψ x = 0 by linarith]
  · rintro ⟨hi,hnorm,hpos,hs,hz⟩
    obtain ⟨f,hf⟩ := exists_measurableEmbedding_real (Fin d → ℝ)
    let D : X n d → ℝ := fun x => (Matrix.vandermonde (f ∘ x)).det
    have hm : Measurable D := by
      unfold D; simp only [Matrix.det_apply, Matrix.vandermonde_apply, Function.comp_apply]; fun_prop (disch := exact hf.measurable)
    let ψ : X n d → ℝ := fun x => D x / |D x| * Real.sqrt (ρ x)
    have hsq : ∀ x, ψ x ^ 2 = ρ x := by
      intro x
      by_cases h : D x = 0
      · have hx : ¬ Function.Injective x := fun h' => (Matrix.det_vandermonde_ne_zero_iff.mpr (hf.injective.comp h')) h
        simp [ψ,h,hz x hx]
      · simp [ψ,mul_pow,div_pow,sq_abs, h,Real.sq_sqrt (hpos x)]
    have hI : (∫ x, ψ x ^ 2) = 1 := by simpa only [hsq] using hnorm
    refine ⟨ψ, ?_, by rw [hI]; norm_num, ?_, by simp [hsq,hnorm]⟩
    · apply (memLp_two_iff_integrable_sq ?_).2
      · simpa only [hsq] using hi
      · exact (hm.div hm.abs).aestronglyMeasurable.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    · intro s x
      have he : D (x ∘ s) = (s.sign : ℤ) * D x := Matrix.det_permute s (Matrix.vandermonde (f ∘ x))
      dsimp only [ψ]; rw [he,hs]; rcases Int.units_eq_one_or s.sign with h|h <;> simp [h] <;> ring
