import OMAStatements.S_mo_383674
import Mathlib
open OMA.S_mo_383674 MeasureTheory Set
private lemma mass : len.real univ = 1 := by simp [len, Measure.real, Real.volume_Ioo]
private lemma constancy (m : Fin 3 → ℝ → ℝ) (hm : ∀ i, Integrable (m i) len) (hs : stationary m) (i : Fin 3) : m i =ᵐ[len] fun _ => ∫ t, m i t ∂len := by
  classical
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hm i) (integrable_const _)
  intro s hme hfin
  let a := len.real s
  let f := fun t : ℝ => s.indicator (fun _ => (1:ℝ)) t - a
  have hf : Measurable f := (measurable_const.indicator hme).sub measurable_const
  have hi : Integrable (s.indicator (fun _ : ℝ => (1:ℝ))) len := (integrable_const _).indicator hme
  have hz : ∫ t, f t ∂len = 0 := by simp [f, integral_sub hi (integrable_const _), integral_indicator hme, mass, a]
  let g := fun (j : Fin 3) (t : ℝ) => if j = i then f t else 0
  have H := hs g (by intro j; by_cases h : j = i <;> simp [g,h,hf,measurable_const]) ⟨1 + |a|, by intro j t; by_cases h : j = i <;> by_cases ht : t ∈ s <;> simp [g,f,h,ht] <;> grind [abs_le, le_abs_self, neg_le_abs]⟩ (by dsimp [g]; split_ifs <;> simp [hz])
  have he : (∫ t, m i t * f t ∂len) = 0 := by
    convert H using 1
    symm
    rw [Finset.sum_eq_single i]
    · simp [g]
    · intro j _ hj; simp [g,hj]
    · simp
  have hfun : (fun t => m i t * f t) = fun t => s.indicator (m i) t - m i t * a := by funext t; by_cases h : t ∈ s <;> simp [f,h,mul_sub]
  rw [hfun, integral_sub ((hm i).indicator hme) ((hm i).mul_const a), integral_indicator hme, integral_mul_const] at he
  simpa [a, mul_comm] using sub_eq_zero.mp he
 theorem OMA.solution : type_of% @OMA.S_mo_383674.main := by
  refine ⟨fun i _ => (![1,1,Real.sqrt 2] : Fin 3 → ℝ) i, ⟨1, by norm_num, ?_⟩, fun i => integrable_const _, ?_, ?_⟩
  · intro i t; fin_cases i <;> norm_num
  · intro g _ _ h; simpa [Fin.sum_univ_three, integral_const_mul] using h
  · intro ⟨m,hm,hn,hp,hs⟩
    have hn' (i : Fin 3) : ∃ n : ℕ, (∫ t, m i t ∂len) = n := by
      haveI : NeZero len := ⟨fun h => by simpa [h, Measure.real] using mass⟩
      obtain ⟨t,ht,nu,hu⟩ := ((constancy m hm hs i).and (hn i)).exists
      exact ⟨nu,ht.symm.trans hu⟩
    obtain ⟨n,hn0⟩ := hn' 0
    obtain ⟨k,hk⟩ := hn' 2
    let g : Fin 3 → ℝ → ℝ := fun i _ => ![-Real.sqrt 2,0,1] i
    have H := hs g (fun _ => measurable_const) ⟨2, by intro i t; fin_cases i <;> norm_num [g,abs_of_nonneg (Real.sqrt_nonneg _)]⟩ (by simp [g])
    simp [g, Fin.sum_univ_three, integral_mul_const,hn0,hk] at H
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two (k:ℤ) (n:ℤ) (by exact_mod_cast (show n ≠ 0 by intro e; simp [e] at hn0; linarith))
    push_cast
    apply (eq_div_iff (by linarith : (n:ℝ) ≠ 0)).2
    linarith
