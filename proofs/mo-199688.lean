import OMAStatements.S_mo_199688
import Mathlib
open OMA.S_mo_199688 Real Set
namespace Example199688
abbrev A : Fin 3 → Fin 2 → ℤ := ![![0,0], ![1,0], ![0,1]]
theorem emb : Embedded A := by
  rw [Embedded, eq_top_iff]
  intro z _
  have e (i : Fin 3) : A i - A 0 ∈ Submodule.span ℤ {z | ∃ i j, z = A i - A j} := Submodule.subset_span ⟨i,0,rfl⟩
  have h := Submodule.add_mem _ (Submodule.smul_mem _ (z 0) (e 1)) (Submodule.smul_mem _ (z 1) (e 2))
  convert h using 1
  ext i; fin_cases i <;> simp [A]
abbrev U : Fin 3 → ℝ := ![4,1,1]
abbrev V : Fin 3 → ℝ := ![0,3,-3]
noncomputable def Y (j : Fin 3) (t : ℝ) := U j * cos t + V j * sin t
noncomputable def X (t : ℝ) : Rn 2 := ![log ((1+3*tan t)/4),log ((1-3*tan t)/4)]
theorem acc (j : Fin 3) (t : ℝ) : deriv (deriv (Y j)) t = -Y j t := by
  have h : deriv (Y j) = (fun t => U j * -sin t + V j * cos t) := funext fun t => (((hasDerivAt_cos t).const_mul _).add ((hasDerivAt_sin t).const_mul _)).deriv
  rw [h]
  trans U j * -cos t + V j * -sin t
  · exact (((hasDerivAt_sin t).neg.const_mul (U j)).add ((hasDerivAt_cos t).const_mul (V j))).deriv
  · unfold Y; ring
theorem geo : Geodesic A (Ioo (-arctan (1/3)) (arctan (1/3))) X := by
  refine ⟨Y,18,by norm_num,?_⟩
  intro t ht
  have hp := arctan_lt_pi_div_two (1/3)
  have ht' : t ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc := cos_pos_of_mem_Ioo ht'
  have ht1 : - (1/3 : ℝ) < tan t := by
    rw [← tan_arctan (-(1/3 : ℝ))]; apply strictMonoOn_tan (arctan_mem_Ioo _) ht'; simpa using ht.1
  have ht2 : tan t < 1/3 := by
    rw [← tan_arctan (1/3 : ℝ)]; exact strictMonoOn_tan ht' (arctan_mem_Ioo _) ht.2
  have htr : tan t * cos t = sin t := by rw [tan_eq_sin_div_cos]; field_simp
  have normY : (∑ j, (Y j t)^2) = 18 := by
    simp [Y,U,V, Fin.sum_univ_succ]; nlinarith [sin_sq_add_cos_sq t]
  refine ⟨fun j => by unfold Y; fun_prop, ⟨4*cos t, by positivity, ?_⟩, normY, ?_⟩
  · intro j; fin_cases j <;> simp [Y,U,V, pairing, A, X, Fin.sum_univ_succ, Real.exp_log (show 0 < (1+3*tan t)/4 by linarith), Real.exp_log (show 0 < (1-3*tan t)/4 by linarith)] <;> nlinarith
  · intro v
    let q := (∑ k, (Y k t)^2 * pairing (A k) v)/18
    change (∑ j, deriv (deriv (Y j)) t * Y j t * (pairing (A j) v - q)) = 0
    simp_rw [acc, show ∀ j, -(Y j t) * Y j t * (pairing (A j) v - q) = -((Y j t)^2 * pairing (A j) v) + (Y j t)^2*q by intro j; ring]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib, ← Finset.sum_mul,normY]; unfold q; ring
end Example199688
open Example199688 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199688.main) := by
  intro h
  have hpos : 0 < arctan (1/3 : ℝ) := arctan_pos.mpr (by norm_num)
  obtain ⟨p,v,hline⟩ := h 2 3 (by decide) (by decide) A emb _ _ (by linarith) X geo
  let b := arctan (1/6 : ℝ)
  have hb : b < arctan (1/3) := arctan_strictMono (by norm_num)
  have hb0 : 0 < b := arctan_pos.mpr (by norm_num)
  obtain ⟨s,hs⟩ := hline 0 ⟨by linarith, hpos⟩
  obtain ⟨u,hu⟩ := hline b ⟨by linarith,hb⟩
  obtain ⟨w,hw⟩ := hline (-b) ⟨by linarith,by linarith⟩
  have det : (X b 0-X 0 0)*(X (-b) 1-X 0 1) - (X b 1-X 0 1)*(X (-b) 0-X 0 0) = 0 := by rw [hs,hu,hw]; simp; ring
  norm_num [X,b,Real.tan_neg,Real.tan_arctan] at det
  have h1 := Real.strictMonoOn_log (show (1/8:ℝ) ∈ Ioi 0 by norm_num) (show (3/8:ℝ) ∈ Ioi 0 by norm_num) (by norm_num : (1/8:ℝ)<3/8)
  have h2 := Real.strictMonoOn_log (show (3/8* (1/8):ℝ) ∈ Ioi 0 by norm_num) (show ((1/4)*(1/4):ℝ) ∈ Ioi 0 by norm_num) (by norm_num : (3/8*(1/8):ℝ)<(1/4)*(1/4))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at h2
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
