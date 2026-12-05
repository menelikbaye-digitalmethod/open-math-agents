import OMAStatements.S_mo_461639
import Mathlib
open MeasureTheory Set OMA.S_mo_461639
private noncomputable def G (p : P) : ℝ := p.1^2/2 + p.2^2/200 + (3*p.2^2-2*p.2^3)*p.1^2*(1-p.1)^2
private lemma component (p v : P) : fderiv ℝ G p v = p.1*v.1 + p.2*v.2/100 + (6*p.2-6*p.2^2)*v.2*p.1^2*(1-p.1)^2 + (3*p.2^2-2*p.2^3)*(2*p.1*(1-p.1)^2-2*p.1^2*(1-p.1))*v.1 := by
 have X := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
 have Y := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
 let C := fun c : ℝ => hasFDerivAt_const (𝕜 := ℝ) c p
 have hd := (((X.pow 2).mul (C (2:ℝ)⁻¹)).add ((Y.pow 2).mul (C (200:ℝ)⁻¹))).add (((((C 3).mul (Y.pow 2)).sub ((C 2).mul (Y.pow 3))).mul (X.pow 2)).mul (((C 1).sub X).pow 2))
 unfold G
 simp only [div_eq_mul_inv] 

 have hh := congrArg (fun q : P →L[ℝ] ℝ => q v) hd.fderiv
 refine hh.trans ?_
 simp <;> ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461639.main) := by
 intro H
 obtain ⟨u,⟨K,hK⟩,hu,he,hb⟩ := H (1/100) G (fun x => 4*(x-1/2)^3+1/2) (by norm_num) (by unfold G; fun_prop) (by fun_prop) (by intro x y h; dsimp; have hc := (show Odd 3 by decide).strictMono_pow (R := ℝ) (sub_lt_sub_right h (1/2)); linarith) (by norm_num) (by norm_num) (by intro t ht; unfold grad; simp only [component]; refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> dsimp <;> ring)
 have ha := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := volume) hb
 have hpos : 0 < volume (Ioo (1/3:ℝ) (2/3)) := IsOpen.measure_pos volume isOpen_Ioo ⟨1/2,by norm_num,by norm_num⟩
 have hex : ∃ x ∈ Ioo (1/3:ℝ) (2/3), (∀ᵐ t : ℝ, (x,t) ∈ box → DifferentiableAt ℝ u (x,t) ∧ grad u (x,t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/100)) := by
  by_contra hn
  apply hpos.ne'
  apply measure_mono_null _ (ae_iff.mp ha)
  intro x hx
  exact fun hg => hn ⟨x,hx,hg⟩
 obtain ⟨x,hx,hgood⟩ := hex
 let L : ℝ → P := fun t => (x,t)
 have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
 have hl : LipschitzWith 1 L := by intro t s; simp [L,Prod.edist_eq]
 have hi : MapsTo L (uIcc 0 1) (closure box) := by
  intro t ht
  simp only [box, closure_prod_eq, closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  exact ⟨⟨hx'.1.le,hx'.2.le⟩, by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht⟩
 have ac := (hK.comp hl.lipschitzOnWith hi).absolutelyContinuousOnInterval
 have hh : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), deriv (u ∘ L) t ≤ 1/100 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have neq (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by rw [ae_iff]; simpa using (measure_singleton c : volume {c} = 0)
  filter_upwards [hgood, neq 0, neq 1] with t ht h0 h1 hm
  obtain ⟨hd,hb'⟩ := ht ⟨hx',lt_of_le_of_ne hm.1 h0.symm,lt_of_le_of_ne hm.2 h1⟩
  have d : HasDerivAt L ((0,1):P) t := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  rw [(hd.hasFDerivAt.comp_hasDerivAt t d).deriv]
  exact hb'.2.2
 have bound := intervalIntegral.integral_mono_ae_restrict (by norm_num : (0:ℝ) ≤ 1) ac.intervalIntegrable_deriv intervalIntegrable_const hh
 rw [ac.integral_deriv_eq_sub] at bound
 have e0 := he (x := L 0) (by simp [L,box])
 have e1 := he (x := L 1) (by simp [L,box])
 simp only [Function.comp_apply,e0,e1] at bound
 norm_num [L,G] at bound
 have hp : (1/3:ℝ)^2 ≤ x^2 := by nlinarith [hx.1, sq_nonneg (x-1/3)]
 have hq : (1/3:ℝ)^2 ≤ (1-x)^2 := by nlinarith [hx.2, sq_nonneg (2/3-x)]
 nlinarith [mul_le_mul hp hq (by positivity) (sq_nonneg x)]
