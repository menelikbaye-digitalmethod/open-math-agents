import OMAStatements.S_mo_263405
import Mathlib
open MeasureTheory Set Filter OMA.S_mo_263405

theorem OMA.solution : type_of% @OMA.S_mo_263405.main := by
  intro n hn A _ _ σ _ nd W hu U hU hi
  haveI : Nonempty (Fin (2*n)) := ⟨⟨0, by omega⟩⟩
  have hw : AEStronglyMeasurable W volume := by
    have hc : Continuous (fun x : H n => ((Real.exp (-‖x‖^2 / 2) : ℂ))⁻¹) := by fun_prop (disch := simp)
    have Hm := hc.aestronglyMeasurable (μ := volume) |>.smul hi.aestronglyMeasurable
    apply Hm.congr
    filter_upwards with x
    change (↑(Real.exp (-‖x‖^2 / 2)) : ℂ)⁻¹ • ((↑(Real.exp (-‖x‖^2 / 2)) : ℂ) • W x) = W x
    simp [smul_smul]
  have sep (x y : H n) (hne : x ≠ y) : 1 ≤ dist (W x) (W y) := by
    obtain ⟨k,hk⟩ := nd (x-y) (sub_ne_zero.mpr hne)
    let t := (Real.pi / σ k (x-y)) • k
    have ht : σ t x = Real.pi + σ t y := by
      have h : σ t (x-y) = Real.pi := by simp only [t,map_smul,LinearMap.smul_apply,smul_eq_mul]; field_simp
      rw [map_sub] at h
      linarith
    let c := Complex.exp ((σ t y : ℂ) * Complex.I)
    have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp]
    have hh : Complex.exp ((σ t x : ℂ) * Complex.I) = -c := by rw [ht, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; simp [c]
    have hd := (U t).isometry.dist_eq (W x) (W y)
    change dist (U t (W x)) (U t (W y)) = _ at hd
    have heq : -(c • W x) - c • W y = -(c • (W x + W y)) := by rw [smul_add]; abel
    rw [hU,hU,hh,dist_eq_norm, neg_smul, heq, norm_neg, norm_smul,hc,one_mul] at hd
    have htr := norm_add_le (W x + W y) (W x - W y)
    have he : W x + W y + (W x - W y) = (2:ℂ) • W x := by rw [two_smul]; abel
    rw [he,norm_smul,hu,hd, ← dist_eq_norm] at htr
    norm_num at htr
    linarith
  obtain ⟨s,⟨d,hd,hcl⟩,hs⟩ := hw.isSeparable_ae_range
  let T := {x | W x ∈ s}
  have hnear (x : T) : ∃ z : d, dist (W x) z < 1/2 := by
    obtain ⟨z,hz,h⟩ := Metric.mem_closure_iff.mp (hcl x.property) (1/2) (by norm_num)
    exact ⟨⟨z,hz⟩,h⟩
  choose f hf using hnear
  have hinj : Function.Injective f := by
    intro x y h
    by_contra hne
    have h1 := sep x y (fun e => hne (Subtype.ext e))
    have h2 := dist_triangle (W x) (f x : A) (W y)
    rw [h, dist_comm (f y : A) (W y)] at h2
    have hx := hf x
    rw [h] at hx
    linarith [hf y]
  haveI : Countable d := hd.to_subtype
  haveI : Countable T := hinj.countable
  have hct : T.Countable := inferInstanceAs (Countable T)
  have hzero := hct.measure_zero volume
  have hout : ∀ᵐ x ∂volume, x ∉ T := by simpa [ae_iff] using hzero
  exact (hs.and hout).exists.elim fun _ h => h.2 h.1
