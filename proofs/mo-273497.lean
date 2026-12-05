import OMAStatements.S_mo_273497
import Mathlib
open Filter Topology OMA.S_mo_273497
private theorem ads {f : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ f p) : AnalyticAt ℂ (dslope f p) p := by
 have hm : {x | DifferentiableAt ℂ f x} ∈ 𝓝 p := Complex.analyticAt_iff_eventually_differentiableAt.mp h
 apply DifferentiableOn.analyticAt _ hm
 apply (Complex.differentiableOn_dslope hm).2
 exact fun x (hx : DifferentiableAt ℂ f x) => hx.differentiableWithinAt
private theorem ja {D : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ D p) (i : ℕ) : AnalyticAt ℂ (jet p D i) p := by
 induction i with
 | zero => exact analyticAt_const
 | succ i ih => exact ads (ih.sub (analyticAt_const.mul h))
private theorem step (D : ℂ → ℂ) (p z : ℂ) (hz : z ≠ p) (hd : D p ≠ 0) (i : ℕ) : jet p D i z = jet p D i p / D p * D z + (z-p)*jet p D (i+1) z := by
 rw [jet, dslope_of_ne _ hz, slope_def_field]; field_simp [sub_ne_zero.mpr hz,hd]; ring
private theorem expand (D : ℂ → ℂ) (p z : ℂ) (hz : z ≠ p) (hd : D p ≠ 0) (i : ℕ) : (1:ℂ) = (∑ j ∈ Finset.range i, jet p D j p / D p * D z * (z-p)^j) + (z-p)^i * jet p D i z := by
 induction i with
 | zero => simp [jet]
 | succ i ih => rw [ih, Finset.sum_range_succ, step D p z hz hd i, pow_succ]; ring
theorem OMA.solution : type_of% @OMA.S_mo_273497.main := by
 intro f s p a w k hf ha hf' hw hs hs2 D
 have hs0 : s p ≠ 0 := by intro h; apply hf'; rw [← hs2.self_of_nhds,h]; norm_num
 have hd : AnalyticAt ℂ D p := (((ads hf).pow _).mul hs).mul (analyticAt_id.sub analyticAt_const)
 have hd0 : D p ≠ 0 := by dsimp [D]; simp [dslope_same,hf',hs0,Ne.symm hw,sub_ne_zero]
 refine ⟨fun z => jet p D (k+1) z / D z,(ja hd _).div hd hd0, ?_⟩
 filter_upwards [self_mem_nhdsWithin, (hd.continuousAt.eventually_ne hd0).filter_mono nhdsWithin_le_nhds] with z hz hdz
 have hn : z ≠ p := hz
 have hx := sub_ne_zero.mpr hn
 have he : (f z-a)^(k+1)*s z*(z-w) = (z-p)^(k+1)*D z := by
  dsimp [D]; rw [dslope_of_ne _ hn,slope_def_field,← ha,div_pow]; field_simp
 have key (i : ℕ) (hi : i ≤ k+1) : jet p D i p / D p / (z-p)^(k+1-i) * ((z-p)^(k+1)*D z) = jet p D i p / D p * D z * (z-p)^i := by
  have heq : (z-p)^(k+1) = (z-p)^(k+1-i)*(z-p)^i := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [heq]; field_simp
 rw [he, div_eq_iff (mul_ne_zero (pow_ne_zero _ hx) hdz), expand D p z hn hd0 (k+1), Finset.sum_range_succ, add_mul, add_mul, Finset.sum_mul]
 rw [Finset.sum_congr rfl (fun i hi => key i (by have := Finset.mem_range.mp hi; omega))]
 simp only [add_assoc,add_right_inj]
 rw [pow_succ]; field_simp <;> ring
