import OMAStatements.S_mo_251864
import Mathlib

open OMA.S_mo_251864 Set
private def D : Set E := {p | ‖p.1‖ < 1 ∧ ‖p.1‖ * ‖p.2‖ < 1}
private def line (t : ℂ) : E := (0,t)
private theorem inD (t : ℂ) : line t ∈ D := by simp [line,D]
private theorem orig : (0 : E) ∈ D := inD 0
private theorem preserves (a : Aut D) : (a.f 0).1 = 0 := by
  let F := a.f ∘ line
  have hline : Differentiable ℂ line := by unfold line; fun_prop
  have hF : Differentiable ℂ F := differentiableOn_univ.mp (a.hf.comp hline.differentiableOn (fun x _ => inD x))
  have hm (t : ℂ) : ‖(F t).1‖ < 1 ∧ ‖(F t).1‖ * ‖(F t).2‖ < 1 := a.mf (inD t)
  have h1 (t : ℂ) : (F t).1 = (F 0).1 := by
    apply hF.fst.apply_eq_apply_of_bounded
    apply (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
    rintro _ ⟨x,rfl⟩
    simpa using (hm x).1
  change (F 0).1 = 0
  by_contra h
  have hp := norm_pos_iff.mpr h
  have h2 : (F 1).2 = (F 0).2 := by
    apply hF.snd.apply_eq_apply_of_bounded
    apply (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1 / ‖(F 0).1‖)).subset
    rintro _ ⟨x,rfl⟩
    simp only [Metric.mem_ball, dist_zero_right]
    apply (lt_div_iff₀ hp).2
    rw [mul_comm, ← h1 x]
    exact (hm x).2
  have eq : F 1 = F 0 := Prod.ext (h1 1) h2
  have e := congrArg a.g eq
  change a.g (a.f (line 1)) = a.g (a.f (line 0)) at e
  rw [a.gf (inD 1), a.gf (inD 0)] at e
  simpa [line] using e

private def chain (a b : Aut D) : Aut D where
  f := b.f ∘ a.f
  g := a.g ∘ b.g
  hf := b.hf.comp a.hf a.mf
  hg := a.hg.comp b.hg b.mg
  mf := b.mf.comp a.mf
  mg := a.mg.comp b.mg
  gf := by intro x hx; simp [b.gf (a.mf hx), a.gf hx]
  fg := by intro x hx; simp [a.fg (b.mg hx), b.fg hx]

theorem OMA.solution : type_of% @OMA.S_mo_251864.main := by
  have ho : IsOpen D := (isOpen_lt (continuous_fst.norm) continuous_const).inter (isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const)
  have hs : StarConvex ℝ (0 : E) D := by
    intro p hp a b ha hb hab
    have hle : b ≤ 1 := by linarith
    have hnorm (z : ℂ) : ‖b • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    simp only [smul_zero, zero_add]
    exact ⟨(hnorm _).trans_lt hp.1, (mul_le_mul (hnorm _) (hnorm _) (norm_nonneg _) (norm_nonneg _)).trans_lt hp.2⟩
  refine ⟨D, ho, (hs.isPathConnected orig).isConnected, ⟨0, orig, ?_⟩, ?_⟩
  · have negD : MapsTo (fun x : E => -x) D D := by intro x hx; simpa [D] using hx
    let a : Aut D := { f := Neg.neg, g := Neg.neg, hf := differentiable_id.neg.differentiableOn, hg := differentiable_id.neg.differentiableOn, mf := negD, mg := negD, gf := fun _ _ => neg_neg _, fg := fun _ _ => neg_neg _ }
    refine ⟨a, fun x _ => neg_neg x, neg_zero, univ, isOpen_univ, mem_univ _, ?_⟩
    intro x _ hx
    change -x = x at hx
    exact neg_eq_self.mp hx
  · rintro ⟨z,hz,hex⟩
    let w : E := ((2:ℂ)⁻¹,0)
    have hw : w ∈ D := by norm_num [w,D,norm_inv]
    obtain ⟨a,_,ha⟩ := hex 0 orig
    obtain ⟨b,hb,_⟩ := hex w hw
    have h := preserves (chain a b)
    change (b.f (a.f 0)).1 = 0 at h
    rw [ha,hb] at h
    norm_num [w] at h
