import OMAStatements.S_mo_438191
import Mathlib
open Set Filter Topology OMA.S_mo_438191
noncomputable section

private def u (x : ℝ) := |x| + x^2/2
private abbrev D := Ioo (-1 : ℝ) 1

private theorem hold : holderBound D u 1 2 := by
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  simp only [Real.rpow_one,u]
  have h : |x+y| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))
  have h'' := abs_abs_sub_abs_le_abs_sub x y
  calc
    _ = |(|x|-|y|) + (x-y)*(x+y)/2| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [abs_div, abs_mul]; norm_num; linarith

private theorem visc : subsol D u 1 := by
  intro x hx p q ht
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp ht
  have hp := hh (y := x+r/2) (by rw [Real.dist_eq]; simp only [add_sub_cancel_left,abs_of_pos (by positivity : 0 < r/2)]; linarith)
  have hm := hh (y := x-r/2) (by rw [Real.dist_eq]; rw [show x-r/2-x = -(r/2) by ring,abs_neg,abs_of_pos (by positivity : 0 < r/2)]; linarith)
  have ha := abs_add_le (x+r/2) (x-r/2)
  rw [show x+r/2+(x-r/2) = 2*x by ring,abs_mul] at ha
  norm_num at ha
  unfold u at hp hm
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (sq_pos_of_pos hr)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438191.main) := by
  intro H
  obtain ⟨v,hv,_,B,hB,K,hK,hBK,_,hclose⟩ := H D isOpen_Ioo (Metric.isBounded_Ioo (-1 : ℝ) 1) (isConnected_Ioo (by norm_num)) 1 1 u (by norm_num) le_rfl (by norm_num) ⟨2,by norm_num,hold⟩ visc (1/2) (by norm_num)
  have h0 : (0:ℝ) ∈ D := ⟨by norm_num,by norm_num⟩
  have dv := ((hv 0 h0).contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by norm_num)
  have lower (x : ℝ) (hx : x ∈ D) : |x|/2 ≤ v x - v 0 := by
    have h := (abs_le.mp (hclose x hx 0 h0)).2
    simp only [u, Real.rpow_one, sub_zero,abs_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,add_zero,zero_sub] at h
    nlinarith [mul_nonneg (show 0 ≤ 1/2-K by linarith) (abs_nonneg x),sq_nonneg x]
  have slope (s : ℝ) (hs : ∀ x : ℝ, s*x ≤ |x|/2) : deriv v 0 - s = 0 := by
    have hm : IsLocalMin (fun x => v x - s*x) 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx
      change v 0 - s*0 ≤ v x - s*x
      linarith [hs x,lower x hx]
    simpa using hm.hasDerivAt_eq_zero (dv.hasDerivAt.sub ((hasDerivAt_id (0:ℝ)).const_mul s))
  have hp := slope (1/2) (fun x => by linarith [le_abs_self x])
  have hm := slope (-1/2) (fun x => by linarith [neg_le_abs x])
  linarith
