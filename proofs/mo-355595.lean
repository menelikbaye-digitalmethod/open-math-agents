import OMAStatements.S_mo_355595
import Mathlib
open Set MeasureTheory OMA.S_mo_355595
private def box1 : Set (E 0) := Set.pi univ (fun _ => Ioo 0 1)
private lemma volbox : volume box1 = 1 := by simp [box1, volume_pi_pi, Real.volume_Ioo, Fin.prod_univ_one]
private lemma db (M : ℝ) (i : Fin 1) (x : E 0) : D (fun z : E 0 => M * z 0 ^ 2) i x = 2*M*x 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  unfold D
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have h := (((hasDerivAt_const (0:ℝ) (x 0)).add (hasDerivAt_id (0:ℝ))).pow 2).const_mul M
  convert h.deriv using 1 <;> simp <;> ring
private lemma ddb (M : ℝ) (i j : Fin 1) (x : E 0) : D (D (fun z : E 0 => M * z 0 ^ 2) i) j x = 2*M := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [show D (fun z : E 0 => M*z 0^2) i = (fun z : E 0 => 2*M*z 0) from funext (db M i)]
  unfold D
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have h := ((hasDerivAt_const (0:ℝ) (x 0)).add (hasDerivAt_id (0:ℝ))).const_mul (2*M)
  convert h.deriv using 1 <;> simp
private lemma boxdom : domain box1 := by
  refine ⟨isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo), ⟨⟨fun _ => 1/2, ?_⟩, ?_⟩⟩
  · intro i hi; constructor <;> norm_num
  · exact (convex_pi (𝕜 := ℝ) (fun i hi => convex_Ioo 0 1)).isPreconnected
private lemma boxcomp : IsCompact (closure box1) := by
  have hc : IsCompact (univ.pi (fun _ : Fin 1 => Icc (0:ℝ) 1)) := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx i hi
  exact ⟨(hx i hi).1.le,(hx i hi).2.le⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355595.main) := by
  intro h
  obtain ⟨p,hp,C,H⟩ := h 0 1 1 zero_lt_one le_rfl
  let M := |C 0| + 1
  have hm : 0 < M := by dsimp [M]; positivity
  specialize H univ box1 ⟨isOpen_univ,isConnected_univ⟩ boxdom boxcomp (subset_univ _) (fun _ _ _ => 1) (fun _ _ => 0) (fun z => M*z 0^2) (fun _ => 0) (by simp [Fin.sum_univ_one, pow_two]) (by
    refine ⟨0,le_rfl,?_⟩
    intro x hx y hy hs α β hα hβ hab
    simp only [zero_mul,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hc := (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even (2:ℕ))).2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) hα hβ hab
    simp only [smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hm.le]) (MemLp.zero) (by simp [ddb,Fin.sum_univ_one,hm.le])
  simp only [ddb, Fin.sum_univ_one, abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hm), lintegral_const, Measure.restrict_apply_univ, volbox, mul_one, ← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at H
  have hh : ENNReal.ofReal (C 0) < ENNReal.ofReal (2*M) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [M]; linarith [le_abs_self (C 0),abs_nonneg (C 0)])
  apply hh.not_ge
  simpa using H
