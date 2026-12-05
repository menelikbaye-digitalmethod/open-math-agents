import OMAStatements.S_mo_286464
-- Problem mo-286464, the Josephson junction return map.
-- Credit: @CoyStan. The local Picard–Lindelöf construction adapts notes by @intellicoins1.

namespace OMA.P286464

open OMA.S_mo_286464 Set

lemma vf_lip (a k A t : ℝ) :
    LipschitzWith ‖a‖₊ (fun x : ℝ => -a * Real.sin x + k + A * Real.cos t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq]
  have h := Real.abs_sin_sub_sin_le x y
  have : -a * Real.sin x + k + A * Real.cos t - (-a * Real.sin y + k + A * Real.cos t)
      = -a * (Real.sin x - Real.sin y) := by ring
  rw [this, abs_mul, abs_neg, coe_nnnorm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

lemma vf_bound (a k A t x : ℝ) :
    |-a * Real.sin x + k + A * Real.cos t| ≤ |a| + |k| + |A| := by
  have h1 : |a * Real.sin x| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one x)
  have h2 : |A * Real.cos t| ≤ |A| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)
  calc |-a * Real.sin x + k + A * Real.cos t|
      ≤ |-a * Real.sin x + k| + |A * Real.cos t| := abs_add_le _ _
    _ ≤ |-a * Real.sin x| + |k| + |A * Real.cos t| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |k| + |A| := by rw [neg_mul, abs_neg]; gcongr

lemma local_exist (a k A x : ℝ) (N : ℕ) : ∃ α : ℝ → ℝ, α 0 = x ∧
    ∀ t ∈ Icc (-(N:ℝ)) N, HasDerivWithinAt α (-a * Real.sin (α t) + k + A * Real.cos t)
      (Icc (-(N:ℝ)) N) t := by
  set L : NNReal := ⟨|a| + |k| + |A|, by positivity⟩ with hL
  have h0 : (0:ℝ) ∈ Icc (-(N:ℝ)) N := ⟨by simp, by simp⟩
  have hPL : IsPicardLindelof (fun t x => -a * Real.sin x + k + A * Real.cos t)
      (⟨0, h0⟩ : Icc (-(N:ℝ)) N) x (L * N) 0 L ‖a‖₊ := by
    refine ⟨fun t _ => (vf_lip a k A t).lipschitzOnWith, fun y _ => ?_, fun t _ y _ => ?_, ?_⟩
    · exact (Continuous.continuousOn (by fun_prop))
    · rw [Real.norm_eq_abs]; exact vf_bound a k A t y
    · simp
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

lemma glue {a k A x : ℝ} (α : ℕ → ℝ → ℝ) (h0 : ∀ N, α N 0 = x)
    (hd : ∀ N : ℕ, ∀ t ∈ Icc (-(N:ℝ)) N, HasDerivWithinAt (α N)
      (-a * Real.sin (α N t) + k + A * Real.cos t) (Icc (-(N:ℝ)) N) t)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) : EqOn (α N) (α M) (Icc (-(N:ℝ)) N) := by
  have hNM' : (N:ℝ) ≤ M := by exact_mod_cast hNM
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have sub : Icc (-(N:ℝ)) N ⊆ Icc (-(M:ℝ)) M := Icc_subset_Icc (by linarith) hNM'
  have dN : ∀ t ∈ Ioo (-(N:ℝ)) N, HasDerivAt (α N) (-a * Real.sin (α N t) + k + A * Real.cos t) t :=
    fun t ht => (hd N t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have dM : ∀ t ∈ Ioo (-(N:ℝ)) N, HasDerivAt (α M) (-a * Real.sin (α M t) + k + A * Real.cos t) t :=
    fun t ht => ((hd M t (sub (Ioo_subset_Icc_self ht))).mono sub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  apply ODE_solution_unique_of_mem_Icc (s := fun _ => univ)
    (fun t _ => (vf_lip a k A t).lipschitzOnWith) (t₀ := 0)
    (show (0:ℝ) ∈ Ioo (-(N:ℝ)) N from ⟨by linarith, by linarith⟩)
    (fun t ht => (hd N t ht).continuousWithinAt) dN (fun _ _ => trivial)
    (fun t ht => ((hd M t (sub ht)).mono sub).continuousWithinAt) dM (fun _ _ => trivial)
  rw [h0, h0]

lemma exists_sol (a k A x : ℝ) : ∃ θ, IsSol a k A θ ∧ θ 0 = x := by
  choose α h0 hd using local_exist a k A x
  choose n hn using fun t : ℝ => exists_nat_gt |t|
  let θ := fun t => α (n t) t
  have hn1 (t : ℝ) : 1 ≤ n t := by
    have := hn t
    by_contra! h
    have : n t = 0 := by omega
    simp [this, not_lt_of_ge (abs_nonneg t)] at *
  have ht (t : ℝ) : t ∈ Ioo (-(n t:ℝ)) (n t) := abs_lt.mp (hn t)
  have heq (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (htN : t ∈ Icc (-(N:ℝ)) N) : θ t = α N t := by
    rcases le_total (n t) N with h | h
    · exact glue α h0 hd _ _ (hn1 t) h (Ioo_subset_Icc_self (ht t))
    · exact (glue α h0 hd _ _ hN h htN).symm
  refine ⟨θ, ?_, h0 _⟩
  intro t
  have H := (hd (n t) t (Ioo_subset_Icc_self (ht t))).hasDerivAt (Icc_mem_nhds (ht t).1 (ht t).2)
  apply H.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (ht t).1 (ht t).2] with s hs
  exact heq _ (hn1 t) _ hs

lemma sol_unique {a k A : ℝ} {θ φ : ℝ → ℝ} (hθ : IsSol a k A θ)
    (hφ : IsSol a k A φ) {t : ℝ} (ht : θ t = φ t) : θ = φ :=
  ODE_solution_unique_univ (s := fun _ => univ)
    (fun t => (vf_lip a k A t).lipschitzOnWith)
    (fun t => ⟨hθ t, trivial⟩) (fun t => ⟨hφ t, trivial⟩) ht

noncomputable def flow (a k A x : ℝ) := (exists_sol a k A x).choose
lemma flow_sol (a k A x : ℝ) : IsSol a k A (flow a k A x) := (exists_sol a k A x).choose_spec.1
@[simp] lemma flow_zero (a k A x : ℝ) : flow a k A x 0 = x := (exists_sol a k A x).choose_spec.2
noncomputable def P (a k A x : ℝ) := flow a k A x (2 * Real.pi)

lemma mem_fixedPts_iff {a k A x : ℝ} :
    x ∈ fixedPts a k A ↔ x ∈ Ico 0 (2*Real.pi) ∧ ∃ n : ℤ, P a k A x = x + 2*Real.pi*n := by
  constructor
  · rintro ⟨hx, θ, hθ, h0, hn⟩
    have := sol_unique hθ (flow_sol a k A x) (h0.trans (flow_zero ..).symm)
    rw [this] at hn
    exact ⟨hx, hn⟩
  · rintro ⟨hx, hn⟩
    exact ⟨hx, flow a k A x, flow_sol a k A x, flow_zero a k A x, hn⟩

lemma sol_add {a k A : ℝ} {θ : ℝ → ℝ} (hθ : IsSol a k A θ) (m : ℤ) :
    IsSol a k A (fun t => θ t + 2*Real.pi*m) := by
  intro t
  have he : Real.sin (θ t + 2*Real.pi*m) = Real.sin (θ t) := by
    rw [mul_comm (2*Real.pi), Real.sin_add_int_mul_two_pi]
  simpa only [he] using (hθ t).add_const (2*Real.pi*m)

lemma P_add_int (a k A x : ℝ) (m : ℤ) :
    P a k A (x + 2*Real.pi*m) = P a k A x + 2*Real.pi*m := by
  have H := sol_unique (flow_sol a k A (x + 2*Real.pi*m)) (sol_add (flow_sol a k A x) m)
    (t := 0) (by simp)
  exact congrFun H _

-- Compare the two solutions with a linear barrier. The positive lower slope also
-- supplies the transversality for the analytic implicit function argument.
lemma P_increase {k l : ℝ} (hkl : k < l) (a A x : ℝ) :
    P a k A x + (l-k)/(2*(1+|a| * (2*Real.pi))) * (2*Real.pi) ≤ P a l A x := by
  let T := 2*Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let c := (l-k)/(2*(1+|a| * T))
  have hc : 0 < c := by dsimp [c]; positivity
  have hprod : c * (2*(1+|a| * T)) = l-k := div_mul_cancel₀ _ (by positivity)
  let f := flow a k A x
  let g := flow a l A x
  have df := flow_sol a k A x
  have dg := flow_sol a l A x
  have d (t : ℝ) : HasDerivAt (fun s => f s + c*s)
      ((-a*Real.sin (f t)+k+A*Real.cos t)+c) t := by
    simpa [f, Pi.add_def] using (df t).add ((hasDerivAt_id t).const_mul c)
  apply image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T)
    (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).hasDerivWithinAt)
    (show f 0 + c*0 ≤ g 0 by simp [f,g]) dg
  · intro s hs he
    change f s + c*s = g s at he
    have hb := Real.abs_sin_sub_sin_le (g s) (f s)
    rw [show g s - f s = c*s by linarith, abs_of_nonneg (mul_nonneg hc.le hs.1)] at hb
    have h := le_abs_self (a*(Real.sin (g s)-Real.sin (f s)))
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_left hb (abs_nonneg a)
    have h'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2.le hc.le) (abs_nonneg a)
    dsimp only [g,f] at *
    nlinarith
  · exact ⟨hT.le,le_rfl⟩

lemma P_strictMono_k (a A x : ℝ) : StrictMono (fun k => P a k A x) := by
  intro k l h
  have h' := P_increase h a A x
  have : 0 < (l-k)/(2*(1+|a| * (2*Real.pi))) * (2*Real.pi) := by positivity
  linarith

open Real in
noncomputable def radius (a k A x t : ℝ) : ℝ :=
  exp (∫ s in (0:ℝ)..t, (a/2) * cos (flow a k A x s))

lemma radius_deriv (a k A x t : ℝ) :
    HasDerivAt (radius a k A x) (radius a k A x t * ((a/2)*Real.cos (flow a k A x t))) t := by
  have hc : Continuous (fun s => (a/2) * Real.cos (flow a k A x s)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_iff_continuousAt.mpr
      fun t => (flow_sol a k A x t).continuousAt))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp

-- Multiplying the half-angle vector by this radius gives a trace-zero linear flow.
-- The signed area of two such vectors is therefore constant.
lemma area_preserved (a k A x y t : ℝ) :
    radius a k A x t * radius a k A y t *
      Real.sin ((flow a k A x t - flow a k A y t)/2) = Real.sin ((x-y)/2) := by
  let F := fun s => radius a k A x s * radius a k A y s *
    Real.sin ((flow a k A x s - flow a k A y s)/2)
  have d (s : ℝ) : HasDerivAt F 0 s := by
    have H := ((radius_deriv a k A x s).mul (radius_deriv a k A y s)).mul
      (((flow_sol a k A x s).sub (flow_sol a k A y s)).div_const 2).sin
    apply H.congr_deriv
    simp only [Pi.sub_apply, Pi.mul_apply]
    generalize flow a k A x s = u
    generalize flow a k A y s = v
    have h1 := Real.sin_sub_sin u v
    have h2 := Real.cos_add_cos u v
    linear_combination (norm := ring_nf) (radius a k A x s * radius a k A y s * a / 2) *
      (Real.sin ((u-v)/2) * h2 - Real.cos ((u-v)/2) * h1)
  have H := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simpa [F, radius] using H

noncomputable abbrev T := 2*Real.pi

lemma sin_half_ne {x y : ℝ} (hx : x ∈ Ico 0 T) (hy : y ∈ Ico 0 T) (hne : x ≠ y) :
    Real.sin ((x-y)/2) ≠ 0 := by
  rintro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  obtain hm0 | hm0 | hm0 := lt_trichotomy m 0
  · have hm1 : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have := mul_le_mul_of_nonneg_right hm1 Real.pi_pos.le
    dsimp [T] at hx hy
    linarith [hx.1, hy.2]
  · subst m
    norm_num at hm
    exact hne (by linarith)
  · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have := mul_le_mul_of_nonneg_right hm1 Real.pi_pos.le
    dsimp [T] at hx hy
    linarith [hx.2, hy.1]

private def det (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1
private noncomputable def v (x : ℝ) : ℝ × ℝ := (Real.cos (x/2), Real.sin (x/2))
private noncomputable def w (a k A x : ℝ) : ℝ × ℝ := radius a k A x T • v (P a k A x)

private lemma det_smul (c d : ℝ) (u v : ℝ × ℝ) :
    det (c • u) (d • v) = c*d*det u v := by simp [det]; ring

private lemma det_v (x y : ℝ) : det (v x) (v y) = Real.sin ((y-x)/2) := by
  rw [sub_div, Real.sin_sub]
  dsimp [det,v]
  ring

private lemma det_w (a k A x y : ℝ) : det (w a k A x) (w a k A y) = det (v x) (v y) := by
  rw [w, w, det_smul, det_v, det_v, mul_comm (radius a k A x T)]
  exact area_preserved a k A y x T

private lemma factor_of_fixed {a k A x : ℝ} (hx : x ∈ fixedPts a k A) :
    ∃ c : ℝ, w a k A x = c • v x := by
  obtain ⟨_,m,hm⟩ := mem_fixedPts_iff.mp hx
  refine ⟨radius a k A x T * (-1)^m, ?_⟩
  have he : P a k A x / 2 = x/2 + m*Real.pi := by rw [hm]; ring
  ext <;> simp [w, v, he, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, mul_assoc]

private lemma factors_mul {a k A x y c d : ℝ}
    (hx : x ∈ Ico 0 T) (hy : y ∈ Ico 0 T) (hne : x ≠ y)
    (hc : w a k A x = c • v x) (hd : w a k A y = d • v y) : c*d = 1 := by
  have H := det_w a k A x y
  rw [hc, hd, det_smul, det_v] at H
  exact (mul_eq_zero.mp (show (c*d-1)*Real.sin ((y-x)/2) = 0 by linarith)).resolve_right
    (sin_half_ne hy hx hne.symm) |> sub_eq_zero.mp

-- Three eigenlines force scalar monodromy. The determinant identities give
-- the same conclusion directly on the half-angle vectors.
lemma all_fixed_of_three {a k A x y z : ℝ} (hx : x ∈ fixedPts a k A) (hy : y ∈ fixedPts a k A)
    (hz : z ∈ fixedPts a k A) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (t : ℝ) :
    ∃ n : ℤ, P a k A t = t + T*n := by
  obtain ⟨c,hc⟩ := factor_of_fixed hx
  obtain ⟨d,hd⟩ := factor_of_fixed hy
  obtain ⟨e,he⟩ := factor_of_fixed hz
  have hcd := factors_mul hx.1 hy.1 hxy hc hd
  have hde := factors_mul hy.1 hz.1 hyz hd he
  have hce := factors_mul hx.1 hz.1 hxz hc he
  have he0 : e ≠ 0 := by intro h; simp [h] at hce
  have hdc : d = c := mul_right_cancel₀ he0 (hde.trans hce.symm)
  subst d
  have H (s : ℝ) (hs : w a k A s = c • v s) :
      c * det (w a k A t) (v s) = det (v t) (v s) := by
    have H := det_w a k A t s
    rw [hs] at H
    simpa [det, mul_sub, mul_left_comm, mul_assoc, mul_comm] using H
  have hdet : det (v x) (v y) ≠ 0 := by rw [det_v]; exact sin_half_ne hy.1 hx.1 hxy.symm
  have hx' := H x hc
  have hy' := H y hd
  have h : (c * det (w a k A t) (v t)) * det (v x) (v y) = 0 := by
    dsimp [det] at hx' hy' ⊢
    linear_combination (norm := (simp only [det]; ring)) (det (v t) (v y)) * hx' - (det (v t) (v x)) * hy'
  have hc0 : c ≠ 0 := by intro h; simp [h] at hcd
  have h' := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hdet)).resolve_left hc0
  have hr : radius a k A t T ≠ 0 := Real.exp_ne_zero _
  have hh : radius a k A t T * det (v (P a k A t)) (v t) = 0 := by
    simpa [w,det,mul_sub,mul_assoc] using h'
  rw [det_v] at hh
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hr)
  exact ⟨-m, by dsimp [T]; push_cast; linarith⟩

lemma P_dist (a k A x b l B y : ℝ) :
    dist (P a k A x) (P b l B y) ≤ gronwallBound (dist x y) |a| (|b-a|+|l-k|+|B-A|) T := by
  let f := flow a k A x
  let g := flow b l B y
  have H := dist_le_of_approx_trajectories_ODE (a := 0) (b := T) (vf_lip a k A)
    (fun s _ => (flow_sol a k A x s).continuousAt.continuousWithinAt)
    (fun s _ => (flow_sol a k A x s).hasDerivWithinAt)
    (εf := 0) (fun s _ => by simp)
    (fun s _ => (flow_sol b l B y s).continuousAt.continuousWithinAt)
    (fun s _ => (flow_sol b l B y s).hasDerivWithinAt)
    (εg := |b-a|+|l-k|+|B-A|) (fun s _ => ?_)
    (δ := dist x y) (by simp) T (show T ∈ Icc 0 T from ⟨by dsimp [T]; positivity,le_rfl⟩)
  · simpa [P, Real.norm_eq_abs] using H
  · rw [Real.dist_eq]
    convert vf_bound (b-a) (l-k) (B-A) s (g s) using 2
    dsimp [g]
    ring

lemma P_continuous : Continuous (fun p : (ℝ × ℝ × ℝ × ℝ) => P p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,k,A,x⟩
  let G := fun p : ℝ × ℝ × ℝ × ℝ => gronwallBound (dist x p.2.2.2) |a|
    (|p.1-a| + |p.2.1-k| + |p.2.2.1-A|) T
  have hc : Continuous G := by
    unfold G gronwallBound
    split <;> fun_prop
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h0 : G (a,k,A,x) = 0 := by simp [G, gronwallBound_ε0_δ0]
  have hg := hc.continuousAt (x := (a,k,A,x))
  rw [ContinuousAt, h0] at hg
  apply squeeze_zero (fun _ => dist_nonneg) _ hg
  intro p
  rw [dist_comm]
  exact P_dist .. 

lemma P_strictMono (a k A : ℝ) : StrictMono (P a k A) := by
  intro x y hxy
  let f := flow a k A x
  let g := flow a k A y
  have hc : Continuous (fun s => g s - f s) :=
    (continuous_iff_continuousAt.mpr fun s => (flow_sol a k A y s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s => (flow_sol a k A x s).continuousAt)
  by_contra! h
  have H := intermediate_value_Icc' (a := (0:ℝ)) (b := T) (by dsimp [T]; positivity)
    hc.continuousOn (show (0:ℝ) ∈ Icc (g T - f T) (g 0 - f 0) from
      ⟨sub_nonpos.mpr h, by simp [g,f,hxy.le]⟩)
  obtain ⟨s,_,hs⟩ := H
  have he := sol_unique (flow_sol a k A y) (flow_sol a k A x) (sub_eq_zero.mp hs)
  exact hxy.ne (by simpa using (congrFun he 0).symm)

lemma T_pos : 0 < T := by dsimp [T]; positivity

noncomputable def displacement (a k A x : ℝ) (n : ℤ) := P a k A x - x - T*n

lemma displacement_cont (n : ℤ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => displacement p.1 p.2.1 p.2.2.1 p.2.2.2 n) :=
  (P_continuous.sub (by fun_prop)).sub continuous_const

lemma displacement_reduce (a k A x : ℝ) (n : ℤ) :
    ∃ y ∈ Ico 0 T, displacement a k A y n = displacement a k A x n := by
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ico T_pos x 0
  rw [zero_add, zsmul_eq_mul, mul_comm (m:ℝ)] at hm
  exact ⟨_,hm, by unfold displacement; rw [P_add_int]; ring⟩

private lemma strict_root {f : ℝ → ℝ} (hc : Continuous f) {x y : ℝ} (hxy : x ≤ y)
    (hs : f x < 0 ∧ 0 < f y ∨ 0 < f x ∧ f y < 0) : ∃ t ∈ Ioo x y, f t = 0 := by
  have H : 0 ∈ f '' Icc x y := by
    rcases hs with h | h
    · exact intermediate_value_Icc hxy hc.continuousOn ⟨h.1.le, h.2.le⟩
    · exact intermediate_value_Icc' hxy hc.continuousOn ⟨h.2.le, h.1.le⟩
  obtain ⟨t,ht,he⟩ := H
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩ <;>
    rintro rfl <;> rcases hs with h | h <;> linarith [h.1,h.2]

private lemma two_roots {f : ℝ → ℝ} (hc : Continuous f) (hT : f T = f 0)
    {x y : ℝ} (hx : x ∈ Ico 0 T) (hy : y ∈ Ico 0 T) (hn : f x < 0) (hp : 0 < f y) :
    ∃ u ∈ Ico 0 T, ∃ v ∈ Ico 0 T, u ≠ v ∧ f u = 0 ∧ f v = 0 := by
  have aux (s : ℝ) (hs : s ∈ Ico 0 T) (h : f 0 < 0 ∧ 0 < f s ∨ 0 < f 0 ∧ f s < 0) :
      ∃ u ∈ Ico 0 T, ∃ v ∈ Ico 0 T, u ≠ v ∧ f u = 0 ∧ f v = 0 := by
    obtain ⟨u,hu,heu⟩ := strict_root hc hs.1 h
    have H : f s < 0 ∧ 0 < f T ∨ 0 < f s ∧ f T < 0 := by rw [hT]; tauto
    obtain ⟨v,hv,hev⟩ := strict_root hc hs.2.le H
    exact ⟨u,⟨hu.1.le,hu.2.trans hs.2⟩,v,⟨(hs.1.trans hv.1.le),hv.2⟩,
      (hu.2.trans hv.1).ne,heu,hev⟩
  rcases lt_trichotomy (f 0) 0 with h|h|h
  · exact aux y hy (Or.inl ⟨h,hp⟩)
  · refine ⟨0,⟨le_rfl,T_pos⟩,?_⟩
    rcases le_total x y with hxy|hyx
    · obtain ⟨v,hv,he⟩ := strict_root hc hxy (Or.inl ⟨hn,hp⟩)
      exact ⟨v,⟨hx.1.trans hv.1.le,hv.2.trans hy.2⟩,(hx.1.trans_lt hv.1).ne,h,he⟩
    · obtain ⟨v,hv,he⟩ := strict_root hc hyx (Or.inr ⟨hp,hn⟩)
      exact ⟨v,⟨hy.1.trans hv.1.le,hv.2.trans hx.2⟩,(hy.1.trans_lt hv.1).ne,h,he⟩
  · exact aux x hx (Or.inr ⟨h,hn⟩)

-- Opposite displacements give two zeros around the circle. A third would force
-- all displacements to be integer multiples of the period, contradicting the IVT.
lemma caseB_of_cross {a k A x y : ℝ} {n : ℤ} (hn : displacement a k A x n < 0)
    (hp : 0 < displacement a k A y n) : CaseB a k A := by
  let f := fun t => displacement a k A t n
  have hc : Continuous f := (displacement_cont n).comp
    (show Continuous (fun t : ℝ => (a,k,A,t)) by fun_prop)
  have he : f T = f 0 := by
    have h : P a k A T = P a k A 0 + T := by simpa [T] using P_add_int a k A 0 1
    dsimp [f,displacement]; rw [h]; ring
  obtain ⟨x',hx',hex⟩ := displacement_reduce a k A x n
  obtain ⟨y',hy',hey⟩ := displacement_reduce a k A y n
  obtain ⟨u,hu,v,hv,huv,hfu,hfv⟩ := two_roots hc he hx' hy' (hex.trans_lt hn) (hp.trans_eq hey.symm)
  have root (s : ℝ) (hs : s ∈ Ico 0 T) (hz : f s = 0) : s ∈ fixedPts a k A :=
    mem_fixedPts_iff.mpr ⟨hs,n,by dsimp [f,displacement] at hz; linarith⟩
  have hu' := root u hu hfu
  have hv' := root v hv hfv
  apply Set.encard_eq_two.mpr
  refine ⟨u,v,huv,Subset.antisymm ?_ (by intro s hs; rcases (show s = u ∨ s = v by simpa using hs) with rfl|rfl <;> assumption)⟩
  intro z hz
  by_contra! h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  let b := min (f y) T / 2
  have hb : 0 < b := half_pos (lt_min hp T_pos)
  have hbT : b < T := by dsimp [b]; linarith [min_le_right (f y) T, T_pos]
  obtain ⟨s,hs⟩ := intermediate_value_univ x y hc
    (show b ∈ Icc (f x) (f y) from ⟨hn.le.trans hb.le, by dsimp [b]; linarith [min_le_left (f y) T]⟩)
  obtain ⟨m,hm⟩ := all_fixed_of_three hu' hv' hz huv (Ne.symm h.2) (Ne.symm h.1) s
  change P a k A s - s - T*n = b at hs
  have hmn : n < m := by
    by_contra! hh
    have H := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast hh) T_pos.le
    linarith
  have H := mul_le_mul_of_nonneg_left (show (n:ℝ)+1 ≤ m by exact_mod_cast (show n+1 ≤ m by omega)) T_pos.le
  linarith

lemma flow_error (a k A x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |flow a k A x t - k*t - A*Real.sin t - x| ≤ |a| * t := by
  let f := fun t => flow a k A x t - k*t - A*Real.sin t
  have hd (s : ℝ) : HasDerivAt f (-a*Real.sin (flow a k A x s)) s := by
    have H := ((flow_sol a k A x s).sub ((hasDerivAt_id s).const_mul k)).sub
      ((Real.hasDerivAt_sin s).const_mul A)
    apply H.congr_deriv
    ring
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (fun s _ => (hd s).hasDerivWithinAt)
    (C := |a|) (fun s _ => ?_) t ⟨ht,le_rfl⟩
  · simpa [f,Real.norm_eq_abs] using H
  · rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma P_bound (a k A x : ℝ) : |P a k A x - k*T - x| ≤ |a| * T := by
  simpa [T,P] using flow_error a k A x T_pos.le

lemma disp_k_mono (a A x : ℝ) (n : ℤ) : StrictMono (fun k => displacement a k A x n) :=
  fun _ _ h => sub_lt_sub_right (sub_lt_sub_right (P_strictMono_k a A x h) _) _

lemma exists_shoot (n : ℤ) (x : ℝ) (p : ℝ × ℝ) : ∃ k, displacement p.1 k p.2 x n = 0 := by
  have hc : Continuous (fun k => displacement p.1 k p.2 x n) := (displacement_cont n).comp
    (show Continuous (fun k : ℝ => (p.1,k,p.2,x)) by fun_prop)
  apply intermediate_value_univ ((n:ℝ)-|p.1|) ((n:ℝ)+|p.1|) hc
  constructor
  · have H := (abs_le.mp (P_bound p.1 ((n:ℝ)-|p.1|) p.2 x)).2
    unfold displacement
    linarith
  · have H := (abs_le.mp (P_bound p.1 ((n:ℝ)+|p.1|) p.2 x)).1
    unfold displacement
    linarith

-- The unique bias k returning phase x with winding n, as a function of (a,A).
noncomputable def shoot (n : ℤ) (x : ℝ) (p : ℝ × ℝ) := (exists_shoot n x p).choose

lemma shoot_root (n : ℤ) (x : ℝ) (p : ℝ × ℝ) : displacement p.1 (shoot n x p) p.2 x n = 0 :=
  (exists_shoot n x p).choose_spec

lemma eq_shoot_iff {n : ℤ} {x k : ℝ} {p : ℝ × ℝ} :
    k = shoot n x p ↔ displacement p.1 k p.2 x n = 0 := by
  rw [← shoot_root n x p]
  exact (disp_k_mono p.1 p.2 x n).injective.eq_iff.symm

lemma shoot_continuous (n : ℤ) (x : ℝ) : Continuous (shoot n x) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.mpr
  have hc (k : ℝ) : Continuous (fun q : ℝ × ℝ => displacement q.1 k q.2 x n) :=
    (displacement_cont n).comp (show Continuous (fun q : ℝ × ℝ => (q.1,k,q.2,x)) by fun_prop)
  constructor
  · intro l hl
    have h := disp_k_mono p.1 p.2 x n hl
    simp only [shoot_root] at h
    filter_upwards [(hc l).continuousAt.eventually_lt_const h] with q hq
    apply (disp_k_mono q.1 q.2 x n).lt_iff_lt.mp
    simpa only [shoot_root] using hq
  · intro u hu
    have h := disp_k_mono p.1 p.2 x n hu
    simp only [shoot_root] at h
    filter_upwards [(hc u).continuousAt.eventually_const_lt h] with q hq
    apply (disp_k_mono q.1 q.2 x n).lt_iff_lt.mp
    simpa only [shoot_root] using hq

lemma caseB_between {n : ℤ} {p : ℝ × ℝ} {x y k : ℝ}
    (hx : shoot n x p < k) (hy : k < shoot n y p) : CaseB p.1 k p.2 := by
  apply caseB_of_cross (x := y) (y := x) (n := n)
  · simpa only [shoot_root] using disp_k_mono p.1 p.2 y n hy
  · simpa only [shoot_root] using disp_k_mono p.1 p.2 x n hx

lemma nearby_between {n : ℤ} {p : ℝ × ℝ} {x y : ℝ} (hd : shoot n x p ≠ shoot n y p)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, |k-shoot n x p| < ε ∧ CaseB p.1 k p.2 := by
  let b := shoot n x p
  let c := shoot n y p
  rcases lt_or_gt_of_ne hd with h|h
  · obtain ⟨k,hk,hk'⟩ := exists_between (lt_min h (show b < b+ε by linarith))
    refine ⟨k, abs_lt.mpr ⟨?_,?_⟩, caseB_between hk (hk'.trans_le (min_le_left ..))⟩
    · change -ε < k-b; linarith
    · change k-b < ε; linarith [hk'.trans_le (min_le_right c (b+ε))]
  · obtain ⟨k,hk,hk'⟩ := exists_between (max_lt h (show b-ε < b by linarith))
    refine ⟨k, abs_lt.mpr ⟨?_,?_⟩, caseB_between ((le_max_left ..).trans_lt hk) hk'⟩
    · change -ε < k-b; linarith [(le_max_right c (b-ε)).trans_lt hk]
    · change k-b < ε; linarith

lemma solution_of_dense_separation
    (sep : ∀ (n : ℤ) (p : ℝ × ℝ) (δ : ℝ), 0 < δ → ∃ q : ℝ × ℝ,
      dist q p < δ ∧ ∃ y z : ℝ, shoot n y q ≠ shoot n z q) :
    type_of% @OMA.S_mo_286464.main := by
  intro a k A hp ε hε
  obtain ⟨θ,hθ,hper⟩ := hp
  let x := θ 0
  let p : ℝ × ℝ := (a,A)
  obtain ⟨n,hn⟩ := hper 0
  have he := sol_unique hθ (flow_sol a k A x) (t := 0) (by simp [x])
  have hk : k = shoot n x p := by
    apply eq_shoot_iff.mpr
    change flow a k A x T - θ 0 - T*n = 0
    rw [← he]
    simpa [T] using (show θ (0+T) - θ 0 - T*n = 0 by linarith)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp (shoot_continuous n x) p (ε/2) (half_pos hε)
  obtain ⟨q,hq,y,z,hyz⟩ := sep n p (min δ ε) (lt_min hδ hε)
  have hqp := hq.trans_le (min_le_right δ ε)
  have hdist := hd q (hq.trans_le (min_le_left δ ε))
  have hex : ∃ s : ℝ, shoot n x q ≠ shoot n s q := by
    by_cases h : shoot n x q = shoot n y q
    · exact ⟨z,h ▸ hyz⟩
    · exact ⟨y,h⟩
  obtain ⟨s,hs⟩ := hex
  obtain ⟨k',hk',hB⟩ := nearby_between hs (half_pos hε)
  rw [Prod.dist_eq, max_lt_iff] at hqp
  refine ⟨q.1,k',q.2,hqp.1,?_,hqp.2,hB⟩
  rw [hk]
  calc |k' - shoot n x p| ≤ |k'-shoot n x q| + |shoot n x q - shoot n x p| := abs_sub_le .. 
       _ < ε := by rw [Real.dist_eq] at hdist; linarith


open MeasureTheory Filter Real

noncomputable def J (n : ℤ) (A : ℝ) := ∫ t in (0:ℝ)..T, cos (n*t+A*sin t)

lemma J_deriv (n : ℤ) (A : ℝ) : HasDerivAt (J n)
    (∫ t in (0:ℝ)..T, -sin (n*t+A*sin t)*sin t) A := by
  let F := fun (b t : ℝ) => cos (n*t+b*sin t)
  let D := fun (b t : ℝ) => -sin (n*t+b*sin t)*sin t
  have hc (b : ℝ) : Continuous (F b) := by dsimp [F]; fun_prop
  have hd (b : ℝ) : Continuous (D b) := by dsimp [D]; fun_prop
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := univ) (bound := fun _ => 1) (x₀ := A) (a := 0) (b := T)
    (μ := volume) univ_mem (.of_forall fun b => (hc b).aestronglyMeasurable)
    ((hc A).intervalIntegrable ..) (hd A).aestronglyMeasurable
    (.of_forall fun t _ b _ => ?_) (intervalIntegrable_const) (.of_forall fun t _ b _ => ?_)).2
  · simp only [D,Real.norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  · simpa [F,D] using (((hasDerivAt_id b).mul_const (sin t)).const_add ((n:ℝ)*t)).cos

-- Differentiating in A and integrating the time derivative of sin(n*t+A*sin t)
-- propagate identically zero Fourier coefficients from n to n-1.
lemma J_step {n : ℤ} (hz : ∀ A : ℝ, 0 < A → J n A = 0) {A : ℝ} (hA : 0 < A) :
    J (n-1) A = 0 := by
  let u := fun t : ℝ => n*t+A*sin t
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s => sin (u s)) (cos (u t)*(n+A*cos t)) t := by
    simpa [u] using (((hasDerivAt_id t).const_mul (n:ℝ)).add ((hasDerivAt_sin t).const_mul A)).sin
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun s _ => hd s) ((show Continuous (fun t => cos (u t)*((n:ℝ)+A*cos t)) by fun_prop).intervalIntegrable _ _)
  have ht : sin (u T) = 0 := by
    simpa [u,T] using sin_add_int_mul_two_pi 0 n
  have h0 : sin (u 0) = 0 := by simp [u]
  have hc : ∀ t, cos (u t)*((n:ℝ)+A*cos t) = n*cos (u t)+A*(cos (u t)*cos t) := fun _ => by ring
  simp_rw [hc] at H
  rw [ht, h0, sub_self, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at H
  · change (n:ℝ)*J n A + A*_ = 0 at H
    rw [hz A hA, mul_zero,zero_add] at H
    have Hc := (mul_eq_zero.mp H).resolve_left hA.ne'
    have hder := (J_deriv n A).congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ))
      (by filter_upwards [lt_mem_nhds hA] with b hb; exact (hz b hb).symm)
    have Hs := hder.unique (hasDerivAt_const A 0)
    change (∫ t in (0:ℝ)..T, -sin (u t)*sin t) = 0 at Hs
    simp_rw [neg_mul, intervalIntegral.integral_neg] at Hs
    unfold J
    simp_rw [Int.cast_sub,Int.cast_one,show ∀ t : ℝ, ((n:ℝ)-1)*t+A*sin t = u t - t by intro t; dsimp [u]; ring,Real.cos_sub]
    rw [intervalIntegral.integral_add, Hc]
    · linarith
    all_goals exact (show Continuous _ by fun_prop).intervalIntegrable ..
  all_goals exact (show Continuous _ by fun_prop).intervalIntegrable ..

lemma exists_J_ne (n : ℤ) : ∃ A : ℝ, J n A ≠ 0 := by
  have natcase (m : ℕ) : ∃ A : ℝ, 0 < A ∧ J (m:ℤ) A ≠ 0 := by
    induction m with
    | zero =>
      have h : J 0 0 = T := by simp [J, T]
      have hpos := (J_deriv 0 0).continuousAt.eventually_const_lt (show 0 < J 0 0 by rw [h]; exact T_pos)
      obtain ⟨l,r,hlr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpos
      refine ⟨r/2, half_pos hlr.2, (hs (show r/2 ∈ Ioo l r by constructor <;> linarith [hlr.1,hlr.2])).ne'⟩
    | succ m ih =>
      by_contra! h
      obtain ⟨A,hA,hJ⟩ := ih
      apply hJ
      simpa using J_step (n := (m:ℤ)+1) (by simpa using h) hA
  cases n with
  | ofNat m => obtain ⟨A,_,h⟩ := natcase m; exact ⟨A,h⟩
  | negSucc m =>
    obtain ⟨A,_,h⟩ := natcase (m+1)
    refine ⟨-A,?_⟩
    intro h0
    apply h
    rw [← h0]
    symm
    unfold J
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show (Int.negSucc m:ℝ)*t+-A*sin t = -(((m+1:ℕ):ℝ)*t+A*sin t) by push_cast; ring, cos_neg]
    norm_cast

lemma shoot_bound (n : ℤ) (x a A : ℝ) : |shoot n x (a,A) - n| ≤ |a| := by
  let k := shoot n x (a,A)
  have he := shoot_root n x (a,A)
  change P a k A x - x - T*n = 0 at he
  have H := P_bound a k A x
  rw [show P a k A x - k*T-x = -(k-n)*T by linarith, abs_mul,abs_neg,abs_of_pos T_pos] at H
  exact le_of_mul_le_mul_right H T_pos

lemma shoot_integral (n : ℤ) (x a A : ℝ) :
    let k := shoot n x (a,A)
    a * (∫ t in (0:ℝ)..T, sin (flow a k A x t)) = (k-n)*T := by
  intro k
  let f := flow a k A x
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s => (flow_sol a k A x s).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun s => k*s+A*sin s-f s) (a*sin (f t)) t := by
    have H := (((hasDerivAt_id t).const_mul k).add ((hasDerivAt_sin t).const_mul A)).sub (flow_sol a k A x t)
    apply H.congr_deriv
    dsimp [f]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun s _ => hd s)
    ((continuous_const.mul (continuous_sin.comp hf)).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at H
  have he := shoot_root n x (a,A)
  change f T - x - T*n = 0 at he
  have h0 : f 0 = x := flow_zero ..
  simp only [show sin T = 0 from sin_two_pi, h0, sin_zero, mul_zero, add_zero, zero_sub, sub_neg_eq_add] at H
  linarith

lemma shoot_integral_error (n : ℤ) (x a A : ℝ) :
    let k := shoot n x (a,A)
    |(∫ t in (0:ℝ)..T, sin (flow a k A x t)) -
      (∫ t in (0:ℝ)..T, sin (x + (n*t+A*sin t)))| ≤ 2*|a| *T^2 := by
  intro k
  let f := flow a k A x
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s => (flow_sol a k A x s).continuousAt
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun t => sin (f t) - sin (x+(n*t+A*sin t))) (C := 2*|a| *T) (fun t ht => ?_)
  · rw [intervalIntegral.integral_sub,Real.norm_eq_abs, sub_zero,abs_of_pos T_pos] at H
    · convert H using 1
      ring
    · exact (continuous_sin.comp hf).intervalIntegrable ..
    · exact (show Continuous _ by fun_prop).intervalIntegrable ..
  · rw [uIoc_of_le T_pos.le] at ht
    rw [Real.norm_eq_abs]
    apply (abs_sin_sub_sin_le ..).trans
    have h1 := flow_error a k A x ht.1.le
    have h2 := shoot_bound n x a A
    change |k-n| ≤ |a| at h2
    have he : f t - (x+(n*t+A*sin t)) = (flow a k A x t - k*t - A*sin t-x) + (k-n)*t := by dsimp [f]; ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_pos ht.1]
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.1.le, mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)]

-- At small positive a the shooting integrals for the two phases approximate
-- opposite values of the same nonzero Fourier coefficient.
lemma shoot_graphs_distinct (n : ℤ) : shoot n (π/2) ≠ shoot n (-(π/2)) := by
  intro heq
  obtain ⟨A,hA⟩ := exists_J_ne n
  let a := |J n A| / (4*T^2)
  have ha : 0 < a := by dsimp [a]; positivity [abs_pos.mpr hA, T_pos]
  have hae : a * (4*T^2) = |J n A| := div_mul_cancel₀ _ (by positivity [T_pos])
  have he := congrFun heq (a,A)
  obtain he' := shoot_integral n (π/2) a A
  obtain he'' := shoot_integral n (-(π/2)) a A
  dsimp only at he' he''
  rw [← he] at he''
  have hI := mul_left_cancel₀ ha.ne' (he'.trans he''.symm)
  have h1 := shoot_integral_error n (π/2) a A
  have h2 := shoot_integral_error n (-(π/2)) a A
  dsimp only at h1 h2
  rw [← he, ← hI] at h2
  simp_rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,one_mul,zero_mul,add_zero] at h1
  simp_rw [Real.sin_add, Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,Real.cos_pi_div_two,
    neg_one_mul,zero_mul,add_zero,intervalIntegral.integral_neg] at h2
  change |_ - J n A| ≤ _ at h1
  change |_ - -J n A| ≤ _ at h2
  rw [abs_of_pos ha] at h1 h2
  rcases abs_cases (J n A) with hh|hh <;> nlinarith [(abs_le.mp h1).1,(abs_le.mp h1).2,
    (abs_le.mp h2).1,(abs_le.mp h2).2,abs_pos.mpr hA,hh.1]

abbrev Time := Icc (0:ℝ) T
abbrev Curves := C(Time, ℝ × ℝ)
abbrev Op := Curves →L[ℝ] Curves
abbrev Params := (ℝ × ℝ) × ℝ

private noncomputable def clipped (t : ℝ) : Time := projIcc 0 T T_pos.le t

-- The exponentially weighted Volterra operator has norm at most 1/c on the
-- entire period. At a given parameter choose c larger than the field operator norm.
private noncomputable def dampInt (c : ℝ) (f : Curves) : Curves where
  toFun t := exp (-c*t) • ∫ s in (0:ℝ)..(t:ℝ), exp (c*s) • f (clipped s)
  continuous_toFun := by
    have hc : Continuous (fun s : ℝ => exp (c*s) • f (clipped s)) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (f.continuous.comp (continuous_projIcc (h := T_pos.le)))
    exact (by fun_prop : Continuous (fun t : Time => exp (-c*t))).smul
      ((intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).comp continuous_subtype_val)

private lemma dampInt_bound {c : ℝ} (hc : 0 < c) (f : Curves) :
    ‖dampInt c f‖ ≤ (1/c)*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖exp (-c*t) • (∫ s in (0:ℝ)..(t:ℝ), exp (c*s) • f (clipped s))‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have he (s : ℝ) : HasDerivAt (fun z => exp (c*z)/c * ‖f‖) (exp (c*s)*‖f‖) s := by
    apply (((((hasDerivAt_id s).const_mul c).exp).div_const c).mul_const ‖f‖).congr_deriv
    simp [hc.ne']
  have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.2.1
    (f := fun s => exp (c*s) • f (clipped s)) (g := fun s => exp (c*s)*‖f‖)
    (.of_forall fun s _ => by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]; gcongr; exact f.norm_coe_le_norm _)
    ((show Continuous (fun s : ℝ => exp (c*s)*‖f‖) by fun_prop).intervalIntegrable ..)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
    ((show Continuous (fun s : ℝ => exp (c*s)*‖f‖) by fun_prop).intervalIntegrable ..)] at H
  apply (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans
  rw [mul_zero,Real.exp_zero,neg_mul,Real.exp_neg]
  field_simp
  nlinarith [exp_pos (c*t),norm_nonneg f]

private noncomputable def Vop (c : ℝ) (hc : 0 < c) : Op :=
  LinearMap.mkContinuous
    { toFun := dampInt c
      map_add' := by
        intro f g
        ext t : 1
        change exp _ • (∫ s in (0:ℝ)..(t:ℝ), exp (c*s) • (f (clipped s) + g (clipped s))) = _
        simp_rw [smul_add]
        rw [intervalIntegral.integral_add,smul_add]
        · rfl
        all_goals apply Continuous.intervalIntegrable; unfold clipped; fun_prop
      map_smul' := by
        intro r f
        ext t : 1
        change exp _ • (∫ s in (0:ℝ)..(t:ℝ), exp (c*s) • (r • f (clipped s))) = _
        simp_rw [smul_comm (exp _) r]
        rw [intervalIntegral.integral_smul,smul_comm]
        rfl } (1/c) (dampInt_bound hc)

private lemma Vop_norm {c : ℝ} (hc : 0 < c) : ‖Vop c hc‖ ≤ 1/c :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private noncomputable def linRhs (a k A t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((a*z.1 - (k+A*cos t)*z.2)/2, ((k+A*cos t)*z.1 - a*z.2)/2)

private noncomputable def fieldOp (a k A : ℝ) : Op :=
  LinearMap.mkContinuous
    { toFun := fun f : Curves => ⟨fun t => linRhs a k A t (f t), by unfold linRhs; fun_prop⟩
      map_add' := by intro f g; ext t <;> simp [linRhs] <;> ring
      map_smul' := by intro r f; ext t <;> simp [linRhs] <;> ring }
    (|a|+|k|+|A|) (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      have hb : |k+A*cos t| ≤ |k|+|A| := calc
        _ ≤ |k|+|A*cos t| := abs_add_le .. 
        _ ≤ _ := by rw [abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      have h1 : |(f t).1| ≤ ‖f‖ := (le_max_left ..).trans (f.norm_coe_le_norm t)
      have h2 : |(f t).2| ≤ ‖f‖ := (le_max_right ..).trans (f.norm_coe_le_norm t)
      change max |(_-_)/2| |(_-_)/2| ≤ _
      apply max_le <;> rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      · have H := abs_sub (a*(f t).1) ((k+A*cos t)*(f t).2)
        rw [abs_mul,abs_mul] at H
        nlinarith [mul_le_mul hb h2 (abs_nonneg _) (by positivity), mul_le_mul_of_nonneg_left h1 (abs_nonneg a),
          mul_nonneg (show 0 ≤ |a|+|k|+|A| by positivity) (norm_nonneg f)]
      · have H := abs_sub ((k+A*cos t)*(f t).1) (a*(f t).2)
        rw [abs_mul,abs_mul] at H
        nlinarith [mul_le_mul hb h1 (abs_nonneg _) (by positivity), mul_le_mul_of_nonneg_left h2 (abs_nonneg a),
          mul_nonneg (show 0 ≤ |a|+|k|+|A| by positivity) (norm_nonneg f)])

private noncomputable def Bop (p : Params) : Op :=
  p.1.1 • fieldOp 1 0 0 + p.2 • fieldOp 0 1 0 + p.1.2 • fieldOp 0 0 1

private lemma Bop_apply (p : Params) (f : Curves) (t : Time) :
    Bop p f t = linRhs p.1.1 p.2 p.1.2 t (f t) := by
  ext <;> simp [Bop,fieldOp,linRhs] <;> ring

private lemma Bop_analytic (p : Params) : AnalyticAt ℝ Bop p := by
  have hf := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).analyticAt p
  have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p.1).comp hf
  have hA := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p.1).comp hf
  have hk := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).analyticAt p
  have hh (D : Op) (z : ℝ) := @ContinuousLinearMap.analyticAt ℝ _ ℝ _ _ Op _ _ (ContinuousLinearMap.toSpanSingleton ℝ D) z
  exact (((hh _ _).comp ha).add ((hh _ _).comp hk)).add ((hh _ _).comp hA)

private noncomputable def liftPath (p : Params) (x t : ℝ) : ℝ × ℝ :=
  radius p.1.1 p.2 p.1.2 x t • v (flow p.1.1 p.2 p.1.2 x t)

private lemma liftPath_deriv (p : Params) (x t : ℝ) :
    HasDerivAt (liftPath p x) (linRhs p.1.1 p.2 p.1.2 t (liftPath p x t)) t := by
  let θ := flow p.1.1 p.2 p.1.2 x
  let r := radius p.1.1 p.2 p.1.2 x
  have hr := radius_deriv p.1.1 p.2 p.1.2 x t
  have hd := (flow_sol p.1.1 p.2 p.1.2 x t).div_const 2
  have h1 : cos (θ t/2) * cos (θ t) + sin (θ t/2) * sin (θ t) = cos (θ t/2) := by
    rw [← cos_sub, show θ t/2-θ t = -(θ t/2) by ring,cos_neg]
  have h2 : sin (θ t/2) * cos (θ t) - cos (θ t/2) * sin (θ t) = -sin (θ t/2) := by
    rw [← sin_sub, show θ t/2-θ t = -(θ t/2) by ring,sin_neg]
  apply ((hr.mul hd.cos).prodMk (hr.mul hd.sin)).congr_deriv
  ext
  · dsimp [liftPath,v,linRhs,Pi.mul_apply]
    dsimp [θ,r] at *
    linear_combination (radius p.1.1 p.2 p.1.2 x t * p.1.1 / 2) * h1
  · dsimp [liftPath,v,linRhs,Pi.mul_apply]
    dsimp [θ,r] at *
    linear_combination (radius p.1.1 p.2 p.1.2 x t * p.1.1 / 2) * h2

private noncomputable def scaledPath (c : ℝ) (p : Params) (x : ℝ) : Curves :=
  ⟨fun t => exp (-c*t) • liftPath p x t, by
    exact (by fun_prop : Continuous (fun t : Time => exp (-c*t))).smul
      ((continuous_iff_continuousAt.mpr fun t => (liftPath_deriv p x t).continuousAt).comp continuous_subtype_val)⟩

private noncomputable def startPath (c x : ℝ) : Curves :=
  ⟨fun t => exp (-c*t) • v x, by fun_prop⟩

private lemma scaled_eq (p : Params) (c : ℝ) (hc : 0 < c) (x : ℝ) :
    (1 - Vop c hc * Bop p : Op) (scaledPath c p x) = startPath c x := by
  ext t : 1
  have hl : Continuous (liftPath p x) := continuous_iff_continuousAt.mpr fun s => (liftPath_deriv p x s).continuousAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t:ℝ))
    (fun s _ => liftPath_deriv p x s)
    ((show Continuous (fun s : ℝ => linRhs p.1.1 p.2 p.1.2 s (liftPath p x s)) by unfold linRhs; exact (((continuous_const.mul hl.fst).sub ((continuous_const.add (continuous_const.mul continuous_cos)).mul hl.snd)).div_const _).prodMk ((((continuous_const.add (continuous_const.mul continuous_cos)).mul hl.fst).sub (continuous_const.mul hl.snd)).div_const _)).intervalIntegrable ..)
  have he : (∫ s in (0:ℝ)..(t:ℝ), exp (c*s) • Bop p (scaledPath c p x) (clipped s)) =
      ∫ s in (0:ℝ)..(t:ℝ), linRhs p.1.1 p.2 p.1.2 s (liftPath p x s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    simp only [Bop_apply,clipped,projIcc_of_mem _ hs',scaledPath,ContinuousMap.coe_mk]
    ext <;> simp [linRhs,neg_mul,exp_neg] <;> field_simp
  change exp (-c*t) • liftPath p x t - exp (-c*t) • _ = exp (-c*t) • v x
  change exp (-c*t) • liftPath p x t - exp (-c*t) • (∫ s in (0:ℝ)..(t:ℝ), exp (c*s) • Bop p (scaledPath c p x) (clipped s)) = _
  rw [he,H,← smul_sub]
  simp [liftPath,radius]

-- Solve the linear integral equation by inversion in the Banach algebra of
-- endomorphisms of continuous curves. Inversion is analytic near a unit.
private lemma analytic_lift (x : ℝ) (p : Params) : AnalyticAt ℝ (fun q => liftPath q x T) p := by
  let c := ‖Bop p‖+1
  have hc : 0 < c := by dsimp [c]; positivity
  let L := fun q => Vop c hc * Bop q
  let VL : Op →L[ℝ] Op := ContinuousLinearMap.compL ℝ Curves Curves Curves (Vop c hc)
  have hVL : AnalyticAt ℝ (⇑VL) (Bop p) := @ContinuousLinearMap.analyticAt ℝ _ Op _ _ Op _ _ VL _
  have hL : AnalyticAt ℝ L p := by
    exact hVL.comp (f := Bop) (Bop_analytic p)
  have hsmall : ‖L p‖ < 1 := calc
    ‖L p‖ ≤ ‖Vop c hc‖ * ‖Bop p‖ := norm_mul_le (Vop c hc) (Bop p)
    _ ≤ 1/c * ‖Bop p‖ := mul_le_mul_of_nonneg_right (Vop_norm hc) (norm_nonneg (Bop p))
    _ < 1 := by rw [one_div,← div_eq_inv_mul]; exact (div_lt_one hc).mpr (by dsimp [c]; linarith)
  have hu := isUnit_one_sub_of_norm_lt_one (R := Op) (x := L p) hsmall
  have hai : AnalyticAt ℝ (fun q => Ring.inverse (1 - L q)) p :=
    (analyticAt_inverse (𝕜 := ℝ) (A := Op) hu.unit).comp_of_eq (analyticAt_const.sub hL) hu.unit_spec.symm
  let Y := fun q => Ring.inverse (1-L q) (startPath c x)
  have hY : AnalyticAt ℝ Y p := (@ContinuousLinearMap.analyticAt ℝ _ Op _ _ Curves _ _ (ContinuousLinearMap.apply ℝ Curves (startPath c x)) _).comp (f := fun q => Ring.inverse (1 - L q)) hai
  let t : Time := ⟨T,T_pos.le,le_rfl⟩
  have hval : AnalyticAt ℝ (fun q => exp (c*T) • Y q t) p :=
    ((@ContinuousLinearMap.analyticAt ℝ _ Curves _ _ (ℝ × ℝ) _ _ (ContinuousMap.evalCLM ℝ t) _).comp (f := Y) hY).const_smul (c := exp (c*T))
  apply hval.congr
  have hnorm : ContinuousAt (fun q => ‖L q‖) p :=
    (continuous_norm (E := Op)).continuousAt.comp hL.continuousAt
  have hnear : ∀ᶠ q in nhds p, ‖L q‖ < 1 := hnorm.tendsto.eventually_lt_const hsmall
  filter_upwards [hnear] with q hq
  have he := congrArg (fun f : Curves => (Ring.inverse (1-L q : Op)) f) (scaled_eq q c hc x)
  have huq := isUnit_one_sub_of_norm_lt_one (R := Op) (x := L q) hq
  change (Ring.inverse (1-L q : Op) * (1-L q)) (scaledPath c q x) = Y q at he
  rw [Ring.inverse_mul_cancel _ huq] at he
  change scaledPath c q x = Y q at he
  rw [← he]
  change exp (c*T) • (exp (-c*T) • liftPath q x T) = _
  rw [smul_smul,← Real.exp_add,show c*T+-c*T=0 by ring,Real.exp_zero,one_smul]

private lemma angle_analytic (x : ℝ) (p : Params) : AnalyticAt ℝ (fun q : Params => P q.1.1 q.2 q.1.2 x) p := by
  let F := fun q : Params => P q.1.1 q.2 q.1.2 x
  let u := fun q => (F q - F p)/2
  have hc : Continuous F := P_continuous.comp
    (show Continuous (fun q : Params => (q.1.1,q.2,q.1.2,x)) by fun_prop)
  have hu : Continuous u := (hc.sub continuous_const).div_const _
  let Y := fun q : Params => liftPath q x T
  have hY₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (analytic_lift x p)
  have hY₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (analytic_lift x p)
  let N := fun q => (Y q).2 * cos (F p/2) - (Y q).1 * sin (F p/2)
  let D := fun q => (Y q).1 * cos (F p/2) + (Y q).2 * sin (F p/2)
  let R := fun q : Params => radius q.1.1 q.2 q.1.2 x T
  have hN (q) : N q = R q * sin (u q) := by
    simp [N,Y,liftPath,v,u,F,P,R,sub_div,sin_sub]; ring
  have hD (q) : D q = R q * cos (u q) := by
    simp [D,Y,liftPath,v,u,F,P,R,sub_div,cos_sub]; ring
  have Rpos (q) : 0 < R q := exp_pos _
  have huz : u p = 0 := by simp [u]
  have hDn : D p ≠ 0 := by rw [hD,huz,cos_zero,mul_one]; exact (Rpos p).ne'
  have hNa : AnalyticAt ℝ N p := (hY₂.mul analyticAt_const).sub (hY₁.mul analyticAt_const)
  have hDa : AnalyticAt ℝ D p := (hY₁.mul analyticAt_const).add (hY₂.mul analyticAt_const)
  have he (q) : N q / D q = tan (u q) := by
    rw [hN,hD,tan_eq_sin_div_cos,mul_div_mul_left _ _ (Rpos q).ne']
  have ht : AnalyticAt ℝ (fun q => tan (u q)) p :=
    (hNa.div hDa hDn).congr (.of_forall he)
  have htan : AnalyticAt ℝ tan 0 := by
    apply ((Real.analyticAt_sin (x := 0)).div (Real.analyticAt_cos (x := 0)) (by simp)).congr
    exact .of_forall fun z => (tan_eq_sin_div_cos z).symm
  have hder : deriv tan 0 ≠ 0 := by simp [Real.deriv_tan]
  let g := htan.hasStrictDerivAt.localInverse tan _ 0 hder
  have hg : AnalyticAt ℝ g (tan 0) := htan.analyticAt_localInverse hder
  have H := htan.hasStrictDerivAt.eventually_left_inverse hder
  have hu0 : Tendsto u (nhds p) (nhds 0) := huz ▸ hu.continuousAt
  have hua : AnalyticAt ℝ u p := by
    rw [← huz] at hg
    apply (hg.comp (f := fun q => tan (u q)) ht).congr
    exact hu0.eventually H
  have hfinal : AnalyticAt ℝ (fun q => 2*u q + F p) p := (analyticAt_const.mul hua).add analyticAt_const
  apply hfinal.congr (.of_forall fun q => ?_)
  dsimp only [u,F]
  ring

private lemma triangular_bij {d : Params →L[ℝ] ℝ} (hd : d (0,1) ≠ 0) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod d) := by
  have he (s : ℝ × ℝ) (k : ℝ) : d (s,k) = d (s,0) + k*d (0,1) := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  constructor
  · rintro ⟨s,k⟩ ⟨u,l⟩ h
    obtain rfl : s = u := congrArg Prod.fst h
    have H : d (s,k) = d (s,l) := congrArg Prod.snd h
    rw [he s k,he s l] at H
    exact Prod.ext rfl (mul_right_cancel₀ hd (add_left_cancel H))
  · rintro ⟨s,b⟩
    refine ⟨(s,(b-d (s,0))/d (0,1)),Prod.ext rfl ?_⟩
    change d _ = b
    rw [he,div_mul_cancel₀ _ hd]
    ring

-- The local inverse of (a,A,k) ↦ (a,A,displacement) restricts to the shooting
-- graph at zero displacement. Its derivative is invertible by the bias comparison.
lemma shoot_analytic (n : ℤ) (x : ℝ) : AnalyticOnNhd ℝ (shoot n x) univ := by
  intro s _
  let S := shoot n x
  let p : Params := (s,S s)
  let F := fun q : Params => displacement q.1.1 q.2 q.1.2 x n
  let G := fun q : Params => (q.1,F q)
  have hF : AnalyticAt ℝ F p := ((angle_analytic x p).sub analyticAt_const).sub analyticAt_const
  let d := fderiv ℝ F p
  let c := T/(2*(1+|s.1| * T))
  have hc : 0 < c := by dsimp [c]; positivity [T_pos]
  have hmono : Monotone (fun k => F (s,k) - k*c) := by
    intro k l h
    rcases h.lt_or_eq with h|rfl
    · have H := P_increase h s.1 s.2 x
      change P s.1 k s.2 x + (l-k)/(2*(1+|s.1| * T))*T ≤ _ at H
      change P s.1 k s.2 x - x - T*n - k*c ≤ P s.1 l s.2 x - x - T*n - l*c
      have he : (l-k)/(2*(1+|s.1| * T))*T = l*c-k*c := by dsimp [c]; ring
      rw [he] at H
      linarith
    · rfl
  have hder : HasDerivAt (fun k => F (s,k)) (d (0,1)) (S s) :=
    hF.differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ s).prodMk (hasDerivAt_id _))
  have hnon := hmono.deriv_nonneg (x := S s)
  have hd' := (hder.sub ((hasDerivAt_id (S s)).mul_const c)).deriv
  change deriv (fun k => F (s,k) - k*c) (S s) = d (0,1) - 1*c at hd'
  rw [hd'] at hnon
  have hd : d (0,1) ≠ 0 := by linarith
  let L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod d
  have hbij := triangular_bij hd
  let e : Params ≃L[ℝ] Params := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hf := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).analyticAt p
  have hG : AnalyticAt ℝ G p := hf.prod hF
  have hGD : HasStrictFDerivAt G (e : Params →L[ℝ] Params) p :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasStrictFDerivAt.prodMk hF.hasStrictFDerivAt
  let U := hGD.toOpenPartialHomeomorph G
  have hU : (U : Params → Params) = G := hGD.toOpenPartialHomeomorph_coe
  have hI : AnalyticAt ℝ (U.symm : Params → Params) (G p) := by
    rw [← hU]
    apply U.analyticAt_symm' hGD.mem_toOpenPartialHomeomorph_source (hU ▸ hG) (i := e)
    rw [hU]; exact hGD.hasFDerivAt.fderiv
  have hG0 (t : ℝ × ℝ) : G (t,S t) = (t,0) := Prod.ext rfl (shoot_root n x t)
  rw [show G p = (s,0) from hG0 s] at hI
  have ha := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).analyticAt _).comp
    (hI.comp (f := fun t : ℝ × ℝ => (t,(0:ℝ))) (analyticAt_id.prod analyticAt_const))
  apply ha.congr
  have hcS : Continuous (fun t => (t,S t)) := continuous_id.prodMk (shoot_continuous n x)
  filter_upwards [hcS.continuousAt.preimage_mem_nhds (U.open_source.mem_nhds hGD.mem_toOpenPartialHomeomorph_source)] with t ht
  change (U.symm (t,0)).2 = S t
  rw [← hG0 t,← hU,U.left_inv ht]

lemma dense_of_analytic (n : ℤ)
    (hp : AnalyticOnNhd ℝ (shoot n (π/2)) univ)
    (hm : AnalyticOnNhd ℝ (shoot n (-(π/2))) univ) (p : ℝ × ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℝ × ℝ, dist q p < δ ∧ ∃ y z : ℝ, shoot n y q ≠ shoot n z q := by
  by_contra! h
  exact shoot_graphs_distinct n (hp.eq_of_eventuallyEq hm
    (Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun _ hq => h _ hq _ _⟩))

end OMA.P286464

theorem OMA.solution : type_of% @OMA.S_mo_286464.main := by
  exact OMA.P286464.solution_of_dense_separation fun n =>
    OMA.P286464.dense_of_analytic n (OMA.P286464.shoot_analytic n _) (OMA.P286464.shoot_analytic n _)
