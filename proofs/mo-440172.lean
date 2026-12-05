import OMAStatements.S_mo_440172
import Mathlib

/-!
MathOverflow 440172: the proof from the question. On coefficient vectors `c ∈ ℂ^(m+1)`, the
maps `c ↦ ∫₀¹ |p_c|` and `c ↦ ∫₀¹ |p_c'|` are continuous and homogeneous, and the first is
positive away from `0` (a nonzero polynomial has finitely many roots). Compactness of the unit
sphere gives `∫₀¹ |q'| ≤ C ∫₀¹ |q|` for all `q ∈ P_m`. Rescaling `q(ξ) = p((b-a)ξ + a)` gives
the bound on `[a,b]` with `C/(b-a)`. Since `U` is open, `f(·,y)` agrees with its polynomial
near each point of `[a,b]`, so `f_x` is the polynomial's derivative there.
-/

namespace OMA.P440172

open Polynomial

variable {m : ℕ}

noncomputable def ev (c : Fin (m + 1) → ℂ) (x : ℂ) : ℂ := ∑ i, c i * x ^ (i : ℕ)

noncomputable def dv (c : Fin (m + 1) → ℂ) (x : ℂ) : ℂ :=
  ∑ i, c i * ((i : ℕ) : ℂ) * x ^ ((i : ℕ) - 1)

noncomputable def L (c : Fin (m + 1) → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, ‖ev c (t : ℂ)‖

noncomputable def D (c : Fin (m + 1) → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, ‖dv c (t : ℂ)‖

lemma ev_cont : Continuous (fun q : (Fin (m + 1) → ℂ) × ℝ => ‖ev q.1 (q.2 : ℂ)‖) := by
  unfold ev; fun_prop

lemma dv_cont : Continuous (fun q : (Fin (m + 1) → ℂ) × ℝ => ‖dv q.1 (q.2 : ℂ)‖) := by
  unfold dv; fun_prop

lemma L_cont : Continuous (L (m := m)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun c (t : ℝ) => ‖ev c (t : ℂ)‖) ev_cont 0 1

lemma D_cont : Continuous (D (m := m)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun c (t : ℝ) => ‖dv c (t : ℂ)‖) dv_cont 0 1

lemma L_smul (s : ℂ) (c : Fin (m + 1) → ℂ) : L (s • c) = ‖s‖ * L c := by
  unfold L
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t
  rw [← norm_mul]; congr 1
  simp [ev, Finset.mul_sum, mul_assoc]

lemma D_smul (s : ℂ) (c : Fin (m + 1) → ℂ) : D (s • c) = ‖s‖ * D c := by
  unfold D
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t
  rw [← norm_mul]; congr 1
  simp [dv, Finset.mul_sum, mul_assoc]

lemma D_nonneg (c : Fin (m + 1) → ℂ) : 0 ≤ D c :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)

noncomputable def P (c : Fin (m + 1) → ℂ) : ℂ[X] := ∑ i, C (c i) * X ^ (i : ℕ)

lemma P_eval (c : Fin (m + 1) → ℂ) (x : ℂ) : (P c).eval x = ev c x := by
  simp [P, ev, eval_finset_sum]

lemma P_coeff (c : Fin (m + 1) → ℂ) (j : Fin (m + 1)) : (P c).coeff j = c j := by
  simp [P, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

lemma L_pos (c : Fin (m + 1) → ℂ) (hc : c ≠ 0) : 0 < L c := by
  have hP : P c ≠ 0 := by
    intro h
    apply hc; ext j
    simpa [h] using (P_coeff c j).symm
  have hfin : Set.Finite {x : ℂ | IsRoot (P c) x} := by
    by_contra h
    exact hP (eq_zero_of_infinite_isRoot _ h)
  have hinf : Set.Infinite ((fun t : ℝ => (t : ℂ)) '' Set.Icc 0 1) :=
    (Set.Icc_infinite zero_lt_one).image Complex.ofReal_injective.injOn
  obtain ⟨z, hz, hzr⟩ := (hinf.diff hfin).nonempty
  obtain ⟨x0, hx0, rfl⟩ := hz
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (ev_cont.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
  · exact fun _ _ => norm_nonneg _
  · refine ⟨x0, hx0, ?_⟩
    rw [norm_pos_iff, ← P_eval]
    exact hzr

lemma core : ∃ K : ℝ, ∀ c : Fin (m + 1) → ℂ, D c ≤ K * L c := by
  have hS : IsCompact (Metric.sphere (0 : Fin (m + 1) → ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Fin (m + 1) → ℂ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨c0, hc0, hmin⟩ := hS.exists_isMinOn hne L_cont.continuousOn
  obtain ⟨c1, hc1, hmax⟩ := hS.exists_isMaxOn hne D_cont.continuousOn
  have hc0ne : c0 ≠ 0 := by
    rintro rfl; simp at hc0
  have hδ : 0 < L c0 := L_pos c0 hc0ne
  refine ⟨D c1 / L c0, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    have h1 := L_smul 0 (0 : Fin (m + 1) → ℂ)
    have h2 := D_smul 0 (0 : Fin (m + 1) → ℂ)
    simp at h1 h2
    rw [h1, h2]; simp
  · have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
    set u : Fin (m + 1) → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c with hu
    have hus : u ∈ Metric.sphere (0 : Fin (m + 1) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hu, norm_smul]
      simp [hn.ne']
    have hcu : c = ((‖c‖ : ℝ) : ℂ) • u := by
      rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne']; simp
    have hDu : D u ≤ D c1 := hmax hus
    have hLu : L c0 ≤ L u := hmin hus
    rw [hcu, D_smul, L_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    have hD1 : 0 ≤ D c1 := D_nonneg c1
    calc ‖c‖ * D u ≤ ‖c‖ * D c1 := by gcongr
      _ = D c1 / L c0 * (‖c‖ * L c0) := by field_simp
      _ ≤ D c1 / L c0 * (‖c‖ * L u) := by gcongr

lemma poly_eval (p : ℂ[X]) (hp : p.natDegree ≤ m) (x : ℂ) :
    p.eval x = ev (fun i : Fin (m + 1) => p.coeff i) x := by
  rw [eval_eq_sum_range' (n := m + 1) (by omega), ev,
    Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]

lemma poly_deriv (p : ℂ[X]) (hp : p.natDegree ≤ m) (x : ℂ) :
    (derivative p).eval x = dv (fun i : Fin (m + 1) => p.coeff i) x := by
  rw [derivative_eval, sum_over_range' p (by simp) (m + 1) (by omega), dv,
    Fin.sum_univ_eq_sum_range (fun i => p.coeff i * (i : ℂ) * x ^ (i - 1))]

lemma unit_ineq : ∃ K : ℝ, ∀ p : ℂ[X], p.natDegree ≤ m →
    ∫ t in (0 : ℝ)..1, ‖(derivative p).eval (t : ℂ)‖ ≤
      K * ∫ t in (0 : ℝ)..1, ‖p.eval (t : ℂ)‖ := by
  obtain ⟨K, hK⟩ := core (m := m)
  refine ⟨K, fun p hp => ?_⟩
  have := hK (fun i => p.coeff i)
  simpa [L, D, poly_eval p hp, poly_deriv p hp] using this

lemma scaled_ineq : ∃ K : ℝ, ∀ p : ℂ[X], p.natDegree ≤ m → ∀ a b : ℝ, a < b →
    ∫ t in a..b, ‖(derivative p).eval (t : ℂ)‖ ≤
      K / (b - a) * ∫ t in a..b, ‖p.eval (t : ℂ)‖ := by
  obtain ⟨K, hK⟩ := unit_ineq (m := m)
  refine ⟨K, fun p hp a b hab => ?_⟩
  have hba : (b - a) ≠ 0 := sub_ne_zero.2 hab.ne'
  set q : ℂ[X] := p.comp (C ((b - a : ℝ) : ℂ) * X + C (a : ℂ)) with hq
  have hqd : q.natDegree ≤ m := by
    calc q.natDegree ≤ p.natDegree * (C ((b - a : ℝ) : ℂ) * X + C (a : ℂ)).natDegree :=
          natDegree_comp_le
      _ ≤ m * 1 := Nat.mul_le_mul hp natDegree_linear_le
      _ = m := mul_one m
  have h := hK q hqd
  have e1 : ∫ t in (0 : ℝ)..1, ‖(derivative q).eval (t : ℂ)‖ =
      ∫ t in a..b, ‖(derivative p).eval (t : ℂ)‖ := by
    have : ∀ t : ℝ, ‖(derivative q).eval (t : ℂ)‖ =
        (b - a) * (fun x : ℝ => ‖(derivative p).eval (x : ℂ)‖) ((b - a) * t + a) := by
      intro t
      simp only [hq, derivative_comp, eval_mul, eval_comp, eval_add, eval_C, eval_X,
        derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one,
        add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (sub_pos.2 hab)]
      push_cast; ring_nf
    have key := intervalIntegral.integral_comp_mul_add
      (f := fun x : ℝ => ‖(derivative p).eval (x : ℂ)‖) (a := 0) (b := 1) hba a
    simp only [mul_zero, mul_one, zero_add, sub_add_cancel, smul_eq_mul] at key
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, key, mul_inv_cancel_left₀ hba]
  have e2 : ∫ t in (0 : ℝ)..1, ‖q.eval (t : ℂ)‖ =
      (b - a)⁻¹ * ∫ t in a..b, ‖p.eval (t : ℂ)‖ := by
    have : ∀ t : ℝ, ‖q.eval (t : ℂ)‖ =
        (fun x : ℝ => ‖p.eval (x : ℂ)‖) ((b - a) * t + a) := by
      intro t
      simp only [hq, eval_comp, eval_add, eval_mul, eval_C, eval_X]
      push_cast; ring_nf
    have key := intervalIntegral.integral_comp_mul_add
      (f := fun x : ℝ => ‖p.eval (x : ℂ)‖) (a := 0) (b := 1) hba a
    simp only [mul_zero, mul_one, zero_add, sub_add_cancel, smul_eq_mul] at key
    simp_rw [this]
    rw [key]
  rw [e1, e2] at h
  calc _ ≤ K * ((b - a)⁻¹ * ∫ t in a..b, ‖p.eval (t : ℂ)‖) := h
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]

end OMA.P440172

open OMA.P440172 in
theorem OMA.solution : type_of% @OMA.S_mo_440172.main := by
  intro U hU m _ K _ hKU f _ hpoly
  obtain ⟨C, hC⟩ := scaled_ineq (m := m)
  refine ⟨C, fun a b ha hab hb y hy => ?_⟩
  obtain ⟨p, hp, hfp⟩ := hpoly y hy
  have hmem : ∀ x ∈ Set.uIcc a b, ((x : ℂ), y) ∈ U := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact hKU x ⟨ha.trans hx.1, hx.2.trans hb⟩ y hy
  have h1 : ∫ x in a..b, ‖deriv (fun z : ℂ => f (z, y)) (x : ℂ)‖ =
      ∫ x in a..b, ‖(Polynomial.derivative p).eval (x : ℂ)‖ := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hopen : IsOpen {z : ℂ | (z, y) ∈ U} :=
      hU.preimage (Continuous.prodMk continuous_id continuous_const)
    have hev : (fun z : ℂ => f (z, y)) =ᶠ[nhds (x : ℂ)] fun z => p.eval z := by
      filter_upwards [hopen.mem_nhds (hmem x hx)] with z hz
      exact hfp z hz
    simp only
    rw [hev.deriv_eq, Polynomial.deriv]
  have h2 : ∫ x in a..b, ‖f ((x : ℂ), y)‖ = ∫ x in a..b, ‖p.eval (x : ℂ)‖ := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [hfp _ (hmem x hx)]
  rw [h1, h2]
  exact hC p hp a b hab
