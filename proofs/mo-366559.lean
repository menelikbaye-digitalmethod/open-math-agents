import OMAStatements.S_mo_366559
import Mathlib

namespace OMA.P366559

abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

noncomputable def e (n : ℕ) : H := lp.single 2 n (1:ℂ)

lemma e_apply (n m : ℕ) : (e n : H) m = if m = n then 1 else 0 := by
  unfold e
  rw [lp.single_apply]
  simp [Pi.single_apply]

lemma e_ne (n : ℕ) : e n ≠ 0 := by
  intro h
  have := congrArg (fun f : H => f n) h
  simp [e_apply] at this

instance : Nontrivial H := ⟨⟨e 0, 0, e_ne 0⟩⟩

lemma p2 : (0:ℝ) < (2:ENNReal).toReal := by norm_num

lemma shift_mem (f : H) : Memℓp (E := fun _ : ℕ => ℂ) (fun n => f (n+1)) 2 := by
  apply memℓp_gen
  have := (lp.memℓp f).summable p2
  exact this.comp_injective (add_left_injective 1)

noncomputable def Bfun (f : H) : H := ⟨fun n => f (n+1), shift_mem f⟩

lemma Bfun_apply (f : H) (n : ℕ) : Bfun f n = f (n+1) := rfl

lemma Bfun_norm (f : H) : ‖Bfun f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  apply lp.norm_le_of_forall_sum_le p2 (norm_nonneg _)
  intro s
  have := lp.sum_rpow_le_norm_rpow p2 f (s.map ⟨fun n => n+1, add_left_injective 1⟩)
  rw [Finset.sum_map] at this
  exact this

noncomputable def Blin : H →ₗ[ℂ] H where
  toFun := Bfun
  map_add' f g := by
    apply lp.ext; funext n
    simp [Bfun_apply]
  map_smul' c f := by
    apply lp.ext; funext n
    simp [Bfun_apply]

noncomputable def B : H →L[ℂ] H := Blin.mkContinuous 1 Bfun_norm

lemma B_apply (f : H) (n : ℕ) : B f n = f (n+1) := rfl

lemma B_e0 : B (e 0) = 0 := by
  apply lp.ext; funext n
  simp [B_apply, e_apply]

lemma B_e_succ (n : ℕ) : B (e (n+1)) = e n := by
  apply lp.ext; funext m
  simp [B_apply, e_apply]

noncomputable def ev (n : ℕ) : H →L[ℂ] ℂ := innerSL ℂ (e n)

lemma ev_apply (n : ℕ) (g : H) : ev n g = g n := by
  have h : ev n g = inner ℂ (e n) g := rfl
  rw [h]
  unfold e
  rw [lp.inner_single_left]
  simp

noncomputable def R (n : ℕ) : H →L[ℂ] H := (ev n).smulRight (e 0)

lemma R_apply (n : ℕ) (g : H) : R n g = g n • e 0 := by
  unfold R
  rw [ContinuousLinearMap.smulRight_apply, ev_apply]

noncomputable def N : H →L[ℂ] H := B - R 1

noncomputable def c : ℂ := ((‖N‖ + 2 : ℝ) : ℂ)

noncomputable def T : H →L[ℂ] H := c • R 0 + N

noncomputable def K : H →L[ℂ] H := (ev 1 - c • ev 0).smulRight (e 0)

lemma T_add_K : T + K = B := by
  ext1 g
  simp only [T, K, N, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply, R_apply, ev_apply,
    smul_eq_mul]
  module

lemma compact_K : IsCompactOperator K := by
  refine ⟨(fun z : ℂ => z • e 0) '' Metric.closedBall 0 1,
    (isCompact_closedBall 0 1).image (by fun_prop), ?_⟩
  have h1 : (ev 1 - c • ev 0) ⁻¹' Metric.closedBall 0 1 ∈ nhds (0 : H) := by
    apply (ev 1 - c • ev 0).continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact Metric.closedBall_mem_nhds 0 one_pos
  apply Filter.mem_of_superset h1
  intro g hg
  exact ⟨(ev 1 - c • ev 0) g, hg, rfl⟩

lemma mem_spec (A : H →L[ℂ] H) (μ : ℂ) (v : H) (hv : v ≠ 0) (h : A v = μ • v) :
    μ ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨u, hu⟩ := hu
  apply hv
  have h1 : (algebraMap ℂ (H →L[ℂ] H) μ - A) v = 0 := by
    simp [h, Algebra.algebraMap_eq_smul_one]
  have h2 : ((↑u⁻¹ : H →L[ℂ] H) * ↑u) v = v := by rw [Units.inv_mul]; rfl
  rw [← h2, ContinuousLinearMap.mul_apply, hu, h1, map_zero]

lemma not_mem_spec (P M : H →L[ℂ] H) (c lam : ℂ) (hPP : P * P = P) (hPN : P * M = 0)
    (hNP : M * P = 0) (hlam : ‖M‖ < ‖lam‖) (hc : lam ≠ c) : lam ∉ spectrum ℂ (c • P + M) := by
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    exact absurd hlam (not_lt.2 (norm_nonneg _))
  have hres : lam ∈ resolventSet ℂ M := spectrum.mem_resolventSet_of_norm_lt hlam
  rw [spectrum.mem_resolventSet_iff] at hres
  obtain ⟨u, hu⟩ := hres
  have hLR : (algebraMap ℂ (H →L[ℂ] H) lam - M) * (↑u⁻¹ : H →L[ℂ] H) = 1 := by
    rw [← hu]; exact Units.mul_inv u
  have hRL : (↑u⁻¹ : H →L[ℂ] H) * (algebraMap ℂ (H →L[ℂ] H) lam - M) = 1 := by
    rw [← hu]; exact Units.inv_mul u
  generalize (↑u⁻¹ : H →L[ℂ] H) = Rr at hLR hRL
  have hPL : P * (algebraMap ℂ (H →L[ℂ] H) lam - M) = lam • P := by
    simp only [mul_sub, hPN, sub_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hLP : (algebraMap ℂ (H →L[ℂ] H) lam - M) * P = lam • P := by
    simp only [sub_mul, hNP, sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  generalize hL : (algebraMap ℂ (H →L[ℂ] H) lam - M) = L at hLR hRL hPL hLP
  have hPR : P * Rr = lam⁻¹ • P := by
    rw [eq_inv_smul_iff₀ hlam0]
    calc lam • (P * Rr) = (lam • P) * Rr := (smul_mul_assoc _ _ _).symm
      _ = P * L * Rr := by rw [hPL]
      _ = P := by rw [mul_assoc, hLR, mul_one]
  have hRP : Rr * P = lam⁻¹ • P := by
    rw [eq_inv_smul_iff₀ hlam0]
    calc lam • (Rr * P) = Rr * (lam • P) := (mul_smul_comm _ _ _).symm
      _ = Rr * (L * P) := by rw [hLP]
      _ = P := by rw [← mul_assoc, hRL, one_mul]
  have hel : algebraMap ℂ (H →L[ℂ] H) lam - (c • P + M) = L - c • P := by
    rw [← hL]; abel
  have hlc : lam - c ≠ 0 := sub_ne_zero.2 hc
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d * lam = c * lam⁻¹ + c * d := by
    refine ⟨c / (lam * (lam - c)), ?_⟩
    field_simp
    ring
  have key : (d * lam) • P = (c * lam⁻¹) • P + (c * d) • P := by
    rw [← add_smul, hd]
  have key2 : (d * lam) • P = (c * lam⁻¹) • P + (d * c) • P := by
    rw [key, mul_comm d c]
  rw [spectrum.notMem_iff, hel]
  have e1 : (L - c • P) * (Rr + d • P)
      = L * Rr + d • (L * P) - c • (P * Rr) - (c * d) • (P * P) := by
    simp only [sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module
  have e2 : (Rr + d • P) * (L - c • P)
      = Rr * L + d • (P * L) - c • (Rr * P) - (d * c) • (P * P) := by
    simp only [sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module
  refine ⟨⟨L - c • P, Rr + d • P, ?_, ?_⟩, rfl⟩
  · rw [e1, hLR, hLP, hPR, hPP, smul_smul, smul_smul, key]; abel
  · rw [e2, hRL, hPL, hRP, hPP, smul_smul, smul_smul, key2]; abel

lemma R0_R0 : R 0 * R 0 = R 0 := by
  ext1 g
  rw [ContinuousLinearMap.mul_apply, R_apply, R_apply]
  simp [e_apply]

lemma R0_N : R 0 * N = 0 := by
  ext1 g
  rw [ContinuousLinearMap.mul_apply, R_apply]
  have hN : N g = B g - g 1 • e 0 := by simp [N, R_apply]
  have h0 : (N g) 0 = 0 := by
    rw [hN, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, B_apply, e_apply]
    simp
  rw [h0, zero_smul]
  rfl

lemma N_R0 : N * R 0 = 0 := by
  ext1 g
  rw [ContinuousLinearMap.mul_apply, R_apply]
  simp [N, R_apply, B_e0, e_apply]

lemma norm_c : ‖c‖ = ‖N‖ + 2 := by
  unfold c
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma T_e0 : T (e 0) = c • e 0 := by
  simp [T, N, R_apply, B_e0, e_apply]

lemma T_e1 : T (e 1) = (0:ℂ) • e 1 := by
  have h := B_e_succ 0
  simp only [zero_add] at h
  simp [T, N, R_apply, h, e_apply]

lemma not_conn : ¬ IsConnected (spectrum ℂ T) := by
  rintro ⟨_, hpre⟩
  have h0 : (0:ℂ) ∈ spectrum ℂ T := mem_spec T 0 (e 1) (e_ne 1) T_e1
  have hc : c ∈ spectrum ℂ T := mem_spec T c (e 0) (e_ne 0) T_e0
  have hcover : spectrum ℂ T ⊆ Metric.ball (0:ℂ) (‖N‖ + 1) ∪ (Metric.closedBall (0:ℂ) (‖N‖ + 1))ᶜ := by
    intro z hz
    rcases lt_trichotomy ‖z‖ (‖N‖ + 1) with h | h | h
    · left; simpa using h
    · exfalso
      refine not_mem_spec (R 0) N c z R0_R0 R0_N N_R0 (by rw [h]; linarith) ?_ hz
      intro hzc
      rw [hzc, norm_c] at h
      linarith
    · right; simpa using h
  obtain ⟨z, _, hz1, hz2⟩ := hpre _ _ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hcover
    ⟨0, h0, by simpa using (by positivity : (0:ℝ) < ‖N‖ + 1)⟩
    ⟨c, hc, by simp [norm_c]⟩
  exact hz2 (Metric.ball_subset_closedBall hz1)

lemma ker_B (g : H) (h : B g = 0) : g = g 0 • e 0 := by
  apply lp.ext; funext n
  cases n with
  | zero => simp [e_apply]
  | succ m =>
    have := congrArg (fun f : H => f m) h
    simp [B_apply] at this
    simp [e_apply, this]

lemma Q_zero (Q : H →L[ℂ] H) (hQQ : Q * Q = Q) (hQB : Q * B = B * Q) (h0 : Q (e 0) = 0) :
    Q = 0 := by
  have hn : ∀ n, Q (e n) = 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have h1 : B (Q (e (n+1))) = 0 := by
        have := congrArg (fun A : H →L[ℂ] H => A (e (n+1))) hQB
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [← this, B_e_succ, ih]
      have h2 := ker_B _ h1
      have h3 : Q (Q (e (n+1))) = Q (e (n+1)) := by
        have := congrArg (fun A : H →L[ℂ] H => A (e (n+1))) hQQ
        simpa using this
      calc Q (e (n+1)) = Q (Q (e (n+1))) := h3.symm
        _ = Q ((Q (e (n+1))) 0 • e 0) := congrArg Q h2
        _ = 0 := by rw [map_smul, h0, smul_zero]
  apply lp.ext_continuousLinearMap (by norm_num : (2:ENNReal) ≠ ⊤)
  intro n
  apply ContinuousLinearMap.ext_ring
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    ContinuousLinearMap.zero_apply]
  exact hn n

instance : TopologicalSpace.SeparableSpace H := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h1 : TopologicalSpace.IsSeparable (Set.range e) := (Set.countable_range e).isSeparable
  have h2 := h1.span (R := ℂ)
  have h3 := h2.closure
  apply h3.mono
  intro g _
  have hs := lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) g
  apply mem_closure_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro i _
  have : lp.single 2 i (g i) = g i • e i := by
    unfold e
    rw [← lp.single_smul]
    simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma not_fd : ¬ FiniteDimensional ℂ H := by
  intro hfd
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    have h : inner ℂ (e i) (e j) = ev i (e j) := rfl
    rw [h, ev_apply, e_apply]
  have := hon.linearIndependent.finite
  exact not_finite ℕ

end OMA.P366559

open OMA.P366559 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366559.main) := by
  intro hmain
  obtain ⟨P, hPP, hP0, hP1, hcomm⟩ := hmain H not_fd T not_conn K compact_K
  rw [T_add_K] at hcomm
  have h1 : B (P (e 0)) = 0 := by
    have := congrArg (fun A : H →L[ℂ] H => A (e 0)) hcomm
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [← this, B_e0, map_zero]
  have h2 := ker_B _ h1
  have h3 : P (P (e 0)) = P (e 0) := by
    have := congrArg (fun A : H →L[ℂ] H => A (e 0)) hPP
    simpa using this
  have h4 : (P (e 0)) 0 • P (e 0) = P (e 0) := by
    rw [← map_smul, ← h2]; exact h3
  by_cases hz : P (e 0) = 0
  · exact hP0 (Q_zero P hPP hcomm hz)
  · have hμ : (P (e 0)) 0 = 1 := by
      by_contra hne
      apply hz
      have : ((P (e 0)) 0 - 1) • P (e 0) = 0 := by rw [sub_smul, h4, one_smul, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    have hQ : (1 - P) = 0 := by
      apply Q_zero (1 - P)
      · rw [sub_mul, mul_sub, mul_sub, hPP]; simp
      · rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
      · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h2, hμ, one_smul,
          sub_self]
    exact hP1 (sub_eq_zero.1 hQ).symm
