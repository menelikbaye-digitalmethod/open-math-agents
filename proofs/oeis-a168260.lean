import OMAStatements.S_oeis_a168260

namespace A168260

open OMA.S_oeis_a168260

/-! ### The recurrence for `e` -/

theorem etab_length (m : ℕ) : (etab m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (etab m ++ [∑ k ∈ Finset.range (m + 1), M m k * (etab m).getD k 0]).length = m + 1 + 1
    rw [List.length_append, ih]
    rfl

theorem etab_getD_stable (m0 i : ℕ) (hi : i ≤ m0) (N : ℕ) (hN : m0 ≤ N) :
    (etab N).getD i 0 = (etab m0).getD i 0 := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hMN ih =>
    show (etab N ++ [∑ k ∈ Finset.range (N + 1), M N k * (etab N).getD k 0]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [etab_length]; omega), ih]

theorem etab_getD (N i : ℕ) (hi : i ≤ N) : (etab N).getD i 0 = e i :=
  etab_getD_stable i i (le_refl i) N hi

theorem e_succ (m : ℕ) : e (m + 1) = ∑ k ∈ Finset.range (m + 1), M m k * e k := by
  have h : e (m + 1)
      = (etab m ++ [∑ k ∈ Finset.range (m + 1), M m k * (etab m).getD k 0]).getD (m + 1) 0 := rfl
  rw [h, List.getD_append_right _ _ _ _ (by rw [etab_length]), etab_length]
  simp only [Nat.sub_self, List.getD_cons_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [etab_getD m k (by omega)]

theorem e_zero : e 0 = 1 := rfl

theorem S_eq (n : ℕ) : S n = e (n + 1) := by
  rw [e_succ]
  rfl

theorem M_eq (m k : ℕ) : M m k = m + 1 - max k ((m + 1) / 2) := by
  unfold M B
  rw [Finset.sum_boole]
  have h : (Finset.Icc k m).filter (fun j => (m + 1) / 2 ≤ j ∧ j ≤ m)
      = Finset.Icc (max k ((m + 1) / 2)) m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [h, Nat.card_Icc]
  simp

/-! ### Partial sums -/

/-- `s1 m = e 0 + ... + e m`. -/
noncomputable def s1 (m : ℕ) : ℝ := ∑ k ∈ Finset.range (m + 1), (e k : ℝ)

/-- `s2 m = s1 0 + ... + s1 m`. -/
noncomputable def s2 (m : ℕ) : ℝ := ∑ k ∈ Finset.range (m + 1), s1 k

theorem s1_succ (m : ℕ) : s1 (m + 1) = s1 m + (e (m + 1) : ℝ) := by
  unfold s1
  rw [Finset.sum_range_succ]

theorem s2_succ (m : ℕ) : s2 (m + 1) = s2 m + s1 (m + 1) := by
  unfold s2
  rw [Finset.sum_range_succ]

theorem s1_nonneg (m : ℕ) : 0 ≤ s1 m := by
  unfold s1
  exact Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)

theorem s2_nonneg (m : ℕ) : 0 ≤ s2 m := by
  unfold s2
  exact Finset.sum_nonneg (fun k _ => s1_nonneg k)

theorem dsum (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((m : ℝ) + 1 - (k : ℝ)) * (e k : ℝ) = s2 m := by
  induction m with
  | zero => simp [s2, s1]
  | succ m ih =>
    rw [Finset.sum_range_succ, s2_succ, ← ih]
    have h1 : ∑ k ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) + 1 - (k : ℝ)) * (e k : ℝ)
        = ∑ k ∈ Finset.range (m + 1), ((m : ℝ) + 1 - (k : ℝ)) * (e k : ℝ)
          + ∑ k ∈ Finset.range (m + 1), (e k : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [h1, s1_succ]
    unfold s1
    push_cast
    ring

/-- The correction coming from the cap `(m+1)/2`. -/
noncomputable def cc (h : ℕ) : ℝ := if h = 0 then 0 else s2 (h - 1)

theorem cc_nonneg (h : ℕ) : 0 ≤ cc h := by
  unfold cc
  split_ifs
  · exact le_refl 0
  · exact s2_nonneg _

theorem cc_mono : Monotone cc := by
  apply monotone_nat_of_le_succ
  intro h
  unfold cc
  rcases h with _ | h
  · simp
    exact s2_nonneg 0
  · simp only [Nat.succ_ne_zero, if_false]
    have := s2_succ h
    have h1 := s1_nonneg (h + 1)
    show s2 h ≤ s2 (h + 1)
    linarith

theorem cc_eq (h : ℕ) : ∑ k ∈ Finset.range h, ((h : ℝ) - (k : ℝ)) * (e k : ℝ) = cc h := by
  unfold cc
  rcases h with _ | h
  · simp
  · simp only [Nat.succ_ne_zero, if_false]
    have := dsum h
    show ∑ k ∈ Finset.range (h + 1), (((h + 1 : ℕ) : ℝ) - (k : ℝ)) * (e k : ℝ) = s2 h
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring

/-- The main recurrence: `e (m + 1) = s2 m - cc ((m + 1) / 2)`. -/
theorem e_rec (m : ℕ) : (e (m + 1) : ℝ) = s2 m - cc ((m + 1) / 2) := by
  obtain ⟨h, hh⟩ : ∃ h, h = (m + 1) / 2 := ⟨_, rfl⟩
  have hhm : h ≤ m + 1 := by omega
  rw [e_succ]
  push_cast
  rw [← hh, ← dsum m, ← cc_eq h]
  have hterm : ∀ k ∈ Finset.range (m + 1), ((M m k : ℕ) : ℝ) * (e k : ℝ)
      = ((m : ℝ) + 1 - (k : ℝ)) * (e k : ℝ)
        - (if k < h then ((h : ℝ) - (k : ℝ)) * (e k : ℝ) else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [M_eq, ← hh]
    by_cases hkh : k < h
    · rw [if_pos hkh, max_eq_right (by omega)]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [if_neg hkh, max_eq_left (by omega)]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_filter]
  have hf : (Finset.range (m + 1)).filter (fun k => k < h) = Finset.range h := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf]

/-- The correction `c m`. -/
noncomputable def c (m : ℕ) : ℝ := cc ((m + 1) / 2)

theorem c_nonneg (m : ℕ) : 0 ≤ c m := cc_nonneg _

theorem c_mono (m : ℕ) : c m ≤ c (m + 1) := by
  unfold c
  apply cc_mono
  omega

/-- The three-term recurrence with a small perturbation. -/
theorem e_three (m : ℕ) :
    (e (m + 3) : ℝ) = 3 * (e (m + 2) : ℝ) - (e (m + 1) : ℝ)
      + (2 * c (m + 1) - c m - c (m + 2)) := by
  have h0 := e_rec m
  have h1 := e_rec (m + 1)
  have h2 := e_rec (m + 2)
  have a1 := s1_succ m
  have a2 := s1_succ (m + 1)
  have b1 := s2_succ m
  have b2 := s2_succ (m + 1)
  unfold c
  linarith

/-! ### The dominant root -/

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_gt : (2.23 : ℝ) < Real.sqrt 5 := by
  have h : Real.sqrt ((2.23 : ℝ) ^ 2) = 2.23 := Real.sqrt_sq (by norm_num)
  rw [← h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_lt : Real.sqrt 5 < (2.24 : ℝ) := by
  have h : Real.sqrt ((2.24 : ℝ) ^ 2) = 2.24 := Real.sqrt_sq (by norm_num)
  rw [← h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The dominant root `λ = φ²`. -/
noncomputable def lam : ℝ := (3 + Real.sqrt 5) / 2

/-- The other root `μ = 1/λ`. -/
noncomputable def mu : ℝ := (3 - Real.sqrt 5) / 2

theorem lam_eq : ((1 + Real.sqrt 5) / 2) ^ 2 = lam := by
  unfold lam
  nlinarith [sqrt5_sq]

theorem lam_add_mu : lam + mu = 3 := by
  unfold lam mu
  ring

theorem lam_mul_mu : lam * mu = 1 := by
  unfold lam mu
  nlinarith [sqrt5_sq]

theorem lam_gt : (2.615 : ℝ) < lam := by
  unfold lam
  linarith [sqrt5_gt]

theorem lam_lt : lam < (2.62 : ℝ) := by
  unfold lam
  linarith [sqrt5_lt]

theorem mu_gt : (0.38 : ℝ) < mu := by
  unfold mu
  linarith [sqrt5_lt]

theorem mu_lt : mu < (0.385 : ℝ) := by
  unfold mu
  linarith [sqrt5_gt]

theorem lam_pos : 0 < lam := by linarith [lam_gt]

theorem lam_sq : lam ^ 2 = 3 * lam - 1 := by
  have h1 := lam_add_mu
  have h2 := lam_mul_mu
  nlinarith

/-! ### Growth bounds -/

theorem growth (m : ℕ) :
    (e m : ℝ) ≤ lam ^ m ∧ s1 m * (lam - 1) ≤ lam ^ (m + 1) ∧ s2 m ≤ lam ^ (m + 1) := by
  have hl := lam_gt
  have hl1 : 0 < lam - 1 := by linarith
  induction m with
  | zero =>
    have h0 : (e 0 : ℝ) = 1 := by
      rw [e_zero]
      norm_num
    refine ⟨by rw [h0]; norm_num, ?_, ?_⟩
    · unfold s1
      simp [h0]
    · unfold s2 s1
      simp [h0]
      linarith
  | succ m ih =>
    obtain ⟨_, i2, i3⟩ := ih
    have hp : 0 < lam ^ (m + 1) := pow_pos lam_pos _
    have he : (e (m + 1) : ℝ) ≤ lam ^ (m + 1) := by
      rw [e_rec]
      linarith [cc_nonneg ((m + 1) / 2)]
    have e2 : lam ^ (m + 1 + 1) = lam ^ (m + 1) * lam := pow_succ _ _
    have hs1 : s1 (m + 1) * (lam - 1) ≤ lam ^ (m + 1 + 1) := by
      rw [s1_succ, e2]
      nlinarith
    refine ⟨he, hs1, ?_⟩
    have e3 : lam ^ (m + 1 + 1 + 1) = lam ^ (m + 1) * lam ^ 2 := by
      rw [pow_succ, pow_succ]
      ring
    have hmain : s2 (m + 1) * (lam - 1) ≤ lam ^ (m + 1 + 1) * (lam - 1) := by
      rw [s2_succ, e2]
      have h4 : s2 m * (lam - 1) ≤ lam ^ (m + 1) * (lam - 1) :=
        mul_le_mul_of_nonneg_right i3 hl1.le
      have h5 : lam ^ (m + 1) * lam * (lam - 1) = lam ^ (m + 1) * (lam - 1) + lam ^ (m + 1) * lam
          := by
        have := lam_sq
        nlinarith
      rw [e2] at hs1
      nlinarith
    exact le_of_mul_le_mul_right hmain hl1

theorem c_le (m : ℕ) : c m ≤ lam ^ ((m + 1) / 2) := by
  unfold c cc
  split_ifs with h
  · rw [h]
    norm_num
  · have h1 := (growth ((m + 1) / 2 - 1)).2.2
    have e1 : (m + 1) / 2 - 1 + 1 = (m + 1) / 2 := by omega
    rw [e1] at h1
    exact h1

/-- The perturbation. -/
noncomputable def del (m : ℕ) : ℝ := 2 * c (m + 1) - c m - c (m + 2)

theorem del_abs (m : ℕ) : |del m| ≤ 2 * lam ^ ((m + 3) / 2) := by
  unfold del
  have h0 := c_nonneg m
  have h1 := c_mono m
  have h2 := c_mono (m + 1)
  have h3 := c_le (m + 2)
  have e1 : (m + 2 + 1) / 2 = (m + 3) / 2 := by omega
  rw [e1] at h3
  rw [abs_le]
  constructor <;> linarith

theorem ratio_bound (m : ℕ) : lam ^ ((m + 3) / 2) ≤ lam ^ (m + 2) * (2 / 3 : ℝ) ^ m := by
  obtain ⟨j, hj⟩ : ∃ j, m + 2 = (m + 3) / 2 + j := ⟨m + 2 - (m + 3) / 2, by omega⟩
  have h1 : lam ^ (m + 2) = lam ^ ((m + 3) / 2) * lam ^ j := by
    rw [← pow_add, ← hj]
  have h2 : (2 / 3 : ℝ) ^ (2 * j) ≤ (2 / 3 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (1 : ℝ) ≤ lam ^ j * (2 / 3 : ℝ) ^ (2 * j) := by
    rw [pow_mul, ← mul_pow]
    apply one_le_pow₀
    have := lam_gt
    norm_num
    linarith
  have hp : 0 < lam ^ ((m + 3) / 2) := pow_pos lam_pos _
  have hpj : 0 ≤ lam ^ j := (pow_pos lam_pos _).le
  have h4 : (1 : ℝ) ≤ lam ^ j * (2 / 3 : ℝ) ^ m :=
    le_trans h3 (mul_le_mul_of_nonneg_left h2 hpj)
  rw [h1]
  calc lam ^ ((m + 3) / 2) = lam ^ ((m + 3) / 2) * 1 := by ring
    _ ≤ lam ^ ((m + 3) / 2) * (lam ^ j * (2 / 3 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left h4 hp.le
    _ = lam ^ ((m + 3) / 2) * lam ^ j * (2 / 3 : ℝ) ^ m := by ring

/-! ### The sequences `u` and `v` -/

/-- `u m = e (m + 1) - μ e m`. -/
noncomputable def u (m : ℕ) : ℝ := (e (m + 1) : ℝ) - mu * (e m : ℝ)

/-- `v m = u m / λ ^ m`. -/
noncomputable def v (m : ℕ) : ℝ := u m / lam ^ m

theorem u_rec (m : ℕ) : u (m + 2) = lam * u (m + 1) + del m := by
  unfold u del
  have h := e_three m
  have h1 := lam_add_mu
  have h2 := lam_mul_mu
  rw [show m + 2 + 1 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring, h]
  have e1 : mu = 3 - lam := by linarith
  rw [e1]
  have h3 : lam * (3 - lam) = 1 := by
    rw [← e1]
    exact h2
  nlinarith

theorem v_step (m : ℕ) : dist (v (m + 1)) (v (m + 1 + 1)) ≤ 2 * (2 / 3 : ℝ) ^ m := by
  rw [Real.dist_eq]
  have h := u_rec m
  have hp : 0 < lam ^ (m + 2) := pow_pos lam_pos _
  have e1 : v (m + 1) - v (m + 1 + 1) = -(del m / lam ^ (m + 2)) := by
    unfold v
    rw [show m + 1 + 1 = m + 2 by ring, h]
    have h0 : lam ≠ 0 := lam_pos.ne'
    have e2 : lam ^ (m + 2) = lam * lam ^ (m + 1) := by
      rw [← pow_succ']
    rw [e2]
    field_simp
    ring
  rw [e1, abs_neg, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h1 := del_abs m
  have h2 := ratio_bound m
  calc |del m| ≤ 2 * lam ^ ((m + 3) / 2) := h1
    _ ≤ 2 * (lam ^ (m + 2) * (2 / 3 : ℝ) ^ m) := by linarith
    _ = 2 * (2 / 3 : ℝ) ^ m * lam ^ (m + 2) := by ring

/-- A linear recurrence with a convergent forcing term converges. -/
theorem lim_rec (θ : ℝ) (hθ : |θ| < 1) (x w : ℕ → ℝ) (X : ℝ)
    (hx : Filter.Tendsto x Filter.atTop (nhds X))
    (hw : ∀ n, w (n + 1) = x n + θ * w n) :
    Filter.Tendsto w Filter.atTop (nhds (X / (1 - θ))) := by
  have hθ' := abs_lt.mp hθ
  have h1θ : 0 < 1 - θ := by linarith [hθ'.2]
  have habs : 0 ≤ |θ| := abs_nonneg θ
  obtain ⟨c0, hc⟩ : ∃ c0, c0 = X / (1 - θ) := ⟨_, rfl⟩
  have hcX : X = (1 - θ) * c0 := by
    rw [hc]
    field_simp
  rw [← hc]
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨N1, hN1⟩ := hx (ε * (1 - |θ|) / 2) (by nlinarith)
  have hd : ∀ k : ℕ, |w (N1 + k) - c0| ≤ |θ| ^ k * |w N1 - c0| + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp
      linarith
    | succ k ih =>
      have hrec := hw (N1 + k)
      have hxk := hN1 (N1 + k) (by omega)
      rw [Real.dist_eq] at hxk
      have e1 : w (N1 + (k + 1)) - c0 = (x (N1 + k) - X) + θ * (w (N1 + k) - c0) := by
        rw [show N1 + (k + 1) = N1 + k + 1 by ring, hrec, hcX]
        ring
      rw [e1]
      have h3 := abs_add_le (x (N1 + k) - X) (θ * (w (N1 + k) - c0))
      rw [abs_mul] at h3
      have h4 : |θ| * |w (N1 + k) - c0| ≤ |θ| * (|θ| ^ k * |w N1 - c0| + ε / 2) :=
        mul_le_mul_of_nonneg_left ih habs
      have h5 : |θ| ^ (k + 1) * |w N1 - c0| = |θ| * (|θ| ^ k * |w N1 - c0|) := by
        rw [pow_succ]
        ring
      rw [h5]
      nlinarith
  have hpow : Filter.Tendsto (fun k : ℕ => |θ| ^ k * |w N1 - c0|) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one habs hθ).mul_const (|w N1 - c0|)
    rw [zero_mul] at this
    exact this
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨k0, hk0⟩ := hpow (ε / 2) (by linarith)
  refine ⟨N1 + k0, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N1 + k := ⟨n - N1, by omega⟩
  have hk := hk0 k (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  rw [Real.dist_eq]
  have := hd k
  linarith

/-! ### Numerical values -/

theorem e_10 : e 10 = 4492 := by decide +kernel

theorem e_11 : e 11 = 11776 := by decide +kernel

theorem v_10 : (1 / 2 : ℝ) ≤ v 10 := by
  unfold v u
  have h1 : (e (10 + 1) : ℝ) = 11776 := by exact_mod_cast e_11
  have h2 : (e 10 : ℝ) = 4492 := by exact_mod_cast e_10
  rw [h1, h2]
  have hp : 0 < lam ^ 10 := pow_pos lam_pos _
  rw [le_div_iff₀ hp]
  have hl : lam ^ 10 ≤ (2.62 : ℝ) ^ 10 :=
    pow_le_pow_left₀ lam_pos.le lam_lt.le 10
  have hm := mu_lt
  have h3 : (2.62 : ℝ) ^ 10 ≤ 15300 := by norm_num
  nlinarith

end A168260

open A168260 in
theorem OMA.solution : type_of% @OMA.S_oeis_a168260.main := by
  have hlam := lam_pos
  have hlam0 : lam ≠ 0 := hlam.ne'
  -- convergence of `v`
  have hcau : CauchySeq (fun n : ℕ => v (n + 1)) :=
    cauchySeq_of_le_geometric (2 / 3) 2 (by norm_num) (fun n => v_step n)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hdist := dist_le_of_le_geometric_of_tendsto (2 / 3) 2 (by norm_num)
    (fun n => v_step n) hL 9
  have hLpos : (1 / 4 : ℝ) < L := by
    rw [Real.dist_eq] at hdist
    have h1 := v_10
    have h2 : (2 : ℝ) * (2 / 3) ^ 9 / (1 - 2 / 3) ≤ 1 / 5 := by norm_num
    have h3 := abs_le.mp (le_trans hdist h2)
    linarith [h3.1]
  have hvL : Filter.Tendsto v Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hL
  -- convergence of `e m / λ ^ m`
  have hx : Filter.Tendsto (fun n : ℕ => v n / lam) Filter.atTop (nhds (L / lam)) :=
    hvL.div_const lam
  have hθ : |mu / lam| < 1 := by
    have h1 := mu_gt
    have h2 := mu_lt
    have h3 := lam_gt
    rw [abs_of_nonneg (div_nonneg (by linarith) hlam.le), div_lt_one hlam]
    linarith
  have hwrec : ∀ n : ℕ, (OMA.S_oeis_a168260.e (n + 1) : ℝ) / lam ^ (n + 1)
      = v n / lam + (mu / lam) * ((OMA.S_oeis_a168260.e n : ℝ) / lam ^ n) := by
    intro n
    unfold v u
    rw [pow_succ]
    field_simp
    ring
  have hw := lim_rec (mu / lam) hθ (fun n => v n / lam)
    (fun n => (OMA.S_oeis_a168260.e n : ℝ) / lam ^ n) (L / lam) hx hwrec
  obtain ⟨W, hW⟩ : ∃ W, W = L / lam / (1 - mu / lam) := ⟨_, rfl⟩
  rw [← hW] at hw
  have hWpos : 0 < W := by
    rw [hW]
    have h1 := mu_lt
    have h3 := lam_gt
    have h4 : mu / lam < 1 := by
      rw [div_lt_one hlam]
      linarith
    exact div_pos (div_pos (by linarith) hlam) (by linarith)
  -- the ratio
  have hw1 : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a168260.e (n + 2) : ℝ) / lam ^ (n + 2))
      Filter.atTop (nhds W) := (Filter.tendsto_add_atTop_iff_nat 2).mpr hw
  have hw2 : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a168260.e (n + 1) : ℝ) / lam ^ (n + 1))
      Filter.atTop (nhds W) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hw
  have hratio := (hw1.div hw2 hWpos.ne').const_mul lam
  rw [div_self hWpos.ne', mul_one] at hratio
  rw [lam_eq]
  refine hratio.congr' ?_
  filter_upwards [hw2.eventually (lt_mem_nhds hWpos)] with n hn
  simp only [Pi.div_apply]
  rw [S_eq, S_eq]
  have hp1 : lam ^ (n + 1) ≠ 0 := (pow_pos hlam _).ne'
  have hp2 : lam ^ (n + 2) ≠ 0 := (pow_pos hlam _).ne'
  have he : (OMA.S_oeis_a168260.e (n + 1) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hn
    exact lt_irrefl 0 hn
  rw [show n + 1 + 1 = n + 2 by ring]
  have e2 : lam ^ (n + 2) = lam ^ (n + 1) * lam := pow_succ _ _
  rw [e2]
  field_simp
