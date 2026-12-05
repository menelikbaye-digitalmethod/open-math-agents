import OMAStatements.S_oeis_a293636

namespace A293636

open OMA.S_oeis_a293636

/-! ### The recurrence satisfied by `a` -/

theorem tab_length (N : ℕ) : (tab N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show (tab N ++ [step (tab N) N]).length = N + 1
    rw [List.length_append, ih]
    rfl

theorem tab_getD_stable (M i : ℕ) (hi : i < M) (N : ℕ) (hN : M ≤ N) :
    (tab N).getD i 0 = (tab M).getD i 0 := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hMN ih =>
    show (tab N ++ [step (tab N) N]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [tab_length]; omega), ih]

theorem tab_getD (N i : ℕ) (hi : i < N) : (tab N).getD i 0 = a i := by
  unfold a
  exact tab_getD_stable (i + 1) i (Nat.lt_succ_self i) N hi

theorem a_eq_step (n : ℕ) : a n = step (tab n) n := by
  unfold a
  show (tab n ++ [step (tab n) n]).getD n 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [tab_length])]
  simp [tab_length]

theorem a_rec (n : ℕ) (hn : 3 ≤ n) :
    a n = ∑ i ∈ (n - 1).divisors, a i + ∑ j ∈ (n - 2).divisors, a j := by
  rw [a_eq_step n]
  unfold step
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Nat.divisor_le hi
    exact tab_getD n i (by omega)
  · apply Finset.sum_congr rfl
    intro j hj
    have h := Nat.divisor_le hj
    exact tab_getD n j (by omega)

/-- The contribution of the proper divisors. -/
def e (n : ℕ) : ℕ :=
  ∑ i ∈ (n - 1).properDivisors, a i + ∑ j ∈ (n - 2).properDivisors, a j

theorem a_dec (n : ℕ) (hn : 3 ≤ n) : a n = a (n - 1) + a (n - 2) + e n := by
  rw [a_rec n hn]
  unfold e
  rw [← Nat.cons_self_properDivisors (by omega : n - 1 ≠ 0),
    ← Nat.cons_self_properDivisors (by omega : n - 2 ≠ 0), Finset.sum_cons, Finset.sum_cons]
  ring

theorem properDivisors_subset (m : ℕ) : m.properDivisors ⊆ Finset.Icc 1 (m / 2) := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd
  rw [Finset.mem_Icc]
  obtain ⟨⟨k, hk⟩, hlt⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hk
      omega
    · exact h
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk
      omega
    · simp at hk
      omega
    · omega
  refine ⟨hd0, ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  calc d * 2 ≤ d * k := Nat.mul_le_mul_left d hk2
    _ = m := hk.symm

theorem e_le (n : ℕ) : e n ≤ 2 * ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), a i := by
  unfold e
  have h1 : ∑ i ∈ (n - 1).properDivisors, a i ≤ ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), a i :=
    Finset.sum_le_sum_of_subset (properDivisors_subset _)
  have h2 : ∑ i ∈ (n - 2).properDivisors, a i ≤ ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), a i := by
    apply Finset.sum_le_sum_of_subset
    refine (properDivisors_subset _).trans ?_
    apply Finset.Icc_subset_Icc_right
    omega
  omega

theorem a_zero : a 0 = 0 := by decide

theorem a_one : a 1 = 1 := by decide

theorem a_two : a 2 = 1 := by decide

/-! ### The golden ratio -/

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_gt : (2.2 : ℝ) < Real.sqrt 5 := by
  have h : Real.sqrt ((2.2 : ℝ) ^ 2) = 2.2 := Real.sqrt_sq (by norm_num)
  rw [← h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_lt : Real.sqrt 5 < (2.3 : ℝ) := by
  have h : Real.sqrt ((2.3 : ℝ) ^ 2) = 2.3 := Real.sqrt_sq (by norm_num)
  rw [← h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [sqrt5_sq]

theorem phi_gt : (1.6 : ℝ) < phi := by
  unfold phi
  linarith [sqrt5_gt]

theorem phi_lt : phi < (1.65 : ℝ) := by
  unfold phi
  linarith [sqrt5_lt]

theorem phi_pos : 0 < phi := by linarith [phi_gt]

theorem phi_pow (n : ℕ) :
    phi ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * phi + (Nat.fib n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    nlinarith [phi_sq]

/-! ### The sequences `u` and `v` -/

/-- `u n = a n - ψ a (n - 1)` with `ψ = 1 - φ`. -/
noncomputable def u (n : ℕ) : ℝ := (a n : ℝ) + (phi - 1) * (a (n - 1) : ℝ)

/-- `v n = u n / φ ^ n`. -/
noncomputable def v (n : ℕ) : ℝ := u n / phi ^ n

theorem u_rec (n : ℕ) (hn : 3 ≤ n) : u n = phi * u (n - 1) + (e n : ℝ) := by
  unfold u
  have h := a_dec n hn
  have h' : (a n : ℝ) = (a (n - 1) : ℝ) + (a (n - 2) : ℝ) + (e n : ℝ) := by exact_mod_cast h
  have e1 : n - 1 - 1 = n - 2 := by omega
  rw [e1, h']
  linear_combination (-(a (n - 2) : ℝ)) * phi_sq

theorem v_rec (n : ℕ) (hn : 3 ≤ n) : v n = v (n - 1) + (e n : ℝ) / phi ^ n := by
  unfold v
  rw [u_rec n hn]
  have hp : phi ^ n = phi * phi ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h0 : phi ≠ 0 := phi_pos.ne'
  rw [hp]
  field_simp

theorem u_nonneg (n : ℕ) : 0 ≤ u n := by
  unfold u
  have h1 : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (a (n - 1) : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ phi - 1 := by linarith [phi_gt]
  have h4 := mul_nonneg h3 h2
  linarith

theorem v_nonneg (n : ℕ) : 0 ≤ v n := by
  unfold v
  exact div_nonneg (u_nonneg n) (pow_pos phi_pos n).le

theorem a_le_u (n : ℕ) : (a n : ℝ) ≤ u n := by
  unfold u
  have h2 : (0 : ℝ) ≤ (a (n - 1) : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ phi - 1 := by linarith [phi_gt]
  have h4 := mul_nonneg h3 h2
  linarith

theorem v_mono : Monotone v := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | _ | n
  · have h0 : v 0 = 0 := by
      unfold v u
      simp [a_zero]
    rw [h0]
    exact v_nonneg 1
  · have h1 : v 1 = 1 / phi := by
      unfold v u
      simp [a_zero, a_one]
    have h2 : v 2 = 1 / phi := by
      unfold v u
      have e21 : (2 : ℕ) - 1 = 1 := rfl
      rw [e21, a_one, a_two]
      have h0 : phi ≠ 0 := phi_pos.ne'
      have h3 : ((1 : ℕ) : ℝ) + (phi - 1) * ((1 : ℕ) : ℝ) = phi := by
        push_cast
        ring
      rw [h3, pow_two]
      field_simp
    rw [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) + 1 + 1 = 2 by rfl, h1, h2]
  · have h := v_rec (n + 1 + 1 + 1) (by omega)
    have e1 : n + 1 + 1 + 1 - 1 = n + 1 + 1 := by omega
    rw [e1] at h
    rw [h]
    have hp : 0 ≤ (e (n + 1 + 1 + 1) : ℝ) / phi ^ (n + 1 + 1 + 1) :=
      div_nonneg (Nat.cast_nonneg _) (pow_pos phi_pos _).le
    linarith

theorem a_le_v (i j : ℕ) (hij : i ≤ j) : (a i : ℝ) ≤ phi ^ i * v j := by
  have h1 := a_le_u i
  have h2 := v_mono hij
  have hp : 0 < phi ^ i := pow_pos phi_pos i
  have h3 : u i = phi ^ i * v i := by
    unfold v
    field_simp
  calc (a i : ℝ) ≤ u i := h1
    _ = phi ^ i * v i := h3
    _ ≤ phi ^ i * v j := mul_le_mul_of_nonneg_left h2 hp.le

theorem geom_sum (h : ℕ) : ∑ i ∈ Finset.Icc 1 h, phi ^ i = phi ^ (h + 2) - phi ^ 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have e1 : phi ^ (h + 1 + 2) = phi ^ (h + 1) * phi ^ 2 := by rw [← pow_add]
    have e2 : phi ^ (h + 2) = phi ^ (h + 1) * phi := by rw [← pow_succ]
    rw [e1, e2, phi_sq]
    ring

theorem e_bound (n : ℕ) (_hn : 3 ≤ n) :
    (e n : ℝ) ≤ 2 * v (n - 1) * phi ^ ((n - 1) / 2 + 2) := by
  have h1 : (e n : ℝ) ≤ 2 * ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), (a i : ℝ) := by
    have := e_le n
    exact_mod_cast this
  have h2 : ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), (a i : ℝ)
      ≤ ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), phi ^ i * v (n - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact a_le_v i (n - 1) (by omega)
  rw [← Finset.sum_mul, geom_sum] at h2
  have hv := v_nonneg (n - 1)
  have hp2 : 0 ≤ phi ^ 2 := by positivity
  have h3 : (phi ^ ((n - 1) / 2 + 2) - phi ^ 2) * v (n - 1)
      ≤ phi ^ ((n - 1) / 2 + 2) * v (n - 1) := by
    apply mul_le_mul_of_nonneg_right _ hv
    linarith
  linarith

theorem ratio_bound (n : ℕ) (hn : 3 ≤ n) :
    phi ^ ((n - 1) / 2 + 2) ≤ phi ^ n * (4 / 5 : ℝ) ^ (n - 3) := by
  obtain ⟨m, hm⟩ : ∃ m, n = (n - 1) / 2 + 2 + m := ⟨n - ((n - 1) / 2 + 2), by omega⟩
  have h1 : phi ^ n = phi ^ ((n - 1) / 2 + 2) * phi ^ m := by
    rw [← pow_add]
    congr 1
  have h2 : (4 / 5 : ℝ) ^ (2 * m) ≤ (4 / 5 : ℝ) ^ (n - 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (1 : ℝ) ≤ phi ^ m * (4 / 5 : ℝ) ^ (2 * m) := by
    rw [pow_mul, ← mul_pow]
    apply one_le_pow₀
    have := phi_gt
    norm_num
    linarith
  have hp : 0 < phi ^ ((n - 1) / 2 + 2) := pow_pos phi_pos _
  have hpm : 0 ≤ phi ^ m := (pow_pos phi_pos _).le
  have h4 : (1 : ℝ) ≤ phi ^ m * (4 / 5 : ℝ) ^ (n - 3) :=
    le_trans h3 (mul_le_mul_of_nonneg_left h2 hpm)
  rw [h1]
  calc phi ^ ((n - 1) / 2 + 2) = phi ^ ((n - 1) / 2 + 2) * 1 := by ring
    _ ≤ phi ^ ((n - 1) / 2 + 2) * (phi ^ m * (4 / 5 : ℝ) ^ (n - 3)) :=
        mul_le_mul_of_nonneg_left h4 hp.le
    _ = phi ^ ((n - 1) / 2 + 2) * phi ^ m * (4 / 5 : ℝ) ^ (n - 3) := by ring

theorem v_step (n : ℕ) (hn : 3 ≤ n) :
    v n ≤ v (n - 1) + 2 * v (n - 1) * (4 / 5 : ℝ) ^ (n - 3) := by
  rw [v_rec n hn]
  have h1 := e_bound n hn
  have h2 := ratio_bound n hn
  have hv := v_nonneg (n - 1)
  have hp : 0 < phi ^ n := pow_pos phi_pos n
  have h3 : (e n : ℝ) / phi ^ n ≤ 2 * v (n - 1) * (4 / 5 : ℝ) ^ (n - 3) := by
    rw [div_le_iff₀ hp]
    calc (e n : ℝ) ≤ 2 * v (n - 1) * phi ^ ((n - 1) / 2 + 2) := h1
      _ ≤ 2 * v (n - 1) * (phi ^ n * (4 / 5 : ℝ) ^ (n - 3)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * v (n - 1) * (4 / 5 : ℝ) ^ (n - 3) * phi ^ n := by ring
  linarith

/-- The upper bound for `v` beyond an index `M`. -/
theorem v_upper (M : ℕ) (hM : 3 ≤ M) (hq : 20 * (4 / 5 : ℝ) ^ (M - 2) ≤ 1) (n : ℕ) (hn : M ≤ n) :
    v n ≤ v M * (1 + 20 * ((4 / 5 : ℝ) ^ (M - 2) - (4 / 5 : ℝ) ^ (n - 2))) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hMn ih =>
    have h := v_step (n + 1) (by omega)
    have e1 : n + 1 - 1 = n := by omega
    have e2 : n + 1 - 3 = n - 2 := by omega
    have e3 : n + 1 - 2 = n - 2 + 1 := by omega
    rw [e1, e2] at h
    rw [e3, pow_succ]
    have hvM := v_nonneg M
    have hq0 : 0 ≤ (4 / 5 : ℝ) ^ (n - 2) := by positivity
    have hle : v n ≤ 2 * v M := by
      have : v M * (1 + 20 * ((4 / 5 : ℝ) ^ (M - 2) - (4 / 5 : ℝ) ^ (n - 2))) ≤ v M * 2 := by
        apply mul_le_mul_of_nonneg_left _ hvM
        linarith
      linarith
    have h5 : 2 * v n * (4 / 5 : ℝ) ^ (n - 2) ≤ 2 * (2 * v M) * (4 / 5 : ℝ) ^ (n - 2) := by
      apply mul_le_mul_of_nonneg_right _ hq0
      linarith
    have h6 : v M * (1 + 20 * ((4 / 5 : ℝ) ^ (M - 2) - (4 / 5 : ℝ) ^ (n - 2) * (4 / 5)))
        = v M * (1 + 20 * ((4 / 5 : ℝ) ^ (M - 2) - (4 / 5 : ℝ) ^ (n - 2)))
          + 2 * (2 * v M) * (4 / 5 : ℝ) ^ (n - 2) := by ring
    rw [h6]
    linarith

/-! ### Convergence -/

/-- A linear recurrence with a convergent forcing term converges. -/
theorem lim_rec (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (x w : ℕ → ℝ) (L : ℝ)
    (hx : Filter.Tendsto x Filter.atTop (nhds L))
    (hw : ∀ n, w (n + 1) = x (n + 1) - θ * w n) :
    Filter.Tendsto w Filter.atTop (nhds (L / (1 + θ))) := by
  have h1θ : 0 < 1 + θ := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = L / (1 + θ) := ⟨_, rfl⟩
  have hcL : L = (1 + θ) * c := by
    rw [hc]
    field_simp
  rw [← hc]
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨N1, hN1⟩ := hx (ε * (1 - θ) / 2) (by nlinarith)
  have hd : ∀ k : ℕ, |w (N1 + k) - c| ≤ θ ^ k * |w N1 - c| + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp
      linarith
    | succ k ih =>
      have hrec := hw (N1 + k)
      have hxk := hN1 (N1 + k + 1) (by omega)
      rw [Real.dist_eq] at hxk
      have e1 : w (N1 + (k + 1)) - c = (x (N1 + k + 1) - L) - θ * (w (N1 + k) - c) := by
        rw [show N1 + (k + 1) = N1 + k + 1 by ring, hrec, hcL]
        ring
      rw [e1]
      have h3 := abs_sub (x (N1 + k + 1) - L) (θ * (w (N1 + k) - c))
      rw [abs_mul, abs_of_nonneg hθ0] at h3
      have h4 : θ * |w (N1 + k) - c| ≤ θ * (θ ^ k * |w N1 - c| + ε / 2) :=
        mul_le_mul_of_nonneg_left ih hθ0
      have h5 : θ ^ (k + 1) * |w N1 - c| = θ * (θ ^ k * |w N1 - c|) := by
        rw [pow_succ]
        ring
      rw [h5]
      nlinarith
  have hpow : Filter.Tendsto (fun k : ℕ => θ ^ k * |w N1 - c|) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (|w N1 - c|)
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

/-- `w n = a n / φ ^ n` satisfies a contracting recurrence driven by `v`. -/
theorem w_rec (n : ℕ) :
    (a (n + 1) : ℝ) / phi ^ (n + 1)
      = v (n + 1) - ((phi - 1) / phi) * ((a n : ℝ) / phi ^ n) := by
  unfold v u
  have h0 : phi ≠ 0 := phi_pos.ne'
  have e1 : n + 1 - 1 = n := by omega
  rw [e1, pow_succ]
  field_simp
  ring

/-! ### Numerical values -/

theorem a_200 : a 200 = 1149517769103883001206254224464527607409034 := by decide +kernel

theorem a_199 : a 199 = 710441051978153450491264579585693085664180 := by decide +kernel

theorem fib_199 : Nat.fib 199 = 173402521172797813159685037284371942044301 := by
  decide +kernel

theorem fib_198 : Nat.fib 198 = 107168651819712326877926895128666735145224 := by
  decide +kernel

theorem eta_small : 20 * (4 / 5 : ℝ) ^ (200 - 2) ≤ 1 / 10 ^ 17 := by norm_num

/-- The value `u 200` and the denominator `φ^199 (2 φ - 1)` in the basis `(1, φ)`. -/
theorem u_200 : u 200 = (1149517769103883001206254224464527607409034
    - 710441051978153450491264579585693085664180 : ℝ)
    + 710441051978153450491264579585693085664180 * phi := by
  unfold u
  have h1 : (a 200 : ℝ) = 1149517769103883001206254224464527607409034 := by
    exact_mod_cast a_200
  have h2 : (a (200 - 1) : ℝ) = 710441051978153450491264579585693085664180 := by
    exact_mod_cast a_199
  rw [h1, h2]
  ring

theorem den_200 : phi ^ 199 * (2 * phi - 1)
    = (173402521172797813159685037284371942044301
        + 2 * 107168651819712326877926895128666735145224 : ℝ) * phi
      + (2 * 173402521172797813159685037284371942044301
        - 107168651819712326877926895128666735145224 : ℝ) := by
  have h := phi_pow 198
  have f1 : (Nat.fib (198 + 1) : ℝ) = 173402521172797813159685037284371942044301 := by
    exact_mod_cast fib_199
  have f2 : (Nat.fib 198 : ℝ) = 107168651819712326877926895128666735145224 := by
    exact_mod_cast fib_198
  rw [f1, f2] at h
  rw [show (199 : ℕ) = 198 + 1 by rfl, h]
  linear_combination (2 * 173402521172797813159685037284371942044301 : ℝ) * phi_sq

theorem den_pos : 0 < phi ^ 199 * (2 * phi - 1) := by
  have h1 : 0 < phi ^ 199 := pow_pos phi_pos _
  have h2 : 0 < 2 * phi - 1 := by linarith [phi_gt]
  exact mul_pos h1 h2

theorem lower_num : (1.83226227102725 : ℝ) * (phi ^ 199 * (2 * phi - 1)) ≤ u 200 := by
  rw [u_200, den_200]
  have hp := phi_pos
  have c1 : (1.83226227102725 : ℝ) * (173402521172797813159685037284371942044301
      + 2 * 107168651819712326877926895128666735145224)
      ≤ 710441051978153450491264579585693085664180 := by norm_num
  have c2 : (1.83226227102725 : ℝ) * (2 * 173402521172797813159685037284371942044301
      - 107168651819712326877926895128666735145224)
      ≤ 1149517769103883001206254224464527607409034
        - 710441051978153450491264579585693085664180 := by norm_num
  have c3 := mul_le_mul_of_nonneg_right c1 hp.le
  linarith

theorem upper_num : u 200 * (1 + 1 / 10 ^ 17)
    < (1.83226227102726 : ℝ) * (phi ^ 199 * (2 * phi - 1)) := by
  rw [u_200, den_200]
  have hp := phi_pos
  have c1 : (710441051978153450491264579585693085664180 : ℝ) * (1 + 1 / 10 ^ 17)
      ≤ (1.83226227102726 : ℝ) * (173402521172797813159685037284371942044301
        + 2 * 107168651819712326877926895128666735145224) := by norm_num
  have c2 : (1149517769103883001206254224464527607409034
      - 710441051978153450491264579585693085664180 : ℝ) * (1 + 1 / 10 ^ 17)
      < (1.83226227102726 : ℝ) * (2 * 173402521172797813159685037284371942044301
        - 107168651819712326877926895128666735145224) := by norm_num
  have c3 := mul_le_mul_of_nonneg_right c1 hp.le
  linarith

theorem v_le_bound (n : ℕ) : v n ≤ v 200 * (1 + 1 / 10 ^ 17) := by
  have hv200 := v_nonneg 200
  rcases le_total n 200 with h | h
  · have h1 := v_mono h
    have h2 : v 200 ≤ v 200 * (1 + 1 / 10 ^ 17) := by nlinarith
    linarith
  · have h1 := v_upper 200 (by norm_num) (by norm_num) n h
    have h2 := eta_small
    have h3 : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (n - 2) := by positivity
    have h4 : v 200 * (1 + 20 * ((4 / 5 : ℝ) ^ (200 - 2) - (4 / 5 : ℝ) ^ (n - 2)))
        ≤ v 200 * (1 + 1 / 10 ^ 17) := by
      apply mul_le_mul_of_nonneg_left _ hv200
      linarith
    linarith

end A293636

open A293636 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293636.main := by
  have hφ0 : phi ≠ 0 := phi_pos.ne'
  -- the limit of `v`
  have hbdd : BddAbove (Set.range v) := by
    refine ⟨v 200 * (1 + 1 / 10 ^ 17), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact v_le_bound n
  have hlim := tendsto_atTop_ciSup v_mono hbdd
  obtain ⟨L, hL⟩ : ∃ L, L = ⨆ i, v i := ⟨_, rfl⟩
  rw [← hL] at hlim
  have hL1 : v 200 ≤ L := by
    rw [hL]
    exact le_ciSup hbdd 200
  have hL2 : L ≤ v 200 * (1 + 1 / 10 ^ 17) := by
    rw [hL]
    exact ciSup_le v_le_bound
  -- the limit of `a n / φ ^ n`
  have hθ0 : 0 ≤ (phi - 1) / phi := div_nonneg (by linarith [phi_gt]) phi_pos.le
  have hθ1 : (phi - 1) / phi < 1 := by
    rw [div_lt_one phi_pos]
    linarith
  have hw := lim_rec ((phi - 1) / phi) hθ0 hθ1 v
    (fun n => (OMA.S_oeis_a293636.a n : ℝ) / phi ^ n) L hlim w_rec
  have h1θ : 1 + (phi - 1) / phi = (2 * phi - 1) / phi := by
    field_simp
    ring
  have h2φ : 0 < 2 * phi - 1 := by linarith [phi_gt]
  -- `v 200 / (1 + θ)` in terms of `u 200`
  have hv200 : v 200 / (1 + (phi - 1) / phi) = u 200 / (phi ^ 199 * (2 * phi - 1)) := by
    rw [h1θ]
    unfold v
    rw [show (200 : ℕ) = 199 + 1 by rfl, pow_succ]
    field_simp
  have hden := den_pos
  refine ⟨L / (1 + (phi - 1) / phi), ?_, ?_, ?_⟩
  · have h1 : (1.83226227102725 : ℝ) ≤ v 200 / (1 + (phi - 1) / phi) := by
      rw [hv200, le_div_iff₀ hden]
      exact lower_num
    have h2 : v 200 / (1 + (phi - 1) / phi) ≤ L / (1 + (phi - 1) / phi) := by
      apply div_le_div_of_nonneg_right hL1
      rw [h1θ]
      exact (div_pos h2φ phi_pos).le
    linarith
  · have h1 : v 200 * (1 + 1 / 10 ^ 17) / (1 + (phi - 1) / phi) < (1.83226227102726 : ℝ) := by
      have e : v 200 * (1 + 1 / 10 ^ 17) / (1 + (phi - 1) / phi)
          = u 200 * (1 + 1 / 10 ^ 17) / (phi ^ 199 * (2 * phi - 1)) := by
        rw [mul_div_right_comm, hv200]
        ring
      rw [e, div_lt_iff₀ hden]
      exact upper_num
    have h2 : L / (1 + (phi - 1) / phi)
        ≤ v 200 * (1 + 1 / 10 ^ 17) / (1 + (phi - 1) / phi) := by
      apply div_le_div_of_nonneg_right hL2
      rw [h1θ]
      exact (div_pos h2φ phi_pos).le
    linarith
  · have hcpos : 0 < L / (1 + (phi - 1) / phi) := by
      have h1 : (1.83226227102725 : ℝ) ≤ v 200 / (1 + (phi - 1) / phi) := by
        rw [hv200, le_div_iff₀ hden]
        exact lower_num
      have h2 : v 200 / (1 + (phi - 1) / phi) ≤ L / (1 + (phi - 1) / phi) := by
        apply div_le_div_of_nonneg_right hL1
        rw [h1θ]
        exact (div_pos h2φ phi_pos).le
      linarith
    apply Asymptotics.isEquivalent_of_tendsto_one
    have h3 := hw.div_const (L / (1 + (phi - 1) / phi))
    rw [div_self hcpos.ne'] at h3
    refine h3.congr' ?_
    refine Filter.Eventually.of_forall (fun n => ?_)
    simp only [Pi.div_apply]
    have hp : phi ^ n ≠ 0 := (pow_pos phi_pos n).ne'
    have e : ((1 + Real.sqrt 5) / 2 : ℝ) = phi := rfl
    rw [e]
    field_simp
