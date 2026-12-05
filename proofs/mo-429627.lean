import OMAStatements.S_mo_429627

/-!
# Proof of MathOverflow 429627: Second-order oscillation of a nonlinear recurrence

For every `a > 0`, the recurrence `x_{k+1} = x_k + (k+1)/S_k`, `S_{k+1} = S_k + x_{k+1}`
with `x_0 = S_0 = a` satisfies:
1. Exact global invariants `x_k S_k ≥ k(k+1)/2` and `(k+1) x_k ≤ 3 S_k`, giving
   `1/4 ≤ q_k ≤ p_k ≤ 3 q_k` for `p_k = x_k^2/(k+1)` and `q_k = x_k S_k/(k+1)^2`.
2. Global convergence `(p_k, q_k) → (3, 2)` via the discrete Lyapunov functional
   `V(p, q) = (p - 3 - 3 log(p/3)) + (q - 2 - 2 log(q/2))`.
3. Exact symplectic rational recurrence `Y_{k+1} - Y_k = u_{k+1}/(k+1)` and
   `((k+2)/(k+1)) u_{k+1} = u_k + (2(W_k + 1)(2 u_k - Y_k) - 3) / W_k^2`, yielding
   `‖wSeq a (k+1) - wSeq a k‖ ≤ (6 ‖z a k‖^2 + 10 ‖z a k‖ + 21/100) / (k+1)^2`,
   boundedness of `z a k`, and convergence `wSeq a k → zInf ∈ ℂ`, hence
   `correction a k - (√3/4 + Re(w * phase k)) → 0` with `w = -((1 - i√2)/(2√3)) zInf`.
4. Universal backward refutation of `zInf = 0` (no case split on `a > 0`): if `zInf = 0`,
   summing the step bound gives `(M+1) ‖z a M‖ ≤ 1/3` for large `M`, and a uniform
   pure-rational backward contraction propagates `(k+1) ‖z a k‖ ≤ 1/3` down to `k = 1`,
   forcing `‖z a 1‖^2 ≤ 1/36`, contradicting `‖z a 1‖^2 > 1/36` for all `a > 0`.
-/

namespace OMAProof_mo_429627

open Filter Topology OMA.S_mo_429627

-- ============================================================================
-- Section 1: Basic sequences, positivity, and exact rational recurrences
-- ============================================================================

noncomputable def xSeq (a : ℝ) (k : ℕ) : ℝ := (state a k).1
noncomputable def SSeq (a : ℝ) (k : ℕ) : ℝ := (state a k).2
noncomputable def pSeq (a : ℝ) (k : ℕ) : ℝ := (xSeq a k) ^ 2 / idx k
noncomputable def qSeq (a : ℝ) (k : ℕ) : ℝ := xSeq a k * SSeq a k / (idx k) ^ 2
noncomputable def WSeq (a : ℝ) (k : ℕ) : ℝ := 4 * idx k - 1 + 2 * Y a k

lemma idx_pos (k : ℕ) : 0 < idx k := by
  unfold idx; positivity

lemma idx_ne_zero (k : ℕ) : idx k ≠ 0 := ne_of_gt (idx_pos k)

lemma idx_succ (k : ℕ) : idx (k + 1) = idx k + 1 := by
  unfold idx; push_cast; ring

lemma xSeq_zero (a : ℝ) : xSeq a 0 = a := rfl
lemma SSeq_zero (a : ℝ) : SSeq a 0 = a := rfl

lemma xSeq_succ (a : ℝ) (k : ℕ) : xSeq a (k + 1) = xSeq a k + idx k / SSeq a k := rfl

lemma SSeq_succ (a : ℝ) (k : ℕ) : SSeq a (k + 1) = SSeq a k + xSeq a (k + 1) := rfl

lemma xSeq_pos_and_SSeq_pos {a : ℝ} (ha : 0 < a) :
    ∀ k, 0 < xSeq a k ∧ 0 < SSeq a k
  | 0 => ⟨ha, ha⟩
  | k + 1 => by
      obtain ⟨hx, hS⟩ := xSeq_pos_and_SSeq_pos ha k
      have hx1 : 0 < xSeq a (k + 1) := by
        rw [xSeq_succ]; have := idx_pos k; positivity
      exact ⟨hx1, by rw [SSeq_succ]; linarith⟩

lemma xSeq_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < xSeq a k :=
  (xSeq_pos_and_SSeq_pos ha k).1

lemma SSeq_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < SSeq a k :=
  (xSeq_pos_and_SSeq_pos ha k).2

lemma pSeq_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < pSeq a k := by
  unfold pSeq; have := xSeq_pos ha k; have := idx_pos k; positivity

lemma qSeq_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < qSeq a k := by
  unfold qSeq; have := xSeq_pos ha k; have := SSeq_pos ha k; have := idx_pos k; positivity

lemma xSeq_strictMono {a : ℝ} (ha : 0 < a) (k : ℕ) : xSeq a k < xSeq a (k + 1) := by
  rw [xSeq_succ]; have := idx_pos k; have := SSeq_pos ha k; linarith [div_pos ‹0 < idx k› ‹0 < SSeq a k›]

lemma SSeq_le_idx_mul_xSeq {a : ℝ} (ha : 0 < a) : ∀ k, SSeq a k ≤ idx k * xSeq a k
  | 0 => by simp [SSeq_zero, xSeq_zero, idx]
  | k + 1 => by
      have ih := SSeq_le_idx_mul_xSeq ha k
      have hlt := le_of_lt (xSeq_strictMono ha k)
      have hn : 0 ≤ idx k := le_of_lt (idx_pos k)
      rw [SSeq_succ, idx_succ]
      nlinarith

lemma qSeq_le_pSeq {a : ℝ} (ha : 0 < a) (k : ℕ) : qSeq a k ≤ pSeq a k := by
  unfold qSeq pSeq
  have hS := SSeq_le_idx_mul_xSeq ha k
  have hx := xSeq_pos ha k
  have hn := idx_pos k
  rw [div_le_div_iff₀ (pow_pos hn 2) hn]
  nlinarith only [hS, mul_pos hx hn]

lemma xSeq_mul_SSeq_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    xSeq a (k + 1) * SSeq a (k + 1) = xSeq a k * SSeq a k + idx k + (xSeq a (k + 1)) ^ 2 := by
  have hS : SSeq a k ≠ 0 := ne_of_gt (SSeq_pos ha k)
  rw [SSeq_succ, mul_add, xSeq_succ]
  field_simp [hS]

lemma xSeq_mul_SSeq_ge {a : ℝ} (ha : 0 < a) :
    ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) + 1)) / 2 ≤ xSeq a k * SSeq a k
  | 0 => by
      simp only [Nat.cast_zero, zero_mul, zero_div]
      rw [xSeq_zero, SSeq_zero]
      positivity
  | k + 1 => by
      have ih := xSeq_mul_SSeq_ge ha k
      rw [xSeq_mul_SSeq_succ ha k]
      have hsq : 0 ≤ (xSeq a (k + 1)) ^ 2 := sq_nonneg _
      unfold idx
      push_cast
      linarith

lemma qSeq_ge_quarter {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) ≤ qSeq a k := by
  unfold qSeq
  have hmul := xSeq_mul_SSeq_ge ha k
  have hn := idx_pos k
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (pow_pos hn 2)]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold idx
  nlinarith only [hmul, hk']

lemma idx_mul_xSeq_le_three_SSeq {a : ℝ} (ha : 0 < a) :
    ∀ k, idx k * xSeq a k ≤ 3 * SSeq a k
  | 0 => by simp [idx, xSeq_zero, SSeq_zero]; linarith
  | 1 => by
      have h1 : xSeq a 1 = a + 1 / a := by simp [xSeq_succ, xSeq_zero, SSeq_zero, idx]
      have h2 : SSeq a 1 = 2 * a + 1 / a := by
        rw [SSeq_succ, SSeq_zero, h1]; ring
      rw [h1, h2]
      have hidx : idx 1 = 2 := by unfold idx; norm_num
      rw [hidx]
      have : 0 < 1 / a := div_pos one_pos ha
      linarith
  | k + 2 => by
      have ih := idx_mul_xSeq_le_three_SSeq ha (k + 1)
      have hS := SSeq_pos ha (k + 1)
      have hmul := xSeq_mul_SSeq_ge ha (k + 1)
      have hn : idx (k + 1) = (k : ℝ) + 2 := by unfold idx; push_cast; ring
      have hn1 : idx (k + 2) = (k : ℝ) + 3 := by unfold idx; push_cast; ring
      have hS2 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2 / 6 ≤ (SSeq a (k + 1)) ^ 2 := by
        have h1 : idx (k + 1) * xSeq a (k + 1) * SSeq a (k + 1) ≤ 3 * (SSeq a (k + 1)) ^ 2 := by
          nlinarith
        rw [hn] at h1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h2 : ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 ≤ xSeq a (k + 1) * SSeq a (k + 1) := by
          push_cast at hmul; linarith
        nlinarith
      have hdiv : ((k : ℝ) * ((k : ℝ) + 2)) / SSeq a (k + 1) ≤ (6 / ((k : ℝ) + 2)) * SSeq a (k + 1) := by
        rw [div_le_iff₀ hS]
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hk2]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hS2, hk0]
      rw [SSeq_succ, hn1, xSeq_succ, hn]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep1 : (k : ℝ) * xSeq a (k + 1) ≤ (3 * (k : ℝ) / ((k : ℝ) + 2)) * SSeq a (k + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk2]
        rw [hn] at ih
        nlinarith
      have hstep2 : (k : ℝ) * (xSeq a (k + 1) + ((k : ℝ) + 2) / SSeq a (k + 1)) ≤ 3 * SSeq a (k + 1) := by
        have hcomb : (3 * (k : ℝ) / ((k : ℝ) + 2)) * SSeq a (k + 1) +
            (6 / ((k : ℝ) + 2)) * SSeq a (k + 1) = 3 * SSeq a (k + 1) := by
          field_simp [ne_of_gt hk2]; ring
        have hmul_div : (k : ℝ) * (((k : ℝ) + 2) / SSeq a (k + 1)) =
            ((k : ℝ) * ((k : ℝ) + 2)) / SSeq a (k + 1) := by ring
        linarith
      linarith

lemma pSeq_le_three_qSeq {a : ℝ} (ha : 0 < a) (k : ℕ) : pSeq a k ≤ 3 * qSeq a k := by
  unfold pSeq qSeq
  have h := idx_mul_xSeq_le_three_SSeq ha k
  have hx := xSeq_pos ha k
  have hn := idx_pos k
  rw [mul_div_assoc', div_le_div_iff₀ hn (pow_pos hn 2)]
  nlinarith only [h, mul_pos hx hn]

lemma pSeq_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    pSeq a (k + 1) = pSeq a k * (idx k / idx (k + 1)) * (1 + 1 / (idx k * qSeq a k)) ^ 2 := by
  unfold pSeq qSeq
  have hx := ne_of_gt (xSeq_pos ha k)
  have hS := ne_of_gt (SSeq_pos ha k)
  have hn := idx_ne_zero k
  have hn1 := idx_ne_zero (k + 1)
  rw [xSeq_succ]
  field_simp [hx, hS, hn, hn1]

lemma qSeq_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    qSeq a (k + 1) =
      ((idx k) ^ 2 * qSeq a k + idx k + idx (k + 1) * pSeq a (k + 1)) / (idx (k + 1)) ^ 2 := by
  unfold qSeq pSeq
  have hn := idx_ne_zero k
  have hn1 := idx_ne_zero (k + 1)
  rw [xSeq_mul_SSeq_succ ha k]
  field_simp [hn, hn1]

lemma WSeq_eq {a : ℝ} (k : ℕ) : WSeq a k = 2 * (xSeq a k * SSeq a k / idx k) := by
  unfold WSeq Y xSeq SSeq; ring

lemma WSeq_eq_qSeq (a : ℝ) (k : ℕ) : WSeq a k = 2 * idx k * qSeq a k := by
  unfold WSeq Y qSeq xSeq SSeq
  have hn := idx_ne_zero k
  field_simp [hn]; ring

lemma WSeq_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < WSeq a k := by
  rw [WSeq_eq_qSeq]; have := idx_pos k; have := qSeq_pos ha k; positivity

lemma D_eq_u_add_Y (a : ℝ) (k : ℕ) : D a k = u a k + Y a k := by
  unfold u; ring

lemma D_eq_pSeq (a : ℝ) (k : ℕ) : D a k = idx k * (pSeq a k - 3) + 3 / 2 := by
  unfold D pSeq xSeq
  have hn := idx_ne_zero k
  field_simp [hn]

lemma Y_eq_qSeq (a : ℝ) (k : ℕ) : Y a k = idx k * (qSeq a k - 2) + 1 / 2 := by
  unfold Y qSeq xSeq SSeq
  have hn := idx_ne_zero k
  field_simp [hn]

/-- Exact symplectic identity: `Y_{k+1} - Y_k = u_{k+1} / (k + 1)`. -/
lemma Y_succ_sub {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Y a (k + 1) - Y a k = u a (k + 1) / idx k := by
  have hn := idx_ne_zero k
  have hn1 := idx_ne_zero (k + 1)
  have hmul := xSeq_mul_SSeq_succ ha k
  have hY1 : xSeq a (k + 1) * SSeq a (k + 1) = idx (k + 1) * (2 * idx (k + 1) - 1 / 2 + Y a (k + 1)) := by
    unfold Y xSeq SSeq; field_simp [hn1]; ring
  have hY0 : xSeq a k * SSeq a k = idx k * (2 * idx k - 1 / 2 + Y a k) := by
    unfold Y xSeq SSeq; field_simp [hn]; ring
  have hD1 : (xSeq a (k + 1)) ^ 2 = 3 * idx (k + 1) - 3 / 2 + u a (k + 1) + Y a (k + 1) := by
    unfold u D xSeq; ring
  rw [hY1, hY0, hD1, idx_succ] at hmul
  rw [eq_div_iff hn]
  linarith

/-- Exact rational recurrence for `D_{k+1} - D_k`. -/
lemma D_succ_sub {a : ℝ} (ha : 0 < a) (k : ℕ) :
    D a (k + 1) - D a k =
      (2 * (WSeq a k + 1) * (2 * u a k - Y a k) - 3) / (WSeq a k) ^ 2 := by
  have hW := ne_of_gt (WSeq_pos ha k)
  have hx := ne_of_gt (xSeq_pos ha k)
  have hS := ne_of_gt (SSeq_pos ha k)
  have hn := idx_ne_zero k
  have hWdef : WSeq a k = 2 * xSeq a k * SSeq a k / idx k := by
    rw [WSeq_eq]; ring
  have hx1_sq : (xSeq a (k + 1)) ^ 2 = (xSeq a k) ^ 2 * ((WSeq a k + 2) / WSeq a k) ^ 2 := by
    rw [xSeq_succ, hWdef]
    field_simp [hx, hS, hn]
  have hx0_sq : (xSeq a k) ^ 2 = 3 * idx k - 3 / 2 + u a k + Y a k := by
    unfold u D xSeq; ring
  have hD1 : D a (k + 1) = (xSeq a (k + 1)) ^ 2 - 3 * (idx k + 1) + 3 / 2 := by
    unfold D xSeq; rw [idx_succ]
  have hD0 : D a k = u a k + Y a k := D_eq_u_add_Y a k
  have hWlin : WSeq a k = 4 * idx k - 1 + 2 * Y a k := rfl
  rw [hD1, hx1_sq, hx0_sq, hD0]
  field_simp [hW]
  rw [hWlin]
  ring

/-- Exact rational forward recurrence for `u_{k+1}`. -/
lemma u_succ_rel {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (idx (k + 1) / idx k) * u a (k + 1) =
      u a k + (2 * (WSeq a k + 1) * (2 * u a k - Y a k) - 3) / (WSeq a k) ^ 2 := by
  have hD := D_succ_sub ha k
  have hY := Y_succ_sub ha k
  have hn := idx_ne_zero k
  have hW := ne_of_gt (WSeq_pos ha k)
  have hu : u a (k + 1) - u a k = (D a (k + 1) - D a k) - (Y a (k + 1) - Y a k) := by
    unfold u; ring
  rw [hD, hY] at hu
  rw [idx_succ]
  field_simp [hn, hW] at hu ⊢
  linarith

/-- Exact rational backward formula solving for `u_k` from `(u_{k+1}, Y_k)`. -/
lemma u_back_eq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    u a k =
      ((idx (k + 1) / idx k) * (WSeq a k) ^ 2 * u a (k + 1) +
        2 * (WSeq a k + 1) * Y a k + 3) / (WSeq a k + 2) ^ 2 := by
  have hrel := u_succ_rel ha k
  have hWpos := WSeq_pos ha k
  have hW := ne_of_gt hWpos
  have hn := idx_ne_zero k
  have hW2 : WSeq a k + 2 ≠ 0 := by linarith
  have hmul : (idx (k + 1) / idx k) * (WSeq a k) ^ 2 * u a (k + 1) =
      u a k * (WSeq a k) ^ 2 + (2 * (WSeq a k + 1) * (2 * u a k - Y a k) - 3) := by
    have := congrArg (· * (WSeq a k) ^ 2) hrel
    field_simp [hW, hn] at this ⊢
    linarith
  rw [eq_div_iff (pow_ne_zero 2 hW2)]
  nlinarith only [hmul]

-- ============================================================================
-- Section 2: Global convergence (p_k, q_k) → (3, 2) via discrete Lyapunov V
-- ============================================================================

noncomputable def lyapV (p q : ℝ) : ℝ :=
  (p - 3 - 3 * Real.log (p / 3)) + (q - 2 - 2 * Real.log (q / 2))

lemma lyapV_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 ≤ lyapV p q := by
  unfold lyapV
  have h1 : Real.log (p / 3) ≤ p / 3 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (q / 2) ≤ q / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  linarith

lemma q_le_two_lyapV_add {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q ≤ 2 * lyapV p q + 12 := by
  have h1 : 0 ≤ p - 3 - 3 * Real.log (p / 3) := by
    have := Real.log_le_sub_one_of_pos (show 0 < p / 3 by positivity); linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
      _ = 2 := Real.log_exp 2
  have h2 : Real.log (q / 2) ≤ q / 8 + 1 := by
    have hdiv : Real.log (q / 8) ≤ q / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log (q / 2) = Real.log (q / 8) + Real.log 4 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf
    linarith
  unfold lyapV
  linarith

lemma log_one_add_ge_div {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have hpos : 0 < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + t) by positivity)
  rw [one_div, Real.log_inv] at h
  have hrewrite : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [ne_of_gt hpos]; ring
  linarith

private lemma lyapV_step_R1 {n p q : ℝ} (hn : 2 ≤ n) (hq : 1 / 4 ≤ q) (hqp : q ≤ p) (hpq : p ≤ 3 * q) :
    let p1 := p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2
    let q1 := (n ^ 2 * q + n + (n + 1) * p1) / (n + 1) ^ 2
    ((p1 - p) + 3 / n - 6 / (n * q) + (q1 - q) * (1 - 2 / q)) + 2 * (q - 2) ^ 2 / (n * q) ≤
      32 * (1 + q) / n ^ 2 := by
  intro p1 q1
  have hn0 : 0 < n := by linarith only [hn]
  have hn1 : 0 < n + 1 := by linarith only [hn]
  have hq0 : 0 < q := by linarith only [hq]
  have hp0 : 0 < p := by linarith only [hq, hqp]
  have hR1_eq : ((p1 - p) + 3 / n - 6 / (n * q) + (q1 - q) * (1 - 2 / q)) +
      2 * (q - 2) ^ 2 / (n * q) =
      (n * (-p * q ^ 3 + 4 * p * q ^ 2 - 3 * p * q + 3 * q ^ 4 - 8 * q ^ 3 + 4 * q ^ 2) +
        (2 * p * q - 2 * p + 2 * q ^ 4 - 5 * q ^ 3 + 2 * q ^ 2)) / (n * q ^ 3 * (n + 1) ^ 2) := by
    change ((p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2 - p) + 3 / n - 6 / (n * q) +
      ((n ^ 2 * q + n + (n + 1) * (p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2)) / (n + 1) ^ 2 - q) *
        (1 - 2 / q)) + 2 * (q - 2) ^ 2 / (n * q) = _
    field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hq0]
    ring
  rw [hR1_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq2 : q ^ 2 ≤ 4 * q ^ 3 := by nlinarith only [hq, sq_nonneg q]
  have hq3_pos : 0 < q ^ 3 := pow_pos hq0 3
  have hnum1 : -p * q ^ 3 + 4 * p * q ^ 2 - 3 * p * q + 3 * q ^ 4 - 8 * q ^ 3 + 4 * q ^ 2 ≤
      3 * q ^ 4 + 20 * q ^ 3 := by
    have hpq2 : 4 * p * q ^ 2 ≤ 12 * q ^ 3 := by nlinarith only [hpq, sq_nonneg q]
    have hneg1 : 0 ≤ p * q ^ 3 := by positivity
    have hneg2 : 0 ≤ 3 * p * q := by positivity
    linarith only [hpq2, hq2, hneg1, hneg2, hq3_pos]
  have hnum0 : 2 * p * q - 2 * p + 2 * q ^ 4 - 5 * q ^ 3 + 2 * q ^ 2 ≤ 2 * q ^ 4 + 32 * q ^ 3 := by
    have hpq1 : 2 * p * q ≤ 6 * q ^ 2 := by nlinarith only [hpq, hq0]
    linarith only [hpq1, hq2, hp0, hq3_pos]
  have hA : (n * (-p * q ^ 3 + 4 * p * q ^ 2 - 3 * p * q + 3 * q ^ 4 - 8 * q ^ 3 + 4 * q ^ 2) +
      (2 * p * q - 2 * p + 2 * q ^ 4 - 5 * q ^ 3 + 2 * q ^ 2)) ≤
      n * (3 * q ^ 4 + 20 * q ^ 3) + (2 * q ^ 4 + 32 * q ^ 3) := by
    nlinarith only [hn0, hnum1, hnum0]
  have hB : n * (3 * q ^ 4 + 20 * q ^ 3) + (2 * q ^ 4 + 32 * q ^ 3) ≤
      32 * (1 + q) * q ^ 3 * (n + 1) := by
    have : 32 * (1 + q) * q ^ 3 * (n + 1) - (n * (3 * q ^ 4 + 20 * q ^ 3) + (2 * q ^ 4 + 32 * q ^ 3)) =
        q ^ 3 * (29 * n * q + 12 * n + 30 * q) := by ring
    have hpos : 0 ≤ q ^ 3 * (29 * n * q + 12 * n + 30 * q) := by positivity
    linarith only [this, hpos]
  have hC : (n * (3 * q ^ 4 + 20 * q ^ 3) + (2 * q ^ 4 + 32 * q ^ 3)) * n ^ 2 ≤
      32 * (1 + q) * (n * q ^ 3 * (n + 1) ^ 2) := by
    have h1 : (n * (3 * q ^ 4 + 20 * q ^ 3) + (2 * q ^ 4 + 32 * q ^ 3)) * n ^ 2 ≤
        (32 * (1 + q) * q ^ 3 * (n + 1)) * n ^ 2 :=
      mul_le_mul_of_nonneg_right hB (sq_nonneg n)
    have h2 : n ^ 2 ≤ n * (n + 1) := by nlinarith only [hn0]
    have h3 : 0 ≤ 32 * (1 + q) * q ^ 3 * (n + 1) := by positivity
    have h4 : (32 * (1 + q) * q ^ 3 * (n + 1)) * n ^ 2 ≤
        (32 * (1 + q) * q ^ 3 * (n + 1)) * (n * (n + 1)) :=
      mul_le_mul_of_nonneg_left h2 h3
    have h5 : (32 * (1 + q) * q ^ 3 * (n + 1)) * (n * (n + 1)) =
        32 * (1 + q) * (n * q ^ 3 * (n + 1) ^ 2) := by ring
    linarith only [h1, h4, h5]
  have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg n)
  linarith only [hA', hC]

lemma dq_abs {n p q : ℝ} (hn : 2 ≤ n) (hq : 1 / 4 ≤ q) (hqp : q ≤ p) (hpq : p ≤ 3 * q) :
    |(n ^ 2 * q + n + (n + 1) * (p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2)) / (n + 1) ^ 2 - q| ≤
      15 * q / n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hdq_eq : (n ^ 2 * q + n + (n + 1) * (p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2)) / (n + 1) ^ 2 - q =
      (n ^ 2 * (p - 2 * q + 1) * q ^ 2 + 2 * n * p * q - n * q ^ 3 + p) /
        (n * q ^ 2 * (n + 1) ^ 2) := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hq0]
    ring
  rw [hdq_eq, abs_div, abs_of_pos (show 0 < n * q ^ 2 * (n + 1) ^ 2 by positivity),
      div_le_div_iff₀ (by positivity) hn0]
  have habs_p : |p - 2 * q + 1| ≤ 5 * q := by
    rw [abs_le]; constructor <;> linarith
  have h1 : |n ^ 2 * (p - 2 * q + 1) * q ^ 2 + 2 * n * p * q - n * q ^ 3 + p| ≤
      n ^ 2 * (5 * q) * q ^ 2 + 2 * n * (3 * q) * q + n * q ^ 3 + 3 * q := by
    have ha1 : |n ^ 2 * (p - 2 * q + 1) * q ^ 2| ≤ n ^ 2 * (5 * q) * q ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hn0), abs_of_pos (sq_pos_of_pos hq0)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_p (sq_nonneg n)) (sq_nonneg q)
    have ha2 : |2 * n * p * q| ≤ 2 * n * (3 * q) * q := by
      rw [abs_of_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpq (show 0 ≤ 2 * n by linarith only [hn0])) (le_of_lt hq0)
      linarith only [hmul]
    have ha3 : |n * q ^ 3| = n * q ^ 3 := abs_of_pos (by positivity)
    have ha4 : |p| ≤ 3 * q := by rw [abs_of_pos hp0]; exact hpq
    calc |n ^ 2 * (p - 2 * q + 1) * q ^ 2 + 2 * n * p * q - n * q ^ 3 + p|
        ≤ |n ^ 2 * (p - 2 * q + 1) * q ^ 2 + 2 * n * p * q - n * q ^ 3| + |p| := abs_add_le _ _
      _ ≤ |n ^ 2 * (p - 2 * q + 1) * q ^ 2 + 2 * n * p * q| + |n * q ^ 3| + |p| := by
          linarith only [abs_sub (n ^ 2 * (p - 2 * q + 1) * q ^ 2 + 2 * n * p * q) (n * q ^ 3)]
      _ ≤ |n ^ 2 * (p - 2 * q + 1) * q ^ 2| + |2 * n * p * q| + |n * q ^ 3| + |p| := by
          linarith only [abs_add_le (n ^ 2 * (p - 2 * q + 1) * q ^ 2) (2 * n * p * q)]
      _ ≤ n ^ 2 * (5 * q) * q ^ 2 + 2 * n * (3 * q) * q + n * q ^ 3 + 3 * q := by
          linarith only [ha1, ha2, ha3, ha4]
  have hq2_le : q ^ 2 ≤ 4 * q ^ 3 := by nlinarith only [hq, sq_nonneg q]
  have hq1_le : q ≤ 16 * q ^ 3 := by nlinarith only [hq, hq2_le, hq0]
  have h2 : n ^ 2 * (5 * q) * q ^ 2 + 2 * n * (3 * q) * q + n * q ^ 3 + 3 * q ≤
      15 * q ^ 3 * (n + 1) ^ 2 := by
    have h5 : 5 * n ^ 2 + 25 * n + 48 ≤ 15 * (n + 1) ^ 2 := by nlinarith only [hn]
    have hprod := mul_le_mul_of_nonneg_right h5 (pow_nonneg (le_of_lt hq0) 3)
    have h3 : 2 * n * (3 * q) * q ≤ 24 * n * q ^ 3 := by nlinarith only [hq2_le, hn0]
    have h4 : 3 * q ≤ 48 * q ^ 3 := by linarith only [hq1_le]
    linarith only [hprod, h3, h4]
  have hmul := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hn0)
  linarith only [hmul]

lemma lyapV_step_bound {n p q : ℝ} (hn : 2 ≤ n) (hq : 1 / 4 ≤ q) (hqp : q ≤ p) (hpq : p ≤ 3 * q) :
    let p1 := p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2
    let q1 := (n ^ 2 * q + n + (n + 1) * p1) / (n + 1) ^ 2
    lyapV p1 q1 - lyapV p q ≤ -2 * (q - 2) ^ 2 / (n * q) + 1200 * (1 + q) / n ^ 2 := by
  intro p1 q1
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p1 := by
    change 0 < p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2; positivity
  have hq1_pos : 0 < q1 := by
    change 0 < (n ^ 2 * q + n + (n + 1) * p1) / (n + 1) ^ 2; positivity
  -- Bound -3 log(p1/p)
  have hlogp : Real.log (p1 / 3) - Real.log (p / 3) =
      -Real.log (1 + 1 / n) + 2 * Real.log (1 + 1 / (n * q)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hrat : (p1 / 3) / (p / 3) = (1 + 1 / n)⁻¹ * (1 + 1 / (n * q)) ^ 2 := by
      change (p * (n / (n + 1)) * (1 + 1 / (n * q)) ^ 2 / 3) / (p / 3) = _
      field_simp [ne_of_gt hp0, ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hq0]
    rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow]
    push_cast; ring
  have hlog1 : Real.log (1 + 1 / n) ≤ 1 / n := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / n by positivity); linarith
  have hlog2 : 1 / (n * q) - 1 / (n ^ 2 * q ^ 2) ≤ Real.log (1 + 1 / (n * q)) := by
    have h := log_one_add_ge_div (show 0 ≤ 1 / (n * q) by positivity)
    have hdiff : 1 / (n * q) - 1 / (n ^ 2 * q ^ 2) ≤ (1 / (n * q)) / (1 + 1 / (n * q)) := by
      have hd : 0 < n * q + 1 := by positivity
      have : (1 / (n * q)) / (1 + 1 / (n * q)) = 1 / (n * q + 1) := by
        field_simp [ne_of_gt hn0, ne_of_gt hq0]
      rw [this, sub_le_iff_le_add]
      have h1 : 1 / (n * q) - 1 / (n * q + 1) = 1 / (n * q * (n * q + 1)) := by
        field_simp [ne_of_gt hn0, ne_of_gt hq0, ne_of_gt hd]; ring
      have h2 : 1 / (n * q * (n * q + 1)) ≤ 1 / (n ^ 2 * q ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_pos hn0 hq0]
      linarith
    linarith
  -- Bound -2 log(q1/q) using log(q/q1) <= q/q1 - 1
  have hlogq : -(Real.log (q1 / 2) - Real.log (q / 2)) ≤ -(q1 - q) / q + (q1 - q) ^ 2 / (q * q1) := by
    have h1 : -(Real.log (q1 / 2) - Real.log (q / 2)) = Real.log (q / q1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have : (q1 / 2) / (q / 2) = q1 / q := by ring
      rw [this, ← Real.log_inv, inv_div]
    rw [h1]
    have h2 : Real.log (q / q1) ≤ q / q1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : q / q1 - 1 = -(q1 - q) / q + (q1 - q) ^ 2 / (q * q1) := by
      field_simp [ne_of_gt hq0, ne_of_gt hq1_pos]; ring
    linarith
  -- Combine into algebraic pieces
  have hV_le : lyapV p1 q1 - lyapV p q ≤
      ((p1 - p) + 3 / n - 6 / (n * q) + (q1 - q) * (1 - 2 / q)) +
        6 / (n ^ 2 * q ^ 2) + 2 * (q1 - q) ^ 2 / (q * q1) := by
    have hVeq : lyapV p1 q1 - lyapV p q =
        (p1 - p) - 3 * (Real.log (p1 / 3) - Real.log (p / 3)) +
        (q1 - q) - 2 * (Real.log (q1 / 2) - Real.log (q / 2)) := by
      unfold lyapV; ring
    rw [hVeq, hlogp]
    have hqstep : (q1 - q) - 2 * (Real.log (q1 / 2) - Real.log (q / 2)) ≤
        (q1 - q) * (1 - 2 / q) + 2 * (q1 - q) ^ 2 / (q * q1) := by
      have : (q1 - q) + 2 * (-(q1 - q) / q + (q1 - q) ^ 2 / (q * q1)) =
          (q1 - q) * (1 - 2 / q) + 2 * (q1 - q) ^ 2 / (q * q1) := by ring
      linarith only [hlogq, this]
    have hpstep : -3 * (-Real.log (1 + 1 / n) + 2 * Real.log (1 + 1 / (n * q))) ≤
        3 / n - 6 / (n * q) + 6 / (n ^ 2 * q ^ 2) := by
      have ha1 : 3 * (1 / n) = 3 / n := by ring
      have ha2 : 6 * (1 / (n * q) - 1 / (n ^ 2 * q ^ 2)) = 6 / (n * q) - 6 / (n ^ 2 * q ^ 2) := by ring
      linarith only [hlog1, hlog2, ha1, ha2]
    linarith only [hqstep, hpstep]
  -- Piece 1: R1 = ((p1 - p) + 3/n - 6/(nq) + (q1 - q)*(1 - 2/q)) + 2*(q - 2)^2 / (n*q) <= 32*(1 + q)/n^2
  have hR1 : ((p1 - p) + 3 / n - 6 / (n * q) + (q1 - q) * (1 - 2 / q)) + 2 * (q - 2) ^ 2 / (n * q) ≤
      32 * (1 + q) / n ^ 2 := lyapV_step_R1 hn hq hqp hpq
  -- Piece 2: 6 / (n^2 * q^2) <= 96 / n^2
  have hR2 : 6 / (n ^ 2 * q ^ 2) ≤ 96 / n ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq2 : (1 / 16 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
    nlinarith only [hq2, sq_nonneg n]
  -- Piece 3: 2 * (q1 - q)^2 / (q * q1) <= 1020 / n^2
  have hq1_lb : (4 / 9 : ℝ) * q ≤ q1 := by
    have h1 : n ^ 2 * q / (n + 1) ^ 2 ≤ q1 := by
      change n ^ 2 * q / (n + 1) ^ 2 ≤ (n ^ 2 * q + n + (n + 1) * p1) / (n + 1) ^ 2
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hn0, mul_pos hn1 hp1_pos]
    have h2 : (4 / 9 : ℝ) ≤ n ^ 2 / (n + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hn]
    calc (4 / 9 : ℝ) * q ≤ (n ^ 2 / (n + 1) ^ 2) * q := mul_le_mul_of_nonneg_right h2 (le_of_lt hq0)
      _ = n ^ 2 * q / (n + 1) ^ 2 := by ring
      _ ≤ q1 := h1
  have hdq_abs : |q1 - q| ≤ 15 * q / n := dq_abs hn hq hqp hpq
  have hR3 : 2 * (q1 - q) ^ 2 / (q * q1) ≤ 1020 / n ^ 2 := by
    have hsq : (q1 - q) ^ 2 ≤ (15 * q / n) ^ 2 := by
      rw [← sq_abs (q1 - q)]; exact sq_le_sq' (by linarith only [abs_nonneg (q1 - q), hdq_abs]) hdq_abs
    rw [div_le_div_iff₀ (mul_pos hq0 hq1_pos) (sq_pos_of_pos hn0)]
    have hnum : 2 * (q1 - q) ^ 2 * n ^ 2 ≤ 450 * q ^ 2 := by
      have hsqn : (15 * q / n) ^ 2 * n ^ 2 = 225 * q ^ 2 := by field_simp [ne_of_gt hn0]; ring
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg n)
      linarith only [hmul, hsqn]
    have hden : 450 * q ^ 2 ≤ 1020 * (q * q1) := by
      have hmul := mul_le_mul_of_nonneg_left hq1_lb (le_of_lt hq0)
      linarith only [hmul, sq_nonneg q]
    linarith only [hnum, hden]
  have hcombine : 32 * (1 + q) / n ^ 2 + 96 / n ^ 2 + 1020 / n ^ 2 ≤ 1200 * (1 + q) / n ^ 2 := by
    have hsum : 32 * (1 + q) / n ^ 2 + 96 / n ^ 2 + 1020 / n ^ 2 = (32 * (1 + q) + 1116) / n ^ 2 := by ring
    rw [hsum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg n)
    linarith only [hq]
  have hneg_eq : -2 * (q - 2) ^ 2 / (n * q) = -(2 * (q - 2) ^ 2 / (n * q)) := by ring
  linarith only [hV_le, hR1, hR2, hR3, hcombine, hneg_eq]

lemma sum_inv_idx_sq_Ico_le {N₀ k : ℕ} (hN : 1 ≤ N₀) :
    ∑ j ∈ Finset.Ico N₀ k, (1 : ℝ) / (idx j) ^ 2 ≤ 1 / (N₀ : ℝ) := by
  rcases le_total N₀ k with h | h
  · have key : ∑ j ∈ Finset.Ico N₀ k, (1 : ℝ) / (idx j) ^ 2 ≤ 1 / N₀ - 1 / k := by
      induction k, h using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hN.trans hk
        have : 1 / idx k ^ 2 ≤ 1 / k - 1 / ((k + 1 : ℕ) : ℝ) := by
          unfold idx; push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity
lemma lyapV_bounded {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → lyapV (pSeq a k) (qSeq a k) ≤ M := by
  let C : ℝ := 15600
  have hstep : ∀ k, 1 ≤ k →
      1 + lyapV (pSeq a (k + 1)) (qSeq a (k + 1)) ≤
        (1 + C / (idx k) ^ 2) * (1 + lyapV (pSeq a k) (qSeq a k)) := by
    intro k hk
    have hn : 2 ≤ idx k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      unfold idx; linarith
    have hq := qSeq_ge_quarter ha hk
    have hqp := qSeq_le_pSeq ha k
    have hpq := pSeq_le_three_qSeq ha k
    have hVstep := lyapV_step_bound hn hq hqp hpq
    dsimp only at hVstep
    have hp1 := pSeq_succ ha k
    have hq1 := qSeq_succ ha k
    rw [idx_succ] at hp1 hq1
    rw [← hp1, ← hq1] at hVstep
    have hq_le := q_le_two_lyapV_add (pSeq_pos ha k) (qSeq_pos ha k)
    have hV0 := lyapV_nonneg (pSeq_pos ha k) (qSeq_pos ha k)
    have hneg : -2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k) ≤ 0 := by
      have hpos : 0 ≤ 2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k) := by
        have := idx_pos k; have := qSeq_pos ha k; positivity
      have hneg_eq : -2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k) =
          -(2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k)) := by ring
      linarith only [hpos, hneg_eq]
    have hbound : 1200 * (1 + qSeq a k) / (idx k) ^ 2 ≤
        C / (idx k) ^ 2 * (1 + lyapV (pSeq a k) (qSeq a k)) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simp only [C]; linarith
    linarith
  have hind : ∀ k, 1 ≤ k →
      1 + lyapV (pSeq a k) (qSeq a k) ≤
        (1 + lyapV (pSeq a 1) (qSeq a 1)) *
          Real.exp (C * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (idx j) ^ 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h1 := hstep k hk
      have hV0 := lyapV_nonneg (pSeq_pos ha k) (qSeq_pos ha k)
      have hexp : 1 + C / (idx k) ^ 2 ≤ Real.exp (C / (idx k) ^ 2) := by
        linarith [Real.add_one_le_exp (C / (idx k) ^ 2)]
      have hsum : C * ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (idx j) ^ 2 =
          C * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (idx j) ^ 2 + C / (idx k) ^ 2 := by
        rw [Finset.sum_Ico_succ_top hk, mul_add]; ring
      calc 1 + lyapV (pSeq a (k + 1)) (qSeq a (k + 1))
          ≤ (1 + C / (idx k) ^ 2) * (1 + lyapV (pSeq a k) (qSeq a k)) := h1
        _ ≤ Real.exp (C / (idx k) ^ 2) *
            ((1 + lyapV (pSeq a 1) (qSeq a 1)) *
              Real.exp (C * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (idx j) ^ 2)) := by
            apply mul_le_mul hexp ih (by linarith) (le_of_lt (Real.exp_pos _))
        _ = (1 + lyapV (pSeq a 1) (qSeq a 1)) *
            Real.exp (C * ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (idx j) ^ 2) := by
            rw [hsum, Real.exp_add]; ring
  let M : ℝ := max 1 ((1 + lyapV (pSeq a 1) (qSeq a 1)) * Real.exp C)
  refine ⟨M, le_max_left _ _, fun k hk => ?_⟩
  have h1 := hind k hk
  have h2 : C * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (idx j) ^ 2 ≤ C := by
    have hs := sum_inv_idx_sq_Ico_le (N₀ := 1) (k := k) le_rfl; rw [Nat.cast_one, div_one] at hs
    nlinarith [show (0 : ℝ) < C by norm_num [C]]
  have h3 := Real.exp_le_exp.mpr h2
  have hV1 : 0 ≤ 1 + lyapV (pSeq a 1) (qSeq a 1) := by
    linarith [lyapV_nonneg (pSeq_pos ha 1) (qSeq_pos ha 1)]
  have h4 : (1 + lyapV (pSeq a 1) (qSeq a 1)) *
      Real.exp (C * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (idx j) ^ 2) ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left h3 hV1) (le_max_right _ _)
  linarith

lemma qSeq_and_pSeq_bounded {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ k, 1 ≤ k → qSeq a k ≤ B ∧ pSeq a k ≤ 3 * B) := by
  obtain ⟨M, hM1, hM⟩ := lyapV_bounded ha
  refine ⟨2 * M + 12, by linarith, fun k hk => ?_⟩
  have hq : qSeq a k ≤ 2 * M + 12 := by
    linarith [q_le_two_lyapV_add (pSeq_pos ha k) (qSeq_pos ha k), hM k hk]
  exact ⟨hq, by linarith [pSeq_le_three_qSeq ha k]⟩

lemma sum_q_sub_two_sq_div_bounded {a : ℝ} (ha : 0 < a) :
    ∃ S : ℝ, ∀ N : ℕ, ∑ k ∈ Finset.Ico 1 N, (qSeq a k - 2) ^ 2 / idx k ≤ S := by
  obtain ⟨B, hB1, hB⟩ := qSeq_and_pSeq_bounded ha
  let S : ℝ := (B / 2) * (lyapV (pSeq a 1) (qSeq a 1) + 1200 * (1 + B))
  refine ⟨S, fun N => ?_⟩
  have hstep : ∀ k ∈ Finset.Ico 1 N,
      (qSeq a k - 2) ^ 2 / idx k ≤
        (B / 2) * (lyapV (pSeq a k) (qSeq a k) - lyapV (pSeq a (k + 1)) (qSeq a (k + 1))) +
          (B / 2) * (1200 * (1 + B) / (idx k) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hn : 2 ≤ idx k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      unfold idx; linarith
    have hq := qSeq_ge_quarter ha hk1
    have hqp := qSeq_le_pSeq ha k
    have hpq := pSeq_le_three_qSeq ha k
    have hVstep := lyapV_step_bound hn hq hqp hpq
    dsimp only at hVstep
    have hp1 := pSeq_succ ha k
    have hq1 := qSeq_succ ha k
    rw [idx_succ] at hp1 hq1
    rw [← hp1, ← hq1] at hVstep
    have hqB : qSeq a k ≤ B := (hB k hk1).1
    have hq0 : 0 < qSeq a k := qSeq_pos ha k
    have hn0 : 0 < idx k := idx_pos k
    have h1 : 2 * (qSeq a k - 2) ^ 2 / (idx k * B) ≤ 2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have h2 : 1200 * (1 + qSeq a k) / (idx k) ^ 2 ≤ 1200 * (1 + B) / (idx k) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _); linarith
    have h3 : 2 * (qSeq a k - 2) ^ 2 / (idx k * B) ≤
        (lyapV (pSeq a k) (qSeq a k) - lyapV (pSeq a (k + 1)) (qSeq a (k + 1))) +
          1200 * (1 + B) / (idx k) ^ 2 := by
      have hneg_eq : -2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k) =
          -(2 * (qSeq a k - 2) ^ 2 / (idx k * qSeq a k)) := by ring
      linarith only [hVstep, h1, h2, hneg_eq]
    have h4 : (qSeq a k - 2) ^ 2 / idx k = (B / 2) * (2 * (qSeq a k - 2) ^ 2 / (idx k * B)) := by
      field_simp [ne_of_gt hn0, show B ≠ 0 by linarith]
    rw [h4]
    nlinarith [show (0 : ℝ) < B / 2 by linarith]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htel : ∑ k ∈ Finset.Ico 1 N,
      (lyapV (pSeq a k) (qSeq a k) - lyapV (pSeq a (k + 1)) (qSeq a (k + 1))) ≤
        lyapV (pSeq a 1) (qSeq a 1) := by
    rcases le_total 1 N with h | h
    · have h1 := Finset.sum_Ico_sub (f := fun k => lyapV (pSeq a k) (qSeq a k)) h
      beta_reduce at h1
      rw [Finset.sum_sub_distrib] at h1 ⊢
      linarith [lyapV_nonneg (pSeq_pos ha N) (qSeq_pos ha N)]
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; exact lyapV_nonneg (pSeq_pos ha 1) (qSeq_pos ha 1)
  have hinv : ∑ k ∈ Finset.Ico 1 N, 1200 * (1 + B) / (idx k) ^ 2 ≤ 1200 * (1 + B) := by
    have : ∑ k ∈ Finset.Ico 1 N, 1200 * (1 + B) / (idx k) ^ 2 =
        (1200 * (1 + B)) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (idx k) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [this]
    have := sum_inv_idx_sq_Ico_le (N₀ := 1) (k := N) le_rfl; rw [Nat.cast_one, div_one] at this
    nlinarith
  have : (B / 2) * (lyapV (pSeq a 1) (qSeq a 1) + 1200 * (1 + B)) = S := rfl
  nlinarith [show (0 : ℝ) < B / 2 by linarith]

lemma qSeq_step_lip {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ k, 1 ≤ k → |qSeq a (k + 1) - qSeq a k| ≤ L / idx k := by
  obtain ⟨B, hB1, hB⟩ := qSeq_and_pSeq_bounded ha
  refine ⟨15 * B, by linarith, fun k hk => ?_⟩
  have hn : 2 ≤ idx k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold idx; linarith
  have hq : 1 / 4 ≤ qSeq a k := qSeq_ge_quarter ha hk
  have hqp := qSeq_le_pSeq ha k
  have hpq := pSeq_le_three_qSeq ha k
  have hp1 := pSeq_succ ha k
  have hq1 := qSeq_succ ha k
  rw [idx_succ] at hp1 hq1
  have h15q := dq_abs hn hq hqp hpq
  rw [← hp1, ← hq1] at h15q
  calc |qSeq a (k + 1) - qSeq a k| ≤ 15 * qSeq a k / idx k := h15q
    _ ≤ 15 * B / idx k := by gcongr; exact (hB k hk).1

lemma pSeq_step_lip {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ k, 1 ≤ k → |pSeq a (k + 1) - pSeq a k| ≤ L / idx k := by
  obtain ⟨B, hB1, hB⟩ := qSeq_and_pSeq_bounded ha
  refine ⟨36 * B, by linarith, fun k hk => ?_⟩
  have hn : 2 ≤ idx k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold idx; linarith
  have hn0 : 0 < idx k := by linarith
  have hn1 : 0 < idx k + 1 := by linarith
  have hq : 1 / 4 ≤ qSeq a k := qSeq_ge_quarter ha hk
  have hq0 : 0 < qSeq a k := by linarith
  have hp0 : 0 < pSeq a k := pSeq_pos ha k
  have hpB : pSeq a k ≤ 3 * B := (hB k hk).2
  have hdp_eq : pSeq a (k + 1) - pSeq a k =
      pSeq a k * (2 * idx k * qSeq a k + 1 - idx k * (qSeq a k) ^ 2) /
        (idx k * (qSeq a k) ^ 2 * (idx k + 1)) := by
    rw [pSeq_succ ha k, idx_succ]
    field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hq0]
    ring
  have hden_pos : 0 < idx k * (qSeq a k) ^ 2 * (idx k + 1) := by positivity
  rw [hdp_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hn0]
  have hnum : |pSeq a k * (2 * idx k * qSeq a k + 1 - idx k * (qSeq a k) ^ 2)| ≤
      pSeq a k * (2 * idx k * qSeq a k + 1 + idx k * (qSeq a k) ^ 2) := by
    rw [abs_mul, abs_of_pos hp0]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hp0)
    rw [abs_le]; constructor <;> nlinarith only [mul_pos hn0 hq0, sq_nonneg (qSeq a k), hn0]
  have hq1_le : qSeq a k ≤ 4 * (qSeq a k) ^ 2 := by nlinarith only [hq, hq0]
  have h1_le : 1 ≤ 16 * (qSeq a k) ^ 2 := by nlinarith only [hq, hq1_le]
  have hq2_pos : 0 < (qSeq a k) ^ 2 := sq_pos_of_pos hq0
  have hpoly : 9 * idx k + 16 ≤ 12 * (idx k + 1) := by linarith only [hn]
  have hmid : 2 * idx k * qSeq a k + 1 + idx k * (qSeq a k) ^ 2 ≤
      12 * (idx k + 1) * (qSeq a k) ^ 2 := by
    have h1 : 2 * idx k * qSeq a k ≤ 8 * idx k * (qSeq a k) ^ 2 := by nlinarith only [hn0, hq1_le]
    have h2 : (9 * idx k + 16) * (qSeq a k) ^ 2 ≤ 12 * (idx k + 1) * (qSeq a k) ^ 2 :=
      mul_le_mul_of_nonneg_right hpoly (le_of_lt hq2_pos)
    linarith only [h1, h1_le, h2]
  have hmul1 : pSeq a k * (2 * idx k * qSeq a k + 1 + idx k * (qSeq a k) ^ 2) ≤
      (3 * B) * (12 * (idx k + 1) * (qSeq a k) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hmid (le_of_lt hp0)
    have h2 := mul_le_mul_of_nonneg_right hpB (show 0 ≤ 12 * (idx k + 1) * (qSeq a k) ^ 2 by positivity)
    linarith only [h1, h2]
  have hmul2 := mul_le_mul_of_nonneg_right (le_trans hnum hmul1) (le_of_lt hn0)
  linarith only [hmul2]

lemma block {x : ℕ → ℝ} {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : ∀ k, 1 ≤ k → |x (k + 1) - x k| ≤ L / idx k) {m : ℕ} (hm : 4 * L / ε ≤ m) :
    ∃ d : ℕ, (∀ k ∈ Finset.Ico m (m + d), |x k - x m| ≤ ε / 2) ∧
      ε / (8 * L) ≤ ∑ k ∈ Finset.Ico m (m + d), (1 : ℝ) / idx k := by
  have hm0 := idx_pos m
  have h4 : 4 * L ≤ ε * idx m := by
    rw [div_le_iff₀ hε] at hm; unfold idx; nlinarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by unfold idx at h4; nlinarith
    exact_mod_cast this
  have hd_le : (⌊ε * idx m / (2 * L)⌋₊ : ℝ) ≤ ε * idx m / (2 * L) := Nat.floor_le (by positivity)
  have hd_gt := Nat.lt_floor_add_one (ε * idx m / (2 * L))
  rw [le_div_iff₀ (by positivity)] at hd_le
  rw [div_lt_iff₀ (by positivity)] at hd_gt
  refine ⟨⌊ε * idx m / (2 * L)⌋₊, fun k hk => ?_, ?_⟩
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have h := dist_le_Ico_sum_of_dist_le (f := x) hk1 (d := fun _ => L / idx m) fun {j} hj _ => by
      have : (m : ℝ) ≤ j := by exact_mod_cast hj
      rw [dist_comm, Real.dist_eq]
      refine (hx j (by omega)).trans
        (div_le_div_of_nonneg_left (by linarith) hm0 (by unfold idx; linarith))
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    rw [Real.dist_eq, abs_sub_comm] at h
    have : ((k - m : ℕ) : ℝ) ≤ ⌊ε * idx m / (2 * L)⌋₊ := by exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_right this (div_nonneg (by linarith : (0 : ℝ) ≤ L) hm0.le)
    have h5 : (⌊ε * idx m / (2 * L)⌋₊ : ℝ) * (L / idx m) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hm0]; linarith
    linarith
  · calc ε / (8 * L) ≤ ∑ _k ∈ Finset.Ico m (m + ⌊ε * idx m / (2 * L)⌋₊), 1 / (2 * idx m) := by
          rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul, mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ _ := Finset.sum_le_sum fun k hk => one_div_le_one_div_of_le (idx_pos k) (by
          have : (k : ℝ) + 1 ≤ m + ⌊ε * idx m / (2 * L)⌋₊ := by exact_mod_cast (Finset.mem_Ico.mp hk).2
          unfold idx at *; nlinarith)

/-- Global convergence `q_k → 2` for every `a > 0`. -/
lemma tendsto_qSeq_two {a : ℝ} (ha : 0 < a) : Tendsto (qSeq a) atTop (𝓝 2) := by
  obtain ⟨S, hS⟩ := sum_q_sub_two_sq_div_bounded ha
  obtain ⟨L, hL1, hL⟩ := qSeq_step_lip ha
  have hsummable : Summable (fun k : ℕ => if 1 ≤ k then (qSeq a k - 2) ^ 2 / idx k else 0) := by
    apply summable_of_sum_range_le (c := S)
    · intro k; by_cases hk : 1 ≤ k
      · simp [hk]; exact div_nonneg (sq_nonneg _) (le_of_lt (idx_pos k))
      · simp [hk]
    · intro N
      have hsub : ∑ k ∈ Finset.range N, (if 1 ≤ k then (qSeq a k - 2) ^ 2 / idx k else 0) =
          ∑ k ∈ Finset.Ico 1 N, (qSeq a k - 2) ^ 2 / idx k := by
        cases N with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ m + 1)]
          simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, zero_add]
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          simp [hk1]
      rw [hsub]; exact hS N
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsummable) (ε₀ ^ 3 / (32 * L)) (by positivity)
  refine ⟨max 1 (max (s.sup id + 1) ⌈4 * L / ε₀⌉₊), fun m hm => ?_⟩
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  have hmε : ε₀ ≤ |qSeq a m - 2| := (min_le_left _ _).trans hge
  obtain ⟨d, hd1, hd2⟩ := block hL1 hε₀ (min_le_right _ _) hL (m := m)
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega)))
  have hup := hs (Finset.Ico m (m + d)) (Finset.disjoint_left.2 fun {k} hk hks => by
    have := (Finset.mem_Ico.mp hk).1; have := Finset.le_sup (f := id) hks; simp at *; omega)
  rw [Finset.sum_congr rfl fun k hk => if_pos (by have := (Finset.mem_Ico.mp hk).1; omega),
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ =>
      div_nonneg (sq_nonneg _) (idx_pos k).le)] at hup
  have hterm : ∀ k ∈ Finset.Ico m (m + d),
      (ε₀ / 2) ^ 2 * (1 / idx k) ≤ (qSeq a k - 2) ^ 2 / idx k := by
    intro k hk
    have h3 := abs_sub_abs_le_abs_sub (qSeq a m - 2) (qSeq a k - 2)
    rw [sub_sub_sub_cancel_right, abs_sub_comm (qSeq a m) (qSeq a k)] at h3
    have h4 := pow_le_pow_left₀ (by positivity) (by linarith [hd1 k hk] : ε₀ / 2 ≤ |qSeq a k - 2|) 2
    rw [sq_abs] at h4
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h4 (idx_pos k).le
  have h5 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h5
  have := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (ε₀ / 2))
  have : (ε₀ / 2) ^ 2 * (ε₀ / (8 * L)) = ε₀ ^ 3 / (32 * L) := by ring
  linarith

/-- Global convergence `p_k → 3` for every `a > 0`. -/
lemma tendsto_pSeq_three {a : ℝ} (ha : 0 < a) : Tendsto (pSeq a) atTop (𝓝 3) := by
  obtain ⟨B, hB1, hB⟩ := qSeq_and_pSeq_bounded ha
  obtain ⟨Lp, hLp1, hLp⟩ := pSeq_step_lip ha
  have hq_lim := tendsto_qSeq_two ha
  -- Express q_{k+1} - q_k = (p_k - 3 - 2*(q_k - 2)) / idx k + O(1 / (idx k)^2)
  have hq_approx : ∃ C : ℝ, 0 < C ∧ ∀ k, 1 ≤ k →
      |(qSeq a (k + 1) - qSeq a k) - (pSeq a k - 3 - 2 * (qSeq a k - 2)) / idx k| ≤
        C / (idx k) ^ 2 := by
    refine ⟨100 * B, by positivity, fun k hk => ?_⟩
    have hn : 2 ≤ idx k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      unfold idx; linarith
    have hn0 : 0 < idx k := by linarith
    have hn1 : 0 < idx k + 1 := by linarith
    have hq : 1 / 4 ≤ qSeq a k := qSeq_ge_quarter ha hk
    have hq0 : 0 < qSeq a k := by linarith
    have hqB : qSeq a k ≤ B := (hB k hk).1
    have hpB : pSeq a k ≤ 3 * B := (hB k hk).2
    have hp0 : 0 < pSeq a k := pSeq_pos ha k
    have hdiff_eq : (qSeq a (k + 1) - qSeq a k) - (pSeq a k - 3 - 2 * (qSeq a k - 2)) / idx k =
        (idx k * (2 * pSeq a k * qSeq a k - (qSeq a k) ^ 3 -
            2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2) +
          (pSeq a k - (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2)) /
          (idx k * (qSeq a k) ^ 2 * (idx k + 1) ^ 2) := by
      rw [qSeq_succ ha k, pSeq_succ ha k, idx_succ]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hq0]
      ring
    have hden_pos : 0 < idx k * (qSeq a k) ^ 2 * (idx k + 1) ^ 2 := by positivity
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos (sq_pos_of_pos hn0)]
    have hqp := qSeq_le_pSeq ha k
    have hpq := pSeq_le_three_qSeq ha k
    have habs_p : |pSeq a k - 2 * qSeq a k + 1| ≤ 5 * qSeq a k := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |2 * pSeq a k * qSeq a k - (qSeq a k) ^ 3 -
        2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| ≤
        6 * (qSeq a k) ^ 2 + (qSeq a k) ^ 3 + 10 * (qSeq a k) ^ 3 := by
      have ha1 : |2 * pSeq a k * qSeq a k| ≤ 6 * (qSeq a k) ^ 2 := by
        rw [abs_of_pos (by positivity)]; nlinarith
      have ha2 : |(qSeq a k) ^ 3| = (qSeq a k) ^ 3 := abs_of_pos (by positivity)
      have ha3 : |2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| ≤ 10 * (qSeq a k) ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (sq_pos_of_pos hq0)]
        nlinarith [sq_pos_of_pos hq0]
      calc _ ≤ |2 * pSeq a k * qSeq a k - (qSeq a k) ^ 3| +
              |2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| := abs_sub _ _
        _ ≤ |2 * pSeq a k * qSeq a k| + |(qSeq a k) ^ 3| +
              |2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| := by
            linarith [abs_sub (2 * pSeq a k * qSeq a k) ((qSeq a k) ^ 3)]
        _ ≤ _ := by linarith
    have h2 : |pSeq a k - (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| ≤
        3 * qSeq a k + 5 * (qSeq a k) ^ 3 := by
      have ha1 : |pSeq a k| ≤ 3 * qSeq a k := by rw [abs_of_pos hp0]; linarith
      have ha2 : |(pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| ≤ 5 * (qSeq a k) ^ 3 := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hq0)]; nlinarith [sq_pos_of_pos hq0]
      calc _ ≤ |pSeq a k| + |(pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| := abs_sub _ _
        _ ≤ _ := by linarith
    have htri : |idx k * (2 * pSeq a k * qSeq a k - (qSeq a k) ^ 3 -
          2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2) +
          (pSeq a k - (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2)| ≤
        idx k * (6 * (qSeq a k) ^ 2 + 11 * (qSeq a k) ^ 3) +
          (3 * qSeq a k + 5 * (qSeq a k) ^ 3) := by
      calc _ ≤ |idx k * (2 * pSeq a k * qSeq a k - (qSeq a k) ^ 3 -
                2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2)| +
              |pSeq a k - (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| := abs_add_le _ _
        _ = idx k * |2 * pSeq a k * qSeq a k - (qSeq a k) ^ 3 -
                2 * (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| +
              |pSeq a k - (pSeq a k - 2 * qSeq a k + 1) * (qSeq a k) ^ 2| := by
            rw [abs_mul, abs_of_pos hn0]
        _ ≤ _ := by nlinarith
    have hq2_pos : 0 < (qSeq a k) ^ 2 := sq_pos_of_pos hq0
    have hq1_le : qSeq a k ≤ 4 * (qSeq a k) ^ 2 := by nlinarith
    have hq3_le : (qSeq a k) ^ 3 ≤ B * (qSeq a k) ^ 2 := by nlinarith
    have hsum_le : idx k * (6 * (qSeq a k) ^ 2 + 11 * (qSeq a k) ^ 3) +
        (3 * qSeq a k + 5 * (qSeq a k) ^ 3) ≤
        idx k * (100 * B * (qSeq a k) ^ 2) := by
      have : idx k * (6 + 11 * B) + (12 + 5 * B) ≤ idx k * (100 * B) := by nlinarith
      nlinarith
    have hsq_le : (idx k) ^ 2 ≤ (idx k + 1) ^ 2 := by nlinarith only [hn0]
    have h1 := mul_le_mul_of_nonneg_right (le_trans htri hsum_le) (sq_nonneg (idx k))
    have h2 : idx k * (100 * B * (qSeq a k) ^ 2) * (idx k) ^ 2 ≤
        100 * B * (idx k * (qSeq a k) ^ 2 * (idx k + 1) ^ 2) := by
      have hpos : 0 ≤ 100 * B * idx k * (qSeq a k) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hsq_le hpos
      linarith only [this]
    linarith only [h1, h2]
  rcases hq_approx with ⟨Cq, hCq, hq_err⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  let δ : ℝ := min (ε₀ / 8) (ε₀ ^ 2 / (128 * Lp))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ ε₀ / 8 := min_le_left _ _
  have hδ2 : 2 * δ ≤ (ε₀ / 8) * (ε₀ / (8 * Lp)) := by
    have : δ ≤ ε₀ ^ 2 / (128 * Lp) := min_le_right _ _
    have : 2 * (ε₀ ^ 2 / (128 * Lp)) = (ε₀ / 8) * (ε₀ / (8 * Lp)) := by ring
    linarith
  rcases (Metric.tendsto_atTop.mp hq_lim) δ hδ with ⟨N₁, hN₁⟩
  refine ⟨max N₁ (max ⌈4 * Lp / ε₀⌉₊ ⌈32 * Cq / ε₀⌉₊), fun m hm => ?_⟩
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  have hmε : ε₀ ≤ |pSeq a m - 3| := (min_le_left _ _).trans hge
  obtain ⟨d, hd1, hd2⟩ := block hLp1 hε₀ (min_le_right _ _) hLp (m := m)
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega)))
  have hC : 32 * Cq / ε₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hm1 : 1 ≤ m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hC)
  rw [div_le_iff₀ hε₀] at hC
  have key : ∀ k ∈ Finset.Ico m (m + d), |(qSeq a (k + 1) - qSeq a k) - (pSeq a k - 3) * (1 / idx k)| ≤
      (3 * ε₀ / 8) * (1 / idx k) := by
    intro k hk
    have hkm := (Finset.mem_Ico.mp hk).1
    have hi := idx_pos k
    have h1 := hq_err k (by omega)
    have h2 : |2 * (qSeq a k - 2)| ≤ ε₀ / 4 := by
      have := hN₁ k (by omega); rw [Real.dist_eq] at this; rw [abs_mul]; norm_num; linarith
    have h3 : Cq / idx k ^ 2 ≤ (ε₀ / 8) * (1 / idx k) := by
      have : (m : ℝ) ≤ k := by exact_mod_cast hkm
      have : Cq ≤ ε₀ / 8 * idx k := by unfold idx; nlinarith [mul_le_mul_of_nonneg_left this hε₀.le]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hi]
      nlinarith [mul_le_mul_of_nonneg_right this hi.le]
    have h5 : |2 * (qSeq a k - 2) * (1 / idx k)| ≤ ε₀ / 4 * (1 / idx k) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / idx k)]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [show (pSeq a k - 3 - 2 * (qSeq a k - 2)) / idx k =
      (pSeq a k - 3) * (1 / idx k) - 2 * (qSeq a k - 2) * (1 / idx k) by ring] at h1
    rw [abs_le] at *
    constructor <;> linarith
  have hq_diff : |qSeq a (m + d) - qSeq a m| < 2 * δ := by
    have h1 := hN₁ (m + d) (by omega)
    have h2 := hN₁ m (by omega)
    rw [Real.dist_eq] at h1 h2
    rw [abs_lt] at *
    constructor <;> linarith
  have hsum : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ε₀ ≤ σ * (pSeq a m - 3) → False := by
    intro σ hσ hσm
    have h := Finset.sum_le_sum fun k hk =>
      (show ε₀ / 8 * (1 / idx k) ≤ σ * (qSeq a (k + 1) - qSeq a k) by
        have h1 := abs_le.mp (key k hk)
        have h2 := abs_le.mp (hd1 k hk)
        have := mul_le_mul_of_nonneg_right (show ε₀ / 2 ≤ σ * (pSeq a k - 3) by
          rcases hσ with rfl | rfl <;> linarith) (show 0 ≤ 1 / idx k by have := idx_pos k; positivity)
        rcases hσ with rfl | rfl <;> linarith)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_Ico_sub (f := qSeq a) (by omega)] at h
    have := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ ε₀ / 8 by positivity)
    rcases hσ with rfl | rfl <;> linarith [abs_lt.mp hq_diff]
  rcases le_or_gt 0 (pSeq a m - 3) with h | h
  · exact hsum 1 (.inl rfl) (by rw [abs_of_nonneg h] at hmε; linarith)
  · exact hsum (-1) (.inr rfl) (by rw [abs_of_neg h] at hmε; linarith)

-- ============================================================================
-- Section 3: Complex rotation, O(1/n^2) step bound, bootstrap, and convergence
-- ============================================================================

noncomputable def wSeq (a : ℝ) (k : ℕ) : ℂ :=
  z a k * Complex.exp (-Complex.I * ((Real.log (idx k) / Real.sqrt 2 : ℝ) : ℂ))

lemma norm_phase (k : ℕ) : ‖phase k‖ = 1 := by
  unfold phase
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_wSeq (a : ℝ) (k : ℕ) : ‖wSeq a k‖ = ‖z a k‖ := by
  unfold wSeq
  rw [norm_mul]
  have h1 : -Complex.I * ((Real.log (idx k) / Real.sqrt 2 : ℝ) : ℂ) =
      ((-(Real.log (idx k) / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma z_eq_wSeq_mul_phase (a : ℝ) (k : ℕ) : z a k = wSeq a k * phase k := by
  unfold wSeq phase idx
  rw [mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * ((Real.log ((k : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) +
      Complex.I * ((Real.log ((k : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, mul_one]

lemma norm_wSeq_succ_sub (a : ℝ) (k : ℕ) :
    ‖wSeq a (k + 1) - wSeq a k‖ =
      ‖z a (k + 1) -
        Complex.exp (Complex.I * ((Real.log (idx (k + 1) / idx k) / Real.sqrt 2 : ℝ) : ℂ)) * z a k‖ := by
  have hnorm : ‖Complex.exp (-Complex.I * ((Real.log (idx (k + 1)) / Real.sqrt 2 : ℝ) : ℂ))‖ = 1 := by
    have : -Complex.I * ((Real.log (idx (k + 1)) / Real.sqrt 2 : ℝ) : ℂ) =
        ((-(Real.log (idx (k + 1)) / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hfac : wSeq a (k + 1) - wSeq a k =
      Complex.exp (-Complex.I * ((Real.log (idx (k + 1)) / Real.sqrt 2 : ℝ) : ℂ)) *
        (z a (k + 1) -
          Complex.exp (Complex.I * ((Real.log (idx (k + 1) / idx k) / Real.sqrt 2 : ℝ) : ℂ)) * z a k) := by
    unfold wSeq
    rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
    have hlog : Real.log (idx (k + 1) / idx k) = Real.log (idx (k + 1)) - Real.log (idx k) :=
      Real.log_div (idx_ne_zero (k + 1)) (idx_ne_zero k)
    rw [hlog]
    have hexp : -Complex.I * ((Real.log (idx (k + 1)) / Real.sqrt 2 : ℝ) : ℂ) +
        Complex.I * (((Real.log (idx (k + 1)) - Real.log (idx k)) / Real.sqrt 2 : ℝ) : ℂ) =
        -Complex.I * ((Real.log (idx k) / Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]; ring
  rw [hfac, norm_mul, hnorm, one_mul]

lemma norm_z_sq (a : ℝ) (k : ℕ) :
    ‖z a k‖ ^ 2 = (u a k) ^ 2 + (Y a k) ^ 2 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold z
  simp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : Y a k / Real.sqrt 2 * (Y a k / Real.sqrt 2) = (Y a k) ^ 2 / (Real.sqrt 2) ^ 2 := by ring
  rw [this, hsq]; ring

lemma abs_u_le_norm_z (a : ℝ) (k : ℕ) : |u a k| ≤ ‖z a k‖ := by
  have h := norm_z_sq a k
  have h1 : (u a k) ^ 2 ≤ ‖z a k‖ ^ 2 := by linarith [div_nonneg (sq_nonneg (Y a k)) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (z a k))]
  exact Real.sqrt_le_sqrt h1

lemma abs_Y_le_sqrt2_norm_z (a : ℝ) (k : ℕ) : |Y a k| ≤ Real.sqrt 2 * ‖z a k‖ := by
  have h := norm_z_sq a k
  have h1 : (Y a k) ^ 2 ≤ (Real.sqrt 2 * ‖z a k‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (u a k)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * ‖z a k‖)]
  exact Real.sqrt_le_sqrt h1

lemma sqrt2_bounds : (7 / 5 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
  constructor
  · rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

lemma abs_Y_le_three_halves_norm_z (a : ℝ) (k : ℕ) : |Y a k| ≤ (3 / 2 : ℝ) * ‖z a k‖ := by
  have h1 := abs_Y_le_sqrt2_norm_z a k
  have h2 := sqrt2_bounds.2
  nlinarith [norm_nonneg (z a k)]

lemma sin_sub_bound {θ : ℝ} (h0 : 0 ≤ θ) : 0 ≤ θ - Real.sin θ ∧ θ - Real.sin θ ≤ θ ^ 3 / 2 := by
  have hge : 0 ≤ θ - Real.sin θ := by linarith [Real.sin_le h0]
  have hle : θ - Real.sin θ ≤ θ ^ 3 / 2 := by
    let f : ℝ → ℝ := fun t => t ^ 3 / 2 - (t - Real.sin t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) θ, HasDerivAt f (3 * t ^ 2 / 2 - (1 - Real.cos t)) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => x ^ 3 / 2) (3 * t ^ 2 / 2) t := by
        simpa [mul_div_assoc] using ((hasDerivAt_pow 3 t).div_const (2 : ℝ))
      have hd2 : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      exact hd1.sub hd2
    have hnonneg : ∀ t ∈ Set.Ico (0 : ℝ) θ, 0 ≤ 3 * t ^ 2 / 2 - (1 - Real.cos t) := by
      intro t ht
      have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul (t / 2)
        have hsin2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this
        linarith
      have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]) habs
      nlinarith only [hcos, hsq]
    have hmono : MonotoneOn f (Set.Icc 0 θ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 θ)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => hnonneg t ⟨(interior_subset ht).1, by
          have := interior_Icc (a := (0 : ℝ)) (b := θ); rw [this] at ht; exact ht.2⟩)
    have h0le := hmono (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
    simp only [f, Real.sin_zero] at h0le; linarith
  exact ⟨hge, hle⟩

lemma phase_step_approx {n : ℝ} (hn : 4 ≤ n) :
    ‖((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((Real.log ((n + 1) / n) / Real.sqrt 2 : ℝ) : ℂ))‖ ≤ 1 / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lo : (7 / 5 : ℝ) ≤ Real.sqrt 2 := sqrt2_bounds.1
  let θ : ℝ := Real.log ((n + 1) / n) / Real.sqrt 2
  have hdiv_eq : (n + 1) / n = 1 + 1 / n := by field_simp [ne_of_gt hn0]
  have hlog_ub : Real.log ((n + 1) / n) ≤ 1 / n := by
    rw [hdiv_eq]; linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / n by positivity)]
  have hlog_lb : 1 / n - 1 / n ^ 2 ≤ Real.log ((n + 1) / n) := by
    rw [hdiv_eq]
    have h := log_one_add_ge_div (show 0 ≤ 1 / n by positivity)
    have h1 : (1 / n) / (1 + 1 / n) = 1 / (n + 1) := by field_simp [ne_of_gt hn0]
    rw [h1] at h
    have h2 : 1 / n - 1 / n ^ 2 ≤ 1 / (n + 1) := by
      rw [sub_le_iff_le_add]
      have : 1 / n - 1 / (n + 1) = 1 / (n * (n + 1)) := by field_simp [ne_of_gt hn0, show n + 1 ≠ 0 by linarith]; ring
      have : 1 / (n * (n + 1)) ≤ 1 / n ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hn0) (by nlinarith)
      linarith
    linarith
  have hθ_nonneg : 0 ≤ θ := by
    unfold θ; apply div_nonneg _ (le_of_lt hsq2_pos)
    exact Real.log_nonneg (by rw [hdiv_eq]; linarith [show 0 < 1 / n by positivity])
  have hθ_ub : θ ≤ 1 / (Real.sqrt 2 * n) := by
    unfold θ; rw [div_le_div_iff₀ hsq2_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hlog_ub (le_of_lt hsq2_pos)
    have : Real.sqrt 2 * (1 / n) * n = Real.sqrt 2 := by field_simp [ne_of_gt hn0]
    nlinarith
  have hre : |1 - Real.cos θ| ≤ 1 / (4 * n ^ 2) := by
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsin2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    rw [hcos, abs_of_nonneg (by positivity)]
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]) Real.abs_sin_le_abs
    have hθ2 : θ ^ 2 ≤ 1 / (2 * n ^ 2) := by
      have hsq' : θ ^ 2 ≤ (1 / (Real.sqrt 2 * n)) ^ 2 :=
        sq_le_sq' (by linarith) hθ_ub
      have : (1 / (Real.sqrt 2 * n)) ^ 2 = 1 / (2 * n ^ 2) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have h2 : 2 * (θ / 2) ^ 2 = θ ^ 2 / 2 := by ring
    have h3 : (1 / (2 * n ^ 2)) / 2 = 1 / (4 * n ^ 2) := by ring
    linarith only [hsq, hθ2, h2, h3]
  have him : |1 / (Real.sqrt 2 * n) - Real.sin θ| ≤ 4 / (5 * n ^ 2) := by
    obtain ⟨hs0, hs1⟩ := sin_sub_bound hθ_nonneg
    have h1 : 0 ≤ 1 / (Real.sqrt 2 * n) - θ := by linarith
    have h2 : 1 / (Real.sqrt 2 * n) - θ ≤ 1 / (Real.sqrt 2 * n ^ 2) := by
      unfold θ
      have hrewrite : 1 / (Real.sqrt 2 * n) - Real.log ((n + 1) / n) / Real.sqrt 2 =
          (1 / n - Real.log ((n + 1) / n)) / Real.sqrt 2 := by field_simp [ne_of_gt hsq2_pos, ne_of_gt hn0]
      rw [hrewrite, show 1 / (Real.sqrt 2 * n ^ 2) = (1 / n ^ 2) / Real.sqrt 2 by
        field_simp [ne_of_gt hsq2_pos, ne_of_gt hn0]]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq2_pos)
    have htot_nonneg : 0 ≤ 1 / (Real.sqrt 2 * n) - Real.sin θ := by linarith
    rw [abs_of_nonneg htot_nonneg]
    have hθ3 : θ ^ 3 / 2 ≤ 1 / (20 * n ^ 2) := by
      have hθ_n : θ ≤ 5 / (7 * n) := by
        have : 1 / (Real.sqrt 2 * n) ≤ 5 / (7 * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hcube : θ ^ 3 ≤ (5 / (7 * n)) ^ 3 := pow_le_pow_left₀ hθ_nonneg hθ_n 3
      have hcalc : (5 / (7 * n)) ^ 3 / 2 = 125 / (686 * n ^ 3) := by ring
      have hle : 125 / (686 * n ^ 3) ≤ 1 / (20 * n ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hn, sq_pos_of_pos hn0]
      linarith
    have hterm1 : 1 / (Real.sqrt 2 * n ^ 2) ≤ 3 / (4 * n ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hsq2_lo, sq_pos_of_pos hn0]
    have hadd : 3 / (4 * n ^ 2) + 1 / (20 * n ^ 2) = 4 / (5 * n ^ 2) := by ring
    linarith only [h2, hs1, hθ3, hterm1, hadd]
  have hcomp : ((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((Real.log ((n + 1) / n) / Real.sqrt 2 : ℝ) : ℂ)) =
      ⟨1 - Real.cos θ, 1 / (Real.sqrt 2 * n) - Real.sin θ⟩ := by
    have hexp : Complex.exp (Complex.I * ((Real.log ((n + 1) / n) / Real.sqrt 2 : ℝ) : ℂ)) =
        ⟨Real.cos θ, Real.sin θ⟩ := by
      change Complex.exp (Complex.I * (θ : ℂ)) = _
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
        Complex.I_re, zero_div, add_zero]
    · simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofReal_im,
        Complex.I_im, zero_add]
  rw [hcomp]
  have hsq : ‖(⟨1 - Real.cos θ, 1 / (Real.sqrt 2 * n) - Real.sin θ⟩ : ℂ)‖ ^ 2 ≤ (1 / n ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    have hre2 : (1 - Real.cos θ) ^ 2 ≤ (1 / (4 * n ^ 2)) ^ 2 := by
      rw [← sq_abs (1 - Real.cos θ)]; exact sq_le_sq' (by linarith [abs_nonneg (1 - Real.cos θ)]) hre
    have him2 : (1 / (Real.sqrt 2 * n) - Real.sin θ) ^ 2 ≤ (4 / (5 * n ^ 2)) ^ 2 := by
      rw [← sq_abs (1 / (Real.sqrt 2 * n) - Real.sin θ)]
      exact sq_le_sq' (by linarith [abs_nonneg (1 / (Real.sqrt 2 * n) - Real.sin θ)]) him
    have hnum : (1 / (4 * n ^ 2)) ^ 2 + (4 / (5 * n ^ 2)) ^ 2 ≤ (1 / n ^ 2) ^ 2 := by
      have : (1 / n ^ 2) ^ 2 - ((1 / (4 * n ^ 2)) ^ 2 + (4 / (5 * n ^ 2)) ^ 2) =
          119 / (400 * n ^ 4) := by ring
      have : 0 ≤ 119 / (400 * n ^ 4) := by positivity
      linarith
    linarith only [hre2, him2, hnum, show (1 - Real.cos θ) * (1 - Real.cos θ) = (1 - Real.cos θ) ^ 2 by ring,
      show (1 / (Real.sqrt 2 * n) - Real.sin θ) * (1 / (Real.sqrt 2 * n) - Real.sin θ) =
        (1 / (Real.sqrt 2 * n) - Real.sin θ) ^ 2 by ring]
  nlinarith only [hsq, norm_nonneg (⟨1 - Real.cos θ, 1 / (Real.sqrt 2 * n) - Real.sin θ⟩ : ℂ),
    show 0 ≤ 1 / n ^ 2 by positivity]

/-- Uniform `O(1/n^2)` drift bound on `wSeq a (k+1) - wSeq a k` with sharp constant `21/100 < 1/4`. -/
lemma wSeq_step_bound {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 19 ≤ k)
    (hY : |Y a k| ≤ idx k / 2) (hu : |u a k| ≤ idx k / 4) :
    ‖wSeq a (k + 1) - wSeq a k‖ ≤
      (6 * ‖z a k‖ ^ 2 + 10 * ‖z a k‖ + 21 / 100) / (idx k) ^ 2 := by
  set n := idx k
  have hn : 20 ≤ n := by
    have : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    change 20 ≤ (k : ℝ) + 1; linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  set uv := u a k
  set Yv := Y a k
  set W := WSeq a k
  have hW_eq : W = 4 * n - 1 + 2 * Yv := rfl
  have hW_lb : 2 * n ≤ W := by
    have := (abs_le.mp hY).1; linarith
  have hW_pos : 0 < W := by linarith
  have h4n1_lb : (79 / 20 : ℝ) * n ≤ 4 * n - 1 := by linarith
  have h4n1_pos : 0 < 4 * n - 1 := by linarith
  have hu_le : |uv| ≤ ‖z a k‖ := abs_u_le_norm_z a k
  have hY_le : |Yv| ≤ (3 / 2 : ℝ) * ‖z a k‖ := abs_Y_le_three_halves_norm_z a k
  -- Exact rational formula for Eu = u_{k+1} - u_k + Y_k / (2 n)
  set Eu := u a (k + 1) - uv + Yv / (2 * n)
  have hEu_eq : Eu =
      -3 * n / ((n + 1) * (4 * n - 1) ^ 2) +
      3 * n * (4 * Yv * (4 * n - 1 + Yv)) / ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2) +
      (4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
        n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv) +
        n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)) /
        (2 * n * (n + 1) * W ^ 2) := by
    have hrel := u_succ_rel ha k
    have hidx1 : idx (k + 1) = n + 1 := idx_succ k
    rw [hidx1] at hrel
    change ((n + 1) / n) * u a (k + 1) = uv + (2 * (W + 1) * (2 * uv - Yv) - 3) / W ^ 2 at hrel
    have hu1 : u a (k + 1) = (n / (n + 1)) * (uv + (2 * (W + 1) * (2 * uv - Yv) - 3) / W ^ 2) := by
      have := congrArg ((n / (n + 1)) * ·) hrel
      field_simp [ne_of_gt hn0, ne_of_gt hn1] at this ⊢
      linarith
    change u a (k + 1) - uv + Yv / (2 * n) = _
    rw [hu1]
    set A := 4 * n - 1
    have hA_pos : 0 < A := h4n1_pos
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hW_ne : W ≠ 0 := ne_of_gt hW_pos
    have hn_ne : n ≠ 0 := ne_of_gt hn0
    have hn1_ne : n + 1 ≠ 0 := ne_of_gt hn1
    field_simp [hn_ne, hn1_ne, hW_ne, hA_ne]
    rw [hW_eq]
    simp only [A]
    ring
  -- Bound the three terms of Eu
  have hT1 : |-3 * n / ((n + 1) * (4 * n - 1) ^ 2)| ≤ (1 / 5 : ℝ) / n ^ 2 := by
    have hnum_abs : |-3 * n| = 3 * n := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hn0]
    rw [abs_div, hnum_abs, abs_of_pos (by positivity : 0 < (n + 1) * (4 * n - 1) ^ 2),
        div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn0)]
    have hsq : 15 * n ^ 2 ≤ (4 * n - 1) ^ 2 := by nlinarith only [hn]
    nlinarith only [hn0, hsq, sq_pos_of_pos hn0]
  have hT2 : |3 * n * (4 * Yv * (4 * n - 1 + Yv)) / ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2)| ≤
      2 * ‖z a k‖ / n ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (n + 1) * (4 * n - 1) ^ 2 * W ^ 2),
        div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn0)]
    have h4y : |4 * n - 1 + Yv| ≤ 5 * n := by
      rw [abs_le]; have := abs_le.mp hY; constructor <;> linarith
    have hnum : |3 * n * (4 * Yv * (4 * n - 1 + Yv))| ≤ 60 * n ^ 2 * |Yv| := by
      have h1 : |3 * n * (4 * Yv * (4 * n - 1 + Yv))| = 12 * n * |Yv| * |4 * n - 1 + Yv| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hn0,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        ring
      rw [h1]
      have hpos : 0 ≤ 12 * n * |Yv| := by positivity
      have := mul_le_mul_of_nonneg_left h4y hpos
      linarith only [this]
    have hden : 60 * n ^ 2 * |Yv| * n ^ 2 ≤ 2 * ‖z a k‖ * ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2) := by
      have hsq1 : 9 * n ^ 2 ≤ (4 * n - 1) ^ 2 := by nlinarith only [hn]
      have hsq2 : 4 * n ^ 2 ≤ W ^ 2 := by nlinarith only [hn0, hW_lb]
      have hden_lb : 36 * n ^ 5 ≤ (n + 1) * (4 * n - 1) ^ 2 * W ^ 2 := by
        have h1 : 36 * n ^ 4 ≤ (4 * n - 1) ^ 2 * W ^ 2 := by nlinarith only [hsq1, hsq2, sq_pos_of_pos hn0]
        nlinarith only [h1, hn0, pow_pos hn0 4]
      have h90 : 60 * n ^ 4 * |Yv| ≤ 90 * n ^ 4 * ‖z a k‖ := by
        have := mul_le_mul_of_nonneg_left hY_le (show 0 ≤ 60 * n ^ 4 by positivity)
        linarith only [this]
      have h72 : 90 * n ^ 4 * ‖z a k‖ ≤ 72 * n ^ 5 * ‖z a k‖ := by
        have h1 : 90 * n ^ 4 ≤ 72 * n ^ 5 := by nlinarith only [hn, pow_pos hn0 4]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have h3 : 72 * n ^ 5 * ‖z a k‖ ≤ 2 * ‖z a k‖ * ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2) := by
        have := mul_le_mul_of_nonneg_left hden_lb (show 0 ≤ 2 * ‖z a k‖ by positivity)
        linarith only [this]
      linarith only [h90, h72, h3]
    have hnum' := mul_le_mul_of_nonneg_right hnum (sq_nonneg n)
    linarith only [hnum', hden]
  have hT3 : |(4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
        n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv) +
        n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)) /
        (2 * n * (n + 1) * W ^ 2)| ≤
      (5 * ‖z a k‖ ^ 2 + 5 * ‖z a k‖) / n ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * n * (n + 1) * W ^ 2),
        div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn0)]
    set R := ‖z a k‖
    have hR0 : 0 ≤ R := norm_nonneg _
    have hY2 : Yv ^ 2 ≤ (9 / 4 : ℝ) * R ^ 2 := by
      rw [← sq_abs Yv]; nlinarith only [hY_le, abs_nonneg Yv, hR0]
    have hYu : |Yv * uv| ≤ (3 / 2 : ℝ) * R ^ 2 := by
      rw [abs_mul]; nlinarith only [hY_le, hu_le, abs_nonneg Yv, abs_nonneg uv, hR0]
    have hY3 : |Yv ^ 3| ≤ (n / 2) * Yv ^ 2 := by
      rw [show Yv ^ 3 = Yv * Yv ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg Yv)]
      exact mul_le_mul_of_nonneg_right hY (sq_nonneg Yv)
    have hY2u : |Yv ^ 2 * uv| ≤ (n / 2) * |Yv * uv| := by
      rw [show Yv ^ 2 * uv = Yv * (Yv * uv) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hY (abs_nonneg _)
    have hp1 : |4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv| ≤ 2 * n * Yv ^ 2 + 4 * Yv ^ 2 + |Yv| := by
      have ha1 : |4 * Yv ^ 3| ≤ 2 * n * Yv ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hY3]
      have ha2 : |4 * Yv ^ 2| = 4 * Yv ^ 2 := abs_of_nonneg (by positivity)
      calc _ ≤ |4 * Yv ^ 3 - 4 * Yv ^ 2| + |Yv| := abs_add_le _ _
        _ ≤ |4 * Yv ^ 3| + |4 * Yv ^ 2| + |Yv| := by linarith only [abs_sub (4 * Yv ^ 3) (4 * Yv ^ 2)]
        _ ≤ _ := by linarith only [ha1, ha2]
    have hp2 : |8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv| ≤
        8 * Yv ^ 2 + 16 * |Yv * uv| + 8 * |Yv| + 16 * |uv| := by
      have ha1 : |8 * Yv ^ 2| = 8 * Yv ^ 2 := abs_of_nonneg (by positivity)
      have ha2 : |16 * Yv * uv| = 16 * |Yv * uv| := by
        rw [show 16 * Yv * uv = 16 * (Yv * uv) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have ha3 : |8 * Yv| = 8 * |Yv| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have ha4 : |16 * uv| = 16 * |uv| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      calc _ ≤ |8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv| + |16 * uv| := abs_add_le _ _
        _ ≤ |8 * Yv ^ 2 - 16 * Yv * uv| + |8 * Yv| + |16 * uv| := by
            linarith only [abs_add_le (8 * Yv ^ 2 - 16 * Yv * uv) (8 * Yv)]
        _ ≤ |8 * Yv ^ 2| + |16 * Yv * uv| + |8 * Yv| + |16 * uv| := by
            linarith only [abs_sub (8 * Yv ^ 2) (16 * Yv * uv)]
        _ = 8 * Yv ^ 2 + 16 * |Yv * uv| + 8 * |Yv| + 16 * |uv| := by
            linarith only [ha1, ha2, ha3, ha4]
    have hp3 : |4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv| ≤
        2 * n * Yv ^ 2 + 4 * n * |Yv * uv| + 12 * Yv ^ 2 + 8 * |Yv * uv| + 7 * |Yv| + 2 * |uv| := by
      have ha1 : |4 * Yv ^ 3| ≤ 2 * n * Yv ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hY3]
      have ha2 : |8 * Yv ^ 2 * uv| ≤ 4 * n * |Yv * uv| := by
        rw [show 8 * Yv ^ 2 * uv = 8 * (Yv ^ 2 * uv) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hY2u]
      have ha3 : |12 * Yv ^ 2| = 12 * Yv ^ 2 := abs_of_nonneg (by positivity)
      have ha4 : |8 * Yv * uv| = 8 * |Yv * uv| := by
        rw [show 8 * Yv * uv = 8 * (Yv * uv) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have ha5 : |7 * Yv| = 7 * |Yv| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
      have ha6 : |2 * uv| = 2 * |uv| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc _ ≤ |4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv| + |2 * uv| := abs_sub _ _
        _ ≤ |4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv| + |7 * Yv| + |2 * uv| := by
            linarith only [abs_sub (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv) (7 * Yv)]
        _ ≤ |4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2| + |8 * Yv * uv| + |7 * Yv| + |2 * uv| := by
            linarith only [abs_add_le (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2) (8 * Yv * uv)]
        _ ≤ |4 * Yv ^ 3 - 8 * Yv ^ 2 * uv| + |12 * Yv ^ 2| + |8 * Yv * uv| + |7 * Yv| + |2 * uv| := by
            linarith only [abs_add_le (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv) (12 * Yv ^ 2)]
        _ ≤ |4 * Yv ^ 3| + |8 * Yv ^ 2 * uv| + |12 * Yv ^ 2| + |8 * Yv * uv| + |7 * Yv| + |2 * uv| := by
            linarith only [abs_sub (4 * Yv ^ 3) (8 * Yv ^ 2 * uv)]
        _ ≤ _ := by linarith only [ha1, ha2, ha3, ha4, ha5, ha6]
    have htot_num : |4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
          n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv) +
          n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)| ≤
        n ^ 2 * (60 * R ^ 2 + 40 * R) := by
      have htri : |4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
            n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv) +
            n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)| ≤
          |4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv| +
          n ^ 2 * |8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv| +
          n * |4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv| := by
        calc _ ≤ |4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
                n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv)| +
                |n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)| := abs_add_le _ _
          _ ≤ |4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv| +
                |n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv)| +
                |n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)| := by
              linarith only [abs_add_le (4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv)
                (n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv))]
          _ = _ := by
              rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hn0), abs_of_pos hn0]
      have hc1 : 2 * n * Yv ^ 2 + 4 * Yv ^ 2 + |Yv| ≤ n ^ 2 * (2 * R ^ 2 + R) := by
        have h1 : (2 * n + 4) * Yv ^ 2 ≤ 2 * n ^ 2 * R ^ 2 := by
          have : (2 * n + 4) * (9 / 4 : ℝ) ≤ 2 * n ^ 2 := by nlinarith only [hn]
          nlinarith only [this, hY2, sq_nonneg R, hn0]
        have h2 : |Yv| ≤ n ^ 2 * R := by
          have h32 : (3 / 2 : ℝ) ≤ n ^ 2 := by nlinarith only [hn]
          nlinarith only [hY_le, h32, hR0]
        linarith only [h1, h2]
      have hc2 : 8 * Yv ^ 2 + 16 * |Yv * uv| + 8 * |Yv| + 16 * |uv| ≤ 42 * R ^ 2 + 28 * R := by
        linarith only [hY2, hYu, hY_le, hu_le]
      have hc3 : n * (2 * n * Yv ^ 2 + 4 * n * |Yv * uv| + 12 * Yv ^ 2 + 8 * |Yv * uv| + 7 * |Yv| + 2 * |uv|) ≤
          n ^ 2 * (16 * R ^ 2 + 11 * R) := by
        have h3a : 2 * Yv ^ 2 + 4 * |Yv * uv| ≤ 11 * R ^ 2 := by linarith only [hY2, hYu, sq_nonneg R]
        have h3b : 12 * Yv ^ 2 + 8 * |Yv * uv| + 7 * |Yv| + 2 * |uv| ≤ 40 * R ^ 2 + 13 * R := by
          linarith only [hY2, hYu, hY_le, hu_le, sq_nonneg R, hR0]
        have h3c : 12 * Yv ^ 2 + 8 * |Yv * uv| + 7 * |Yv| + 2 * |uv| ≤ n * (5 * R ^ 2 + 11 * R) := by
          nlinarith only [h3b, hn, sq_nonneg R, hR0]
        have h3d : 2 * n * Yv ^ 2 + 4 * n * |Yv * uv| + (12 * Yv ^ 2 + 8 * |Yv * uv| + 7 * |Yv| + 2 * |uv|) ≤
            n * (16 * R ^ 2 + 11 * R) := by nlinarith only [h3a, h3c, hn0]
        have := mul_le_mul_of_nonneg_left h3d (le_of_lt hn0)
        linarith only [this]
      have hp2' := mul_le_mul_of_nonneg_left (le_trans hp2 hc2) (sq_nonneg n)
      have hp3' := mul_le_mul_of_nonneg_left hp3 (le_of_lt hn0)
      linarith only [htri, hp1, hc1, hp2', hp3', hc3]
    have hW_tight : (59 / 20 : ℝ) * n ≤ W := by
      have := (abs_le.mp hY).1; linarith only [this, hn, hW_eq]
    have hden_lb : 16 * n ^ 4 ≤ 2 * n * (n + 1) * W ^ 2 := by
      have hW2 : 8 * n ^ 2 ≤ W ^ 2 := by nlinarith only [hW_tight, hn0]
      nlinarith only [hW2, hn0, sq_pos_of_pos hn0]
    have hnum' := mul_le_mul_of_nonneg_right htot_num (sq_nonneg n)
    have hrhs_ge : n ^ 2 * (60 * R ^ 2 + 40 * R) * n ^ 2 ≤ (5 * R ^ 2 + 5 * R) * (2 * n * (n + 1) * W ^ 2) := by
      have h1 : (5 * R ^ 2 + 5 * R) * (16 * n ^ 4) ≤ (5 * R ^ 2 + 5 * R) * (2 * n * (n + 1) * W ^ 2) :=
        mul_le_mul_of_nonneg_left hden_lb (by positivity)
      have h2 : n ^ 2 * (60 * R ^ 2 + 40 * R) * n ^ 2 ≤ (5 * R ^ 2 + 5 * R) * (16 * n ^ 4) := by
        have : (5 * R ^ 2 + 5 * R) * (16 * n ^ 4) - n ^ 2 * (60 * R ^ 2 + 40 * R) * n ^ 2 =
            n ^ 4 * (20 * R ^ 2 + 40 * R) := by ring
        have hpos : 0 ≤ n ^ 4 * (20 * R ^ 2 + 40 * R) := by positivity
        linarith only [this, hpos]
      linarith only [h1, h2]
    linarith only [hnum', hrhs_ge]
  have hEu_bound : |Eu| ≤ (5 * ‖z a k‖ ^ 2 + 7 * ‖z a k‖ + 1 / 5) / n ^ 2 := by
    rw [hEu_eq]
    calc _ ≤ |-3 * n / ((n + 1) * (4 * n - 1) ^ 2) +
              3 * n * (4 * Yv * (4 * n - 1 + Yv)) / ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2)| +
            |(4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
              n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv) +
              n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)) /
              (2 * n * (n + 1) * W ^ 2)| := abs_add_le _ _
      _ ≤ |-3 * n / ((n + 1) * (4 * n - 1) ^ 2)| +
            |3 * n * (4 * Yv * (4 * n - 1 + Yv)) / ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2)| +
            |(4 * Yv ^ 3 - 4 * Yv ^ 2 + Yv +
              n ^ 2 * (8 * Yv ^ 2 - 16 * Yv * uv + 8 * Yv + 16 * uv) +
              n * (4 * Yv ^ 3 - 8 * Yv ^ 2 * uv + 12 * Yv ^ 2 + 8 * Yv * uv - 7 * Yv - 2 * uv)) /
              (2 * n * (n + 1) * W ^ 2)| := by
          linarith only [abs_add_le (-3 * n / ((n + 1) * (4 * n - 1) ^ 2))
            (3 * n * (4 * Yv * (4 * n - 1 + Yv)) / ((n + 1) * (4 * n - 1) ^ 2 * W ^ 2))]
      _ ≤ (1 / 5 : ℝ) / n ^ 2 + 2 * ‖z a k‖ / n ^ 2 + (5 * ‖z a k‖ ^ 2 + 5 * ‖z a k‖) / n ^ 2 := by
          linarith only [hT1, hT2, hT3]
      _ = (5 * ‖z a k‖ ^ 2 + 7 * ‖z a k‖ + 1 / 5) / n ^ 2 := by ring
  -- Bound the imaginary error Ev = (Y_{k+1} - Y_k - u_k / n) / sqrt(2) = (-Y/(2n) + Eu) / (sqrt(2) * n)
  set Ev := (Y a (k + 1) - Yv - uv / n) / Real.sqrt 2
  have hEv_eq : Ev = (-Yv / (2 * n) + Eu) / (Real.sqrt 2 * n) := by
    have hYsub := Y_succ_sub ha k
    change Y a (k + 1) - Yv = u a (k + 1) / n at hYsub
    have hu_diff : u a (k + 1) - uv = -Yv / (2 * n) + Eu := by
      change u a (k + 1) - uv = -Yv / (2 * n) + (u a (k + 1) - uv + Yv / (2 * n)); ring
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    change (Y a (k + 1) - Yv - uv / n) / Real.sqrt 2 = _
    rw [hYsub, show u a (k + 1) / n - uv / n = (u a (k + 1) - uv) / n by ring, hu_diff]
    field_simp [hsq2_ne, ne_of_gt hn0]
  have hEv_bound : |Ev| ≤ (‖z a k‖ ^ 2 + 2 * ‖z a k‖ + 1 / 100) / n ^ 2 := by
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hden_ev : 0 < Real.sqrt 2 * n := mul_pos hsq2_pos hn0
    rw [hEv_eq, abs_div, abs_of_pos hden_ev]
    have hsq2_lo : (7 / 5 : ℝ) ≤ Real.sqrt 2 := sqrt2_bounds.1
    have h1 : |-Yv / (2 * n) + Eu| ≤ |Yv| / (2 * n) + |Eu| := by
      have hneg : |-Yv / (2 * n)| = |Yv| / (2 * n) := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * n)]
      linarith only [hneg, abs_add_le (-Yv / (2 * n)) Eu]
    have h2 : |Yv| / (2 * n) / (Real.sqrt 2 * n) ≤ ‖z a k‖ / n ^ 2 := by
      rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) hden_ev) (sq_pos_of_pos hn0)]
      have ha' : |Yv| * n ^ 2 ≤ (3 / 2 : ℝ) * ‖z a k‖ * n ^ 2 :=
        mul_le_mul_of_nonneg_right hY_le (sq_nonneg n)
      have hb' : (3 / 2 : ℝ) * ‖z a k‖ * n ^ 2 ≤ ‖z a k‖ * (2 * n * (Real.sqrt 2 * n)) := by
        have hcoeff : (3 / 2 : ℝ) ≤ 2 * Real.sqrt 2 := by linarith only [hsq2_lo]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (z a k))) (sq_nonneg n)
        linarith only [hmul]
      linarith only [ha', hb']
    have h3 : |Eu| / (Real.sqrt 2 * n) ≤ (‖z a k‖ ^ 2 + ‖z a k‖ + 1 / 100) / n ^ 2 := by
      have hdiv20 : |Eu| / (Real.sqrt 2 * n) ≤ |Eu| / 20 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        nlinarith only [hsq2_lo, hn]
      have hEu20 : |Eu| / 20 ≤ (‖z a k‖ ^ 2 + ‖z a k‖ + 1 / 100) / n ^ 2 := by
        have hstep : (5 * ‖z a k‖ ^ 2 + 7 * ‖z a k‖ + 1 / 5) / n ^ 2 / 20 =
            (‖z a k‖ ^ 2 / 4 + 7 / 20 * ‖z a k‖ + 1 / 100) / n ^ 2 := by ring
        have hle1 : |Eu| / 20 ≤ (5 * ‖z a k‖ ^ 2 + 7 * ‖z a k‖ + 1 / 5) / n ^ 2 / 20 :=
          div_le_div_of_nonneg_right hEu_bound (by norm_num)
        rw [hstep] at hle1
        have hle2 : (‖z a k‖ ^ 2 / 4 + 7 / 20 * ‖z a k‖ + 1 / 100) / n ^ 2 ≤
            (‖z a k‖ ^ 2 + ‖z a k‖ + 1 / 100) / n ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg n)
          nlinarith only [sq_nonneg ‖z a k‖, norm_nonneg (z a k)]
        linarith only [hle1, hle2]
      linarith only [hdiv20, hEu20]
    have hsplit : (|Yv| / (2 * n) + |Eu|) / (Real.sqrt 2 * n) =
        |Yv| / (2 * n) / (Real.sqrt 2 * n) + |Eu| / (Real.sqrt 2 * n) := add_div _ _ _
    have h4 : |-Yv / (2 * n) + Eu| / (Real.sqrt 2 * n) ≤
        (|Yv| / (2 * n) + |Eu|) / (Real.sqrt 2 * n) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hden_ev)
    have hsum : ‖z a k‖ / n ^ 2 + (‖z a k‖ ^ 2 + ‖z a k‖ + 1 / 100) / n ^ 2 =
        (‖z a k‖ ^ 2 + 2 * ‖z a k‖ + 1 / 100) / n ^ 2 := by ring
    linarith only [h4, hsplit, h2, h3, hsum]
  -- Combine linear algebraic approximation with phase_step_approx
  have hlin_diff : z a (k + 1) - ((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) * z a k =
      ⟨Eu, Ev⟩ := by
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [z, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.one_re,
        Complex.div_ofReal_re, Complex.I_re, zero_div, add_zero, Complex.add_im,
        Complex.one_im, Complex.div_ofReal_im, Complex.I_im, zero_add]
      change u a (k + 1) - (1 * uv - 1 / (Real.sqrt 2 * n) * (Yv / Real.sqrt 2)) =
        u a (k + 1) - uv + Yv / (2 * n)
      have hterm : 1 / (Real.sqrt 2 * n) * (Yv / Real.sqrt 2) = Yv / (2 * n) := by
        field_simp [hsq2_ne, ne_of_gt hn0]
        rw [Real.sq_sqrt (by norm_num)]
        ring
      linarith only [hterm]
    · simp only [z, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.one_re,
        Complex.div_ofReal_re, Complex.I_re, zero_div, add_zero, Complex.add_im,
        Complex.one_im, Complex.div_ofReal_im, Complex.I_im, zero_add]
      change Y a (k + 1) / Real.sqrt 2 - (1 * (Yv / Real.sqrt 2) + 1 / (Real.sqrt 2 * n) * uv) =
        (Y a (k + 1) - Yv - uv / n) / Real.sqrt 2
      field_simp [hsq2_ne, ne_of_gt hn0]
      ring
  have hnorm_lin : ‖z a (k + 1) - ((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) * z a k‖ ≤
      |Eu| + |Ev| := by
    rw [hlin_diff]
    have hsq : ‖(⟨Eu, Ev⟩ : ℂ)‖ ^ 2 ≤ (|Eu| + |Ev|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only
      nlinarith only [abs_nonneg Eu, abs_nonneg Ev, sq_abs Eu, sq_abs Ev]
    nlinarith only [hsq, norm_nonneg (⟨Eu, Ev⟩ : ℂ), abs_nonneg Eu, abs_nonneg Ev]
  rw [norm_wSeq_succ_sub]
  have htri : ‖z a (k + 1) -
      Complex.exp (Complex.I * ((Real.log (idx (k + 1) / idx k) / Real.sqrt 2 : ℝ) : ℂ)) * z a k‖ ≤
      ‖z a (k + 1) - ((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) * z a k‖ +
      ‖(((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((Real.log ((n + 1) / n) / Real.sqrt 2 : ℝ) : ℂ))) * z a k‖ := by
    have hsplit : z a (k + 1) -
        Complex.exp (Complex.I * ((Real.log (idx (k + 1) / idx k) / Real.sqrt 2 : ℝ) : ℂ)) * z a k =
        (z a (k + 1) - ((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) * z a k) +
        (((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((Real.log ((n + 1) / n) / Real.sqrt 2 : ℝ) : ℂ))) * z a k := by
      rw [idx_succ]; change _ = _; ring
    rw [hsplit]; exact norm_add_le _ _
  have hph : ‖(((1 : ℂ) + Complex.I / ((Real.sqrt 2 * n : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((Real.log ((n + 1) / n) / Real.sqrt 2 : ℝ) : ℂ))) * z a k‖ ≤
      ‖z a k‖ / n ^ 2 := by
    rw [norm_mul]
    have hp := phase_step_approx (by linarith only [hn] : 4 ≤ n)
    calc _ ≤ (1 / n ^ 2) * ‖z a k‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = ‖z a k‖ / n ^ 2 := by ring
  have htot : (5 * ‖z a k‖ ^ 2 + 7 * ‖z a k‖ + 1 / 5) / n ^ 2 +
      (‖z a k‖ ^ 2 + 2 * ‖z a k‖ + 1 / 100) / n ^ 2 + ‖z a k‖ / n ^ 2 =
      (6 * ‖z a k‖ ^ 2 + 10 * ‖z a k‖ + 21 / 100) / n ^ 2 := by ring
  linarith only [htri, hnorm_lin, hEu_bound, hEv_bound, hph, htot]

lemma w_drift {a K : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → ‖wSeq a (j + 1) - wSeq a j‖ ≤ K / idx j ^ 2) (hK : 0 ≤ K) :
    dist (wSeq a m) (wSeq a n) ≤ K / m := by
  refine (dist_le_Ico_sum_of_dist_le hmn (d := fun j => K * (1 / idx j ^ 2)) fun hj hj' => ?_).trans ?_
  · rw [dist_comm, dist_eq_norm, mul_one_div]; exact h _ hj hj'
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_inv_idx_sq_Ico_le hm) hK).trans_eq (mul_one_div _ _)

/-- Scale-invariant bootstrap gives boundedness of `z a k` and Cauchy convergence of `wSeq a`. -/
lemma exists_limit_wSeq {a : ℝ} (ha : 0 < a) :
    ∃ zInf : ℂ, Tendsto (wSeq a) atTop (𝓝 zInf) := by
  have hp_lim := tendsto_pSeq_three ha
  have hq_lim := tendsto_qSeq_two ha
  rcases (Metric.tendsto_atTop.mp hp_lim) (1 / 1000 : ℝ) (by norm_num) with ⟨Np, hNp⟩
  rcases (Metric.tendsto_atTop.mp hq_lim) (1 / 1000 : ℝ) (by norm_num) with ⟨Nq, hNq⟩
  let N₀ : ℕ := max 1000 (max Np Nq)
  have hN₀_ge : 1000 ≤ N₀ := le_max_left _ _
  have hsmall : ∀ k, N₀ ≤ k →
      |Y a k| ≤ idx k / 2 ∧ |u a k| ≤ idx k / 4 ∧ ‖z a k‖ ≤ idx k / 200 := by
    intro k hk
    have hp := hNp k (by omega); rw [Real.dist_eq] at hp
    have hq := hNq k (by omega); rw [Real.dist_eq] at hq
    have hn : 1000 ≤ idx k := by
      have : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1000 ≤ k)
      unfold idx; linarith
    have hY : |Y a k| ≤ idx k / 1000 + 1 / 2 := by
      rw [Y_eq_qSeq]
      calc |idx k * (qSeq a k - 2) + 1 / 2| ≤ |idx k * (qSeq a k - 2)| + |1 / 2| := abs_add_le _ _
        _ = idx k * |qSeq a k - 2| + 1 / 2 := by
            rw [abs_mul, abs_of_pos (idx_pos k), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ idx k / 1000 + 1 / 2 := by nlinarith
    have hD : |D a k| ≤ idx k / 1000 + 3 / 2 := by
      rw [D_eq_pSeq]
      calc |idx k * (pSeq a k - 3) + 3 / 2| ≤ |idx k * (pSeq a k - 3)| + |3 / 2| := abs_add_le _ _
        _ = idx k * |pSeq a k - 3| + 3 / 2 := by
            rw [abs_mul, abs_of_pos (idx_pos k), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        _ ≤ idx k / 1000 + 3 / 2 := by nlinarith
    have hu : |u a k| ≤ idx k / 500 + 2 := by
      unfold u; linarith [abs_sub (D a k) (Y a k)]
    have hz : ‖z a k‖ ≤ idx k / 200 := by
      have hsq : ‖z a k‖ ^ 2 ≤ (idx k / 200) ^ 2 := by
        rw [norm_z_sq]
        have hu2 : (u a k) ^ 2 ≤ (idx k / 500 + 2) ^ 2 := by
          rw [← sq_abs (u a k)]; exact sq_le_sq' (by linarith [abs_nonneg (u a k)]) hu
        have hY2 : (Y a k) ^ 2 ≤ (idx k / 1000 + 1 / 2) ^ 2 := by
          rw [← sq_abs (Y a k)]; exact sq_le_sq' (by linarith [abs_nonneg (Y a k)]) hY
        nlinarith
      nlinarith [norm_nonneg (z a k), idx_pos k]
    exact ⟨by linarith, by linarith, hz⟩
  let R : ℝ := max 1 ‖z a N₀‖
  have hN0_le : ‖z a N₀‖ ≤ R := le_max_right _ _
  have hN₀_real : (1000 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge
  have hRN : R ≤ N₀ / 100 :=
    max_le (by linarith) (by have := (hsmall N₀ le_rfl).2.2; unfold idx at this; linarith)
  let K : ℝ := 24 * R ^ 2 + 20 * R + 1
  have hstep_K : ∀ k, N₀ ≤ k → ‖z a k‖ ≤ 2 * R → ‖wSeq a (k + 1) - wSeq a k‖ ≤ K / (idx k) ^ 2 := by
    intro k hk hzk
    obtain ⟨hYk, huk, _⟩ := hsmall k hk
    refine (wSeq_step_bound ha (by omega) hYk huk).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith [norm_nonneg (z a k), le_max_left 1 ‖z a N₀‖]
  have hbdd : ∀ k, N₀ ≤ k → ‖z a k‖ ≤ 2 * R := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have h1 := w_drift (by omega) hk (fun j hj hjk => hstep_K j hj (ih j hjk hj)) (by positivity)
      have h2 := norm_sub_norm_le (wSeq a k) (wSeq a N₀)
      have h3 : K / N₀ ≤ R := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [le_max_left 1 ‖z a N₀‖]
      rw [dist_comm, dist_eq_norm] at h1
      rw [norm_wSeq, norm_wSeq] at h2
      linarith
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε =>
    ⟨max N₀ (⌈K / ε⌉₊ + 1), fun n hn => ?_⟩)
  have hM := le_max_left N₀ (⌈K / ε⌉₊ + 1)
  have hc := Nat.le_ceil (K / ε)
  have hM' : (⌈K / ε⌉₊ : ℝ) + 1 ≤ (max N₀ (⌈K / ε⌉₊ + 1) : ℕ) := by exact_mod_cast le_max_right N₀ _
  rw [dist_comm]
  refine (w_drift (by omega) hn (fun j hj _ => hstep_K j (by omega) (hbdd j (by omega)))
    (by positivity)).trans_lt ?_
  rw [div_le_iff₀ hε] at hc
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Connect `wSeq a k → zInf` to the target limit for `correction a k`. -/
lemma tendsto_correction_of_wSeq {a : ℝ} (ha : 0 < a) {zInf : ℂ}
    (hw : Tendsto (wSeq a) atTop (𝓝 zInf)) :
    let w : ℂ := -((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)) * zInf
    Tendsto (fun k => correction a k - (Real.sqrt 3 / 4 + (w * phase k).re)) atTop (𝓝 0) ∧
      (zInf ≠ 0 → w ≠ 0) := by
  intro w
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_ne : (-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ))) ≠ 0 := by
    intro h
    have h1 : (⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ) = 0 := neg_eq_zero.mp h
    have h2 : (⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) = 0 := by
      have hden : ((2 * Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by positivity : 0 < 2 * Real.sqrt 3)
      exact (div_eq_zero_iff.mp h1).resolve_right hden
    have hre := congrArg Complex.re h2
    simp at hre
  have hne : zInf ≠ 0 → w ≠ 0 := fun hz => mul_ne_zero hc_ne hz
  -- First show D a k = Re((1 - i sqrt 2) * z a k)
  have hD_re : ∀ k, D a k = ((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) * z a k).re := by
    intro k
    rw [D_eq_u_add_Y]
    simp only [Complex.mul_re, z]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
    field_simp [hsq2_ne]; ring
  -- Show (w * phase k).re + D a k / (2 * sqrt 3) → 0
  have hD_part : Tendsto (fun k => -D a k / (2 * Real.sqrt 3) - (w * phase k).re) atTop (𝓝 0) := by
    have hrewrite : ∀ k, -D a k / (2 * Real.sqrt 3) - (w * phase k).re =
        (((-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ))) *
          (wSeq a k - zInf)) * phase k).re := by
      intro k
      have h1 : -D a k / (2 * Real.sqrt 3) =
          ((-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ))) * z a k).re := by
        rw [hD_re k]
        simp only [neg_mul, Complex.neg_re, div_mul_eq_mul_div, Complex.div_ofReal_re]
        ring
      rw [h1, z_eq_wSeq_mul_phase]
      have h2 : (-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)) * (wSeq a k * phase k)).re -
          (w * phase k).re =
          ((-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)) * (wSeq a k * phase k)) -
            w * phase k).re := (Complex.sub_re _ _).symm
      rw [h2]
      congr 1
      simp only [w]; ring
    simp_rw [hrewrite]
    have hnorm0 : Tendsto (fun k =>
        ‖(((-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ))) *
          (wSeq a k - zInf)) * phase k)‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k => wSeq a k - zInf) atTop (𝓝 0) := by
        simpa using hw.sub (tendsto_const_nhds (x := zInf))
      have hsub_n : Tendsto (fun k => ‖wSeq a k - zInf‖) atTop (𝓝 0) := by
        simpa using hsub.norm
      have hmul := hsub_n.const_mul ‖-((⟨(1 : ℝ), -Real.sqrt 2⟩ : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ))‖
      simp only [mul_zero] at hmul
      refine hmul.congr fun k => ?_
      rw [norm_mul, norm_mul, norm_phase, mul_one]
    refine squeeze_zero_norm (fun k => ?_) hnorm0
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  -- Next show xSeq a k / sqrt(idx k) → sqrt 3
  have hratio : Tendsto (fun k => xSeq a k / Real.sqrt (idx k)) atTop (𝓝 (Real.sqrt 3)) := by
    have hp := tendsto_pSeq_three ha
    have hsq := (Real.continuous_sqrt.tendsto 3).comp hp
    refine hsq.congr fun k => ?_
    change Real.sqrt (pSeq a k) = xSeq a k / Real.sqrt (idx k)
    unfold pSeq
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_of_lt (xSeq_pos ha k))]
  -- Show correction a k = (3/2 - D a k) / (sqrt 3 + x_k / sqrt(idx k))
  have hcorr_eq : ∀ k, correction a k = (3 / 2 - D a k) / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) := by
    intro k
    have hn0 : 0 < idx k := idx_pos k
    have hsqn_pos : 0 < Real.sqrt (idx k) := Real.sqrt_pos.mpr hn0
    have hden_pos : 0 < Real.sqrt 3 + xSeq a k / Real.sqrt (idx k) := by
      have := xSeq_pos ha k; positivity
    rw [eq_div_iff (ne_of_gt hden_pos)]
    unfold correction D xSeq idx
    have hsqn2 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hsq32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul_eq : (((k : ℝ) + 1) * Real.sqrt 3 - (state a k).1 * Real.sqrt ((k : ℝ) + 1)) *
        (Real.sqrt 3 + (state a k).1 / Real.sqrt ((k : ℝ) + 1)) =
        ((k : ℝ) + 1) * Real.sqrt 3 ^ 2 - (state a k).1 ^ 2 := by
      have hne_s : Real.sqrt ((k : ℝ) + 1) ≠ 0 := ne_of_gt hsqn_pos
      field_simp [hne_s]
      have hlin : (((k : ℝ) + 1) * Real.sqrt 3 - (state a k).1 * Real.sqrt ((k : ℝ) + 1)) *
            (Real.sqrt 3 * Real.sqrt ((k : ℝ) + 1) + (state a k).1) -
          Real.sqrt ((k : ℝ) + 1) * (((k : ℝ) + 1) * Real.sqrt 3 ^ 2 - (state a k).1 ^ 2) =
          (state a k).1 * Real.sqrt 3 * (((k : ℝ) + 1) - Real.sqrt ((k : ℝ) + 1) ^ 2) := by ring
      rw [hsqn2, sub_self, mul_zero] at hlin
      linarith only [hlin]
    rw [hmul_eq, hsq32]
    ring
  -- Show D a k is bounded (from hw)
  have hD_bdd : Tendsto (fun k =>
      (3 / 2 - D a k) / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) -
        (3 / 2 - D a k) / (2 * Real.sqrt 3)) atTop (𝓝 0) := by
    have hinv_diff : Tendsto (fun k =>
        1 / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) - 1 / (2 * Real.sqrt 3)) atTop (𝓝 0) := by
      have hden : Tendsto (fun k => Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) atTop (𝓝 (2 * Real.sqrt 3)) := by
        simpa [two_mul] using tendsto_const_nhds.add hratio
      have hinv := hden.inv₀ (ne_of_gt (by positivity : 0 < 2 * Real.sqrt 3))
      simpa [one_div] using hinv.sub (tendsto_const_nhds (x := (2 * Real.sqrt 3)⁻¹))
    -- 3/2 - D a k is bounded since wSeq a k → zInf
    have hwn := hw.norm
    rcases (Metric.tendsto_atTop.mp hwn) 1 one_pos with ⟨N₁, hN₁⟩
    have hbdd_D : ∀ k, N₁ ≤ k → |3 / 2 - D a k| ≤ 3 / 2 + 3 * (‖zInf‖ + 1) := by
      intro k hk
      have h1 := hN₁ k hk
      rw [Real.dist_eq, norm_wSeq] at h1
      have hzk : ‖z a k‖ ≤ ‖zInf‖ + 1 := by linarith [(abs_lt.mp h1).2]
      have hDk : |D a k| ≤ 3 * (‖zInf‖ + 1) := by
        rw [D_eq_u_add_Y]
        have hu := abs_u_le_norm_z a k
        have hY := abs_Y_le_three_halves_norm_z a k
        calc |u a k + Y a k| ≤ |u a k| + |Y a k| := abs_add_le _ _
          _ ≤ 3 * ‖z a k‖ := by linarith [norm_nonneg (z a k)]
          _ ≤ 3 * (‖zInf‖ + 1) := by linarith
      linarith [abs_sub (3 / 2 : ℝ) (D a k), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    let B : ℝ := 3 / 2 + 3 * (‖zInf‖ + 1)
    have hB_pos : 0 < B := by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hinv_diff) (ε / B) (by positivity) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hfact : (3 / 2 - D a k) / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) -
        (3 / 2 - D a k) / (2 * Real.sqrt 3) =
        (3 / 2 - D a k) * (1 / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) - 1 / (2 * Real.sqrt 3)) := by
      ring
    rw [hfact, abs_mul]
    have hd1 := hbdd_D k (le_trans (le_max_left _ _) hk)
    have hd2 := hN₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero] at hd2
    calc |3 / 2 - D a k| * |1 / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) - 1 / (2 * Real.sqrt 3)|
        ≤ B * |1 / (Real.sqrt 3 + xSeq a k / Real.sqrt (idx k)) - 1 / (2 * Real.sqrt 3)| :=
          mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hd2 hB_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hB_pos)
  refine ⟨?_, hne⟩
  have hsum := hD_bdd.add hD_part
  simp only [add_zero] at hsum
  refine hsum.congr fun k => ?_
  rw [hcorr_eq k]
  have hconst : (3 / 2 : ℝ) / (2 * Real.sqrt 3) = Real.sqrt 3 / 4 := by
    have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3_pos
    field_simp [hsq3_ne]
    have : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hsplit : (3 / 2 - D a k) / (2 * Real.sqrt 3) =
      (3 / 2 : ℝ) / (2 * Real.sqrt 3) + (-D a k / (2 * Real.sqrt 3)) := by ring
  rw [hsplit, hconst]
  ring

-- ============================================================================
-- Section 4: Universal backward refutation of zInf = 0 (zero case-split on a > 0)
-- ============================================================================

/-- Exact SOS lower bound at `k = 1` (`n = 2`): `‖z a 1‖^2 > 1/36` for all `a > 0`. -/
lemma norm_z_one_sq_gt {a : ℝ} (ha : 0 < a) : (1 / 36 : ℝ) < ‖z a 1‖ ^ 2 := by
  have hx1 : xSeq a 1 = a + 1 / a := by simp [xSeq_succ, xSeq_zero, SSeq_zero, idx]
  have hS1 : SSeq a 1 = 2 * a + 1 / a := by rw [SSeq_succ, SSeq_zero, hx1]; ring
  have hidx1 : idx 1 = 2 := by unfold idx; norm_num
  have hu1 : u a 1 = 1 / (2 * a ^ 2) - 1 / 2 := by
    unfold u D Y
    change (xSeq a 1) ^ 2 - 3 * idx 1 + 3 / 2 - (xSeq a 1 * SSeq a 1 / idx 1 - 2 * idx 1 + 1 / 2) = _
    rw [hx1, hS1, hidx1]
    field_simp [ne_of_gt ha]; ring
  have hY1 : Y a 1 = a ^ 2 + 1 / (2 * a ^ 2) - 2 := by
    unfold Y
    change xSeq a 1 * SSeq a 1 / idx 1 - 2 * idx 1 + 1 / 2 = _
    rw [hx1, hS1, hidx1]
    field_simp [ne_of_gt ha]; ring
  rw [norm_z_sq, hu1, hY1]
  set t := a ^ 2
  have ht : 0 < t := sq_pos_of_pos ha
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hdiff : (1 / (2 * t) - 1 / 2) ^ 2 + (t + 1 / (2 * t) - 2) ^ 2 / 2 - 1 / 36 =
      ((6 * t ^ 2 - 12 * t + 4) ^ 2 + (2 * t - 3) ^ 2 + 2) / (72 * t ^ 2) := by
    field_simp [ht_ne]; ring
  have hpos : 0 < ((6 * t ^ 2 - 12 * t + 4) ^ 2 + (2 * t - 3) ^ 2 + 2) / (72 * t ^ 2) := by
    positivity
  linarith

private lemma back_poly1 {m : ℝ} (hm0 : 0 ≤ m) :
    ((4 * (m + 2) + 3 / 2 - 2) ^ 2 / (4 * (m + 2) + 3 / 2) ^ 2) *
        (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) -
      (2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2) ^ 2 / ((m + 2) + 1) -
      1 / (2 * ((m + 2) + 1)) ≤ 0 := by
  have hd1 : (0 : ℝ) < (4 * (m + 2) + 3 / 2) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < (4 * (m + 2) + 1 / 2) ^ 2 := by positivity
  have hd3 : (0 : ℝ) < (m + 2) + 1 := by positivity
  have hden : (0 : ℝ) < 2 * ((m + 2) + 1) * (4 * (m + 2) + 3 / 2) ^ 4 * (4 * (m + 2) + 1 / 2) ^ 2 := by
    positivity
  have hident : (((4 * (m + 2) + 3 / 2 - 2) ^ 2 / (4 * (m + 2) + 3 / 2) ^ 2) *
        (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) -
      (2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2) ^ 2 / ((m + 2) + 1) -
      1 / (2 * ((m + 2) + 1))) *
      (2 * ((m + 2) + 1) * (4 * (m + 2) + 3 / 2) ^ 4 * (4 * (m + 2) + 1 / 2) ^ 2) =
      -((98304 * m ^ 5 + 1363968 * m ^ 4 + 7191552 * m ^ 3 +
         18316928 * m ^ 2 + 22753656 * m + 11094441) / 64) := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hd3]
    ring
  have hpos : (0 : ℝ) ≤ (98304 * m ^ 5 + 1363968 * m ^ 4 + 7191552 * m ^ 3 +
      18316928 * m ^ 2 + 22753656 * m + 11094441) / 64 := by positivity
  by_contra hgt
  push Not at hgt
  have hmul : 0 < (((4 * (m + 2) + 3 / 2 - 2) ^ 2 / (4 * (m + 2) + 3 / 2) ^ 2) *
        (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) -
      (2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2) ^ 2 / ((m + 2) + 1) -
      1 / (2 * ((m + 2) + 1))) *
      (2 * ((m + 2) + 1) * (4 * (m + 2) + 3 / 2) ^ 4 * (4 * (m + 2) + 1 / 2) ^ 2) :=
    mul_pos hgt hden
  rw [hident] at hmul
  linarith only [hmul, hpos]

private lemma back_poly2 {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ ((4 * (m + 2) + 1 / 2 - 2) ^ 2 / (4 * (m + 2) + 1 / 2) ^ 2) *
        (2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2) -
      (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 / ((m + 2) + 1) -
      1 / (2 * ((m + 2) + 1)) + 9 / (20 * (m + 2) * ((m + 2) + 1)) := by
  have hd1 : (0 : ℝ) < (4 * (m + 2) + 1 / 2) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < (4 * (m + 2) + 3 / 2) ^ 2 := by positivity
  have hd3 : (0 : ℝ) < (m + 2) := by positivity
  have hd4 : (0 : ℝ) < (m + 2) + 1 := by positivity
  have hden : (0 : ℝ) < 20 * (m + 2) * ((m + 2) + 1) * (4 * (m + 2) + 1 / 2) ^ 4 * (4 * (m + 2) + 3 / 2) ^ 2 := by
    positivity
  rw [← mul_nonneg_iff_left_nonneg_of_pos hden]
  have hident : (((4 * (m + 2) + 1 / 2 - 2) ^ 2 / (4 * (m + 2) + 1 / 2) ^ 2) *
        (2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2) -
      (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 / ((m + 2) + 1) -
      1 / (2 * ((m + 2) + 1)) + 9 / (20 * (m + 2) * ((m + 2) + 1))) *
      (20 * (m + 2) * ((m + 2) + 1) * (4 * (m + 2) + 1 / 2) ^ 4 * (4 * (m + 2) + 3 / 2) ^ 2) =
      (720896 * m ^ 6 + 7462912 * m ^ 5 + 31574016 * m ^ 4 +
        69824256 * m ^ 3 + 85274096 * m ^ 2 + 54953670 * m + 14896669) / 64 := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hd3, ne_of_gt hd4]
    ring
  rw [hident]; positivity

private lemma back_poly3 {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ (1 - 9 * (m + 2) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 -
      (((4 * (m + 2) + 3 / 2 - 2) ^ 2 / (4 * (m + 2) + 3 / 2) ^ 2 -
        2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2 / ((m + 2) + 1)) ^ 2 +
      1 / (2 * ((m + 2) + 1) ^ 2) + 13 / (20 * ((m + 2) + 1) ^ 2)) := by
  have hd1 : (0 : ℝ) < (4 * (m + 2) + 1 / 2) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < (4 * (m + 2) + 3 / 2) ^ 2 := by positivity
  have hd3 : (0 : ℝ) < (m + 2) + 1 := by positivity
  have hden : (0 : ℝ) < 20 * ((m + 2) + 1) ^ 2 * (4 * (m + 2) + 1 / 2) ^ 4 * (4 * (m + 2) + 3 / 2) ^ 4 := by
    positivity
  rw [← mul_nonneg_iff_left_nonneg_of_pos hden]
  have hident : ((1 - 9 * (m + 2) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 -
      (((4 * (m + 2) + 3 / 2 - 2) ^ 2 / (4 * (m + 2) + 3 / 2) ^ 2 -
        2 * (4 * (m + 2) + 3 / 2 - 1) / (4 * (m + 2) + 3 / 2) ^ 2 / ((m + 2) + 1)) ^ 2 +
      1 / (2 * ((m + 2) + 1) ^ 2) + 13 / (20 * ((m + 2) + 1) ^ 2))) *
      (20 * ((m + 2) + 1) ^ 2 * (4 * (m + 2) + 1 / 2) ^ 4 * (4 * (m + 2) + 3 / 2) ^ 4) =
      (293601280 * m ^ 9 + 5854461952 * m ^ 8 + 51397001216 * m ^ 7 +
        260491567104 * m ^ 6 + 839031971840 * m ^ 5 + 1778680668992 * m ^ 4 +
        2477276827360 * m ^ 3 + 2180408669056 * m ^ 2 + 1096572302208 * m +
        238794398297) / 256 := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hd3]
    ring
  rw [hident]; positivity

private lemma back_poly4 {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ (1 - 9 * (m + 2) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 -
      (2 * (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 * (m + 2) ^ 2 / ((m + 2) + 1) ^ 2 +
        (m + 2) ^ 2 / ((m + 2) + 1) ^ 2 + 13 / (20 * ((m + 2) + 1) ^ 2)) := by
  have hd1 : (0 : ℝ) < (4 * (m + 2) + 1 / 2) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < (m + 2) + 1 := by positivity
  have hden : (0 : ℝ) < 20 * ((m + 2) + 1) ^ 2 * (4 * (m + 2) + 1 / 2) ^ 4 := by positivity
  rw [← mul_nonneg_iff_left_nonneg_of_pos hden]
  have hident : ((1 - 9 * (m + 2) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 -
      (2 * (2 * (4 * (m + 2) + 1 / 2 - 1) / (4 * (m + 2) + 1 / 2) ^ 2) ^ 2 * (m + 2) ^ 2 / ((m + 2) + 1) ^ 2 +
        (m + 2) ^ 2 / ((m + 2) + 1) ^ 2 + 13 / (20 * ((m + 2) + 1) ^ 2))) *
      (20 * ((m + 2) + 1) ^ 2 * (4 * (m + 2) + 1 / 2) ^ 4) =
      (71680 * m ^ 5 + 604992 * m ^ 4 + 1924832 * m ^ 3 +
        2766912 * m ^ 2 + 1593832 * m + 132567) / 16 := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
    ring
  rw [hident]; positivity

/-- Uniform pure-rational backward contraction for ALL `k ≥ 1` (`n = k + 1 ≥ 2`). -/
lemma backward_contraction {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k)
    (hnext : idx (k + 1) * ‖z a (k + 1)‖ ≤ 1 / 3) :
    idx k * ‖z a k‖ ≤ 1 / 3 := by
  set n := idx k
  have hn : 2 ≤ n := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    change 2 ≤ (k : ℝ) + 1; linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hidx1 : idx (k + 1) = n + 1 := idx_succ k
  rw [hidx1] at hnext
  set U1 := (n + 1) * u a (k + 1)
  set V1 := (n + 1) * Y a (k + 1)
  set T1 := V1 / Real.sqrt 2
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hUT_sq : U1 ^ 2 + T1 ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    have heq : U1 ^ 2 + T1 ^ 2 = ((n + 1) * ‖z a (k + 1)‖) ^ 2 := by
      simp only [U1, T1, V1]
      rw [mul_pow, mul_pow, div_pow, norm_z_sq, hsq2_sq]; ring
    rw [heq]
    exact sq_le_sq' (by linarith [mul_nonneg (le_of_lt hn1) (norm_nonneg (z a (k + 1)))]) hnext
  have hU1_abs : |U1| ≤ 1 / 3 := by
    have : U1 ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by linarith [sq_nonneg T1]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact Real.sqrt_le_sqrt this
  have hT1_abs : |T1| ≤ 1 / 3 := by
    have : T1 ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by linarith [sq_nonneg U1]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact Real.sqrt_le_sqrt this
  have hV1_abs : |V1| ≤ 1 / 2 := by
    have hV : V1 = Real.sqrt 2 * T1 := by simp only [T1]; field_simp [hsq2_ne]
    rw [hV, abs_mul, abs_of_pos hsq2_pos]
    have := sqrt2_bounds.2
    nlinarith [abs_nonneg T1]
  -- Exact backward relation for Y_k and W_k
  have hY_eq : Y a k = (n * V1 - U1) / (n * (n + 1)) := by
    have hYsub := Y_succ_sub ha k
    change Y a (k + 1) - Y a k = u a (k + 1) / n at hYsub
    simp only [U1, V1]
    field_simp [ne_of_gt hn0, ne_of_gt hn1] at hYsub ⊢
    linarith
  have hY_abs : |Y a k| ≤ 1 / 4 := by
    rw [hY_eq, abs_div, abs_of_pos (by positivity : 0 < n * (n + 1)),
        div_le_iff₀ (by positivity : 0 < n * (n + 1))]
    have htri : |n * V1 - U1| ≤ n * |V1| + |U1| := by
      have : |n * V1| = n * |V1| := by rw [abs_mul, abs_of_pos hn0]
      linarith [abs_sub (n * V1) U1]
    nlinarith
  set W := WSeq a k
  set s := W + 2
  have hs_lo : 4 * n + 1 / 2 ≤ s := by
    have hY_lo := (abs_le.mp hY_abs).1
    change 4 * n + 1 / 2 ≤ (4 * n - 1 + 2 * Y a k) + 2; linarith
  have hs_hi : s ≤ 4 * n + 3 / 2 := by
    have hY_hi := (abs_le.mp hY_abs).2
    change (4 * n - 1 + 2 * Y a k) + 2 ≤ 4 * n + 3 / 2; linarith
  have hs_pos : 0 < s := by linarith
  -- Express (n * u_k, n * Y_k / sqrt 2) as affine map of (U1, T1)
  set av := (s - 2) ^ 2 / s ^ 2
  set cv := 2 * (s - 1) / s ^ 2
  set bv := 3 * n / s ^ 2
  set al := av - cv / (n + 1)
  set be := Real.sqrt 2 * cv * n / (n + 1)
  set ga := -(1 / (Real.sqrt 2 * (n + 1)))
  set de := n / (n + 1)
  set Tnew := n * Y a k / Real.sqrt 2
  set Ulin := al * U1 + be * T1
  have hTnew_eq : Tnew = ga * U1 + de * T1 := by
    simp only [Tnew, ga, de, T1]
    rw [hY_eq]
    field_simp [ne_of_gt hn0, ne_of_gt hn1, hsq2_ne]
    ring
  have hUnew_eq : n * u a k = Ulin + bv := by
    have hback := u_back_eq ha k
    have hW_s : WSeq a k = s - 2 := by simp only [s, W]; ring
    rw [hback, hidx1, hW_s, hY_eq]
    change n * (((n + 1) / n * (s - 2) ^ 2 * u a (k + 1) +
        2 * (s - 2 + 1) * ((n * V1 - U1) / (n * (n + 1))) + 3) / (s - 2 + 2) ^ 2) = Ulin + bv
    simp only [Ulin, al, be, av, cv, bv, U1, T1, V1]
    field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hs_pos, hsq2_ne]
    ring
  -- Monotonicity of av(s) and cv(s) on [s_lo, s_hi]
  set s_lo := 4 * n + 1 / 2
  set s_hi := 4 * n + 3 / 2
  have hs_lo_ge8 : 8 ≤ s_lo := by simp only [s_lo]; linarith only [hn]
  have hs_lo_pos : 0 < s_lo := by linarith only [hs_lo_ge8]
  have hs_hi_pos : 0 < s_hi := by linarith only [hs_lo_pos, hs_lo, hs_hi]
  set a_lo := (s_lo - 2) ^ 2 / s_lo ^ 2
  set a_hi := (s_hi - 2) ^ 2 / s_hi ^ 2
  set c_lo := 2 * (s_hi - 1) / s_hi ^ 2
  set c_hi := 2 * (s_lo - 1) / s_lo ^ 2
  have ha_bounds : a_lo ≤ av ∧ av ≤ a_hi := by
    constructor
    · simp only [a_lo, av]
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_lo_pos) (sq_pos_of_pos hs_pos)]
      have h1 : (s_lo - 2) * s ≤ (s - 2) * s_lo := by nlinarith only [hs_lo]
      have h2 : 0 ≤ (s_lo - 2) * s := by nlinarith only [hs_lo_ge8, hs_pos]
      have h3 : ((s_lo - 2) * s) ^ 2 ≤ ((s - 2) * s_lo) ^ 2 := by nlinarith only [h1, h2]
      linarith only [h3]
    · simp only [av, a_hi]
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (sq_pos_of_pos hs_hi_pos)]
      have h1 : (s - 2) * s_hi ≤ (s_hi - 2) * s := by nlinarith only [hs_hi]
      have h2 : 0 ≤ (s - 2) * s_hi := by nlinarith only [hs_lo_ge8, hs_lo, hs_hi_pos]
      have h3 : ((s - 2) * s_hi) ^ 2 ≤ ((s_hi - 2) * s) ^ 2 := by nlinarith only [h1, h2]
      linarith only [h3]
  have hc_bounds : c_lo ≤ cv ∧ cv ≤ c_hi := by
    constructor
    · simp only [c_lo, cv]
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_hi_pos) (sq_pos_of_pos hs_pos)]
      have hdiff : 2 * (s - 1) * s_hi ^ 2 - 2 * (s_hi - 1) * s ^ 2 =
          2 * (s_hi - s) * (s * s_hi - s - s_hi) := by ring
      have hfac : 0 ≤ s * s_hi - s - s_hi := by nlinarith only [hs_lo_ge8, hs_lo, hs_hi]
      have hprod : 0 ≤ 2 * (s_hi - s) * (s * s_hi - s - s_hi) := by nlinarith only [hs_hi, hfac]
      linarith only [hdiff, hprod]
    · simp only [cv, c_hi]
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (sq_pos_of_pos hs_lo_pos)]
      have hdiff : 2 * (s_lo - 1) * s ^ 2 - 2 * (s - 1) * s_lo ^ 2 =
          2 * (s - s_lo) * (s * s_lo - s - s_lo) := by ring
      have hfac : 0 ≤ s * s_lo - s - s_lo := by nlinarith only [hs_lo_ge8, hs_lo]
      have hprod : 0 ≤ 2 * (s - s_lo) * (s * s_lo - s - s_lo) := by nlinarith only [hs_lo, hfac]
      linarith only [hdiff, hprod]
  have ha_pos : 0 < a_lo := by
    simp only [a_lo]
    have : 0 < s_lo - 2 := by linarith only [hs_lo_ge8]
    positivity
  have hc_pos : 0 < c_lo := by
    simp only [c_lo]
    have : 0 < s_hi - 1 := by linarith only [hs_lo_ge8, hs_lo, hs_hi]
    positivity
  -- Shift variable m = n - 2 ≥ 0 for all 4 positive-coefficient polynomial bounds!
  set m := n - 2
  have hm0 : 0 ≤ m := by linarith only [hn]
  have hn_m : n = m + 2 := by simp only [m]; ring
  -- Bound 1: |al * be + ga * de| ≤ 13 / (20 * (n + 1)^2)
  have hcross_eq : al * be + ga * de =
      Real.sqrt 2 * (n / (n + 1)) * (av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1))) := by
    simp only [al, be, ga, de]
    field_simp [ne_of_gt hn1, hsq2_ne]
    rw [hsq2_sq]
    ring
  have hinner_le0 : av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1)) ≤ 0 := by
    have hmono : av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1)) ≤
        a_hi * c_hi - c_lo ^ 2 / (n + 1) - 1 / (2 * (n + 1)) := by
      have h1 : av * cv ≤ a_hi * c_hi :=
        mul_le_mul ha_bounds.2 hc_bounds.2 (by linarith only [hc_pos, hc_bounds.1])
          (by linarith only [ha_pos, ha_bounds.1, ha_bounds.2])
      have h2 : c_lo ^ 2 / (n + 1) ≤ cv ^ 2 / (n + 1) :=
        div_le_div_of_nonneg_right (sq_le_sq' (by linarith only [hc_pos, hc_bounds.1]) hc_bounds.1) (le_of_lt hn1)
      linarith only [h1, h2]
    have hpoly : a_hi * c_hi - c_lo ^ 2 / (n + 1) - 1 / (2 * (n + 1)) ≤ 0 := by
      simp only [a_hi, c_hi, c_lo, s_hi, s_lo]
      rw [hn_m]
      exact back_poly1 hm0
    linarith only [hmono, hpoly]
  have hinner_ge : -(9 / (20 * n * (n + 1))) ≤ av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1)) := by
    have hmono : a_lo * c_lo - c_hi ^ 2 / (n + 1) - 1 / (2 * (n + 1)) ≤
        av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1)) := by
      have h1 : a_lo * c_lo ≤ av * cv :=
        mul_le_mul ha_bounds.1 hc_bounds.1 (le_of_lt hc_pos) (by linarith only [ha_pos, ha_bounds.1])
      have h2 : cv ^ 2 / (n + 1) ≤ c_hi ^ 2 / (n + 1) :=
        div_le_div_of_nonneg_right (sq_le_sq' (by linarith only [hc_pos, hc_bounds.1, hc_bounds.2]) hc_bounds.2) (le_of_lt hn1)
      linarith only [h1, h2]
    have hpoly : 0 ≤ (a_lo * c_lo - c_hi ^ 2 / (n + 1) - 1 / (2 * (n + 1))) + 9 / (20 * n * (n + 1)) := by
      simp only [a_lo, c_lo, c_hi, s_lo, s_hi]
      rw [hn_m]
      exact back_poly2 hm0
    linarith only [hmono, hpoly]
  have hcross_abs : |al * be + ga * de| ≤ 13 / (20 * (n + 1) ^ 2) := by
    rw [hcross_eq, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 2 * (n / (n + 1)))]
    have habs_in : |av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1))| ≤ 9 / (20 * n * (n + 1)) := by
      rw [abs_of_nonpos hinner_le0]; linarith only [hinner_ge]
    have hsq2_13 : Real.sqrt 2 * 9 ≤ 13 := by
      have hsq : (Real.sqrt 2 * 9) ^ 2 ≤ 13 ^ 2 := by rw [mul_pow, hsq2_sq]; norm_num
      nlinarith only [hsq, hsq2_pos]
    calc Real.sqrt 2 * (n / (n + 1)) * |av * cv - cv ^ 2 / (n + 1) - 1 / (2 * (n + 1))|
        ≤ Real.sqrt 2 * (n / (n + 1)) * (9 / (20 * n * (n + 1))) :=
          mul_le_mul_of_nonneg_left habs_in (by positivity)
      _ = (Real.sqrt 2 * 9) / (20 * (n + 1) ^ 2) := by field_simp [ne_of_gt hn0, ne_of_gt hn1]
      _ ≤ 13 / (20 * (n + 1) ^ 2) := div_le_div_of_nonneg_right hsq2_13 (by positivity)
  -- Bound 2: al^2 + ga^2 + 13/(20*(n+1)^2) ≤ rhs
  set rhs_base := 1 - 9 * n / s_lo ^ 2
  have hrhs_base_pos : 0 < rhs_base := by
    simp only [rhs_base, s_lo]
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith only [hn]
  have hM1 : al ^ 2 + ga ^ 2 + 13 / (20 * (n + 1) ^ 2) ≤ rhs_base ^ 2 := by
    have hal_nonneg : 0 ≤ al := by
      simp only [al]
      have h1 : cv / (n + 1) ≤ c_hi / (n + 1) := div_le_div_of_nonneg_right hc_bounds.2 (le_of_lt hn1)
      have h2 : c_hi / (n + 1) ≤ a_lo := by
        simp only [c_hi, a_lo, s_lo]
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : 2 * (4 * n + 1 / 2 - 1) ≤ (4 * n + 1 / 2 - 2) ^ 2 * (n + 1) := by nlinarith only [hn]
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (4 * n + 1 / 2))
        linarith only [hmul]
      linarith only [h1, h2, ha_bounds.1]
    have hal_le : al ≤ a_hi - c_lo / (n + 1) := by
      simp only [al]
      have h1 : c_lo / (n + 1) ≤ cv / (n + 1) := div_le_div_of_nonneg_right hc_bounds.1 (le_of_lt hn1)
      linarith only [h1, ha_bounds.2]
    have hal_sq : al ^ 2 ≤ (a_hi - c_lo / (n + 1)) ^ 2 := sq_le_sq' (by linarith only [hal_nonneg, hal_le]) hal_le
    have hga_sq : ga ^ 2 = 1 / (2 * (n + 1) ^ 2) := by
      simp only [ga]; rw [neg_sq, div_pow, one_pow, mul_pow, hsq2_sq]
    have hpoly : 0 ≤ rhs_base ^ 2 - ((a_hi - c_lo / (n + 1)) ^ 2 + 1 / (2 * (n + 1) ^ 2) + 13 / (20 * (n + 1) ^ 2)) := by
      simp only [rhs_base, a_hi, c_lo, s_lo, s_hi]
      rw [hn_m]
      exact back_poly3 hm0
    linarith only [hal_sq, hga_sq, hpoly]
  -- Bound 3: be^2 + de^2 + 13/(20*(n+1)^2) ≤ rhs_base^2
  have hM2 : be ^ 2 + de ^ 2 + 13 / (20 * (n + 1) ^ 2) ≤ rhs_base ^ 2 := by
    have hbe_sq : be ^ 2 ≤ 2 * c_hi ^ 2 * n ^ 2 / (n + 1) ^ 2 := by
      simp only [be]
      rw [div_pow, mul_pow, mul_pow, hsq2_sq]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hcv2 : cv ^ 2 ≤ c_hi ^ 2 := sq_le_sq' (by linarith only [hc_pos, hc_bounds.1, hc_bounds.2]) hc_bounds.2
      have hmul := mul_le_mul_of_nonneg_right hcv2 (sq_nonneg n)
      linarith only [hmul]
    have hde_sq : de ^ 2 = n ^ 2 / (n + 1) ^ 2 := by simp only [de]; rw [div_pow]
    have hpoly : 0 ≤ rhs_base ^ 2 - (2 * c_hi ^ 2 * n ^ 2 / (n + 1) ^ 2 + n ^ 2 / (n + 1) ^ 2 + 13 / (20 * (n + 1) ^ 2)) := by
      simp only [rhs_base, c_hi, s_lo]
      rw [hn_m]
      exact back_poly4 hm0
    linarith only [hbe_sq, hde_sq, hpoly]
  -- Combine quadratic bound on (Ulin, Tnew) with shift bv ≤ 3*n / s_lo^2
  have hlin_sq : Ulin ^ 2 + Tnew ^ 2 ≤ rhs_base ^ 2 * (U1 ^ 2 + T1 ^ 2) := by
    have hexp : Ulin ^ 2 + Tnew ^ 2 =
        (al ^ 2 + ga ^ 2) * U1 ^ 2 + (be ^ 2 + de ^ 2) * T1 ^ 2 +
          2 * (al * be + ga * de) * (U1 * T1) := by
      rw [hTnew_eq]; simp only [Ulin]; ring
    have hcs : 2 * (al * be + ga * de) * (U1 * T1) ≤ |al * be + ga * de| * (U1 ^ 2 + T1 ^ 2) := by
      have h1 : 2 * |U1 * T1| ≤ U1 ^ 2 + T1 ^ 2 := by
        rw [abs_mul]; nlinarith only [sq_abs U1, sq_abs T1, sq_nonneg (|U1| - |T1|)]
      have h2 : (al * be + ga * de) * (2 * (U1 * T1)) ≤ |al * be + ga * de| * (2 * |U1 * T1|) := by
        calc _ ≤ |(al * be + ga * de) * (2 * (U1 * T1))| := le_abs_self _
          _ = |al * be + ga * de| * (2 * |U1 * T1|) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (al * be + ga * de))
      linarith only [h2, h3]
    have h3 : (al ^ 2 + ga ^ 2) * U1 ^ 2 + (be ^ 2 + de ^ 2) * T1 ^ 2 +
        |al * be + ga * de| * (U1 ^ 2 + T1 ^ 2) ≤
        rhs_base ^ 2 * (U1 ^ 2 + T1 ^ 2) := by
      have h1' : (al ^ 2 + ga ^ 2 + |al * be + ga * de|) * U1 ^ 2 ≤ rhs_base ^ 2 * U1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hM1, hcross_abs]) (sq_nonneg U1)
      have h2' : (be ^ 2 + de ^ 2 + |al * be + ga * de|) * T1 ^ 2 ≤ rhs_base ^ 2 * T1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hM2, hcross_abs]) (sq_nonneg T1)
      linarith only [h1', h2']
    linarith only [hexp, hcs, h3]
  have hlin_norm : Real.sqrt (Ulin ^ 2 + Tnew ^ 2) ≤ rhs_base / 3 := by
    have h1 : Ulin ^ 2 + Tnew ^ 2 ≤ (rhs_base / 3) ^ 2 := by
      have hmul : rhs_base ^ 2 * (U1 ^ 2 + T1 ^ 2) ≤ rhs_base ^ 2 * (1 / 3 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hUT_sq (sq_nonneg _)
      have hsq : rhs_base ^ 2 * (1 / 3 : ℝ) ^ 2 = (rhs_base / 3) ^ 2 := by ring
      linarith only [hlin_sq, hmul, hsq]
    rw [← Real.sqrt_sq (by linarith only [hrhs_base_pos] : 0 ≤ rhs_base / 3)]
    exact Real.sqrt_le_sqrt h1
  have hbv_le : bv ≤ 3 * n / s_lo ^ 2 := by
    simp only [bv]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_lo_pos)
      (sq_le_sq' (by linarith only [hs_lo_pos, hs_lo]) hs_lo)
  have hfinal_eq : n * ‖z a k‖ = Real.sqrt ((Ulin + bv) ^ 2 + Tnew ^ 2) := by
    rw [← hUnew_eq]
    have h1 : (n * ‖z a k‖) ^ 2 = (n * u a k) ^ 2 + Tnew ^ 2 := by
      rw [mul_pow, norm_z_sq]
      simp only [Tnew]; rw [div_pow, hsq2_sq]; ring
    rw [← h1, Real.sqrt_sq (mul_nonneg (le_of_lt hn0) (norm_nonneg _))]
  have htri : Real.sqrt ((Ulin + bv) ^ 2 + Tnew ^ 2) ≤ Real.sqrt (Ulin ^ 2 + Tnew ^ 2) + bv := by
    have hbv0 : 0 ≤ bv := by simp only [bv]; positivity
    have hsq : (Ulin + bv) ^ 2 + Tnew ^ 2 ≤ (Real.sqrt (Ulin ^ 2 + Tnew ^ 2) + bv) ^ 2 := by
      rw [add_sq Ulin bv, add_sq (Real.sqrt (Ulin ^ 2 + Tnew ^ 2)) bv,
          Real.sq_sqrt (by positivity : 0 ≤ Ulin ^ 2 + Tnew ^ 2)]
      have hU_le : Ulin ≤ Real.sqrt (Ulin ^ 2 + Tnew ^ 2) := by
        calc Ulin ≤ |Ulin| := le_abs_self _
          _ = Real.sqrt (Ulin ^ 2) := (Real.sqrt_sq_eq_abs Ulin).symm
          _ ≤ Real.sqrt (Ulin ^ 2 + Tnew ^ 2) := Real.sqrt_le_sqrt (by linarith only [sq_nonneg Tnew])
      nlinarith only [hU_le, hbv0]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Ulin ^ 2 + Tnew ^ 2) + bv)]
    exact Real.sqrt_le_sqrt hsq
  have hrhs_add : rhs_base / 3 + 3 * n / s_lo ^ 2 = 1 / 3 := by
    simp only [rhs_base]; ring
  rw [hfinal_eq]
  linarith only [htri, hlin_norm, hbv_le, hrhs_add]

/-- Non-vanishing `zInf ≠ 0` for EVERY `a > 0` via the universal backward contraction. -/
lemma limit_wSeq_ne_zero {a : ℝ} (ha : 0 < a) {zInf : ℂ}
    (hw : Tendsto (wSeq a) atTop (𝓝 zInf)) : zInf ≠ 0 := by
  intro hz0
  rw [hz0] at hw
  have hnorm0 : Tendsto (fun k => ‖z a k‖) atTop (𝓝 0) := by
    simpa [norm_wSeq] using hw.norm
  -- Pick M ≥ 20 such that ‖z a k‖ ≤ 1/500 for all k ≥ M
  rcases (Metric.tendsto_atTop.mp hnorm0) (1 / 500 : ℝ) (by norm_num) with ⟨N₁, hN₁⟩
  let M : ℕ := max 20 N₁
  have hM_ge : 20 ≤ M := le_max_left _ _
  have hstep_quarter : ∀ k, M ≤ k → ‖wSeq a (k + 1) - wSeq a k‖ ≤ (1 / 4 : ℝ) / (idx k) ^ 2 := by
    intro k hk
    have hzk : ‖z a k‖ < 1 / 500 := by
      have h1 := hN₁ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1
    have hn : 20 ≤ idx k := by
      have : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 20 ≤ k)
      unfold idx; linarith
    have hYk : |Y a k| ≤ idx k / 2 := by
      have := abs_Y_le_three_halves_norm_z a k; linarith
    have huk : |u a k| ≤ idx k / 4 := by
      have := abs_u_le_norm_z a k; linarith
    have hstep := wSeq_step_bound ha (by omega : 19 ≤ k) hYk huk
    have hnum : 6 * ‖z a k‖ ^ 2 + 10 * ‖z a k‖ + 21 / 100 ≤ 1 / 4 := by
      have := norm_nonneg (z a k); nlinarith
    exact le_trans hstep (div_le_div_of_nonneg_right hnum (sq_nonneg _))
  have hzM_le : ‖z a M‖ ≤ (1 / 4 : ℝ) / (M : ℝ) := by
    rw [← norm_wSeq, ← dist_zero_right]
    exact le_of_tendsto (tendsto_const_nhds.dist hw) (eventually_atTop.mpr ⟨M, fun N hN =>
      w_drift (by omega) hN (fun j hj _ => hstep_quarter j hj) (by norm_num)⟩)
  have hM_start : idx M * ‖z a M‖ ≤ 1 / 3 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM20 : (20 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    calc idx M * ‖z a M‖ ≤ ((M : ℝ) + 1) * ((1 / 4 : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hzM_le (le_of_lt (idx_pos M))
      _ ≤ 1 / 3 := by
          rw [mul_div_assoc', div_le_iff₀ hM_pos]; linarith
  -- Descending induction from M down to 1!
  have hdesc : ∀ d : ℕ, d ≤ M - 1 → idx (M - d) * ‖z a (M - d)‖ ≤ 1 / 3 := by
    intro d
    induction d with
    | zero => intro _; simpa using hM_start
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hge1 : 1 ≤ M - (d + 1) := by omega
      have hsucc : M - (d + 1) + 1 = M - d := by omega
      rw [← hsucc] at hprev
      exact backward_contraction ha hge1 hprev
  have h1 := hdesc (M - 1) (le_refl _)
  have hsub : M - (M - 1) = 1 := by omega
  rw [hsub] at h1
  have hidx1 : idx 1 = 2 := by unfold idx; norm_num
  rw [hidx1] at h1
  have hsq : ‖z a 1‖ ^ 2 ≤ 1 / 36 := by
    have := norm_nonneg (z a 1); nlinarith
  linarith [norm_z_one_sq_gt ha]

theorem main_proof : ∀ a : ℝ, 0 < a → ∃ w : ℂ, w ≠ 0 ∧
    Tendsto (fun k => correction a k - (Real.sqrt 3 / 4 + (w * phase k).re))
      atTop (𝓝 0) := by
  intro a ha
  obtain ⟨zInf, hw⟩ := exists_limit_wSeq ha
  have hz_ne := limit_wSeq_ne_zero ha hw
  obtain ⟨hlim, hne⟩ := tendsto_correction_of_wSeq ha hw
  exact ⟨_, hne hz_ne, hlim⟩

end OMAProof_mo_429627

theorem OMA.solution : type_of% @OMA.S_mo_429627.main :=
  OMAProof_mo_429627.main_proof


