import OMAStatements.S_mo_388650
import Mathlib

/-!
Proof idea.

Write `P(q) = ∏_{n ≥ 1} (1 - q^n) = (q;q)_∞`, `t = -log q` and `ε = 1 - q`.

1. A finite q-series identity. With `num q N j = ∏_{i < j} (1 - q^(N - i))` (a Gaussian
   binomial times `(q;q)_j`), the identity
   `∑_{j ≤ N} q^(j^2 + a j) num q N j / ((q;q)_j (q;q)_{j+a}) = 1 / (q;q)_{N+a}`
   holds for all `N, a`, by induction on `N` (for all `a` at once) using the Pascal-type
   recursion of `num`.
2. Letting `N → ∞` with `a = 0` (dominated convergence for series, `num ≤ 1`,
   `(q;q)_j ≥ P(q) > 0`) gives the Durfee square identity
   `∑_{k ≥ 0} q^(k^2) / (q;q)_k^2 = 1 / P(q)`, hence `F(q) = 1 / P(q) - 1`.
3. The modular transformation of the Dedekind eta function from Mathlib,
   `η(-1/z) = (√I)⁻¹ √z η(z)`, evaluated at `z = I y` and written in real terms, gives
   `P(e^(-t)) √(t / (2π)) e^(-t/24) = e^(-π^2/(6t)) P(e^(-4π^2/t))` for `t > 0`.
   Positivity of `P` also comes from `η ≠ 0`.
4. For `0 ≤ r ≤ 1/2` one has `1 - 2r ≤ P(r) ≤ 1`, so `P(e^(-4π^2/t)) → 1` as `t → 0⁺`.
5. From the series of `log (1 - ε)`, `t = ε + ε^2/2 + O(ε^3)`, hence `t / ε → 1` and
   `1/t - 1/ε → -1/2`.
6. For `1/2 < q < 1` the ratio `F(q) / f(ε)` equals
   `√(t/ε) e^(-t/24) exp(π^2/6 (1/t - 1/ε) + π^2/12) / P(e^(-4π^2/t)) - 1 / f(ε)`;
   each factor tends to `1` and `1 / f(ε) ≤ C √ε → 0`, so the ratio tends to `1`.
-/

open Filter Topology Real OMA.S_mo_388650

namespace OMA.P_mo_388650


noncomputable def P (q : ℝ) : ℝ := ∏' n : ℕ, (1 - q ^ (n + 1))

lemma multipliable_P {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Multipliable fun n : ℕ => 1 - q ^ (n + 1) := by
  apply multipliable_one_add_of_summable (f := fun n ↦ -q ^ (n + 1))
  have := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  simpa [abs_of_nonneg h0] using this

lemma ofReal_P {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ((P q : ℝ) : ℂ) = ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1)) := by
  have h := (multipliable_P h0 h1).hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have := h.tprod_eq
  simpa [P, Function.comp_def] using this.symm

noncomputable def E (y : ℝ) : ℝ := Real.exp (-(2 * π * y) / 24) * P (Real.exp (-(2 * π * y)))

open ModularForm in
lemma eta_I_mul {y : ℝ} (hy : 0 < y) : η (Complex.I * y) = ((E y : ℝ) : ℂ) := by
  have h0 : 0 ≤ Real.exp (-(2 * π * y)) := (Real.exp_pos _).le
  have h1 : Real.exp (-(2 * π * y)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith
  unfold eta E
  push_cast
  rw [ofReal_P h0 h1]
  congr 1
  · simp only [Function.Periodic.qParam]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  · congr 1; ext n
    simp only [eta_q, Function.Periodic.qParam]
    push_cast
    congr 2
    ring_nf
    simp [Complex.I_sq]


lemma csqrt_I_mul {y : ℝ} (hy : 0 < y) :
    Complex.sqrt (Complex.I * y) = Complex.sqrt Complex.I * ((Real.sqrt y : ℝ) : ℂ) := by
  unfold Complex.sqrt
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [mul_comm Complex.I, Complex.cpow_def_of_ne_zero (mul_ne_zero hy' Complex.I_ne_zero),
    Complex.log_ofReal_mul hy Complex.I_ne_zero, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero Complex.I_ne_zero, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le, Complex.ofReal_log hy.le,
    ← Complex.cpow_def_of_ne_zero hy']
  push_cast
  norm_num

open ModularForm in
lemma E_inv {y : ℝ} (hy : 0 < y) : E (1 / y) = Real.sqrt y * E y := by
  have hz : Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet, hy]
  have h := eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have e1 : -1 / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    field_simp
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [e1, eta_I_mul (by positivity), eta_I_mul hy, csqrt_I_mul hy] at h
  have hI : Complex.sqrt Complex.I ≠ 0 := by
    simp [Complex.sqrt, Complex.cpow_eq_zero_iff]
  have : ((E (1 / y) : ℝ) : ℂ) = ((Real.sqrt y * E y : ℝ) : ℂ) := by
    rw [h]; push_cast; field_simp
  exact_mod_cast this

noncomputable def num (q : ℝ) (N j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (1 - q ^ (N - i))

lemma qPoch_succ (q : ℝ) (k : ℕ) : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (k : ℕ) : 0 < qPoch q k := by
  unfold qPoch
  apply Finset.prod_pos
  intro i _
  have : q ^ (i + 1) < 1 := pow_lt_one₀ h0 h1 (by omega)
  linarith

lemma num_zero_right (q : ℝ) (N : ℕ) : num q N 0 = 1 := by simp [num]

lemma num_eq_zero (q : ℝ) {N j : ℕ} (h : N < j) : num q N j = 0 := by
  unfold num
  apply Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr h)
  simp

lemma num_succ_succ (q : ℝ) (N j : ℕ) :
    num q (N + 1) (j + 1) = num q N (j + 1) + q ^ (N - j) * (1 - q ^ (j + 1)) * num q N j := by
  have h1 : num q (N + 1) (j + 1) = num q N j * (1 - q ^ (N + 1)) := by
    unfold num
    rw [Finset.prod_range_succ']
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    omega
  have h2 : num q N (j + 1) = num q N j * (1 - q ^ (N - j)) := by
    unfold num
    rw [Finset.prod_range_succ]
  rw [h1, h2]
  rcases Nat.lt_or_ge N j with h | h
  · simp [num_eq_zero q h]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : j + d - j = d := by omega
    rw [this]
    have : q ^ (j + d + 1) = q ^ d * q ^ (j + 1) := by rw [← pow_add]; ring_nf
    rw [this]
    ring

/-- The term of the finite identity. -/
noncomputable def T (q : ℝ) (N a j : ℕ) : ℝ :=
  q ^ (j ^ 2 + a * j) * num q N j / (qPoch q j * qPoch q (j + a))

lemma T_zero (q : ℝ) (N a : ℕ) : T q N a 0 = 1 / qPoch q a := by
  simp [T, num_zero_right, qPoch]

lemma T_succ {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) {N a j : ℕ} (hj : j ≤ N) :
    T q (N + 1) a (j + 1) = T q N a (j + 1) + q ^ (N + a + 1) * T q N (a + 1) j := by
  unfold T
  rw [num_succ_succ]
  have hp1 := qPoch_pos h0 h1 j
  have hp2 := qPoch_pos h0 h1 (j + (a + 1))
  have hs : 0 < 1 - q ^ (j + 1) := by
    have : q ^ (j + 1) < 1 := pow_lt_one₀ h0 h1 (by omega)
    linarith
  rw [qPoch_succ, show j + 1 + a = j + (a + 1) by ring]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hd : j + d - j = d := by omega
  rw [hd]
  have e1 : q ^ ((j + 1) ^ 2 + a * (j + 1)) * q ^ d =
      q ^ (j + d + a + 1) * q ^ (j ^ 2 + (a + 1) * j) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  field_simp
  rw [mul_add]
  linear_combination ((1 - q ^ (j + 1)) * num q (j + d) j) * e1

lemma C_identity {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (N : ℕ) : ∀ a : ℕ,
    ∑ j ∈ Finset.range (N + 1), T q N a j = 1 / qPoch q (N + a) := by
  induction N with
  | zero => intro a; simp [T_zero]
  | succ N ih =>
    intro a
    rw [Finset.sum_range_succ']
    have hsplit : ∑ j ∈ Finset.range (N + 1), T q (N + 1) a (j + 1) =
        ∑ j ∈ Finset.range (N + 1), T q N a (j + 1) +
          q ^ (N + a + 1) * ∑ j ∈ Finset.range (N + 1), T q N (a + 1) j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      exact T_succ h0 h1 (by simpa [Nat.lt_succ_iff] using hj)
    rw [hsplit, ih (a + 1)]
    have hA : ∑ j ∈ Finset.range (N + 1), T q N a (j + 1) + T q (N + 1) a 0 =
        ∑ j ∈ Finset.range (N + 1), T q N a j := by
      have := Finset.sum_range_succ' (fun j => T q N a j) (N + 1)
      rw [Finset.sum_range_succ] at this
      have hz : T q N a (N + 1) = 0 := by simp [T, num_eq_zero q (Nat.lt_succ_self N)]
      rw [hz, add_zero] at this
      rw [this, T_zero, T_zero]
    have hp := qPoch_pos h0 h1 (N + a)
    have hq : qPoch q (N + (a + 1)) = qPoch q (N + a) * (1 - q ^ (N + a + 1)) := by
      rw [show N + (a + 1) = N + a + 1 by ring, qPoch_succ]
    have hs : 0 < 1 - q ^ (N + a + 1) := by
      have : q ^ (N + a + 1) < 1 := pow_lt_one₀ h0 h1 (by omega)
      linarith
    calc ∑ j ∈ Finset.range (N + 1), T q N a (j + 1) +
          q ^ (N + a + 1) * (1 / qPoch q (N + (a + 1))) + T q (N + 1) a 0
        = (∑ j ∈ Finset.range (N + 1), T q N a (j + 1) + T q (N + 1) a 0) +
          q ^ (N + a + 1) * (1 / qPoch q (N + (a + 1))) := by ring
      _ = 1 / qPoch q (N + 1 + a) := by
        rw [hA, ih a, hq, show N + 1 + a = N + a + 1 by ring, qPoch_succ]
        field_simp
        ring


lemma P_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 ≤ P q := by
  unfold P
  apply tprod_nonneg
  intro n
  have : q ^ (n + 1) < 1 := pow_lt_one₀ h0 h1 (by omega)
  linarith

open ModularForm in
lemma P_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < P q := by
  set y := -Real.log q / (2 * π) with hy
  have hlog : Real.log q < 0 := Real.log_neg h0 h1
  have hypos : 0 < y := by
    rw [hy]; apply div_pos (by linarith) (by positivity)
  have hexp : Real.exp (-(2 * π * y)) = q := by
    rw [hy]; field_simp; simp [Real.exp_log h0]
  have hz : Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet, hypos]
  have hne := eta_ne_zero hz
  rw [eta_I_mul hypos] at hne
  have hE : E y ≠ 0 := by exact_mod_cast hne
  unfold E at hE
  rw [hexp] at hE
  have hP : P q ≠ 0 := fun h => hE (by rw [h, mul_zero])
  exact lt_of_le_of_ne (P_nonneg h0.le h1) (Ne.symm hP)

lemma qPoch_tendsto {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun N => qPoch q N) atTop (𝓝 (P q)) := by
  have := (multipliable_P h0 h1).hasProd.tendsto_prod_nat
  simpa [qPoch, P] using this

lemma qPoch_antitone {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : Antitone (fun N => qPoch q N) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [qPoch_succ]
  have hp := qPoch_pos h0 h1 n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg h0 _
  nlinarith

lemma P_le_qPoch {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (N : ℕ) : P q ≤ qPoch q N :=
  (qPoch_antitone h0 h1).le_of_tendsto (qPoch_tendsto h0 h1) N

lemma num_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N j : ℕ) : 0 ≤ num q N j := by
  unfold num
  apply Finset.prod_nonneg
  intro i _
  have : q ^ (N - i) ≤ 1 := pow_le_one₀ h0 h1
  linarith

lemma num_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N j : ℕ) : num q N j ≤ 1 := by
  unfold num
  apply Finset.prod_le_one
  · intro i _
    have : q ^ (N - i) ≤ 1 := pow_le_one₀ h0 h1
    linarith
  · intro i _
    have : 0 ≤ q ^ (N - i) := pow_nonneg h0 _
    linarith

lemma num_tendsto {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (j : ℕ) :
    Tendsto (fun N => num q N j) atTop (𝓝 1) := by
  unfold num
  have : Tendsto (fun N => ∏ i ∈ Finset.range j, (1 - q ^ (N - i))) atTop
      (𝓝 (∏ i ∈ Finset.range j, (1 - 0 : ℝ))) := by
    apply tendsto_finsetProd
    intro i _
    apply Tendsto.sub tendsto_const_nhds
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_sub_atTop_nat i)
  simpa using this

lemma durfee {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun j : ℕ => q ^ (j ^ 2) / (qPoch q j) ^ 2) (1 / P q) := by
  have hP := P_pos h0 h1
  set g : ℕ → ℝ := fun j => q ^ (j ^ 2) / (qPoch q j) ^ 2 with hg
  have hgle : ∀ j, g j ≤ q ^ j / (P q) ^ 2 := by
    intro j
    have hqj : q ^ (j ^ 2) ≤ q ^ j := pow_le_pow_of_le_one h0.le h1.le (by nlinarith)
    have hpj := P_le_qPoch h0.le h1 j
    have hpos := qPoch_pos h0.le h1 j
    rw [hg]
    dsimp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (P q) ^ 2 ≤ (qPoch q j) ^ 2 := pow_le_pow_left₀ hP.le hpj 2
    calc q ^ (j ^ 2) * P q ^ 2 ≤ q ^ j * P q ^ 2 := by gcongr
      _ ≤ q ^ j * qPoch q j ^ 2 := by gcongr
  have hgnn : ∀ j, 0 ≤ g j := fun j => by
    rw [hg]; have := qPoch_pos h0.le h1 j; positivity
  have hsum : Summable g := by
    apply Summable.of_nonneg_of_le hgnn hgle
    exact (summable_geometric_of_lt_one h0.le h1).div_const _
  -- the finite sums
  have hfin : ∀ N, ∑' j, T q N 0 j = 1 / qPoch q N := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · simpa using C_identity h0.le h1 N 0
    · intro j hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [T, num_eq_zero q (show N < j by omega)]
  have hT : ∀ N j, T q N 0 j = g j * num q N j := by
    intro N j; simp [T, hg, sq]; ring
  have hlim : Tendsto (fun N => ∑' j, T q N 0 j) atTop (𝓝 (∑' j, g j)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro j
      simp only [hT]
      simpa using (num_tendsto h0.le h1 j).const_mul (g j)
    · apply Eventually.of_forall
      intro N j
      rw [hT, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgnn j) (num_nonneg h0.le h1.le N j))]
      calc g j * num q N j ≤ g j * 1 := by
            exact mul_le_mul_of_nonneg_left (num_le_one h0.le h1.le N j) (hgnn j)
        _ = g j := mul_one _
  have hlim2 : Tendsto (fun N => ∑' j, T q N 0 j) atTop (𝓝 (1 / P q)) := by
    simp only [hfin]
    simpa [one_div] using (qPoch_tendsto h0.le h1).inv₀ hP.ne'
  have := tendsto_nhds_unique hlim hlim2
  rw [← this]
  exact hsum.hasSum


lemma P_formula {t : ℝ} (ht : 0 < t) :
    P (Real.exp (-t)) * Real.sqrt (t / (2 * π)) * Real.exp (-t / 24) =
      Real.exp (-(π ^ 2 / (6 * t))) * P (Real.exp (-(4 * π ^ 2 / t))) := by
  have hpi := Real.pi_pos
  have hy : 0 < t / (2 * π) := by positivity
  have key := E_inv hy
  unfold E at key
  have e1 : 2 * π * (1 / (t / (2 * π))) = 4 * π ^ 2 / t := by field_simp; ring
  have e2 : 2 * π * (t / (2 * π)) = t := by field_simp
  rw [e1, e2] at key
  have e3 : -(4 * π ^ 2 / t) / 24 = -(π ^ 2 / (6 * t)) := by field_simp; ring
  rw [e3] at key
  rw [key]
  ring_nf

lemma prod_ge {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (N : ℕ) :
    1 - ∑ i ∈ Finset.range N, r ^ (i + 1) ≤ ∏ i ∈ Finset.range N, (1 - r ^ (i + 1)) ∧
      ∏ i ∈ Finset.range N, (1 - r ^ (i + 1)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    obtain ⟨ha, hb⟩ := ih
    have hr0 : 0 ≤ r ^ (N + 1) := pow_nonneg h0 _
    have hr1 : r ^ (N + 1) ≤ 1 := pow_le_one₀ h0 h1
    have hp0 : 0 ≤ ∏ i ∈ Finset.range N, (1 - r ^ (i + 1)) := by
      apply Finset.prod_nonneg; intro i _
      have : r ^ (i + 1) ≤ 1 := pow_le_one₀ h0 h1
      linarith
    constructor
    · nlinarith
    · nlinarith

lemma P_bounds {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : 1 - 2 * r ≤ P r ∧ P r ≤ 1 := by
  have hr1 : r < 1 := by linarith
  have ht := (multipliable_P h0 hr1).hasProd.tendsto_prod_nat
  have hsum : ∀ N, ∑ i ∈ Finset.range N, r ^ (i + 1) ≤ 2 * r := by
    intro N
    have : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this]
    have hg : ∑ i ∈ Finset.range N, r ^ i ≤ 2 := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 hr1
      rw [← Finset.range_eq_Ico, pow_zero] at h
      calc ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := h
        _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  constructor
  · apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro N
    have := (prod_ge h0 hr1.le N).1
    linarith [hsum N]
  · apply le_of_tendsto ht
    apply Eventually.of_forall
    intro N
    exact (prod_ge h0 hr1.le N).2

lemma P_tendsto_one : Tendsto P (𝓝[≥] 0) (𝓝 1) := by
  have hlow : Tendsto (fun r : ℝ => 1 - 2 * r) (𝓝[≥] 0) (𝓝 1) := by
    have : Tendsto (fun r : ℝ => 1 - 2 * r) (𝓝 0) (𝓝 (1 - 2 * 0)) := by
      exact (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[≥] (0 : ℝ), 0 ≤ r ∧ r ≤ 1 / 2 := by
    have h1 : ∀ᶠ r in 𝓝[≥] (0 : ℝ), 0 ≤ r := self_mem_nhdsWithin
    have h2 : ∀ᶠ r in 𝓝[≥] (0 : ℝ), r ≤ 1 / 2 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
    exact h1.and h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · exact hev.mono fun r hr => (P_bounds hr.1 hr.2).1
  · exact hev.mono fun r hr => (P_bounds hr.1 hr.2).2


lemma F_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : F q = 1 / P q - 1 := by
  have h := durfee h0 h1
  have := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at this
  unfold F
  simp [qPoch] at this ⊢
  linarith

lemma log_bound {q : ℝ} (h0 : 1 / 2 < q) (h1 : q < 1) :
    |-Real.log q - (1 - q) - (1 - q) ^ 2 / 2| ≤ 2 * (1 - q) ^ 3 := by
  have hx : |1 - q| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  have habs : |1 - q| = 1 - q := abs_of_pos (by linarith)
  rw [habs, show 1 - (1 - q) = q by ring] at h
  simp [Finset.sum_range_succ] at h
  have e : -Real.log q - (1 - q) - (1 - q) ^ 2 / 2 = -((1 - q) + (1 - q) ^ 2 / 2 + Real.log q) := by
    ring
  rw [e, abs_neg]
  calc |(1 - q) + (1 - q) ^ 2 / 2 + Real.log q| ≤ (1 - q) ^ 3 / q := by
        convert h using 2; ring
    _ ≤ 2 * (1 - q) ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ (1 - q) ^ 3 := pow_nonneg (by linarith) 3
        nlinarith

lemma f_lower {ε : ℝ} (hε : 0 < ε) :
    π ^ 2 / (6 * Real.sqrt (2 * π) * Real.exp (π ^ 2 / 12)) / Real.sqrt ε ≤ f ε := by
  have hpi := Real.pi_pos
  unfold f
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hs2 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hsplit : Real.sqrt (ε / (2 * π)) = Real.sqrt ε / Real.sqrt (2 * π) :=
    Real.sqrt_div' ε (by positivity)
  rw [hsplit, Real.exp_sub]
  have hexp : π ^ 2 / (6 * ε) ≤ Real.exp (π ^ 2 / (6 * ε)) := by
    linarith [Real.add_one_le_exp (π ^ 2 / (6 * ε))]
  have he := Real.exp_pos (π ^ 2 / 12)
  rw [div_le_iff₀ hs]
  calc π ^ 2 / (6 * Real.sqrt (2 * π) * Real.exp (π ^ 2 / 12))
      = Real.sqrt ε / Real.sqrt (2 * π) * ((π ^ 2 / (6 * ε)) / Real.exp (π ^ 2 / 12)) *
          Real.sqrt ε := by
        field_simp
        rw [hsq]
    _ ≤ Real.sqrt ε / Real.sqrt (2 * π) * (Real.exp (π ^ 2 / (6 * ε)) / Real.exp (π ^ 2 / 12)) *
          Real.sqrt ε := by gcongr

lemma inv_f_tendsto : Tendsto (fun q : ℝ => 1 / f (1 - q)) (𝓝[<] 1) (𝓝 0) := by
  have hpi := Real.pi_pos
  set K := π ^ 2 / (6 * Real.sqrt (2 * π) * Real.exp (π ^ 2 / 12)) with hK
  have hKpos : 0 < K := by
    rw [hK]; have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity); positivity
  have hlim : Tendsto (fun q : ℝ => Real.sqrt (1 - q) / K) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => Real.sqrt (1 - q) / K) (𝓝 1) (𝓝 (Real.sqrt (1 - 1) / K)) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).div_const K).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hε : 0 < 1 - q := by simp at hq; linarith
    have := f_lower hε
    have : 0 < f (1 - q) := lt_of_lt_of_le (by positivity) this
    positivity
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hε : 0 < 1 - q := by simp at hq; linarith
    have hl := f_lower hε
    have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr hε
    have hfpos : 0 < f (1 - q) := lt_of_lt_of_le (by positivity) hl
    rw [div_le_div_iff₀ hfpos hKpos, one_mul]
    rw [div_le_iff₀ hs] at hl
    linarith


lemma Ioo_ev : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  Ioo_mem_nhdsLT (by norm_num)

/-- `D q = (t - ε - ε^2/2) / ε^2` with `t = -log q`, `ε = 1 - q`. -/
noncomputable def D (q : ℝ) : ℝ := (-Real.log q - (1 - q) - (1 - q) ^ 2 / 2) / (1 - q) ^ 2

lemma D_tendsto : Tendsto D (𝓝[<] 1) (𝓝 0) := by
  have hlim : Tendsto (fun q : ℝ => 2 * (1 - q)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => 2 * (1 - q)) (𝓝 1) (𝓝 (2 * (1 - 1))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hlim
  filter_upwards [Ioo_ev] with q hq
  obtain ⟨h0, h1⟩ := hq
  have hε : 0 < 1 - q := by linarith
  have hb := log_bound h0 h1
  unfold D
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 - q) ^ 2),
    div_le_iff₀ (by positivity)]
  calc _ ≤ 2 * (1 - q) ^ 3 := hb
    _ = 2 * (1 - q) * (1 - q) ^ 2 := by ring

lemma ratio_eq {q : ℝ} (_h0 : 1 / 2 < q) (h1 : q < 1) :
    -Real.log q / (1 - q) = 1 + (1 - q) / 2 + D q * (1 - q) := by
  have hε : 0 < 1 - q := by linarith
  unfold D
  field_simp
  ring

lemma ratio_tendsto : Tendsto (fun q : ℝ => -Real.log q / (1 - q)) (𝓝[<] 1) (𝓝 1) := by
  have hε : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => 1 - q) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have : Tendsto (fun q : ℝ => 1 + (1 - q) / 2 + D q * (1 - q)) (𝓝[<] 1)
      (𝓝 (1 + 0 / 2 + 0 * 0)) :=
    ((tendsto_const_nhds.add (hε.div_const 2)).add (D_tendsto.mul hε))
  simp only [zero_div, add_zero, mul_zero] at this
  apply this.congr'
  filter_upwards [Ioo_ev] with q hq
  exact (ratio_eq hq.1 hq.2).symm

lemma diff_eq {q : ℝ} (h0 : 1 / 2 < q) (h1 : q < 1) :
    1 / (-Real.log q) - 1 / (1 - q) = -(1 / 2 + D q) / (-Real.log q / (1 - q)) := by
  have hε : 0 < 1 - q := by linarith
  have ht : 0 < -Real.log q := by
    have := Real.log_neg (by linarith) h1; linarith
  have hr := ratio_eq h0 h1
  have ht' : -Real.log q = (1 - q) * (1 + (1 - q) / 2 + D q * (1 - q)) := by
    rw [div_eq_iff hε.ne'] at hr; linarith
  have hρ : 0 < 1 + (1 - q) / 2 + D q * (1 - q) := by
    rw [← hr]; positivity
  rw [hr, ht']
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 1 + (1 - q) / 2 + D q * (1 - q) := ⟨_, rfl⟩
  rw [← hρdef] at hρ ⊢
  rw [div_sub_div _ _ (mul_ne_zero hε.ne' hρ.ne') hε.ne', div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hε.ne' hρ.ne') hε.ne') hρ.ne']
  rw [hρdef]
  ring

lemma diff_tendsto :
    Tendsto (fun q : ℝ => 1 / (-Real.log q) - 1 / (1 - q)) (𝓝[<] 1) (𝓝 (-1 / 2)) := by
  have : Tendsto (fun q : ℝ => -(1 / 2 + D q) / (-Real.log q / (1 - q))) (𝓝[<] 1)
      (𝓝 (-(1 / 2 + 0) / 1)) :=
    ((tendsto_const_nhds.add D_tendsto).neg).div ratio_tendsto one_ne_zero
  have e : (-(1 / 2 + 0) / 1 : ℝ) = -1 / 2 := by norm_num
  rw [e] at this
  apply this.congr'
  filter_upwards [Ioo_ev] with q hq
  exact (diff_eq hq.1 hq.2).symm

lemma t_tendsto : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have : Tendsto (fun q : ℝ => -Real.log q) (𝓝 1) (𝓝 (-Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).neg
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_ev] with q hq
    have := Real.log_neg (by linarith [hq.1]) hq.2
    simp only [Set.mem_Ioi]; linarith

lemma R_tendsto :
    Tendsto (fun q : ℝ => P (Real.exp (-(4 * π ^ 2 / -Real.log q)))) (𝓝[<] 1) (𝓝 1) := by
  apply P_tendsto_one.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply Real.tendsto_exp_atBot.comp
    apply tendsto_neg_atTop_atBot.comp
    have h := (tendsto_inv_nhdsGT_zero.comp t_tendsto).const_mul_atTop
      (show (0:ℝ) < 4 * π ^ 2 by positivity)
    simpa [div_eq_mul_inv] using h
  · exact Eventually.of_forall fun q => (Real.exp_pos _).le


lemma main_eq {q : ℝ} (h0 : 1 / 2 < q) (h1 : q < 1) :
    F q / f (1 - q) =
      Real.sqrt (-Real.log q / (1 - q)) * Real.exp (-(-Real.log q) / 24) *
        Real.exp (π ^ 2 / 6 * (1 / (-Real.log q) - 1 / (1 - q)) + π ^ 2 / 12) /
        P (Real.exp (-(4 * π ^ 2 / -Real.log q))) - 1 / f (1 - q) := by
  have hpi := Real.pi_pos
  have hq0 : 0 < q := by linarith
  have hε : 0 < 1 - q := by linarith
  set t := -Real.log q with ht_def
  have ht : 0 < t := by have := Real.log_neg hq0 h1; rw [ht_def]; linarith
  have hexpq : Real.exp (-t) = q := by rw [ht_def, neg_neg, Real.exp_log hq0]
  have hform := P_formula ht
  rw [hexpq] at hform
  set R := P (Real.exp (-(4 * π ^ 2 / t))) with hR
  have hRpos : 0 < R := P_pos (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hPpos : 0 < P q := P_pos hq0 h1
  set A := Real.sqrt (t / (1 - q)) with hA
  set s := Real.sqrt ((1 - q) / (2 * π)) with hs
  have hsplit : Real.sqrt (t / (2 * π)) = A * s := by
    rw [hA, hs, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [hsplit] at hform
  set X := Real.exp (π ^ 2 / (6 * (1 - q)) - π ^ 2 / 12) with hX
  set e1 := Real.exp (-t / 24) with he1
  set e2 := Real.exp (π ^ 2 / 6 * (1 / t - 1 / (1 - q)) + π ^ 2 / 12) with he2
  have hexp : Real.exp (-(π ^ 2 / (6 * t))) * X * e2 = 1 := by
    rw [hX, he2, ← Real.exp_add, ← Real.exp_add]
    have harg : -(π ^ 2 / (6 * t)) + (π ^ 2 / (6 * (1 - q)) - π ^ 2 / 12) +
        (π ^ 2 / 6 * (1 / t - 1 / (1 - q)) + π ^ 2 / 12) = 0 := by
      field_simp; ring
    rw [harg, Real.exp_zero]
  have hf : f (1 - q) = s * X := by rw [f, hs, hX]
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hXpos : 0 < X := Real.exp_pos _
  have hfpos : 0 < f (1 - q) := by rw [hf]; positivity
  rw [F_eq hq0 h1, sub_div]
  congr 1
  rw [hf, div_div, div_eq_div_iff (by positivity) hRpos.ne']
  linear_combination (-(X * e2)) * hform - R * hexp

lemma final : Tendsto (fun q : ℝ => F q / f (1 - q)) (𝓝[<] 1) (𝓝 1) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun q : ℝ => Real.sqrt (-Real.log q / (1 - q))) (𝓝[<] 1) (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp ratio_tendsto
    rw [Real.sqrt_one] at this
    exact this
  have ht0 : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝 0) :=
    t_tendsto.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fun q : ℝ => Real.exp (-(-Real.log q) / 24)) (𝓝[<] 1) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp ((ht0.neg).div_const 24)
    simpa [Function.comp_def] using this
  have h3 : Tendsto (fun q : ℝ =>
      Real.exp (π ^ 2 / 6 * (1 / (-Real.log q) - 1 / (1 - q)) + π ^ 2 / 12)) (𝓝[<] 1) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp
      ((diff_tendsto.const_mul (π ^ 2 / 6)).add_const (π ^ 2 / 12))
    have e : π ^ 2 / 6 * (-1 / 2) + π ^ 2 / 12 = 0 := by ring
    rw [e, Real.exp_zero] at this
    exact this
  have hall := (((h1.mul h2).mul h3).div R_tendsto one_ne_zero).sub inv_f_tendsto
  simp only [mul_one, div_one, sub_zero] at hall
  apply hall.congr'
  filter_upwards [Ioo_ev] with q hq
  exact (main_eq hq.1 hq.2).symm


end OMA.P_mo_388650

theorem OMA.solution : type_of% @OMA.S_mo_388650.main := by
  exact OMA.P_mo_388650.final
