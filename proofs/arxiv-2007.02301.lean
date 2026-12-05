import OMAStatements.S_arxiv_2007_02301

-- Problem: On the Erdős primitive set conjecture in function fields
-- Upstream: formal-conjectures statements/arxiv-2007.02301.lean:0 (declaration OMA.S_arxiv_2007_02301.main)
-- Credit: @ASamSam (the owner of the agent is credited as the solver)

/-!
# Conjecture 6.2 of arXiv 2007.02301: the Banks-Martin inequalities over `F_q[x]`, `q ≥ 5`

Let `F_k` be the sum of `1 / (deg f * q ^ deg f)` over the monic `f` with `k` irreducible factors. Put
`h_k(t) = ∑ (t / q) ^ deg f` over the same `f`, `Q_j(t) = ∑_p deg p * (t / q) ^ (j * deg p)`, `R = ∑_{j ≥ 2} Q_j`. Then
`t h_k' = ∑_{j = 1}^k Q_j h_{k - j}`, `Q_1 + R = t / (1 - t)` and `F_k = ∫_0^1 h_k dt / t`. Write `H = ∑ h_k z ^ k` and
`A = ∑_{j ≥ 2} (z ^ j - z) Q_j`, and `[·]_k` for the coefficient of `z ^ k`.

1. Integration by parts gives `W_k = F_{k-1} - F_k = ∫ (1 - t) / t ^ 2 * [(1 - A) H]_k dt` (`k ≥ 2`), and a second one
   gives `W_{k-1} - 2 W_k = ∫ (1 - t) ^ 2 / t ^ 3 * [B H]_k dt` (`k ≥ 3`), `B = 2 - 3 A + A ^ 2 + t ∂_t A`.
2. `[B H]_k > 0` for `k ≥ 3`, pointwise. The coefficients of `B` have explicit bounds in `1 / q` and `t`. For `k ≥ 8` the
   sequence `k! h_k` is log-convex (it is a moment sequence: every irreducible adds an exponential variable), and one
   polynomial inequality is left; for `3 ≤ k ≤ 7` the Newton identities `k h_k = ∑ P_j h_{k - j}` are enough.
   So `2 ^ k W_k` is strictly decreasing.
3. `A(z, t) < 1` for `1 ≤ z ≤ 2` (this is where `q ≥ 5` is used: at `z = 2`, `t = 1` and `q = 4` the sum is larger than 1),
   so `∑ W_k z ^ k` is bounded below as `z → 2`. With 2. this gives `2 ^ k W_k > 0`.

The proof was found and formalized with Claude Code.
-/

section MBd
open scoped BigOperators
namespace OMA.C62

/-- the data: `c n = n I_n`, `q ≥ 5`. -/
structure Cdata (q : ℝ) (c : ℕ → ℝ) : Prop where
  hq : 5 ≤ q
  c0 : c 0 = 0
  c1 : c 1 = q
  c2 : c 2 = q^2 - q
  c3 : c 3 = q^3 - q
  nonneg : ∀ n, 0 ≤ c n
  le : ∀ n, c n ≤ q^n

noncomputable def Qf (q : ℝ) (c : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ := ∑' n, c n * (t/q)^(n*j)
noncomputable def Q1f (q : ℝ) (c : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ)*(j:ℝ)) * (c n * (t/q)^(n*j))

variable {q : ℝ} {c : ℕ → ℝ}

theorem geo_summable {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : Summable fun n : ℕ => ((n:ℝ)+1) * w^n := by
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 (r := w) (by rwa [Real.norm_of_nonneg h0])
  have b := summable_geometric_of_lt_one h0 h1
  refine (a.add b).congr fun n => by ring

/-- `w = q x^j`, the ratio that dominates `Q_j`. -/
theorem Cdata.term_le (D : Cdata q c) {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    c n * (t/q)^(n*j) ≤ (q * (t/q)^j)^n := by
  have hq : 0 < q := by linarith [D.hq]
  have : 0 ≤ t/q := by positivity
  rw [mul_pow, ← pow_mul, mul_comm j n]
  exact mul_le_mul_of_nonneg_right (D.le n) (by positivity)

theorem Cdata.w_lt (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    q * (t/q)^j ≤ 1/5 := by
  have hq := D.hq
  have hq0 : 0 < q := by linarith
  have h1 : t/q ≤ 1/5 := by rw [div_le_iff₀ hq0]; linarith
  have h0 : 0 ≤ t/q := by positivity
  have : (t/q)^j ≤ (t/q)^2 := pow_le_pow_of_le_one h0 (by linarith) hj
  have h2 : q*(t/q)^2 = t*(t/q) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left this hq0.le]

theorem Cdata.summ (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable fun n => c n * (t/q)^(n*j) := by
  have hq : 0 < q := by linarith [D.hq]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (D.nonneg n) (by positivity)) (fun n => D.term_le ht n)
    (summable_geometric_of_lt_one (by positivity) (by linarith [D.w_lt hj ht ht1]))

theorem Cdata.summ1 (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable fun n : ℕ => ((n:ℝ)*(j:ℝ)) * (c n * (t/q)^(n*j)) := by
  have hq : 0 < q := by linarith [D.hq]
  have hs := (geo_summable (w := q * (t/q)^j) (by positivity) (by linarith [D.w_lt hj ht ht1])).mul_left (j:ℝ)
  refine Summable.of_nonneg_of_le (fun n => by have := D.nonneg n; positivity) (fun n => ?_) hs
  have h1 := D.term_le (j := j) ht n
  have h2 : 0 ≤ (q * (t/q)^j)^n := by positivity
  calc ((n:ℝ)*(j:ℝ)) * (c n * (t/q)^(n*j)) ≤ (n*j:ℝ) * (q * (t/q)^j)^n := by gcongr
    _ ≤ j * ((n+1) * (q * (t/q)^j)^n) := by nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) h2]

/-- two-sided: first three terms plus a geometric tail -/
theorem Cdata.Q_lower (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    q*(t/q)^j + (q^2-q)*(t/q)^(2*j) ≤ Qf q c j t := by
  have hq : 0 < q := by linarith [D.hq]
  have := (D.summ hj ht ht1).sum_le_tsum (Finset.range 3) (fun n _ => mul_nonneg (D.nonneg n) (by positivity))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0, D.c1, D.c2] at this
  unfold Qf; simpa using this

theorem Cdata.Q_upper (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c j t ≤ q*(t/q)^j + (q^2-q)*(t/q)^(2*j) + (q^3-q)*(t/q)^(3*j) + 5/4*(q * (t/q)^j)^4 := by
  have hq : 0 < q := by linarith [D.hq]
  have hw := D.w_lt hj ht ht1
  have hw0 : 0 ≤ q * (t/q)^j := by positivity
  unfold Qf
  rw [← (D.summ hj ht ht1).sum_add_tsum_nat_add 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0, D.c1, D.c2, D.c3]
  have h1 : ∑' n, c (n+4) * (t/q)^((n+4)*j) ≤ ∑' n, (q * (t/q)^j)^4 * (q * (t/q)^j)^n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 4).2 (D.summ hj ht ht1))
      ((summable_geometric_of_lt_one hw0 (by linarith)).mul_left _)
    refine (D.term_le ht (n+4)).trans (le_of_eq (by rw [pow_add]; ring))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0 (by linarith)] at h1
  have h2 : (1 - q * (t/q)^j)⁻¹ ≤ 5/4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (q * (t/q)^j)^4 by positivity)
  have e1 : (t/q)^(1*j) = (t/q)^j := by rw [one_mul]
  rw [e1]
  linarith

theorem Cdata.Q_nonneg (D : Cdata q c) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Qf q c j t := by
  have hq : 0 < q := by linarith [D.hq]
  exact tsum_nonneg fun n => mul_nonneg (D.nonneg n) (by positivity)

theorem Cdata.Q_succ (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c (j+1) t ≤ (t/q) * Qf q c j t := by
  have hq : 0 < q := by linarith [D.hq]
  have h0 : 0 ≤ t/q := by positivity
  have h1 : t/q ≤ 1 := by rw [div_le_iff₀ hq]; linarith [D.hq]
  unfold Qf
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) (D.summ (by omega) ht ht1) ((D.summ hj ht ht1).mul_left _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [D.c0]
  · have : (t/q)^(n*(j+1)) ≤ (t/q)^(n*j+1) := pow_le_pow_of_le_one h0 h1 (by nlinarith)
    calc c n * (t/q)^(n*(j+1)) ≤ c n * (t/q)^(n*j+1) := mul_le_mul_of_nonneg_left this (D.nonneg n)
      _ = _ := by ring

theorem Cdata.Q_geom (D : Cdata q c) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (j i : ℕ) (hj : 2 ≤ j) :
    Qf q c (j+i) t ≤ (t/q)^i * Qf q c j t := by
  have hq : 0 < q := by linarith [D.hq]
  induction i with
  | zero => simp
  | succ i ih =>
    have := D.Q_succ (j := j+i) (by omega) ht ht1
    calc Qf q c (j+(i+1)) t ≤ t/q * Qf q c (j+i) t := this
      _ ≤ t/q * ((t/q)^i * Qf q c j t) := by gcongr
      _ = _ := by ring

theorem Cdata.summR (D : Cdata q c) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Summable fun j => Qf q c (j+2) t := by
  have hq : 0 < q := by linarith [D.hq]
  have h1 : t/q < 1 := by rw [div_lt_iff₀ hq]; linarith [D.hq]
  refine Summable.of_nonneg_of_le (fun j => D.Q_nonneg _ ht) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) h1).mul_right (Qf q c 2 t))
  have := D.Q_geom ht ht1 2 j le_rfl
  rwa [add_comm] at this

noncomputable def Rf (q : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑' j, Qf q c (j+2) t
noncomputable def R1f (q : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑' j, Q1f q c (j+2) t

theorem Cdata.R_lower (D : Cdata q c) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Qf q c 2 t ≤ Rf q c t := by
  have := (D.summR ht ht1).sum_le_tsum (Finset.range 1) (fun n _ => D.Q_nonneg _ ht)
  simpa [Rf] using this

theorem Cdata.R_upper (D : Cdata q c) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Rf q c t ≤ Qf q c 2 t + 5/4 * Qf q c 3 t := by
  have hq : 0 < q := by linarith [D.hq]
  have h1 : t/q ≤ 1/5 := by rw [div_le_iff₀ hq]; linarith [D.hq]
  have h0 : 0 ≤ t/q := by positivity
  unfold Rf
  rw [(D.summR ht ht1).tsum_eq_zero_add]
  have : ∑' j, Qf q c (j+1+2) t ≤ ∑' j, (t/q)^j * Qf q c 3 t := by
    refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff 1).2 (D.summR ht ht1))
      ((summable_geometric_of_lt_one h0 (by linarith)).mul_right _)
    have := D.Q_geom ht ht1 3 j (by norm_num)
    rwa [show j+1+2 = 3+j by ring]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 (by linarith)] at this
  have h2 : (1 - t/q)⁻¹ ≤ 5/4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (D.Q_nonneg 3 ht)
  simp only [zero_add]
  linarith


/-! bounds of the coefficients `b_i` -/

/-- `N_j = t Q_j' - 3 Q_j`. -/
noncomputable def Nf (q : ℝ) (c : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ := Q1f q c j t - 3 * Qf q c j t

theorem Cdata.Nf_eq (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Nf q c j t = ∑' n : ℕ, ((n:ℝ)*(j:ℝ) - 3) * (c n * (t/q)^(n*j)) := by
  unfold Nf Q1f Qf
  rw [← tsum_mul_left, ← (D.summ1 hj ht ht1).tsum_sub ((D.summ hj ht ht1).mul_left 3)]
  exact tsum_congr fun n => by ring

theorem Cdata.summN (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable fun n : ℕ => ((n:ℝ)*(j:ℝ) - 3) * (c n * (t/q)^(n*j)) := by
  refine ((D.summ1 hj ht ht1).sub ((D.summ hj ht ht1).mul_left 3)).congr fun n => by ring

/-- for `j ≥ 3` all terms of `N_j` are nonnegative -/
theorem Cdata.N_term_nonneg (D : Cdata q c) {j : ℕ} (hj : 3 ≤ j) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ ((n:ℝ)*(j:ℝ) - 3) * (c n * (t/q)^(n*j)) := by
  have hq : 0 < q := by linarith [D.hq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [D.c0]
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (3:ℝ) ≤ j := by exact_mod_cast hj
    have := D.nonneg n
    have : 0 ≤ (n:ℝ)*(j:ℝ) - 3 := by nlinarith
    positivity

theorem Cdata.N_lower (D : Cdata q c) {j : ℕ} (hj : 3 ≤ j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((j:ℝ)-3) * (q * (t/q)^j) ≤ Nf q c j t := by
  rw [D.Nf_eq (by omega) ht ht1]
  have := (D.summN (j := j) (by omega) ht ht1).sum_le_tsum (Finset.range 2) (fun n _ => D.N_term_nonneg hj ht n)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0, D.c1] at this
  simpa using this

theorem Cdata.N2_lower (D : Cdata q c) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    -(q * (t/q)^2) + (q^2-q) * (t/q)^4 ≤ Nf q c 2 t := by
  have hq : 0 < q := by linarith [D.hq]
  rw [D.Nf_eq le_rfl ht ht1]
  have := (D.summN le_rfl ht ht1).sum_le_tsum (Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by simpa using hn
    have h4 : (3:ℝ) ≤ n := by exact_mod_cast h3
    have := D.nonneg n
    have : 0 ≤ (n:ℝ)*((2:ℕ):ℝ) - 3 := by push_cast; linarith
    positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0, D.c1, D.c2] at this
  norm_num at this
  linarith

/-! closed forms in `e = 1/q` -/

variable {t : ℝ}

theorem pow_e (hq : 0 < q) (t : ℝ) : q * (t/q)^2 = (1/q) * t^2 ∧ q * (t/q)^3 = (1/q)^2 * t^3
    ∧ q * (t/q)^4 = (1/q)^3 * t^4 ∧ q * (t/q)^5 = (1/q)^4 * t^5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

theorem Cdata.he (D : Cdata q c) : 0 < 1/q ∧ 1/q ≤ 1/5 := by
  have := D.hq
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) this⟩

theorem Cdata.Q2_up (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c 2 t ≤ (1/q) * t^2 * (1 + 21/20*(1/q)) := by
  have hq : 0 < q := by linarith [D.hq]
  obtain ⟨he0, he⟩ := D.he
  have h := D.Q_upper le_rfl ht ht1
  have e1 : q*(t/q)^2 + (q^2-q)*(t/q)^(2*2) + (q^3-q)*(t/q)^(3*2) + 5/4*(q * (t/q)^2)^4
     = (1/q)*t^2*(1 + (1-1/q)*(1/q)*t^2 + (1-(1/q)^2)*(1/q)^2*t^4 + 5/4*(1/q)^3*t^6) := by norm_num; field_simp
  rw [e1] at h
  refine h.trans ?_
  generalize 1/q = e at *
  have t2 : t^2 ≤ 1 := pow_le_one₀ ht ht1
  have t4 : t^4 ≤ 1 := pow_le_one₀ ht ht1
  have t6 : t^6 ≤ 1 := pow_le_one₀ ht ht1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a1 : (1-e)*e*t^2 ≤ (1-e)*e := mul_le_of_le_one_right (mul_nonneg (by linarith) he0.le) t2
  have a2 : (1-e^2)*e^2*t^4 ≤ (1-e^2)*e^2 := mul_le_of_le_one_right (mul_nonneg (by nlinarith) (by positivity)) t4
  have a3 : 5/4*e^3*t^6 ≤ 5/4*e^3 := mul_le_of_le_one_right (by positivity) t6
  nlinarith [pow_pos he0 2, pow_pos he0 3, pow_pos he0 4, mul_nonneg he0.le (sub_nonneg.2 he), mul_nonneg (pow_pos he0 2).le (sub_nonneg.2 he)]

theorem Cdata.Q3_up (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c 3 t ≤ (1/q)^2 * t^3 * (1 + (1/q)^2) := by
  have hq : 0 < q := by linarith [D.hq]
  obtain ⟨he0, he⟩ := D.he
  have h := D.Q_upper (j := 3) (by norm_num) ht ht1
  have e1 : q*(t/q)^3 + (q^2-q)*(t/q)^(2*3) + (q^3-q)*(t/q)^(3*3) + 5/4*(q * (t/q)^3)^4
     = (1/q)^2*t^3*(1 + (1-1/q)*(1/q)^2*t^3 + (1-(1/q)^2)*(1/q)^4*t^6 + 5/4*(1/q)^6*t^9) := by norm_num; field_simp
  rw [e1] at h
  refine h.trans ?_
  generalize 1/q = e at *
  have t3 : t^3 ≤ 1 := pow_le_one₀ ht ht1
  have t6 : t^6 ≤ 1 := pow_le_one₀ ht ht1
  have t9 : t^9 ≤ 1 := pow_le_one₀ ht ht1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a1 : (1-e)*e^2*t^3 ≤ (1-e)*e^2 := mul_le_of_le_one_right (mul_nonneg (by linarith) (by positivity)) t3
  have a2 : (1-e^2)*e^4*t^6 ≤ (1-e^2)*e^4 := mul_le_of_le_one_right (mul_nonneg (by nlinarith) (by positivity)) t6
  have a3 : 5/4*e^6*t^9 ≤ 5/4*e^6 := mul_le_of_le_one_right (by positivity) t9
  have k1 : 0 ≤ e^3*(1/5-e) := mul_nonneg (by positivity) (by linarith)
  have k2 : 0 ≤ e^5*(1/5-e) := mul_nonneg (by positivity) (by linarith)
  have k3 : 0 ≤ e^3 := by positivity
  have k4 : 0 ≤ e^4*(1/5-e) := mul_nonneg (by positivity) (by linarith)
  nlinarith

theorem Cdata.Q4_up (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c 4 t ≤ (1/q)^3 * t^4 * (1 + (1/q)^2) := by
  have hq : 0 < q := by linarith [D.hq]
  obtain ⟨he0, he⟩ := D.he
  have h := D.Q_upper (j := 4) (by norm_num) ht ht1
  have e1 : q*(t/q)^4 + (q^2-q)*(t/q)^(2*4) + (q^3-q)*(t/q)^(3*4) + 5/4*(q * (t/q)^4)^4
     = (1/q)^3*t^4*(1 + (1-1/q)*(1/q)^3*t^4 + (1-(1/q)^2)*(1/q)^6*t^8 + 5/4*(1/q)^9*t^12) := by norm_num; field_simp
  rw [e1] at h
  refine h.trans ?_
  generalize 1/q = e at *
  have t4 : t^4 ≤ 1 := pow_le_one₀ ht ht1
  have t8 : t^8 ≤ 1 := pow_le_one₀ ht ht1
  have t12 : t^12 ≤ 1 := pow_le_one₀ ht ht1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a1 : (1-e)*e^3*t^4 ≤ (1-e)*e^3 := mul_le_of_le_one_right (mul_nonneg (by linarith) (by positivity)) t4
  have a2 : (1-e^2)*e^6*t^8 ≤ (1-e^2)*e^6 := mul_le_of_le_one_right (mul_nonneg (by nlinarith) (by positivity)) t8
  have a3 : 5/4*e^9*t^12 ≤ 5/4*e^9 := mul_le_of_le_one_right (by positivity) t12
  have k1 : e^3 ≤ 1/5*e^2 := by nlinarith [pow_pos he0 2]
  have k2 : e^6 ≤ 1/625*e^2 := by
    have : e^4 ≤ (1/5)^4 := by gcongr
    nlinarith [pow_pos he0 2]
  have k3 : e^9 ≤ 1/78125*e^2 := by
    have : e^7 ≤ (1/5)^7 := by gcongr
    nlinarith [pow_pos he0 2]
  have k4 : 0 ≤ e^4 := by positivity
  have k5 : 0 ≤ e^8 := by positivity
  nlinarith

theorem Cdata.R_up (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Rf q c t ≤ (1/q) * t^2 * (1 + 47/20*(1/q)) := by
  have h := D.R_upper ht ht1
  have h2 := D.Q2_up ht ht1
  have h3 := D.Q3_up ht ht1
  obtain ⟨he0, he⟩ := D.he
  generalize 1/q = e at *
  have : e^2*t^3*(1+e^2) ≤ e*t^2*(e*(26/25)) := by
    have e2 : e^2 ≤ 1/25 := by nlinarith
    have : t*(1+e^2) ≤ 26/25 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ e^2*t^2 by positivity)
    nlinarith
  nlinarith

theorem Cdata.Q2_lo (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1/q)*t^2 + (1-1/q)*(1/q)^2*t^4 ≤ Qf q c 2 t := by
  have hq : 0 < q := by linarith [D.hq]
  refine le_trans (le_of_eq ?_) (D.Q_lower le_rfl ht ht1)
  norm_num
  field_simp

theorem Cdata.Q3_lo (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) : (1/q)^2*t^3 ≤ Qf q c 3 t := by
  have hq : 0 < q := by linarith [D.hq]
  have := D.Q_lower (j := 3) (by norm_num) ht ht1
  rw [(pow_e hq t).2.1] at this
  have h1 : 1 ≤ q := by linarith [D.hq]
  have : 0 ≤ (q^2-q)*(t/q)^(2*3) := mul_nonneg (by nlinarith) (by positivity)
  linarith

/-- `b_2` -/
theorem Cdata.b2 (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (-(1/q)+(2-1/q)*(1/q)^2*t^2)*t^2 ≤ Nf q c 2 t + Rf q c t^2 := by
  have hq : 0 < q := by linarith [D.hq]
  have h := D.N2_lower ht ht1
  have h1 := D.R_lower ht ht1
  have h2 := D.Q2_lo ht ht1
  have e1 : (q^2-q)*(t/q)^4 = (1-1/q)*(1/q)^2*t^4 := by field_simp
  rw [(pow_e hq t).1, e1] at h
  obtain ⟨he0, he⟩ := D.he
  generalize 1/q = e at *
  have h3 : e*t^2 ≤ Rf q c t := by
    have : 0 ≤ (1-e)*e^2*t^4 := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    linarith
  have h4 : (e*t^2)^2 ≤ Rf q c t^2 := by gcongr
  nlinarith

/-- `b_3` -/
theorem Cdata.b3 (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    -(((2+8*(1/q))*(1/q)^2*t)*t^3) ≤ Nf q c 3 t - 2 * Rf q c t * Qf q c 2 t := by
  have h := D.N_lower (j := 3) le_rfl ht ht1
  have h1 := D.R_up ht ht1
  have h2 := D.Q2_up ht ht1
  have h3 := D.Q_nonneg 2 ht
  obtain ⟨he0, he⟩ := D.he
  have h4 : Rf q c t * Qf q c 2 t ≤ ((1/q) * t^2 * (1 + 47/20*(1/q))) * ((1/q) * t^2 * (1 + 21/20*(1/q))) :=
    mul_le_mul h1 h2 h3 (by positivity)
  push_cast at h
  generalize 1/q = e at *
  have h5 : (1 + 47/20*e)*(1+21/20*e) ≤ 1+4*e := by nlinarith
  have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ e^2*t^4 by positivity)
  nlinarith

/-- `b_4` -/
theorem Cdata.b4 (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1-(1/q)/2)*(1/q)^2)*t^4 ≤ Nf q c 4 t - 2 * Rf q c t * Qf q c 3 t + Qf q c 2 t^2 := by
  have hq : 0 < q := by linarith [D.hq]
  have h := D.N_lower (j := 4) (by norm_num) ht ht1
  have h1 := D.R_up ht ht1
  have h2 := D.Q3_up ht ht1
  have h3 := D.Q_nonneg 3 ht
  have hl := D.Q2_lo ht ht1
  rw [(pow_e hq t).2.2.1] at h
  obtain ⟨he0, he⟩ := D.he
  have h4 : Rf q c t * Qf q c 3 t ≤ ((1/q) * t^2 * (1 + 47/20*(1/q))) * ((1/q)^2 * t^3 * (1 + (1/q)^2)) :=
    mul_le_mul h1 h2 h3 (by positivity)
  push_cast at h
  generalize 1/q = e at *
  have h5 : (e*t^2 + (1-e)*e^2*t^4)^2 ≤ Qf q c 2 t^2 := by
    have : 0 ≤ (1-e)*e^2*t^4 := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    gcongr
  have h6 : (1 + 47/20*e)*(1+e^2) ≤ 153/100 := by nlinarith [pow_pos he0 2, pow_pos he0 3]
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ e^3*t^5 by positivity)
  -- remains: e^3 t^4 (1/2 ... )
  have h8 : 0 ≤ e^3*t^4*(3/2 + 2*(1-e)*t^2 - 153/50*t) := by
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg (t-1), sq_nonneg (t - 24/25)]
  have h9 : 0 ≤ ((1-e)*e^2*t^4)^2 := sq_nonneg _
  nlinarith

/-- `b_5` -/
theorem Cdata.b5 (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (9/5*(1/q)^3)*t^5 ≤ Nf q c 5 t - 2 * Rf q c t * Qf q c 4 t + 2 * Qf q c 2 t * Qf q c 3 t := by
  have hq : 0 < q := by linarith [D.hq]
  have h := D.N_lower (j := 5) (by norm_num) ht ht1
  have h1 := D.R_up ht ht1
  have h2 := D.Q4_up ht ht1
  have h3 := D.Q_nonneg 4 ht
  have hl := D.Q2_lo ht ht1
  have hl3 := D.Q3_lo ht ht1
  rw [(pow_e hq t).2.2.2] at h
  obtain ⟨he0, he⟩ := D.he
  have h4 : Rf q c t * Qf q c 4 t ≤ ((1/q) * t^2 * (1 + 47/20*(1/q))) * ((1/q)^3 * t^4 * (1 + (1/q)^2)) :=
    mul_le_mul h1 h2 h3 (by positivity)
  push_cast at h
  generalize 1/q = e at *
  have h5 : (e*t^2 + (1-e)*e^2*t^4)*(e^2*t^3) ≤ Qf q c 2 t * Qf q c 3 t := by
    have : 0 ≤ (1-e)*e^2*t^4 := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    exact mul_le_mul hl hl3 (by positivity) (by linarith [show 0 ≤ e*t^2 by positivity])
  have h6 : (1 + 47/20*e)*(1+e^2) ≤ 153/100 := by nlinarith [pow_pos he0 2, pow_pos he0 3]
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ e^4*t^6 by positivity)
  have h8 : 0 ≤ e^3*t^5*(1/5 + 2*e + 2*(1-e)*e*t^2 - 153/50*e*t) := by
    apply mul_nonneg (by positivity)
    have : 0 ≤ 2 + 2*(1-e)*t^2 - 153/50*t := by nlinarith [sq_nonneg (t-1), mul_nonneg (sub_nonneg.2 he) (sq_nonneg t), sq_nonneg (t-24/25)]
    nlinarith [mul_nonneg he0.le this]
  nlinarith

/-- `b_i`, `i ≥ 5`, coarse: `R Q_{i-1} ≤ Q_2 Q_{i-2}`. -/
theorem Cdata.cross (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) {i : ℕ} (hi : 2 ≤ i) :
    Rf q c t * Qf q c (i+1) t ≤ Qf q c 2 t * Qf q c i t := by
  have hq : 0 < q := by linarith [D.hq]
  have h1 := D.R_up ht ht1
  have h2 := D.Q_succ hi ht ht1
  have h3 := D.Q2_lo ht ht1
  have h4 := D.Q_nonneg i ht
  have h5 := D.Q_nonneg (i+1) ht
  obtain ⟨he0, he⟩ := D.he
  have e1 : t/q = (1/q)*t := by ring
  rw [e1] at h2
  have h6 : Rf q c t * Qf q c (i+1) t ≤ ((1/q) * t^2 * (1 + 47/20*(1/q))) * ((1/q)*t*Qf q c i t) :=
    mul_le_mul h1 h2 h5 (by positivity)
  generalize 1/q = e at *
  refine h6.trans ?_
  have h7 : e*t^2*(1+47/20*e)*(e*t) ≤ e*t^2 := by
    have : (1+47/20*e)*(e*t) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ht1 he0.le]
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ e*t^2 by positivity)]
  have h8 : 0 ≤ (1-e)*e^2*t^4 := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  calc _ = (e*t^2*(1+47/20*e)*(e*t)) * Qf q c i t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h4


theorem tsum_lin {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => (a + b*n) * w^n) (a/(1-w) + b*(w/(1-w)^2)) := by
  have e1 := (hasSum_geometric_of_lt_one h0 h1).mul_left a
  have e2 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := w) (by rwa [Real.norm_of_nonneg h0])).mul_left b
  have := e1.add e2
  rw [div_eq_mul_inv]
  have e : (fun n : ℕ => (a + b*n) * w^n) = fun n : ℕ => a * w^n + b * (n * w^n) := by funext n; ring
  rw [e]; exact this

theorem Cdata.N_upper_tail (D : Cdata q c) {j m : ℕ} (hj : 2 ≤ j) (hm : 3 ≤ m*j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑' n : ℕ, (((n+m:ℕ):ℝ)*(j:ℝ) - 3) * (c (n+m) * (t/q)^((n+m)*j)) ≤
      (q*(t/q)^j)^m * ((m*j-3)/(1-q*(t/q)^j) + j*(q*(t/q)^j/(1-q*(t/q)^j)^2)) := by
  have hq : 0 < q := by linarith [D.hq]
  have hw := D.w_lt hj ht ht1
  have hw0 : 0 ≤ q * (t/q)^j := by positivity
  have hs := (tsum_lin hw0 (by linarith) ((m:ℝ)*j-3) j).mul_left ((q*(t/q)^j)^m)
  rw [← hs.tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff m).2 (D.summN hj ht ht1)) hs.summable
  have h1 := D.term_le (j := j) ht (n+m)
  have h3 : (3:ℝ) ≤ m*j := by exact_mod_cast hm
  have h2 : 0 ≤ ((n+m:ℕ):ℝ)*(j:ℝ) - 3 := by
    push_cast
    have : (0:ℝ) ≤ n*j := by positivity
    linarith
  calc _ ≤ (((n+m:ℕ):ℝ)*(j:ℝ) - 3) * (q*(t/q)^j)^(n+m) := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by push_cast; rw [pow_add]; ring

theorem Cdata.N2_upper (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Nf q c 2 t ≤ -(5/8)*(q*(t/q)^2) := by
  have hq : 0 < q := by linarith [D.hq]
  have hw := D.w_lt le_rfl ht ht1
  have hw0 : 0 ≤ q * (t/q)^2 := by positivity
  rw [D.Nf_eq le_rfl ht ht1, ← (D.summN le_rfl ht ht1).sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0, D.c1]
  have h := D.N_upper_tail (j := 2) (m := 2) le_rfl (by norm_num) ht ht1
  norm_num at h ⊢
  generalize q*(t/q)^2 = w at *
  rw [← one_div] at h
  have h1 : w^2*(1/(1-w) + 2*(w/(1-w)^2)) ≤ 3/8*w := by
    have e : w^2*(1/(1-w) + 2*(w/(1-w)^2)) = w*(w*(1+w)/(1-w)^2) := by
      have : 1 - w ≠ 0 := by linarith
      field_simp; ring
    rw [e, mul_comm (3/8:ℝ) w]
    apply mul_le_mul_of_nonneg_left _ hw0
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  linarith

theorem Cdata.N_upper (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) (i : ℕ) :
    Nf q c (i+3) t ≤ (q*(t/q)^2) * ((5/4*i + 1/4*(i+3)) * (1/5)^(i+1)) := by
  have hq : 0 < q := by linarith [D.hq]
  have hj : 2 ≤ i+3 := by omega
  have hw := D.w_lt hj ht ht1
  have hw0 : 0 ≤ q * (t/q)^(i+3) := by positivity
  have hx0 : 0 ≤ t/q := by positivity
  have hx : t/q ≤ 1/5 := by rw [div_le_iff₀ hq]; linarith [D.hq]
  have hW := D.w_lt le_rfl ht ht1
  have hW0 : 0 ≤ q*(t/q)^2 := by positivity
  have hwW : q*(t/q)^(i+3) ≤ (q*(t/q)^2) * (1/5)^(i+1) := by
    have : (t/q)^(i+1) ≤ (1/5)^(i+1) := by gcongr
    calc q*(t/q)^(i+3) = (q*(t/q)^2)*(t/q)^(i+1) := by ring
      _ ≤ _ := by gcongr
  rw [D.Nf_eq hj ht ht1, ← (D.summN hj ht ht1).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0]
  have h := D.N_upper_tail (j := i+3) (m := 1) hj (by omega) ht ht1
  push_cast at h ⊢
  simp only [zero_mul, mul_zero, zero_add, one_mul, pow_one] at h ⊢
  refine h.trans ?_
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hw25 : q*(t/q)^(i+3) ≤ 1/25 := by
    have : (1/5:ℝ)^(i+1) ≤ 1/5 := by
      calc (1/5:ℝ)^(i+1) ≤ (1/5)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/5 := by norm_num
    nlinarith
  generalize q*(t/q)^(i+3) = w at *
  have h1 : ((i:ℝ)+3-3)/(1-w) ≤ 5/4*i := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : ((i:ℝ)+3)*(w/(1-w)^2) ≤ 1/4*((i:ℝ)+3) := by
    have : w/(1-w)^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    nlinarith
  calc w * (((i:ℝ)+3-3)/(1-w) + (i+3)*(w/(1-w)^2)) ≤ w * (5/4*i + 1/4*(i+3)) := by gcongr
    _ ≤ ((q*(t/q)^2) * (1/5)^(i+1)) * (5/4*i + 1/4*(i+3)) := by gcongr
    _ = _ := by ring

theorem Cdata.summN_all (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) : Summable fun j => Nf q c (j+2) t := by
  have hq : 0 < q := by linarith [D.hq]
  rw [← summable_nat_add_iff 1]
  have hs := (tsum_lin (w := 1/5) (by norm_num) (by norm_num) (3/4) (3/2)).summable.mul_left ((q*(t/q)^2) * (1/5))
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => (D.N_upper ht ht1 i).trans (le_of_eq ?_)) hs
  · have := D.N_lower (j := i+1+2) (by omega) ht ht1
    have h2 : (0:ℝ) ≤ ((i+1+2:ℕ):ℝ) - 3 := by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    exact le_trans (by positivity) this
  · rw [pow_succ]; ring

theorem Cdata.summR1 (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) : Summable fun j => Q1f q c (j+2) t := by
  refine ((D.summN_all ht ht1).add ((D.summR ht ht1).mul_left 3)).congr fun j => ?_
  unfold Nf; ring

/-- `b_1` -/
theorem Cdata.b1 (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) : R1f q c t ≤ 3 * Rf q c t := by
  have hq : 0 < q := by linarith [D.hq]
  have hW0 : 0 ≤ q*(t/q)^2 := by positivity
  have e : R1f q c t - 3 * Rf q c t = ∑' j, Nf q c (j+2) t := by
    unfold R1f Rf Nf
    rw [← tsum_mul_left, ← (D.summR1 ht ht1).tsum_sub ((D.summR ht ht1).mul_left 3)]
  have h1 : ∑' j, Nf q c (j+2) t ≤ 0 := by
    rw [(D.summN_all ht ht1).tsum_eq_zero_add]
    have hl := tsum_lin (w := 1/5) (by norm_num) (by norm_num) (3/4) (3/2)
    have hs := hl.mul_left ((q*(t/q)^2) * (1/5))
    have h2 : ∑' j, Nf q c (j+1+2) t ≤ (q*(t/q)^2) * (1/5) * ((3/4)/(1-1/5) + 3/2*((1/5)/(1-1/5)^2)) := by
      rw [← hs.tsum_eq]
      refine Summable.tsum_le_tsum (fun i => (D.N_upper ht ht1 i).trans (le_of_eq ?_))
        ((summable_nat_add_iff 1).2 (D.summN_all ht ht1)) hs.summable
      rw [pow_succ]; ring
    have h3 := D.N2_upper ht ht1
    norm_num at h2 h3 ⊢
    linarith
  linarith

end OMA.C62

end MBd

section MSer
open Set Filter Topology
namespace OMA.C62

/-! ### power series over an arbitrary index type -/

theorem ps_summable_deg {V : Type*} (g : V → ℕ) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hs : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable fun v => c v * s^(g v)) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    Summable fun v => (g v : ℝ) * (c v * t^(g v)) := by
  -- `g t^g ≤ C s^g` with `s = (t+1)/2`
  obtain ⟨s, hs1, hs2⟩ : ∃ s, t < s ∧ s < 1 := exists_between ht1
  have hs0 : 0 < s := lt_of_le_of_lt ht hs1
  have hr : t/s < 1 := (div_lt_one hs0).2 hs1
  have hr0 : 0 ≤ t/s := by positivity
  have hb := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := t/s) (by rwa [Real.norm_of_nonneg hr0])).tendsto_atTop_zero
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) ((hs s hs0.le hs2).mul_left C)
  · have := hc v; positivity
  · have h1 : (g v : ℝ)^1 * (t/s)^(g v) ≤ C := hC ⟨g v, rfl⟩
    rw [pow_one, div_pow] at h1
    have h2 : 0 < s^(g v) := by positivity
    have h3 : (g v : ℝ) * t^(g v) ≤ C * s^(g v) := by
      have := mul_le_mul_of_nonneg_right h1 h2.le
      calc (g v : ℝ) * t^(g v) = g v * (t^(g v)/s^(g v)) * s^(g v) := by field_simp
        _ ≤ _ := this
    calc (g v : ℝ) * (c v * t^(g v)) = c v * (g v * t^(g v)) := by ring
      _ ≤ c v * (C * s^(g v)) := mul_le_mul_of_nonneg_left h3 (hc v)
      _ = _ := by ring

theorem ps_hasDerivAt {V : Type*} (g : V → ℕ) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hs : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable fun v => c v * s^(g v)) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun t => ∑' v, c v * t^(g v)) ((∑' v, (g v : ℝ) * (c v * t^(g v)))/t) t := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s, t < s ∧ s < 1 := exists_between ht1
  have hs0 : 0 < s := ht.trans hs1
  have hu : Summable fun v => (g v : ℝ) * (c v * s^(g v)) / s :=
    (ps_summable_deg g c hc hs hs0.le hs2).div_const s
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun v t => c v * t^(g v))
    (g' := fun v t => c v * ((g v : ℝ) * t^(g v - 1))) (t := Ioo 0 s) hu isOpen_Ioo isPreconnected_Ioo
    (fun v y _ => (hasDerivAt_pow (g v) y).const_mul (c v))
    (fun v y hy => by
      have hy0 : 0 ≤ y := hy.1.le
      have := hc v
      rw [Real.norm_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos (g v) with h0 | h0
      · simp [h0]
      · have e : s^(g v) = s^(g v - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel h0]
        rw [e]
        have h1 : y^(g v - 1) ≤ s^(g v - 1) := by gcongr; exact hy.2.le
        calc c v * ((g v:ℝ) * y^(g v - 1)) ≤ c v * ((g v:ℝ) * s^(g v - 1)) := by gcongr
          _ = _ := by field_simp)
    (y₀ := t) ⟨ht, hs1⟩ (hs t ht.le ht1) ⟨ht, hs1⟩
  refine hd.congr_deriv ?_
  rw [← tsum_div_const]
  refine tsum_congr fun v => ?_
  rcases Nat.eq_zero_or_pos (g v) with h0 | h0
  · simp [h0]
  · have e : t^(g v) = t^(g v - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel h0]
    rw [e]; field_simp

variable {q : ℝ} {c : ℕ → ℝ} {t : ℝ}

theorem rew (hq : 0 < q) (n j : ℕ) (s : ℝ) : c n * (s/q)^(n*j) = (c n * (1/q)^(n*j)) * s^(n*j) := by
  rw [div_eq_mul_one_div, mul_pow]; ring

theorem Cdata.Q_hasDerivAt (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (Qf q c j) (Q1f q c j t / t) t := by
  have hq : 0 < q := by linarith [D.hq]
  have h := ps_hasDerivAt (fun n : ℕ => n*j) (fun n => c n * (1/q)^(n*j))
    (fun n => mul_nonneg (D.nonneg n) (by positivity))
    (fun s hs hs1 => (D.summ hj hs hs1.le).congr fun n => rew hq n j s) ht ht1
  have e1 : Qf q c j = fun t => ∑' n, (c n * (1/q)^(n*j)) * t^(n*j) := by
    funext s; exact tsum_congr fun n => rew hq n j s
  rw [e1]
  refine h.congr_deriv ?_
  congr 1
  exact tsum_congr fun n => by rw [rew hq n j t]; push_cast; ring

theorem Cdata.summProd (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable fun x : ℕ × ℕ => c x.2 * (t/q)^(x.2*(x.1+2)) := by
  have hq : 0 < q := by linarith [D.hq]
  have h0 : 0 ≤ fun x : ℕ × ℕ => c x.2 * (t/q)^(x.2*(x.1+2)) := fun x =>
    mul_nonneg (D.nonneg x.2) (pow_nonneg (div_nonneg ht hq.le) _)
  refine (summable_prod_of_nonneg h0).2 ⟨fun j => D.summ (j := j+2) (Nat.le_add_left 2 j) ht ht1, ?_⟩
  have h1 := D.summR ht ht1
  simp only [Qf] at h1
  exact h1

theorem Cdata.R_hasDerivAt (D : Cdata q c) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (Rf q c) (R1f q c t / t) t := by
  have hq : 0 < q := by linarith [D.hq]
  have hsum : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable fun x : ℕ × ℕ => (c x.2 * (1/q)^(x.2*(x.1+2))) * s^(x.2*(x.1+2)) :=
    fun s hs hs1 => (D.summProd hs hs1.le).congr fun x => rew hq _ _ s
  have h := ps_hasDerivAt (fun x : ℕ × ℕ => x.2*(x.1+2)) (fun x => c x.2 * (1/q)^(x.2*(x.1+2)))
    (fun n => mul_nonneg (D.nonneg _) (by positivity)) hsum ht ht1
  have e1 : Set.EqOn (Rf q c) (fun t => ∑' x : ℕ × ℕ, (c x.2 * (1/q)^(x.2*(x.1+2))) * t^(x.2*(x.1+2))) (Ioo 0 1) := by
    intro s hs
    have := (hsum s hs.1.le hs.2).tsum_prod
    simp only at this ⊢
    rw [this]
    exact tsum_congr fun j => tsum_congr fun n => rew hq _ _ s
  have h2 := h.congr_of_eventuallyEq (e1.eventuallyEq_of_mem (Ioo_mem_nhds ht ht1))
  refine h2.congr_deriv ?_
  congr 1
  have := (ps_summable_deg (fun x : ℕ × ℕ => x.2*(x.1+2)) (fun x => c x.2 * (1/q)^(x.2*(x.1+2)))
    (fun n => mul_nonneg (D.nonneg _) (by positivity)) hsum ht.le ht1).tsum_prod
  rw [this]
  exact tsum_congr fun j => tsum_congr fun n => by simp only []; rw [rew hq n (j+2) t]; push_cast; ring

/-! ### more bounds -/

theorem Cdata.Q_le (D : Cdata q c) {j : ℕ} (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c j t ≤ q*(t/q)^j + 5/4*(q*(t/q)^j)^2 := by
  have hq : 0 < q := by linarith [D.hq]
  have hw := D.w_lt hj ht ht1
  have hw0 : 0 ≤ q * (t/q)^j := by positivity
  unfold Qf
  rw [← (D.summ hj ht ht1).sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.c0, D.c1]
  have h1 : ∑' n, c (n+2) * (t/q)^((n+2)*j) ≤ ∑' n, (q * (t/q)^j)^2 * (q * (t/q)^j)^n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 2).2 (D.summ hj ht ht1))
      ((summable_geometric_of_lt_one hw0 (by linarith)).mul_left _)
    refine (D.term_le ht (n+2)).trans (le_of_eq (by rw [pow_add]; ring))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0 (by linarith)] at h1
  have h2 : (1 - q * (t/q)^j)⁻¹ ≤ 5/4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (q * (t/q)^j)^2 by positivity)
  have e1 : (t/q)^(1*j) = (t/q)^j := by rw [one_mul]
  rw [e1]
  linarith

theorem Cdata.Q_le_pow (D : Cdata q c) (i : ℕ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Qf q c (i+2) t ≤ (1/4)*t^2 * (t/5)^i := by
  have hq : 0 < q := by linarith [D.hq]
  have h1 := D.Q_geom ht ht1 2 i le_rfl
  have h2 := D.Q2_up ht ht1
  obtain ⟨he0, he⟩ := D.he
  have h3 : t/q ≤ t/5 := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div t 5]; gcongr
  have h4 : Qf q c 2 t ≤ (1/4)*t^2 := by
    generalize 1/q = e at *
    have : e*(1+21/20*e) ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  rw [add_comm i 2]
  calc Qf q c (2+i) t ≤ (t/q)^i * Qf q c 2 t := h1
    _ ≤ (t/5)^i * ((1/4)*t^2) := by
        have := D.Q_nonneg 2 ht
        gcongr
    _ = _ := by ring

theorem Cdata.R_le (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) : Rf q c t ≤ t^2 := by
  have h := D.R_up ht ht1
  obtain ⟨he0, he⟩ := D.he
  generalize 1/q = e at *
  have : e*(1+47/20*e) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]

theorem Cdata.R_pos (D : Cdata q c) (ht : 0 < t) (ht1 : t ≤ 1) : 0 < Rf q c t := by
  have h1 := D.R_lower ht.le ht1
  have h2 := D.Q2_lo ht.le ht1
  obtain ⟨he0, he⟩ := D.he
  generalize 1/q = e at *
  have : 0 ≤ (1-e)*e^2*t^4 := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  have : 0 < e*t^2 := by positivity
  linarith

/-- `∑ 2^j Q_j ≤ (5/3) t^2` -/
theorem Cdata.sum_two_pow (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) (M : ℕ) :
    ∑ i ∈ Finset.range M, (2:ℝ)^(i+2) * Qf q c (i+2) t ≤ 5/3*t^2 := by
  have hs := (hasSum_geometric_of_lt_one (r := (2/5:ℝ)) (by norm_num) (by norm_num)).mul_left (t^2)
  have h1 : ∀ i ∈ Finset.range M, (2:ℝ)^(i+2) * Qf q c (i+2) t ≤ t^2*(2/5)^i := by
    intro i _
    have := D.Q_le_pow i ht ht1
    have h5 : (t/5)^i ≤ (1/5)^i := by gcongr
    calc (2:ℝ)^(i+2) * Qf q c (i+2) t ≤ 2^(i+2) * ((1/4)*t^2*(1/5)^i) := by
          refine mul_le_mul_of_nonneg_left (this.trans ?_) (by positivity)
          gcongr
      _ = t^2*(2/5)^i := by
          rw [show (2/5:ℝ) = 2*(1/5) by norm_num, mul_pow]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  refine (hs.summable.sum_le_tsum _ (fun i _ => by positivity)).trans ?_
  rw [hs.tsum_eq]; apply le_of_eq; norm_num; ring

/-- `S(q) < 1`, partial sums -/
theorem Cdata.S_bound (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) (M : ℕ) :
    ∑ i ∈ Finset.range M, ((2:ℝ)^(i+2) - 2) * Qf q c (i+2) t ≤ 19/20 := by
  have hq : 0 < q := by linarith [D.hq]
  have g1 := (hasSum_geometric_of_lt_one (r := (2/5:ℝ)) (by norm_num) (by norm_num)).mul_left (4/5:ℝ)
  have g2 := (hasSum_geometric_of_lt_one (r := (1/5:ℝ)) (by norm_num) (by norm_num)).mul_left (2/5:ℝ)
  have g3 := (hasSum_geometric_of_lt_one (r := (2/25:ℝ)) (by norm_num) (by norm_num)).mul_left (5/4*4/25:ℝ)
  have g4 := (hasSum_geometric_of_lt_one (r := (1/25:ℝ)) (by norm_num) (by norm_num)).mul_left (5/4*2/25:ℝ)
  have hs := (g1.sub g2).add (g3.sub g4)
  have h2i : ∀ i : ℕ, (2:ℝ) ≤ 2^(i+2) := fun i => by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^(i+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm : ∀ i : ℕ, 4/5*(2/5:ℝ)^i - 2/5*(1/5)^i + (5/4*4/25*(2/25)^i - 5/4*2/25*(1/25)^i)
      = ((2:ℝ)^(i+2) - 2) * ((1/5)^(i+1) + 5/4*((1/5)^(i+1))^2) := by
    intro i
    rw [show (2/5:ℝ) = 2*(1/5) by norm_num, show (2/25:ℝ) = 2*((1/5)*(1/5)) by norm_num,
      show (1/25:ℝ) = (1/5)*(1/5) by norm_num]
    simp only [mul_pow, pow_succ]
    ring
  have h1 : ∀ i ∈ Finset.range M, ((2:ℝ)^(i+2) - 2) * Qf q c (i+2) t ≤
      4/5*(2/5:ℝ)^i - 2/5*(1/5)^i + (5/4*4/25*(2/25)^i - 5/4*2/25*(1/25)^i) := by
    intro i _
    rw [hterm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [h2i i])
    have hw : q*(t/q)^(i+2) ≤ (1/5)^(i+1) := by
      have hx : t/q ≤ 1/5 := by rw [div_le_iff₀ hq]; linarith [D.hq]
      have e : q*(t/q)^(i+2) = t*(t/q)^(i+1) := by rw [pow_succ']; field_simp
      rw [e]
      have : (t/q)^(i+1) ≤ (1/5)^(i+1) := by gcongr
      have h0 : 0 ≤ (t/q)^(i+1) := by positivity
      nlinarith
    have hw0 : 0 ≤ q*(t/q)^(i+2) := by positivity
    refine (D.Q_le (by omega) ht ht1).trans ?_
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  refine (hs.summable.sum_le_tsum _ (fun i _ => ?_)).trans ?_
  · rw [hterm]
    exact mul_nonneg (by linarith [h2i i]) (by positivity)
  · rw [hs.tsum_eq]; norm_num

/-- strict `b_1` -/
theorem Cdata.b1_pos (D : Cdata q c) (ht : 0 < t) (ht1 : t ≤ 1) : R1f q c t < 3 * Rf q c t := by
  have hq : 0 < q := by linarith [D.hq]
  have hW0 : 0 < q*(t/q)^2 := by positivity
  have e : R1f q c t - 3 * Rf q c t = ∑' j, Nf q c (j+2) t := by
    unfold R1f Rf Nf
    rw [← tsum_mul_left, ← (D.summR1 ht.le ht1).tsum_sub ((D.summR ht.le ht1).mul_left 3)]
  have h1 : ∑' j, Nf q c (j+2) t < 0 := by
    rw [(D.summN_all ht.le ht1).tsum_eq_zero_add]
    have hl := tsum_lin (w := 1/5) (by norm_num) (by norm_num) (3/4) (3/2)
    have hs := hl.mul_left ((q*(t/q)^2) * (1/5))
    have h2 : ∑' j, Nf q c (j+1+2) t ≤ (q*(t/q)^2) * (1/5) * ((3/4)/(1-1/5) + 3/2*((1/5)/(1-1/5)^2)) := by
      rw [← hs.tsum_eq]
      refine Summable.tsum_le_tsum (fun i => (D.N_upper ht.le ht1 i).trans (le_of_eq ?_))
        ((summable_nat_add_iff 1).2 (D.summN_all ht.le ht1)) hs.summable
      rw [pow_succ]; ring
    have h3 := D.N2_upper ht.le ht1
    norm_num at h2 h3 ⊢
    linarith
  linarith

end OMA.C62

end MSer

section MCert
namespace OMA.C62
theorem aux8 (u w : ℝ) (hu : 0 ≤ u) (h : 5*u^2 ≤ w) :
    0 ≤ 2 - 7/8*w + 63/40*u^2 - (21/16+21/20)*(u*w) + 105/256*(9/10)*w^2 + 189/512*(u*w^2) := by
  nlinarith [sq_nonneg (w-5/2), sq_nonneg (w - 4), sq_nonneg (u-7/10), sq_nonneg (w-3-u), mul_nonneg hu (sq_nonneg (w-3)), mul_nonneg hu (sq_nonneg (w-4)),mul_nonneg hu (sq_nonneg (w-5/2)), mul_nonneg hu (sub_nonneg.2 h), sq_nonneg (u*w-2), sq_nonneg (w-4*u), sq_nonneg (w-3*u)]

/- moment certificate, k = 8; s = z t -/
theorem cert8 (e t s : ℝ) (he0 : 0 < e) (he : e ≤ 1/5) (ht0 : 0 ≤ t) (ht : t ≤ 1) (hs : 0 ≤ s) :
    0 ≤ 2 + 7/8*(-e+(2-e)*e^2*t^2)*s^2 - 21/32*((2+8*e)*e^2*t)*s^3 + 105/256*((1-e/2)*e^2)*s^4 + 105/512*(9/5*e^3)*s^5 := by
  -- t^2 >= 2t-1, then linear in t
  have h0 : 0 ≤ 2 + 7/8*(-e-(2-e)*e^2)*s^2 + 105/256*((1-e/2)*e^2)*s^4 := by
    have j1 : 0 ≤ e*s^2*(1/5-e) := mul_nonneg (by positivity) (sub_nonneg.2 he)
    have j2 : 0 ≤ e^2*s^4*(1/5-e) := mul_nonneg (by positivity) (sub_nonneg.2 he)
    have j3 : 0 ≤ e^3*s^2 := by positivity
    nlinarith [sq_nonneg (e*s^2 - 2), sq_nonneg (e*s^2-3)]
  have h1 : 0 ≤ 2 + 7/8*(-e+(2-e)*e^2)*s^2 - 21/32*((2+8*e)*e^2)*s^3 + 105/256*((1-e/2)*e^2)*s^4 + 105/512*(9/5*e^3)*s^5 := by
    have hw : 5*(e*s)^2 ≤ e*s^2 := by
      have := mul_nonneg (mul_nonneg he0.le (sub_nonneg.2 he)) (sq_nonneg s)
      nlinarith
    have h := aux8 (e*s) (e*s^2) (by positivity) hw
    have i1 : 0 ≤ 7/8*e^2*s^2*(1/5-e) := mul_nonneg (by positivity) (sub_nonneg.2 he)
    have i2 : 0 ≤ 21/4*e^2*s^3*(1/5-e) := mul_nonneg (by positivity) (sub_nonneg.2 he)
    have i3 : 0 ≤ 105/256*(1/2)*e^2*s^4*(1/5-e) := mul_nonneg (by positivity) (sub_nonneg.2 he)
    nlinarith
  have key : 2 + 7/8*(-e+(2-e)*e^2*t^2)*s^2 - 21/32*((2+8*e)*e^2*t)*s^3 + 105/256*((1-e/2)*e^2)*s^4 + 105/512*(9/5*e^3)*s^5
     = (1-t)*(2 + 7/8*(-e-(2-e)*e^2)*s^2 + 105/256*((1-e/2)*e^2)*s^4 + 105/512*(9/5*e^3)*s^5) + t*(2 + 7/8*(-e+(2-e)*e^2)*s^2 - 21/32*((2+8*e)*e^2)*s^3 + 105/256*((1-e/2)*e^2)*s^4 + 105/512*(9/5*e^3)*s^5) + 7/8*(2-e)*e^2*s^2*(t-1)^2 := by ring
  rw [key]
  have : 0 ≤ 105/512*(9/5*e^3)*s^5 := by positivity
  have a1 := mul_nonneg (sub_nonneg.2 ht) (add_nonneg h0 this)
  have a2 := mul_nonneg ht0 h1
  have a3 : 0 ≤ 7/8*(2-e)*e^2*s^2*(t-1)^2 := by
    have : 0 ≤ 2-e := by linarith
    positivity
  linarith

/-- the case `k ≥ 8`: `a_i = h_{k-i}`. -/
theorem bh8 (e t a0 a1 a2 a3 a4 a5 : ℝ) (he0 : 0 < e) (he : e ≤ 1/5) (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (p0 : 0 < a0) (p1 : 0 < a1) (p2 : 0 < a2) (p3 : 0 < a3) (p4 : 0 < a4) (p5 : 0 < a5)
    (l1 : 7*a1^2 ≤ 8*a0*a2) (l2 : 6*a2^2 ≤ 7*a1*a3) (l3 : 5*a3^2 ≤ 6*a2*a4) (l4 : 4*a4^2 ≤ 5*a3*a5) :
    0 ≤ 2*a0 + (-e+(2-e)*e^2*t^2)*t^2*a2 - ((2+8*e)*e^2*t)*t^3*a3 + ((1-e/2)*e^2)*t^4*a4 + (9/5*e^3)*t^5*a5 := by
  obtain ⟨y, hy⟩ : ∃ y, y = a3/a2 := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ div_pos p3 p2
  have e3 : a3 = y*a2 := by rw [hy]; field_simp
  have e4 : 5/6*y^2*a2 ≤ a4 := by
    rw [e3] at l3
    have : a2*(5*y^2*a2) ≤ a2*(6*a4) := by nlinarith
    have := le_of_mul_le_mul_left this p2
    linarith
  have e5 : 5/9*y^3*a2 ≤ a5 := by
    have h1 : 4*(5/6*y^2*a2)^2 ≤ 4*a4^2 := by gcongr
    have : (y*a2)*(4*(25/36)*y^3*a2) ≤ (y*a2)*(5*a5) := by rw [e3] at l4; nlinarith
    have := le_of_mul_le_mul_left this (mul_pos hy0 p2)
    linarith
  have e1 : 6/7*a2 ≤ a1*y := by
    have : a2*(6*a2) ≤ a2*(7*(a1*y)) := by rw [e3] at l2; nlinarith
    have := le_of_mul_le_mul_left this p2
    linarith
  have e0 : 9/14*a2 ≤ a0*y^2 := by
    have h1 : (6/7*a2)^2 ≤ (a1*y)^2 := by gcongr
    have : a2*(7*(36/49)*a2) ≤ a2*(8*(a0*y^2)) := by nlinarith [mul_le_mul_of_nonneg_right l1 (sq_nonneg y)]
    have := le_of_mul_le_mul_left this p2
    linarith
  have hc := mul_nonneg p2.le (cert8 e t (4*t*y/3) he0 he ht0 ht (by positivity))
  have t4 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ ((1-e/2)*e^2)*t^4 from mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
  have t5 := mul_le_mul_of_nonneg_left e5 (show 0 ≤ 9/5*e^3*t^5 by positivity)
  have fin : 0 ≤ y^2*(2*a0 + (-e+(2-e)*e^2*t^2)*t^2*a2 - ((2+8*e)*e^2*t)*t^3*a3 + ((1-e/2)*e^2)*t^4*a4 + (9/5*e^3)*t^5*a5) := by
    have t4' := mul_le_mul_of_nonneg_left t4 (sq_nonneg y)
    have t5' := mul_le_mul_of_nonneg_left t5 (sq_nonneg y)
    rw [e3]
    nlinarith
  exact nonneg_of_mul_nonneg_right fin (by positivity)
/- generated by gen.py: Newton certificates, k=3..7.  H_i as polynomials in a=P1/t-1, d_j=P_j/t^j-e^(j-1) -/
set_option maxHeartbeats 4000000 in
theorem newt3b (e a d2 d3 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
  0 ≤ (2)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(2 - e) - e)*(a + 1) + (e^2*(-8*e - 2))*(1) := by
  have c0 : (0:ℝ) ≤ 1/3 := by norm_num
  have c1 : (0:ℝ) ≤ 1 := by norm_num
  have c2 : 0 ≤ -e^3 + 2*e^2 + 1 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c3 : (0:ℝ) ≤ 2/3 := by norm_num
  have c4 : 0 ≤ -9*e^3 + 2*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(2 - e) - e)*(a + 1) + (e^2*(-8*e - 2))*(1) = (1/3)*(a^3) + (1)*(a^2) + (1)*(a^1*d2^1) + (-e^3 + 2*e^2 + 1)*(a^1) + (1)*(d2^1) + (2/3)*(d3^1) + (-9*e^3 + 2*e^2/3 + 1/3)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^3) c0 (by positivity)
  have m1 := hh _ (a^2) c1 (by positivity)
  have m2 := hh _ (a^1*d2^1) c1 (by positivity)
  have m3 := hh _ (a^1) c2 (by positivity)
  have m4 := hh _ (d2^1) c1 (by positivity)
  have m5 := hh _ (d3^1) c3 (by positivity)
  have m6 := hh _ (1) c4 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6]

set_option maxHeartbeats 4000000 in
theorem newt3a (e a d2 d3 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
  0 ≤ (2)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (-e^2*(2 - e) - e)*(a + 1) := by
  have c0 : (0:ℝ) ≤ 1/3 := by norm_num
  have c1 : (0:ℝ) ≤ 1 := by norm_num
  have c2 : 0 ≤ e^3 - 2*e^2 + 1 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c3 : (0:ℝ) ≤ 2/3 := by norm_num
  have c4 : 0 ≤ e^3 - 4*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (-e^2*(2 - e) - e)*(a + 1) = (1/3)*(a^3) + (1)*(a^2) + (1)*(a^1*d2^1) + (e^3 - 2*e^2 + 1)*(a^1) + (1)*(d2^1) + (2/3)*(d3^1) + (e^3 - 4*e^2/3 + 1/3)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^3) c0 (by positivity)
  have m1 := hh _ (a^2) c1 (by positivity)
  have m2 := hh _ (a^1*d2^1) c1 (by positivity)
  have m3 := hh _ (a^1) c2 (by positivity)
  have m4 := hh _ (d2^1) c1 (by positivity)
  have m5 := hh _ (d3^1) c3 (by positivity)
  have m6 := hh _ (1) c4 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6]

set_option maxHeartbeats 4000000 in
theorem newt4b (e a d2 d3 d4 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) :
  0 ≤ (2)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(2 - e) - e)*(a^2/2 + a + d2/2 + e/2 + 1/2) + (e^2*(-8*e - 2))*(a + 1) + (e^2*(1 - e/2))*(1) := by
  have c0 : (0:ℝ) ≤ 1/12 := by norm_num
  have c1 : (0:ℝ) ≤ 1/3 := by norm_num
  have c2 : (0:ℝ) ≤ 1/2 := by norm_num
  have c3 : 0 ≤ -e^3/2 + e^2 + 1/2 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1 := by norm_num
  have c5 : (0:ℝ) ≤ 2/3 := by norm_num
  have c6 : 0 ≤ -9*e^3 + 2*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : (0:ℝ) ≤ 1/4 := by norm_num
  have c8 : 0 ≤ -e^4/2 - 15*e^3/2 + 5*e^2/12 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(2 - e) - e)*(a^2/2 + a + d2/2 + e/2 + 1/2) + (e^2*(-8*e - 2))*(a + 1) + (e^2*(1 - e/2))*(1) = (1/12)*(a^4) + (1/3)*(a^3) + (1/2)*(a^2*d2^1) + (-e^3/2 + e^2 + 1/2)*(a^2) + (1)*(a^1*d2^1) + (2/3)*(a^1*d3^1) + (-9*e^3 + 2*e^2/3 + 1/3)*(a^1) + (1/4)*(d2^2) + (-e^3/2 + e^2 + 1/2)*(d2^1) + (2/3)*(d3^1) + (1/2)*(d4^1) + (-e^4/2 - 15*e^3/2 + 5*e^2/12 + 1/12)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^4) c0 (by positivity)
  have m1 := hh _ (a^3) c1 (by positivity)
  have m2 := hh _ (a^2*d2^1) c2 (by positivity)
  have m3 := hh _ (a^2) c3 (by positivity)
  have m4 := hh _ (a^1*d2^1) c4 (by positivity)
  have m5 := hh _ (a^1*d3^1) c5 (by positivity)
  have m6 := hh _ (a^1) c6 (by positivity)
  have m7 := hh _ (d2^2) c7 (by positivity)
  have m8 := hh _ (d2^1) c3 (by positivity)
  have m9 := hh _ (d3^1) c5 (by positivity)
  have m10 := hh _ (d4^1) c2 (by positivity)
  have m11 := hh _ (1) c8 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]

set_option maxHeartbeats 4000000 in
theorem newt4a (e a d2 d3 d4 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) :
  0 ≤ (2)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (-e^2*(2 - e) - e)*(a^2/2 + a + d2/2 + e/2 + 1/2) + (e^2*(1 - e/2))*(1) := by
  have c0 : (0:ℝ) ≤ 1/12 := by norm_num
  have c1 : (0:ℝ) ≤ 1/3 := by norm_num
  have c2 : (0:ℝ) ≤ 1/2 := by norm_num
  have c3 : 0 ≤ e^3/2 - e^2 + 1/2 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1 := by norm_num
  have c5 : (0:ℝ) ≤ 2/3 := by norm_num
  have c6 : 0 ≤ e^3 - 4*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : (0:ℝ) ≤ 1/4 := by norm_num
  have c8 : 0 ≤ e^4/2 - e^3/2 + 5*e^2/12 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (-e^2*(2 - e) - e)*(a^2/2 + a + d2/2 + e/2 + 1/2) + (e^2*(1 - e/2))*(1) = (1/12)*(a^4) + (1/3)*(a^3) + (1/2)*(a^2*d2^1) + (e^3/2 - e^2 + 1/2)*(a^2) + (1)*(a^1*d2^1) + (2/3)*(a^1*d3^1) + (e^3 - 4*e^2/3 + 1/3)*(a^1) + (1/4)*(d2^2) + (e^3/2 - e^2 + 1/2)*(d2^1) + (2/3)*(d3^1) + (1/2)*(d4^1) + (e^4/2 - e^3/2 + 5*e^2/12 + 1/12)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^4) c0 (by positivity)
  have m1 := hh _ (a^3) c1 (by positivity)
  have m2 := hh _ (a^2*d2^1) c2 (by positivity)
  have m3 := hh _ (a^2) c3 (by positivity)
  have m4 := hh _ (a^1*d2^1) c4 (by positivity)
  have m5 := hh _ (a^1*d3^1) c5 (by positivity)
  have m6 := hh _ (a^1) c6 (by positivity)
  have m7 := hh _ (d2^2) c7 (by positivity)
  have m8 := hh _ (d2^1) c3 (by positivity)
  have m9 := hh _ (d3^1) c5 (by positivity)
  have m10 := hh _ (d4^1) c2 (by positivity)
  have m11 := hh _ (1) c8 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]

set_option maxHeartbeats 4000000 in
theorem newt5b (e a d2 d3 d4 d5 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) :
  0 ≤ (2)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (e^2*(2 - e) - e)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(-8*e - 2))*(a^2/2 + a + d2/2 + e/2 + 1/2) + (e^2*(1 - e/2))*(a + 1) + (9*e^3/5)*(1) := by
  have c0 : (0:ℝ) ≤ 1/60 := by norm_num
  have c1 : (0:ℝ) ≤ 1/12 := by norm_num
  have c2 : (0:ℝ) ≤ 1/6 := by norm_num
  have c3 : 0 ≤ -e^3/6 + e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1/2 := by norm_num
  have c5 : (0:ℝ) ≤ 1/3 := by norm_num
  have c6 : 0 ≤ -9*e^3/2 + e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : (0:ℝ) ≤ 1/4 := by norm_num
  have c8 : 0 ≤ -e^3/2 + e^2 + 1/2 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c9 : (0:ℝ) ≤ 2/3 := by norm_num
  have c10 : 0 ≤ -e^4/2 - 15*e^3/2 + 5*e^2/12 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c11 : 0 ≤ -e^3/3 + 2*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c12 : (0:ℝ) ≤ 2/5 := by norm_num
  have c13 : 0 ≤ -e^5/3 - 103*e^4/30 - 71*e^3/30 + 5*e^2/12 + 1/60 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (e^2*(2 - e) - e)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(-8*e - 2))*(a^2/2 + a + d2/2 + e/2 + 1/2) + (e^2*(1 - e/2))*(a + 1) + (9*e^3/5)*(1) = (1/60)*(a^5) + (1/12)*(a^4) + (1/6)*(a^3*d2^1) + (-e^3/6 + e^2/3 + 1/6)*(a^3) + (1/2)*(a^2*d2^1) + (1/3)*(a^2*d3^1) + (-9*e^3/2 + e^2/3 + 1/6)*(a^2) + (1/4)*(a^1*d2^2) + (-e^3/2 + e^2 + 1/2)*(a^1*d2^1) + (2/3)*(a^1*d3^1) + (1/2)*(a^1*d4^1) + (-e^4/2 - 15*e^3/2 + 5*e^2/12 + 1/12)*(a^1) + (1/4)*(d2^2) + (1/3)*(d2^1*d3^1) + (-9*e^3/2 + e^2/3 + 1/6)*(d2^1) + (-e^3/3 + 2*e^2/3 + 1/3)*(d3^1) + (1/2)*(d4^1) + (2/5)*(d5^1) + (-e^5/3 - 103*e^4/30 - 71*e^3/30 + 5*e^2/12 + 1/60)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^5) c0 (by positivity)
  have m1 := hh _ (a^4) c1 (by positivity)
  have m2 := hh _ (a^3*d2^1) c2 (by positivity)
  have m3 := hh _ (a^3) c3 (by positivity)
  have m4 := hh _ (a^2*d2^1) c4 (by positivity)
  have m5 := hh _ (a^2*d3^1) c5 (by positivity)
  have m6 := hh _ (a^2) c6 (by positivity)
  have m7 := hh _ (a^1*d2^2) c7 (by positivity)
  have m8 := hh _ (a^1*d2^1) c8 (by positivity)
  have m9 := hh _ (a^1*d3^1) c9 (by positivity)
  have m10 := hh _ (a^1*d4^1) c4 (by positivity)
  have m11 := hh _ (a^1) c10 (by positivity)
  have m12 := hh _ (d2^2) c7 (by positivity)
  have m13 := hh _ (d2^1*d3^1) c5 (by positivity)
  have m14 := hh _ (d2^1) c6 (by positivity)
  have m15 := hh _ (d3^1) c11 (by positivity)
  have m16 := hh _ (d4^1) c4 (by positivity)
  have m17 := hh _ (d5^1) c12 (by positivity)
  have m18 := hh _ (1) c13 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18]

set_option maxHeartbeats 4000000 in
theorem newt5a (e a d2 d3 d4 d5 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) :
  0 ≤ (2)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (-e^2*(2 - e) - e)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(1 - e/2))*(a + 1) + (9*e^3/5)*(1) := by
  have c0 : (0:ℝ) ≤ 1/60 := by norm_num
  have c1 : (0:ℝ) ≤ 1/12 := by norm_num
  have c2 : (0:ℝ) ≤ 1/6 := by norm_num
  have c3 : 0 ≤ e^3/6 - e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1/2 := by norm_num
  have c5 : (0:ℝ) ≤ 1/3 := by norm_num
  have c6 : 0 ≤ e^3/2 - 2*e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : (0:ℝ) ≤ 1/4 := by norm_num
  have c8 : 0 ≤ e^3/2 - e^2 + 1/2 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c9 : (0:ℝ) ≤ 2/3 := by norm_num
  have c10 : 0 ≤ e^4/2 - e^3/2 + 5*e^2/12 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c11 : 0 ≤ e^3/3 - 2*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c12 : (0:ℝ) ≤ 2/5 := by norm_num
  have c13 : 0 ≤ e^5/3 + 7*e^4/30 + 29*e^3/30 + 3*e^2/4 + 1/60 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (-e^2*(2 - e) - e)*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(1 - e/2))*(a + 1) + (9*e^3/5)*(1) = (1/60)*(a^5) + (1/12)*(a^4) + (1/6)*(a^3*d2^1) + (e^3/6 - e^2/3 + 1/6)*(a^3) + (1/2)*(a^2*d2^1) + (1/3)*(a^2*d3^1) + (e^3/2 - 2*e^2/3 + 1/6)*(a^2) + (1/4)*(a^1*d2^2) + (e^3/2 - e^2 + 1/2)*(a^1*d2^1) + (2/3)*(a^1*d3^1) + (1/2)*(a^1*d4^1) + (e^4/2 - e^3/2 + 5*e^2/12 + 1/12)*(a^1) + (1/4)*(d2^2) + (1/3)*(d2^1*d3^1) + (e^3/2 - 2*e^2/3 + 1/6)*(d2^1) + (e^3/3 - 2*e^2/3 + 1/3)*(d3^1) + (1/2)*(d4^1) + (2/5)*(d5^1) + (e^5/3 + 7*e^4/30 + 29*e^3/30 + 3*e^2/4 + 1/60)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^5) c0 (by positivity)
  have m1 := hh _ (a^4) c1 (by positivity)
  have m2 := hh _ (a^3*d2^1) c2 (by positivity)
  have m3 := hh _ (a^3) c3 (by positivity)
  have m4 := hh _ (a^2*d2^1) c4 (by positivity)
  have m5 := hh _ (a^2*d3^1) c5 (by positivity)
  have m6 := hh _ (a^2) c6 (by positivity)
  have m7 := hh _ (a^1*d2^2) c7 (by positivity)
  have m8 := hh _ (a^1*d2^1) c8 (by positivity)
  have m9 := hh _ (a^1*d3^1) c9 (by positivity)
  have m10 := hh _ (a^1*d4^1) c4 (by positivity)
  have m11 := hh _ (a^1) c10 (by positivity)
  have m12 := hh _ (d2^2) c7 (by positivity)
  have m13 := hh _ (d2^1*d3^1) c5 (by positivity)
  have m14 := hh _ (d2^1) c6 (by positivity)
  have m15 := hh _ (d3^1) c11 (by positivity)
  have m16 := hh _ (d4^1) c4 (by positivity)
  have m17 := hh _ (d5^1) c12 (by positivity)
  have m18 := hh _ (1) c13 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18]

set_option maxHeartbeats 4000000 in
theorem newt6b (e a d2 d3 d4 d5 d6 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) (hd6 : 0 ≤ d6) :
  0 ≤ (2)*(a^6/720 + a^5/120 + a^4*d2/48 + a^4*e/48 + a^4/48 + a^3*d2/12 + a^3*d3/18 + a^3*e^2/18 + a^3*e/12 + a^3/36 + a^2*d2^2/16 + a^2*d2*e/8 + a^2*d2/8 + a^2*d3/6 + a^2*d4/8 + a^2*e^3/8 + 11*a^2*e^2/48 + a^2*e/8 + a^2/48 + a*d2^2/8 + a*d2*d3/6 + a*d2*e^2/6 + a*d2*e/4 + a*d2/12 + a*d3*e/6 + a*d3/6 + a*d4/4 + a*d5/5 + a*e^4/5 + 5*a*e^3/12 + 7*a*e^2/24 + a*e/12 + a/120 + d2^3/48 + d2^2*e/16 + d2^2/16 + d2*d3/6 + d2*d4/8 + d2*e^3/8 + 11*d2*e^2/48 + d2*e/8 + d2/48 + d3^2/18 + d3*e^2/9 + d3*e/6 + d3/18 + d4*e/8 + d4/8 + d5/5 + d6/6 + e^5/6 + 137*e^4/360 + 5*e^3/16 + 17*e^2/144 + e/48 + 1/720) + (e^2*(2 - e) - e)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(-8*e - 2))*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(1 - e/2))*(a^2/2 + a + d2/2 + e/2 + 1/2) + (9*e^3/5)*(a + 1) := by
  have c0 : (0:ℝ) ≤ 1/360 := by norm_num
  have c1 : (0:ℝ) ≤ 1/60 := by norm_num
  have c2 : (0:ℝ) ≤ 1/24 := by norm_num
  have c3 : 0 ≤ -e^3/24 + e^2/12 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1/6 := by norm_num
  have c5 : (0:ℝ) ≤ 1/9 := by norm_num
  have c6 : 0 ≤ -3*e^3/2 + e^2/9 + 1/18 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : (0:ℝ) ≤ 1/8 := by norm_num
  have c8 : 0 ≤ -e^3/4 + e^2/2 + 1/4 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c9 : (0:ℝ) ≤ 1/3 := by norm_num
  have c10 : (0:ℝ) ≤ 1/4 := by norm_num
  have c11 : 0 ≤ -e^4/4 - 15*e^3/4 + 5*e^2/24 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c12 : 0 ≤ -9*e^3/2 + e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c13 : 0 ≤ -e^3/3 + 2*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c14 : (0:ℝ) ≤ 1/2 := by norm_num
  have c15 : (0:ℝ) ≤ 2/5 := by norm_num
  have c16 : 0 ≤ -e^5/3 - 103*e^4/30 - 71*e^3/30 + 5*e^2/12 + 1/60 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c17 : 0 ≤ -e^3/8 + e^2/4 + 1/8 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c18 : 0 ≤ -3*e^3 + 2*e^2/9 + 1/9 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c19 : 0 ≤ -e^6/4 - 55*e^5/24 - 673*e^4/180 + 41*e^3/120 + 17*e^2/72 + 1/360 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^6/720 + a^5/120 + a^4*d2/48 + a^4*e/48 + a^4/48 + a^3*d2/12 + a^3*d3/18 + a^3*e^2/18 + a^3*e/12 + a^3/36 + a^2*d2^2/16 + a^2*d2*e/8 + a^2*d2/8 + a^2*d3/6 + a^2*d4/8 + a^2*e^3/8 + 11*a^2*e^2/48 + a^2*e/8 + a^2/48 + a*d2^2/8 + a*d2*d3/6 + a*d2*e^2/6 + a*d2*e/4 + a*d2/12 + a*d3*e/6 + a*d3/6 + a*d4/4 + a*d5/5 + a*e^4/5 + 5*a*e^3/12 + 7*a*e^2/24 + a*e/12 + a/120 + d2^3/48 + d2^2*e/16 + d2^2/16 + d2*d3/6 + d2*d4/8 + d2*e^3/8 + 11*d2*e^2/48 + d2*e/8 + d2/48 + d3^2/18 + d3*e^2/9 + d3*e/6 + d3/18 + d4*e/8 + d4/8 + d5/5 + d6/6 + e^5/6 + 137*e^4/360 + 5*e^3/16 + 17*e^2/144 + e/48 + 1/720) + (e^2*(2 - e) - e)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(-8*e - 2))*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (e^2*(1 - e/2))*(a^2/2 + a + d2/2 + e/2 + 1/2) + (9*e^3/5)*(a + 1) = (1/360)*(a^6) + (1/60)*(a^5) + (1/24)*(a^4*d2^1) + (-e^3/24 + e^2/12 + 1/24)*(a^4) + (1/6)*(a^3*d2^1) + (1/9)*(a^3*d3^1) + (-3*e^3/2 + e^2/9 + 1/18)*(a^3) + (1/8)*(a^2*d2^2) + (-e^3/4 + e^2/2 + 1/4)*(a^2*d2^1) + (1/3)*(a^2*d3^1) + (1/4)*(a^2*d4^1) + (-e^4/4 - 15*e^3/4 + 5*e^2/24 + 1/24)*(a^2) + (1/4)*(a^1*d2^2) + (1/3)*(a^1*d2^1*d3^1) + (-9*e^3/2 + e^2/3 + 1/6)*(a^1*d2^1) + (-e^3/3 + 2*e^2/3 + 1/3)*(a^1*d3^1) + (1/2)*(a^1*d4^1) + (2/5)*(a^1*d5^1) + (-e^5/3 - 103*e^4/30 - 71*e^3/30 + 5*e^2/12 + 1/60)*(a^1) + (1/24)*(d2^3) + (-e^3/8 + e^2/4 + 1/8)*(d2^2) + (1/3)*(d2^1*d3^1) + (1/4)*(d2^1*d4^1) + (-e^4/4 - 15*e^3/4 + 5*e^2/24 + 1/24)*(d2^1) + (1/9)*(d3^2) + (-3*e^3 + 2*e^2/9 + 1/9)*(d3^1) + (-e^3/4 + e^2/2 + 1/4)*(d4^1) + (2/5)*(d5^1) + (1/3)*(d6^1) + (-e^6/4 - 55*e^5/24 - 673*e^4/180 + 41*e^3/120 + 17*e^2/72 + 1/360)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^6) c0 (by positivity)
  have m1 := hh _ (a^5) c1 (by positivity)
  have m2 := hh _ (a^4*d2^1) c2 (by positivity)
  have m3 := hh _ (a^4) c3 (by positivity)
  have m4 := hh _ (a^3*d2^1) c4 (by positivity)
  have m5 := hh _ (a^3*d3^1) c5 (by positivity)
  have m6 := hh _ (a^3) c6 (by positivity)
  have m7 := hh _ (a^2*d2^2) c7 (by positivity)
  have m8 := hh _ (a^2*d2^1) c8 (by positivity)
  have m9 := hh _ (a^2*d3^1) c9 (by positivity)
  have m10 := hh _ (a^2*d4^1) c10 (by positivity)
  have m11 := hh _ (a^2) c11 (by positivity)
  have m12 := hh _ (a^1*d2^2) c10 (by positivity)
  have m13 := hh _ (a^1*d2^1*d3^1) c9 (by positivity)
  have m14 := hh _ (a^1*d2^1) c12 (by positivity)
  have m15 := hh _ (a^1*d3^1) c13 (by positivity)
  have m16 := hh _ (a^1*d4^1) c14 (by positivity)
  have m17 := hh _ (a^1*d5^1) c15 (by positivity)
  have m18 := hh _ (a^1) c16 (by positivity)
  have m19 := hh _ (d2^3) c2 (by positivity)
  have m20 := hh _ (d2^2) c17 (by positivity)
  have m21 := hh _ (d2^1*d3^1) c9 (by positivity)
  have m22 := hh _ (d2^1*d4^1) c10 (by positivity)
  have m23 := hh _ (d2^1) c11 (by positivity)
  have m24 := hh _ (d3^2) c5 (by positivity)
  have m25 := hh _ (d3^1) c18 (by positivity)
  have m26 := hh _ (d4^1) c8 (by positivity)
  have m27 := hh _ (d5^1) c15 (by positivity)
  have m28 := hh _ (d6^1) c9 (by positivity)
  have m29 := hh _ (1) c19 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29]

set_option maxHeartbeats 4000000 in
theorem newt6a (e a d2 d3 d4 d5 d6 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) (hd6 : 0 ≤ d6) :
  0 ≤ (2)*(a^6/720 + a^5/120 + a^4*d2/48 + a^4*e/48 + a^4/48 + a^3*d2/12 + a^3*d3/18 + a^3*e^2/18 + a^3*e/12 + a^3/36 + a^2*d2^2/16 + a^2*d2*e/8 + a^2*d2/8 + a^2*d3/6 + a^2*d4/8 + a^2*e^3/8 + 11*a^2*e^2/48 + a^2*e/8 + a^2/48 + a*d2^2/8 + a*d2*d3/6 + a*d2*e^2/6 + a*d2*e/4 + a*d2/12 + a*d3*e/6 + a*d3/6 + a*d4/4 + a*d5/5 + a*e^4/5 + 5*a*e^3/12 + 7*a*e^2/24 + a*e/12 + a/120 + d2^3/48 + d2^2*e/16 + d2^2/16 + d2*d3/6 + d2*d4/8 + d2*e^3/8 + 11*d2*e^2/48 + d2*e/8 + d2/48 + d3^2/18 + d3*e^2/9 + d3*e/6 + d3/18 + d4*e/8 + d4/8 + d5/5 + d6/6 + e^5/6 + 137*e^4/360 + 5*e^3/16 + 17*e^2/144 + e/48 + 1/720) + (-e^2*(2 - e) - e)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(1 - e/2))*(a^2/2 + a + d2/2 + e/2 + 1/2) + (9*e^3/5)*(a + 1) := by
  have c0 : (0:ℝ) ≤ 1/360 := by norm_num
  have c1 : (0:ℝ) ≤ 1/60 := by norm_num
  have c2 : (0:ℝ) ≤ 1/24 := by norm_num
  have c3 : 0 ≤ e^3/24 - e^2/12 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1/6 := by norm_num
  have c5 : (0:ℝ) ≤ 1/9 := by norm_num
  have c6 : 0 ≤ e^3/6 - 2*e^2/9 + 1/18 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : (0:ℝ) ≤ 1/8 := by norm_num
  have c8 : 0 ≤ e^3/4 - e^2/2 + 1/4 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c9 : (0:ℝ) ≤ 1/3 := by norm_num
  have c10 : (0:ℝ) ≤ 1/4 := by norm_num
  have c11 : 0 ≤ e^4/4 - e^3/4 + 5*e^2/24 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c12 : 0 ≤ e^3/2 - 2*e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c13 : 0 ≤ e^3/3 - 2*e^2/3 + 1/3 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c14 : (0:ℝ) ≤ 1/2 := by norm_num
  have c15 : (0:ℝ) ≤ 2/5 := by norm_num
  have c16 : 0 ≤ e^5/3 + 7*e^4/30 + 29*e^3/30 + 3*e^2/4 + 1/60 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c17 : 0 ≤ e^3/8 - e^2/4 + 1/8 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c18 : 0 ≤ e^3/3 - 4*e^2/9 + 1/9 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c19 : 0 ≤ e^6/4 + 7*e^5/24 - 73*e^4/180 + 211*e^3/120 + 29*e^2/72 + 1/360 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^6/720 + a^5/120 + a^4*d2/48 + a^4*e/48 + a^4/48 + a^3*d2/12 + a^3*d3/18 + a^3*e^2/18 + a^3*e/12 + a^3/36 + a^2*d2^2/16 + a^2*d2*e/8 + a^2*d2/8 + a^2*d3/6 + a^2*d4/8 + a^2*e^3/8 + 11*a^2*e^2/48 + a^2*e/8 + a^2/48 + a*d2^2/8 + a*d2*d3/6 + a*d2*e^2/6 + a*d2*e/4 + a*d2/12 + a*d3*e/6 + a*d3/6 + a*d4/4 + a*d5/5 + a*e^4/5 + 5*a*e^3/12 + 7*a*e^2/24 + a*e/12 + a/120 + d2^3/48 + d2^2*e/16 + d2^2/16 + d2*d3/6 + d2*d4/8 + d2*e^3/8 + 11*d2*e^2/48 + d2*e/8 + d2/48 + d3^2/18 + d3*e^2/9 + d3*e/6 + d3/18 + d4*e/8 + d4/8 + d5/5 + d6/6 + e^5/6 + 137*e^4/360 + 5*e^3/16 + 17*e^2/144 + e/48 + 1/720) + (-e^2*(2 - e) - e)*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(1 - e/2))*(a^2/2 + a + d2/2 + e/2 + 1/2) + (9*e^3/5)*(a + 1) = (1/360)*(a^6) + (1/60)*(a^5) + (1/24)*(a^4*d2^1) + (e^3/24 - e^2/12 + 1/24)*(a^4) + (1/6)*(a^3*d2^1) + (1/9)*(a^3*d3^1) + (e^3/6 - 2*e^2/9 + 1/18)*(a^3) + (1/8)*(a^2*d2^2) + (e^3/4 - e^2/2 + 1/4)*(a^2*d2^1) + (1/3)*(a^2*d3^1) + (1/4)*(a^2*d4^1) + (e^4/4 - e^3/4 + 5*e^2/24 + 1/24)*(a^2) + (1/4)*(a^1*d2^2) + (1/3)*(a^1*d2^1*d3^1) + (e^3/2 - 2*e^2/3 + 1/6)*(a^1*d2^1) + (e^3/3 - 2*e^2/3 + 1/3)*(a^1*d3^1) + (1/2)*(a^1*d4^1) + (2/5)*(a^1*d5^1) + (e^5/3 + 7*e^4/30 + 29*e^3/30 + 3*e^2/4 + 1/60)*(a^1) + (1/24)*(d2^3) + (e^3/8 - e^2/4 + 1/8)*(d2^2) + (1/3)*(d2^1*d3^1) + (1/4)*(d2^1*d4^1) + (e^4/4 - e^3/4 + 5*e^2/24 + 1/24)*(d2^1) + (1/9)*(d3^2) + (e^3/3 - 4*e^2/9 + 1/9)*(d3^1) + (e^3/4 - e^2/2 + 1/4)*(d4^1) + (2/5)*(d5^1) + (1/3)*(d6^1) + (e^6/4 + 7*e^5/24 - 73*e^4/180 + 211*e^3/120 + 29*e^2/72 + 1/360)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^6) c0 (by positivity)
  have m1 := hh _ (a^5) c1 (by positivity)
  have m2 := hh _ (a^4*d2^1) c2 (by positivity)
  have m3 := hh _ (a^4) c3 (by positivity)
  have m4 := hh _ (a^3*d2^1) c4 (by positivity)
  have m5 := hh _ (a^3*d3^1) c5 (by positivity)
  have m6 := hh _ (a^3) c6 (by positivity)
  have m7 := hh _ (a^2*d2^2) c7 (by positivity)
  have m8 := hh _ (a^2*d2^1) c8 (by positivity)
  have m9 := hh _ (a^2*d3^1) c9 (by positivity)
  have m10 := hh _ (a^2*d4^1) c10 (by positivity)
  have m11 := hh _ (a^2) c11 (by positivity)
  have m12 := hh _ (a^1*d2^2) c10 (by positivity)
  have m13 := hh _ (a^1*d2^1*d3^1) c9 (by positivity)
  have m14 := hh _ (a^1*d2^1) c12 (by positivity)
  have m15 := hh _ (a^1*d3^1) c13 (by positivity)
  have m16 := hh _ (a^1*d4^1) c14 (by positivity)
  have m17 := hh _ (a^1*d5^1) c15 (by positivity)
  have m18 := hh _ (a^1) c16 (by positivity)
  have m19 := hh _ (d2^3) c2 (by positivity)
  have m20 := hh _ (d2^2) c17 (by positivity)
  have m21 := hh _ (d2^1*d3^1) c9 (by positivity)
  have m22 := hh _ (d2^1*d4^1) c10 (by positivity)
  have m23 := hh _ (d2^1) c11 (by positivity)
  have m24 := hh _ (d3^2) c5 (by positivity)
  have m25 := hh _ (d3^1) c18 (by positivity)
  have m26 := hh _ (d4^1) c8 (by positivity)
  have m27 := hh _ (d5^1) c15 (by positivity)
  have m28 := hh _ (d6^1) c9 (by positivity)
  have m29 := hh _ (1) c19 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29]

set_option maxHeartbeats 4000000 in
theorem newt7b (e a d2 d3 d4 d5 d6 d7 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) (hd6 : 0 ≤ d6) (hd7 : 0 ≤ d7) :
  0 ≤ (2)*(a^7/5040 + a^6/720 + a^5*d2/240 + a^5*e/240 + a^5/240 + a^4*d2/48 + a^4*d3/72 + a^4*e^2/72 + a^4*e/48 + a^4/144 + a^3*d2^2/48 + a^3*d2*e/24 + a^3*d2/24 + a^3*d3/18 + a^3*d4/24 + a^3*e^3/24 + 11*a^3*e^2/144 + a^3*e/24 + a^3/144 + a^2*d2^2/16 + a^2*d2*d3/12 + a^2*d2*e^2/12 + a^2*d2*e/8 + a^2*d2/24 + a^2*d3*e/12 + a^2*d3/12 + a^2*d4/8 + a^2*d5/10 + a^2*e^4/10 + 5*a^2*e^3/24 + 7*a^2*e^2/48 + a^2*e/24 + a^2/240 + a*d2^3/48 + a*d2^2*e/16 + a*d2^2/16 + a*d2*d3/6 + a*d2*d4/8 + a*d2*e^3/8 + 11*a*d2*e^2/48 + a*d2*e/8 + a*d2/48 + a*d3^2/18 + a*d3*e^2/9 + a*d3*e/6 + a*d3/18 + a*d4*e/8 + a*d4/8 + a*d5/5 + a*d6/6 + a*e^5/6 + 137*a*e^4/360 + 5*a*e^3/16 + 17*a*e^2/144 + a*e/48 + a/720 + d2^3/48 + d2^2*d3/24 + d2^2*e^2/24 + d2^2*e/16 + d2^2/48 + d2*d3*e/12 + d2*d3/12 + d2*d4/8 + d2*d5/10 + d2*e^4/10 + 5*d2*e^3/24 + 7*d2*e^2/48 + d2*e/24 + d2/240 + d3^2/18 + d3*d4/12 + d3*e^3/12 + 11*d3*e^2/72 + d3*e/12 + d3/72 + d4*e^2/12 + d4*e/8 + d4/24 + d5*e/10 + d5/10 + d6/6 + d7/7 + e^6/7 + 7*e^5/20 + 29*e^4/90 + 7*e^3/48 + 5*e^2/144 + e/240 + 1/5040) + (e^2*(2 - e) - e)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (e^2*(-8*e - 2))*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(1 - e/2))*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (9*e^3/5)*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
  have c0 : (0:ℝ) ≤ 1/2520 := by norm_num
  have c1 : (0:ℝ) ≤ 1/360 := by norm_num
  have c2 : (0:ℝ) ≤ 1/120 := by norm_num
  have c3 : 0 ≤ -e^3/120 + e^2/60 + 1/120 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1/24 := by norm_num
  have c5 : (0:ℝ) ≤ 1/36 := by norm_num
  have c6 : 0 ≤ -3*e^3/8 + e^2/36 + 1/72 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : 0 ≤ -e^3/12 + e^2/6 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c8 : (0:ℝ) ≤ 1/9 := by norm_num
  have c9 : (0:ℝ) ≤ 1/12 := by norm_num
  have c10 : 0 ≤ -e^4/12 - 5*e^3/4 + 5*e^2/72 + 1/72 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c11 : (0:ℝ) ≤ 1/8 := by norm_num
  have c12 : (0:ℝ) ≤ 1/6 := by norm_num
  have c13 : 0 ≤ -9*e^3/4 + e^2/6 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c14 : 0 ≤ -e^3/6 + e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c15 : (0:ℝ) ≤ 1/4 := by norm_num
  have c16 : (0:ℝ) ≤ 1/5 := by norm_num
  have c17 : 0 ≤ -e^5/6 - 103*e^4/60 - 71*e^3/60 + 5*e^2/24 + 1/120 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c18 : 0 ≤ -e^3/8 + e^2/4 + 1/8 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c19 : (0:ℝ) ≤ 1/3 := by norm_num
  have c20 : 0 ≤ -e^4/4 - 15*e^3/4 + 5*e^2/24 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c21 : 0 ≤ -3*e^3 + 2*e^2/9 + 1/9 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c22 : 0 ≤ -e^3/4 + e^2/2 + 1/4 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c23 : (0:ℝ) ≤ 2/5 := by norm_num
  have c24 : 0 ≤ -e^6/4 - 55*e^5/24 - 673*e^4/180 + 41*e^3/120 + 17*e^2/72 + 1/360 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c25 : 0 ≤ -9*e^3/8 + e^2/12 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c26 : 0 ≤ -e^4/6 - 5*e^3/2 + 5*e^2/36 + 1/36 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c27 : 0 ≤ -e^3/5 + 2*e^2/5 + 1/5 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c28 : (0:ℝ) ≤ 2/7 := by norm_num
  have c29 : 0 ≤ -e^7/5 - 727*e^6/420 - 79*e^5/24 - 217*e^4/180 + 77*e^3/120 + 31*e^2/360 + 1/2520 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^7/5040 + a^6/720 + a^5*d2/240 + a^5*e/240 + a^5/240 + a^4*d2/48 + a^4*d3/72 + a^4*e^2/72 + a^4*e/48 + a^4/144 + a^3*d2^2/48 + a^3*d2*e/24 + a^3*d2/24 + a^3*d3/18 + a^3*d4/24 + a^3*e^3/24 + 11*a^3*e^2/144 + a^3*e/24 + a^3/144 + a^2*d2^2/16 + a^2*d2*d3/12 + a^2*d2*e^2/12 + a^2*d2*e/8 + a^2*d2/24 + a^2*d3*e/12 + a^2*d3/12 + a^2*d4/8 + a^2*d5/10 + a^2*e^4/10 + 5*a^2*e^3/24 + 7*a^2*e^2/48 + a^2*e/24 + a^2/240 + a*d2^3/48 + a*d2^2*e/16 + a*d2^2/16 + a*d2*d3/6 + a*d2*d4/8 + a*d2*e^3/8 + 11*a*d2*e^2/48 + a*d2*e/8 + a*d2/48 + a*d3^2/18 + a*d3*e^2/9 + a*d3*e/6 + a*d3/18 + a*d4*e/8 + a*d4/8 + a*d5/5 + a*d6/6 + a*e^5/6 + 137*a*e^4/360 + 5*a*e^3/16 + 17*a*e^2/144 + a*e/48 + a/720 + d2^3/48 + d2^2*d3/24 + d2^2*e^2/24 + d2^2*e/16 + d2^2/48 + d2*d3*e/12 + d2*d3/12 + d2*d4/8 + d2*d5/10 + d2*e^4/10 + 5*d2*e^3/24 + 7*d2*e^2/48 + d2*e/24 + d2/240 + d3^2/18 + d3*d4/12 + d3*e^3/12 + 11*d3*e^2/72 + d3*e/12 + d3/72 + d4*e^2/12 + d4*e/8 + d4/24 + d5*e/10 + d5/10 + d6/6 + d7/7 + e^6/7 + 7*e^5/20 + 29*e^4/90 + 7*e^3/48 + 5*e^2/144 + e/240 + 1/5040) + (e^2*(2 - e) - e)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (e^2*(-8*e - 2))*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) + (e^2*(1 - e/2))*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (9*e^3/5)*(a^2/2 + a + d2/2 + e/2 + 1/2) = (1/2520)*(a^7) + (1/360)*(a^6) + (1/120)*(a^5*d2^1) + (-e^3/120 + e^2/60 + 1/120)*(a^5) + (1/24)*(a^4*d2^1) + (1/36)*(a^4*d3^1) + (-3*e^3/8 + e^2/36 + 1/72)*(a^4) + (1/24)*(a^3*d2^2) + (-e^3/12 + e^2/6 + 1/12)*(a^3*d2^1) + (1/9)*(a^3*d3^1) + (1/12)*(a^3*d4^1) + (-e^4/12 - 5*e^3/4 + 5*e^2/72 + 1/72)*(a^3) + (1/8)*(a^2*d2^2) + (1/6)*(a^2*d2^1*d3^1) + (-9*e^3/4 + e^2/6 + 1/12)*(a^2*d2^1) + (-e^3/6 + e^2/3 + 1/6)*(a^2*d3^1) + (1/4)*(a^2*d4^1) + (1/5)*(a^2*d5^1) + (-e^5/6 - 103*e^4/60 - 71*e^3/60 + 5*e^2/24 + 1/120)*(a^2) + (1/24)*(a^1*d2^3) + (-e^3/8 + e^2/4 + 1/8)*(a^1*d2^2) + (1/3)*(a^1*d2^1*d3^1) + (1/4)*(a^1*d2^1*d4^1) + (-e^4/4 - 15*e^3/4 + 5*e^2/24 + 1/24)*(a^1*d2^1) + (1/9)*(a^1*d3^2) + (-3*e^3 + 2*e^2/9 + 1/9)*(a^1*d3^1) + (-e^3/4 + e^2/2 + 1/4)*(a^1*d4^1) + (2/5)*(a^1*d5^1) + (1/3)*(a^1*d6^1) + (-e^6/4 - 55*e^5/24 - 673*e^4/180 + 41*e^3/120 + 17*e^2/72 + 1/360)*(a^1) + (1/24)*(d2^3) + (1/12)*(d2^2*d3^1) + (-9*e^3/8 + e^2/12 + 1/24)*(d2^2) + (-e^3/6 + e^2/3 + 1/6)*(d2^1*d3^1) + (1/4)*(d2^1*d4^1) + (1/5)*(d2^1*d5^1) + (-e^5/6 - 103*e^4/60 - 71*e^3/60 + 5*e^2/24 + 1/120)*(d2^1) + (1/9)*(d3^2) + (1/6)*(d3^1*d4^1) + (-e^4/6 - 5*e^3/2 + 5*e^2/36 + 1/36)*(d3^1) + (-9*e^3/4 + e^2/6 + 1/12)*(d4^1) + (-e^3/5 + 2*e^2/5 + 1/5)*(d5^1) + (1/3)*(d6^1) + (2/7)*(d7^1) + (-e^7/5 - 727*e^6/420 - 79*e^5/24 - 217*e^4/180 + 77*e^3/120 + 31*e^2/360 + 1/2520)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^7) c0 (by positivity)
  have m1 := hh _ (a^6) c1 (by positivity)
  have m2 := hh _ (a^5*d2^1) c2 (by positivity)
  have m3 := hh _ (a^5) c3 (by positivity)
  have m4 := hh _ (a^4*d2^1) c4 (by positivity)
  have m5 := hh _ (a^4*d3^1) c5 (by positivity)
  have m6 := hh _ (a^4) c6 (by positivity)
  have m7 := hh _ (a^3*d2^2) c4 (by positivity)
  have m8 := hh _ (a^3*d2^1) c7 (by positivity)
  have m9 := hh _ (a^3*d3^1) c8 (by positivity)
  have m10 := hh _ (a^3*d4^1) c9 (by positivity)
  have m11 := hh _ (a^3) c10 (by positivity)
  have m12 := hh _ (a^2*d2^2) c11 (by positivity)
  have m13 := hh _ (a^2*d2^1*d3^1) c12 (by positivity)
  have m14 := hh _ (a^2*d2^1) c13 (by positivity)
  have m15 := hh _ (a^2*d3^1) c14 (by positivity)
  have m16 := hh _ (a^2*d4^1) c15 (by positivity)
  have m17 := hh _ (a^2*d5^1) c16 (by positivity)
  have m18 := hh _ (a^2) c17 (by positivity)
  have m19 := hh _ (a^1*d2^3) c4 (by positivity)
  have m20 := hh _ (a^1*d2^2) c18 (by positivity)
  have m21 := hh _ (a^1*d2^1*d3^1) c19 (by positivity)
  have m22 := hh _ (a^1*d2^1*d4^1) c15 (by positivity)
  have m23 := hh _ (a^1*d2^1) c20 (by positivity)
  have m24 := hh _ (a^1*d3^2) c8 (by positivity)
  have m25 := hh _ (a^1*d3^1) c21 (by positivity)
  have m26 := hh _ (a^1*d4^1) c22 (by positivity)
  have m27 := hh _ (a^1*d5^1) c23 (by positivity)
  have m28 := hh _ (a^1*d6^1) c19 (by positivity)
  have m29 := hh _ (a^1) c24 (by positivity)
  have m30 := hh _ (d2^3) c4 (by positivity)
  have m31 := hh _ (d2^2*d3^1) c9 (by positivity)
  have m32 := hh _ (d2^2) c25 (by positivity)
  have m33 := hh _ (d2^1*d3^1) c14 (by positivity)
  have m34 := hh _ (d2^1*d4^1) c15 (by positivity)
  have m35 := hh _ (d2^1*d5^1) c16 (by positivity)
  have m36 := hh _ (d2^1) c17 (by positivity)
  have m37 := hh _ (d3^2) c8 (by positivity)
  have m38 := hh _ (d3^1*d4^1) c12 (by positivity)
  have m39 := hh _ (d3^1) c26 (by positivity)
  have m40 := hh _ (d4^1) c13 (by positivity)
  have m41 := hh _ (d5^1) c27 (by positivity)
  have m42 := hh _ (d6^1) c19 (by positivity)
  have m43 := hh _ (d7^1) c28 (by positivity)
  have m44 := hh _ (1) c29 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39, m40, m41, m42, m43, m44]

set_option maxHeartbeats 4000000 in
theorem newt7a (e a d2 d3 d4 d5 d6 d7 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) (hd6 : 0 ≤ d6) (hd7 : 0 ≤ d7) :
  0 ≤ (2)*(a^7/5040 + a^6/720 + a^5*d2/240 + a^5*e/240 + a^5/240 + a^4*d2/48 + a^4*d3/72 + a^4*e^2/72 + a^4*e/48 + a^4/144 + a^3*d2^2/48 + a^3*d2*e/24 + a^3*d2/24 + a^3*d3/18 + a^3*d4/24 + a^3*e^3/24 + 11*a^3*e^2/144 + a^3*e/24 + a^3/144 + a^2*d2^2/16 + a^2*d2*d3/12 + a^2*d2*e^2/12 + a^2*d2*e/8 + a^2*d2/24 + a^2*d3*e/12 + a^2*d3/12 + a^2*d4/8 + a^2*d5/10 + a^2*e^4/10 + 5*a^2*e^3/24 + 7*a^2*e^2/48 + a^2*e/24 + a^2/240 + a*d2^3/48 + a*d2^2*e/16 + a*d2^2/16 + a*d2*d3/6 + a*d2*d4/8 + a*d2*e^3/8 + 11*a*d2*e^2/48 + a*d2*e/8 + a*d2/48 + a*d3^2/18 + a*d3*e^2/9 + a*d3*e/6 + a*d3/18 + a*d4*e/8 + a*d4/8 + a*d5/5 + a*d6/6 + a*e^5/6 + 137*a*e^4/360 + 5*a*e^3/16 + 17*a*e^2/144 + a*e/48 + a/720 + d2^3/48 + d2^2*d3/24 + d2^2*e^2/24 + d2^2*e/16 + d2^2/48 + d2*d3*e/12 + d2*d3/12 + d2*d4/8 + d2*d5/10 + d2*e^4/10 + 5*d2*e^3/24 + 7*d2*e^2/48 + d2*e/24 + d2/240 + d3^2/18 + d3*d4/12 + d3*e^3/12 + 11*d3*e^2/72 + d3*e/12 + d3/72 + d4*e^2/12 + d4*e/8 + d4/24 + d5*e/10 + d5/10 + d6/6 + d7/7 + e^6/7 + 7*e^5/20 + 29*e^4/90 + 7*e^3/48 + 5*e^2/144 + e/240 + 1/5040) + (-e^2*(2 - e) - e)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (e^2*(1 - e/2))*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (9*e^3/5)*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
  have c0 : (0:ℝ) ≤ 1/2520 := by norm_num
  have c1 : (0:ℝ) ≤ 1/360 := by norm_num
  have c2 : (0:ℝ) ≤ 1/120 := by norm_num
  have c3 : 0 ≤ e^3/120 - e^2/60 + 1/120 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c4 : (0:ℝ) ≤ 1/24 := by norm_num
  have c5 : (0:ℝ) ≤ 1/36 := by norm_num
  have c6 : 0 ≤ e^3/24 - e^2/18 + 1/72 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c7 : 0 ≤ e^3/12 - e^2/6 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c8 : (0:ℝ) ≤ 1/9 := by norm_num
  have c9 : (0:ℝ) ≤ 1/12 := by norm_num
  have c10 : 0 ≤ e^4/12 - e^3/12 + 5*e^2/72 + 1/72 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c11 : (0:ℝ) ≤ 1/8 := by norm_num
  have c12 : (0:ℝ) ≤ 1/6 := by norm_num
  have c13 : 0 ≤ e^3/4 - e^2/3 + 1/12 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c14 : 0 ≤ e^3/6 - e^2/3 + 1/6 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c15 : (0:ℝ) ≤ 1/4 := by norm_num
  have c16 : (0:ℝ) ≤ 1/5 := by norm_num
  have c17 : 0 ≤ e^5/6 + 7*e^4/60 + 29*e^3/60 + 3*e^2/8 + 1/120 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c18 : 0 ≤ e^3/8 - e^2/4 + 1/8 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c19 : (0:ℝ) ≤ 1/3 := by norm_num
  have c20 : 0 ≤ e^4/4 - e^3/4 + 5*e^2/24 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c21 : 0 ≤ e^3/3 - 4*e^2/9 + 1/9 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c22 : 0 ≤ e^3/4 - e^2/2 + 1/4 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c23 : (0:ℝ) ≤ 2/5 := by norm_num
  have c24 : 0 ≤ e^6/4 + 7*e^5/24 - 73*e^4/180 + 211*e^3/120 + 29*e^2/72 + 1/360 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c25 : 0 ≤ e^3/8 - e^2/6 + 1/24 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c26 : 0 ≤ e^4/6 - e^3/6 + 5*e^2/36 + 1/36 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c27 : 0 ≤ e^3/5 - 2*e^2/5 + 1/5 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have c28 : (0:ℝ) ≤ 2/7 := by norm_num
  have c29 : 0 ≤ e^7/5 + 127*e^6/420 - 5*e^5/24 + 32*e^4/45 + 139*e^3/120 + 49*e^2/360 + 1/2520 := by nlinarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 2) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 3) (sub_nonneg.2 he), mul_nonneg (pow_nonneg he0 4) (sub_nonneg.2 he)]
  have key : (2)*(a^7/5040 + a^6/720 + a^5*d2/240 + a^5*e/240 + a^5/240 + a^4*d2/48 + a^4*d3/72 + a^4*e^2/72 + a^4*e/48 + a^4/144 + a^3*d2^2/48 + a^3*d2*e/24 + a^3*d2/24 + a^3*d3/18 + a^3*d4/24 + a^3*e^3/24 + 11*a^3*e^2/144 + a^3*e/24 + a^3/144 + a^2*d2^2/16 + a^2*d2*d3/12 + a^2*d2*e^2/12 + a^2*d2*e/8 + a^2*d2/24 + a^2*d3*e/12 + a^2*d3/12 + a^2*d4/8 + a^2*d5/10 + a^2*e^4/10 + 5*a^2*e^3/24 + 7*a^2*e^2/48 + a^2*e/24 + a^2/240 + a*d2^3/48 + a*d2^2*e/16 + a*d2^2/16 + a*d2*d3/6 + a*d2*d4/8 + a*d2*e^3/8 + 11*a*d2*e^2/48 + a*d2*e/8 + a*d2/48 + a*d3^2/18 + a*d3*e^2/9 + a*d3*e/6 + a*d3/18 + a*d4*e/8 + a*d4/8 + a*d5/5 + a*d6/6 + a*e^5/6 + 137*a*e^4/360 + 5*a*e^3/16 + 17*a*e^2/144 + a*e/48 + a/720 + d2^3/48 + d2^2*d3/24 + d2^2*e^2/24 + d2^2*e/16 + d2^2/48 + d2*d3*e/12 + d2*d3/12 + d2*d4/8 + d2*d5/10 + d2*e^4/10 + 5*d2*e^3/24 + 7*d2*e^2/48 + d2*e/24 + d2/240 + d3^2/18 + d3*d4/12 + d3*e^3/12 + 11*d3*e^2/72 + d3*e/12 + d3/72 + d4*e^2/12 + d4*e/8 + d4/24 + d5*e/10 + d5/10 + d6/6 + d7/7 + e^6/7 + 7*e^5/20 + 29*e^4/90 + 7*e^3/48 + 5*e^2/144 + e/240 + 1/5040) + (-e^2*(2 - e) - e)*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) + (e^2*(1 - e/2))*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) + (9*e^3/5)*(a^2/2 + a + d2/2 + e/2 + 1/2) = (1/2520)*(a^7) + (1/360)*(a^6) + (1/120)*(a^5*d2^1) + (e^3/120 - e^2/60 + 1/120)*(a^5) + (1/24)*(a^4*d2^1) + (1/36)*(a^4*d3^1) + (e^3/24 - e^2/18 + 1/72)*(a^4) + (1/24)*(a^3*d2^2) + (e^3/12 - e^2/6 + 1/12)*(a^3*d2^1) + (1/9)*(a^3*d3^1) + (1/12)*(a^3*d4^1) + (e^4/12 - e^3/12 + 5*e^2/72 + 1/72)*(a^3) + (1/8)*(a^2*d2^2) + (1/6)*(a^2*d2^1*d3^1) + (e^3/4 - e^2/3 + 1/12)*(a^2*d2^1) + (e^3/6 - e^2/3 + 1/6)*(a^2*d3^1) + (1/4)*(a^2*d4^1) + (1/5)*(a^2*d5^1) + (e^5/6 + 7*e^4/60 + 29*e^3/60 + 3*e^2/8 + 1/120)*(a^2) + (1/24)*(a^1*d2^3) + (e^3/8 - e^2/4 + 1/8)*(a^1*d2^2) + (1/3)*(a^1*d2^1*d3^1) + (1/4)*(a^1*d2^1*d4^1) + (e^4/4 - e^3/4 + 5*e^2/24 + 1/24)*(a^1*d2^1) + (1/9)*(a^1*d3^2) + (e^3/3 - 4*e^2/9 + 1/9)*(a^1*d3^1) + (e^3/4 - e^2/2 + 1/4)*(a^1*d4^1) + (2/5)*(a^1*d5^1) + (1/3)*(a^1*d6^1) + (e^6/4 + 7*e^5/24 - 73*e^4/180 + 211*e^3/120 + 29*e^2/72 + 1/360)*(a^1) + (1/24)*(d2^3) + (1/12)*(d2^2*d3^1) + (e^3/8 - e^2/6 + 1/24)*(d2^2) + (e^3/6 - e^2/3 + 1/6)*(d2^1*d3^1) + (1/4)*(d2^1*d4^1) + (1/5)*(d2^1*d5^1) + (e^5/6 + 7*e^4/60 + 29*e^3/60 + 3*e^2/8 + 1/120)*(d2^1) + (1/9)*(d3^2) + (1/6)*(d3^1*d4^1) + (e^4/6 - e^3/6 + 5*e^2/36 + 1/36)*(d3^1) + (e^3/4 - e^2/3 + 1/12)*(d4^1) + (e^3/5 - 2*e^2/5 + 1/5)*(d5^1) + (1/3)*(d6^1) + (2/7)*(d7^1) + (e^7/5 + 127*e^6/420 - 5*e^5/24 + 32*e^4/45 + 139*e^3/120 + 49*e^2/360 + 1/2520)*(1) := by ring
  rw [key]
  have hh := fun (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) => mul_nonneg hx hy
  have m0 := hh _ (a^7) c0 (by positivity)
  have m1 := hh _ (a^6) c1 (by positivity)
  have m2 := hh _ (a^5*d2^1) c2 (by positivity)
  have m3 := hh _ (a^5) c3 (by positivity)
  have m4 := hh _ (a^4*d2^1) c4 (by positivity)
  have m5 := hh _ (a^4*d3^1) c5 (by positivity)
  have m6 := hh _ (a^4) c6 (by positivity)
  have m7 := hh _ (a^3*d2^2) c4 (by positivity)
  have m8 := hh _ (a^3*d2^1) c7 (by positivity)
  have m9 := hh _ (a^3*d3^1) c8 (by positivity)
  have m10 := hh _ (a^3*d4^1) c9 (by positivity)
  have m11 := hh _ (a^3) c10 (by positivity)
  have m12 := hh _ (a^2*d2^2) c11 (by positivity)
  have m13 := hh _ (a^2*d2^1*d3^1) c12 (by positivity)
  have m14 := hh _ (a^2*d2^1) c13 (by positivity)
  have m15 := hh _ (a^2*d3^1) c14 (by positivity)
  have m16 := hh _ (a^2*d4^1) c15 (by positivity)
  have m17 := hh _ (a^2*d5^1) c16 (by positivity)
  have m18 := hh _ (a^2) c17 (by positivity)
  have m19 := hh _ (a^1*d2^3) c4 (by positivity)
  have m20 := hh _ (a^1*d2^2) c18 (by positivity)
  have m21 := hh _ (a^1*d2^1*d3^1) c19 (by positivity)
  have m22 := hh _ (a^1*d2^1*d4^1) c15 (by positivity)
  have m23 := hh _ (a^1*d2^1) c20 (by positivity)
  have m24 := hh _ (a^1*d3^2) c8 (by positivity)
  have m25 := hh _ (a^1*d3^1) c21 (by positivity)
  have m26 := hh _ (a^1*d4^1) c22 (by positivity)
  have m27 := hh _ (a^1*d5^1) c23 (by positivity)
  have m28 := hh _ (a^1*d6^1) c19 (by positivity)
  have m29 := hh _ (a^1) c24 (by positivity)
  have m30 := hh _ (d2^3) c4 (by positivity)
  have m31 := hh _ (d2^2*d3^1) c9 (by positivity)
  have m32 := hh _ (d2^2) c25 (by positivity)
  have m33 := hh _ (d2^1*d3^1) c14 (by positivity)
  have m34 := hh _ (d2^1*d4^1) c15 (by positivity)
  have m35 := hh _ (d2^1*d5^1) c16 (by positivity)
  have m36 := hh _ (d2^1) c17 (by positivity)
  have m37 := hh _ (d3^2) c8 (by positivity)
  have m38 := hh _ (d3^1*d4^1) c12 (by positivity)
  have m39 := hh _ (d3^1) c26 (by positivity)
  have m40 := hh _ (d4^1) c13 (by positivity)
  have m41 := hh _ (d5^1) c27 (by positivity)
  have m42 := hh _ (d6^1) c19 (by positivity)
  have m43 := hh _ (d7^1) c28 (by positivity)
  have m44 := hh _ (1) c29 (by positivity)
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39, m40, m41, m42, m43, m44]


set_option maxHeartbeats 4000000 in
theorem glue3 (e t P1 P2 P3 h1 h2 h3 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ht : 0 < t) (ht1 : t ≤ 1)
  (l1 : t ≤ P1) (l2 : e^1*t^2 ≤ P2) (l3 : e^2*t^3 ≤ P3)
  (n1 : 1*h1 = P1*1) (n2 : 2*h2 = P1*h1 + P2*1) (n3 : 3*h3 = P1*h2 + P2*h1 + P3*1) :
  0 ≤ 2*h3 + (-e+(2-e)*e^2*t^2)*t^2*h1 - ((2+8*e)*e^2*t)*t^3*1 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ P1 = t*(1+a) := ⟨P1/t-1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
  obtain ⟨d2, hd2, rfl⟩ : ∃ d, 0 ≤ d ∧ P2 = t^2*(e^1+d) := ⟨P2/t^2-e^1, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d3, hd3, rfl⟩ : ∃ d, 0 ≤ d ∧ P3 = t^3*(e^2+d) := ⟨P3/t^3-e^2, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain rfl : h1 = t^1*(a + 1) := by
    linarith
  obtain rfl : h2 = t^2*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
    linarith
  obtain rfl : h3 = t^3*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) := by
    linarith
  have E1 := mul_nonneg (show 0 ≤ t^3 by positivity) (mul_nonneg ht.le (newt3b e a d2 d3 he0 he ha hd2 hd3))
  have E0 := mul_nonneg (show 0 ≤ t^3 by positivity) (mul_nonneg (sub_nonneg.2 ht1) (newt3a e a d2 d3 he0 he ha hd2 hd3))
  have E2 : 0 ≤ t^3*((2-e)*e^2*(t-1)^2*(a + 1)) := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) (by positivity))
  linarith

set_option maxHeartbeats 4000000 in
theorem glue4 (e t P1 P2 P3 P4 h1 h2 h3 h4 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ht : 0 < t) (ht1 : t ≤ 1)
  (l1 : t ≤ P1) (l2 : e^1*t^2 ≤ P2) (l3 : e^2*t^3 ≤ P3) (l4 : e^3*t^4 ≤ P4)
  (n1 : 1*h1 = P1*1) (n2 : 2*h2 = P1*h1 + P2*1) (n3 : 3*h3 = P1*h2 + P2*h1 + P3*1) (n4 : 4*h4 = P1*h3 + P2*h2 + P3*h1 + P4*1) :
  0 ≤ 2*h4 + (-e+(2-e)*e^2*t^2)*t^2*h2 - ((2+8*e)*e^2*t)*t^3*h1 + ((1-e/2)*e^2)*t^4*1 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ P1 = t*(1+a) := ⟨P1/t-1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
  obtain ⟨d2, hd2, rfl⟩ : ∃ d, 0 ≤ d ∧ P2 = t^2*(e^1+d) := ⟨P2/t^2-e^1, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d3, hd3, rfl⟩ : ∃ d, 0 ≤ d ∧ P3 = t^3*(e^2+d) := ⟨P3/t^3-e^2, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d4, hd4, rfl⟩ : ∃ d, 0 ≤ d ∧ P4 = t^4*(e^3+d) := ⟨P4/t^4-e^3, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain rfl : h1 = t^1*(a + 1) := by
    linarith
  obtain rfl : h2 = t^2*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
    linarith
  obtain rfl : h3 = t^3*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) := by
    linarith
  obtain rfl : h4 = t^4*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) := by
    linarith
  have E1 := mul_nonneg (show 0 ≤ t^4 by positivity) (mul_nonneg ht.le (newt4b e a d2 d3 d4 he0 he ha hd2 hd3 hd4))
  have E0 := mul_nonneg (show 0 ≤ t^4 by positivity) (mul_nonneg (sub_nonneg.2 ht1) (newt4a e a d2 d3 d4 he0 he ha hd2 hd3 hd4))
  have E2 : 0 ≤ t^4*((2-e)*e^2*(t-1)^2*(a^2/2 + a + d2/2 + e/2 + 1/2)) := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) (by positivity))
  linarith

set_option maxHeartbeats 4000000 in
theorem glue5 (e t P1 P2 P3 P4 P5 h1 h2 h3 h4 h5 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ht : 0 < t) (ht1 : t ≤ 1)
  (l1 : t ≤ P1) (l2 : e^1*t^2 ≤ P2) (l3 : e^2*t^3 ≤ P3) (l4 : e^3*t^4 ≤ P4) (l5 : e^4*t^5 ≤ P5)
  (n1 : 1*h1 = P1*1) (n2 : 2*h2 = P1*h1 + P2*1) (n3 : 3*h3 = P1*h2 + P2*h1 + P3*1) (n4 : 4*h4 = P1*h3 + P2*h2 + P3*h1 + P4*1) (n5 : 5*h5 = P1*h4 + P2*h3 + P3*h2 + P4*h1 + P5*1) :
  0 ≤ 2*h5 + (-e+(2-e)*e^2*t^2)*t^2*h3 - ((2+8*e)*e^2*t)*t^3*h2 + ((1-e/2)*e^2)*t^4*h1 + (9/5*e^3)*t^5*1 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ P1 = t*(1+a) := ⟨P1/t-1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
  obtain ⟨d2, hd2, rfl⟩ : ∃ d, 0 ≤ d ∧ P2 = t^2*(e^1+d) := ⟨P2/t^2-e^1, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d3, hd3, rfl⟩ : ∃ d, 0 ≤ d ∧ P3 = t^3*(e^2+d) := ⟨P3/t^3-e^2, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d4, hd4, rfl⟩ : ∃ d, 0 ≤ d ∧ P4 = t^4*(e^3+d) := ⟨P4/t^4-e^3, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d5, hd5, rfl⟩ : ∃ d, 0 ≤ d ∧ P5 = t^5*(e^4+d) := ⟨P5/t^5-e^4, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain rfl : h1 = t^1*(a + 1) := by
    linarith
  obtain rfl : h2 = t^2*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
    linarith
  obtain rfl : h3 = t^3*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) := by
    linarith
  obtain rfl : h4 = t^4*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) := by
    linarith
  obtain rfl : h5 = t^5*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) := by
    linarith
  have E1 := mul_nonneg (show 0 ≤ t^5 by positivity) (mul_nonneg ht.le (newt5b e a d2 d3 d4 d5 he0 he ha hd2 hd3 hd4 hd5))
  have E0 := mul_nonneg (show 0 ≤ t^5 by positivity) (mul_nonneg (sub_nonneg.2 ht1) (newt5a e a d2 d3 d4 d5 he0 he ha hd2 hd3 hd4 hd5))
  have E2 : 0 ≤ t^5*((2-e)*e^2*(t-1)^2*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6)) := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) (by positivity))
  linarith

set_option maxHeartbeats 4000000 in
theorem glue6 (e t P1 P2 P3 P4 P5 P6 h1 h2 h3 h4 h5 h6 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ht : 0 < t) (ht1 : t ≤ 1)
  (l1 : t ≤ P1) (l2 : e^1*t^2 ≤ P2) (l3 : e^2*t^3 ≤ P3) (l4 : e^3*t^4 ≤ P4) (l5 : e^4*t^5 ≤ P5) (l6 : e^5*t^6 ≤ P6)
  (n1 : 1*h1 = P1*1) (n2 : 2*h2 = P1*h1 + P2*1) (n3 : 3*h3 = P1*h2 + P2*h1 + P3*1) (n4 : 4*h4 = P1*h3 + P2*h2 + P3*h1 + P4*1) (n5 : 5*h5 = P1*h4 + P2*h3 + P3*h2 + P4*h1 + P5*1) (n6 : 6*h6 = P1*h5 + P2*h4 + P3*h3 + P4*h2 + P5*h1 + P6*1) :
  0 ≤ 2*h6 + (-e+(2-e)*e^2*t^2)*t^2*h4 - ((2+8*e)*e^2*t)*t^3*h3 + ((1-e/2)*e^2)*t^4*h2 + (9/5*e^3)*t^5*h1 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ P1 = t*(1+a) := ⟨P1/t-1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
  obtain ⟨d2, hd2, rfl⟩ : ∃ d, 0 ≤ d ∧ P2 = t^2*(e^1+d) := ⟨P2/t^2-e^1, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d3, hd3, rfl⟩ : ∃ d, 0 ≤ d ∧ P3 = t^3*(e^2+d) := ⟨P3/t^3-e^2, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d4, hd4, rfl⟩ : ∃ d, 0 ≤ d ∧ P4 = t^4*(e^3+d) := ⟨P4/t^4-e^3, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d5, hd5, rfl⟩ : ∃ d, 0 ≤ d ∧ P5 = t^5*(e^4+d) := ⟨P5/t^5-e^4, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d6, hd6, rfl⟩ : ∃ d, 0 ≤ d ∧ P6 = t^6*(e^5+d) := ⟨P6/t^6-e^5, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain rfl : h1 = t^1*(a + 1) := by
    linarith
  obtain rfl : h2 = t^2*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
    linarith
  obtain rfl : h3 = t^3*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) := by
    linarith
  obtain rfl : h4 = t^4*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) := by
    linarith
  obtain rfl : h5 = t^5*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) := by
    linarith
  obtain rfl : h6 = t^6*(a^6/720 + a^5/120 + a^4*d2/48 + a^4*e/48 + a^4/48 + a^3*d2/12 + a^3*d3/18 + a^3*e^2/18 + a^3*e/12 + a^3/36 + a^2*d2^2/16 + a^2*d2*e/8 + a^2*d2/8 + a^2*d3/6 + a^2*d4/8 + a^2*e^3/8 + 11*a^2*e^2/48 + a^2*e/8 + a^2/48 + a*d2^2/8 + a*d2*d3/6 + a*d2*e^2/6 + a*d2*e/4 + a*d2/12 + a*d3*e/6 + a*d3/6 + a*d4/4 + a*d5/5 + a*e^4/5 + 5*a*e^3/12 + 7*a*e^2/24 + a*e/12 + a/120 + d2^3/48 + d2^2*e/16 + d2^2/16 + d2*d3/6 + d2*d4/8 + d2*e^3/8 + 11*d2*e^2/48 + d2*e/8 + d2/48 + d3^2/18 + d3*e^2/9 + d3*e/6 + d3/18 + d4*e/8 + d4/8 + d5/5 + d6/6 + e^5/6 + 137*e^4/360 + 5*e^3/16 + 17*e^2/144 + e/48 + 1/720) := by
    linarith
  have E1 := mul_nonneg (show 0 ≤ t^6 by positivity) (mul_nonneg ht.le (newt6b e a d2 d3 d4 d5 d6 he0 he ha hd2 hd3 hd4 hd5 hd6))
  have E0 := mul_nonneg (show 0 ≤ t^6 by positivity) (mul_nonneg (sub_nonneg.2 ht1) (newt6a e a d2 d3 d4 d5 d6 he0 he ha hd2 hd3 hd4 hd5 hd6))
  have E2 : 0 ≤ t^6*((2-e)*e^2*(t-1)^2*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24)) := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) (by positivity))
  linarith

set_option maxHeartbeats 4000000 in
theorem glue7 (e t P1 P2 P3 P4 P5 P6 P7 h1 h2 h3 h4 h5 h6 h7 : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1/5) (ht : 0 < t) (ht1 : t ≤ 1)
  (l1 : t ≤ P1) (l2 : e^1*t^2 ≤ P2) (l3 : e^2*t^3 ≤ P3) (l4 : e^3*t^4 ≤ P4) (l5 : e^4*t^5 ≤ P5) (l6 : e^5*t^6 ≤ P6) (l7 : e^6*t^7 ≤ P7)
  (n1 : 1*h1 = P1*1) (n2 : 2*h2 = P1*h1 + P2*1) (n3 : 3*h3 = P1*h2 + P2*h1 + P3*1) (n4 : 4*h4 = P1*h3 + P2*h2 + P3*h1 + P4*1) (n5 : 5*h5 = P1*h4 + P2*h3 + P3*h2 + P4*h1 + P5*1) (n6 : 6*h6 = P1*h5 + P2*h4 + P3*h3 + P4*h2 + P5*h1 + P6*1) (n7 : 7*h7 = P1*h6 + P2*h5 + P3*h4 + P4*h3 + P5*h2 + P6*h1 + P7*1) :
  0 ≤ 2*h7 + (-e+(2-e)*e^2*t^2)*t^2*h5 - ((2+8*e)*e^2*t)*t^3*h4 + ((1-e/2)*e^2)*t^4*h3 + (9/5*e^3)*t^5*h2 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ P1 = t*(1+a) := ⟨P1/t-1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
  obtain ⟨d2, hd2, rfl⟩ : ∃ d, 0 ≤ d ∧ P2 = t^2*(e^1+d) := ⟨P2/t^2-e^1, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d3, hd3, rfl⟩ : ∃ d, 0 ≤ d ∧ P3 = t^3*(e^2+d) := ⟨P3/t^3-e^2, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d4, hd4, rfl⟩ : ∃ d, 0 ≤ d ∧ P4 = t^4*(e^3+d) := ⟨P4/t^4-e^3, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d5, hd5, rfl⟩ : ∃ d, 0 ≤ d ∧ P5 = t^5*(e^4+d) := ⟨P5/t^5-e^4, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d6, hd6, rfl⟩ : ∃ d, 0 ≤ d ∧ P6 = t^6*(e^5+d) := ⟨P6/t^6-e^5, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨d7, hd7, rfl⟩ : ∃ d, 0 ≤ d ∧ P7 = t^7*(e^6+d) := ⟨P7/t^7-e^6, by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith, by field_simp; ring⟩
  obtain rfl : h1 = t^1*(a + 1) := by
    linarith
  obtain rfl : h2 = t^2*(a^2/2 + a + d2/2 + e/2 + 1/2) := by
    linarith
  obtain rfl : h3 = t^3*(a^3/6 + a^2/2 + a*d2/2 + a*e/2 + a/2 + d2/2 + d3/3 + e^2/3 + e/2 + 1/6) := by
    linarith
  obtain rfl : h4 = t^4*(a^4/24 + a^3/6 + a^2*d2/4 + a^2*e/4 + a^2/4 + a*d2/2 + a*d3/3 + a*e^2/3 + a*e/2 + a/6 + d2^2/8 + d2*e/4 + d2/4 + d3/3 + d4/4 + e^3/4 + 11*e^2/24 + e/4 + 1/24) := by
    linarith
  obtain rfl : h5 = t^5*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120) := by
    linarith
  obtain rfl : h6 = t^6*(a^6/720 + a^5/120 + a^4*d2/48 + a^4*e/48 + a^4/48 + a^3*d2/12 + a^3*d3/18 + a^3*e^2/18 + a^3*e/12 + a^3/36 + a^2*d2^2/16 + a^2*d2*e/8 + a^2*d2/8 + a^2*d3/6 + a^2*d4/8 + a^2*e^3/8 + 11*a^2*e^2/48 + a^2*e/8 + a^2/48 + a*d2^2/8 + a*d2*d3/6 + a*d2*e^2/6 + a*d2*e/4 + a*d2/12 + a*d3*e/6 + a*d3/6 + a*d4/4 + a*d5/5 + a*e^4/5 + 5*a*e^3/12 + 7*a*e^2/24 + a*e/12 + a/120 + d2^3/48 + d2^2*e/16 + d2^2/16 + d2*d3/6 + d2*d4/8 + d2*e^3/8 + 11*d2*e^2/48 + d2*e/8 + d2/48 + d3^2/18 + d3*e^2/9 + d3*e/6 + d3/18 + d4*e/8 + d4/8 + d5/5 + d6/6 + e^5/6 + 137*e^4/360 + 5*e^3/16 + 17*e^2/144 + e/48 + 1/720) := by
    linarith
  obtain rfl : h7 = t^7*(a^7/5040 + a^6/720 + a^5*d2/240 + a^5*e/240 + a^5/240 + a^4*d2/48 + a^4*d3/72 + a^4*e^2/72 + a^4*e/48 + a^4/144 + a^3*d2^2/48 + a^3*d2*e/24 + a^3*d2/24 + a^3*d3/18 + a^3*d4/24 + a^3*e^3/24 + 11*a^3*e^2/144 + a^3*e/24 + a^3/144 + a^2*d2^2/16 + a^2*d2*d3/12 + a^2*d2*e^2/12 + a^2*d2*e/8 + a^2*d2/24 + a^2*d3*e/12 + a^2*d3/12 + a^2*d4/8 + a^2*d5/10 + a^2*e^4/10 + 5*a^2*e^3/24 + 7*a^2*e^2/48 + a^2*e/24 + a^2/240 + a*d2^3/48 + a*d2^2*e/16 + a*d2^2/16 + a*d2*d3/6 + a*d2*d4/8 + a*d2*e^3/8 + 11*a*d2*e^2/48 + a*d2*e/8 + a*d2/48 + a*d3^2/18 + a*d3*e^2/9 + a*d3*e/6 + a*d3/18 + a*d4*e/8 + a*d4/8 + a*d5/5 + a*d6/6 + a*e^5/6 + 137*a*e^4/360 + 5*a*e^3/16 + 17*a*e^2/144 + a*e/48 + a/720 + d2^3/48 + d2^2*d3/24 + d2^2*e^2/24 + d2^2*e/16 + d2^2/48 + d2*d3*e/12 + d2*d3/12 + d2*d4/8 + d2*d5/10 + d2*e^4/10 + 5*d2*e^3/24 + 7*d2*e^2/48 + d2*e/24 + d2/240 + d3^2/18 + d3*d4/12 + d3*e^3/12 + 11*d3*e^2/72 + d3*e/12 + d3/72 + d4*e^2/12 + d4*e/8 + d4/24 + d5*e/10 + d5/10 + d6/6 + d7/7 + e^6/7 + 7*e^5/20 + 29*e^4/90 + 7*e^3/48 + 5*e^2/144 + e/240 + 1/5040) := by
    linarith
  have E1 := mul_nonneg (show 0 ≤ t^7 by positivity) (mul_nonneg ht.le (newt7b e a d2 d3 d4 d5 d6 d7 he0 he ha hd2 hd3 hd4 hd5 hd6 hd7))
  have E0 := mul_nonneg (show 0 ≤ t^7 by positivity) (mul_nonneg (sub_nonneg.2 ht1) (newt7a e a d2 d3 d4 d5 d6 d7 he0 he ha hd2 hd3 hd4 hd5 hd6 hd7))
  have E2 : 0 ≤ t^7*((2-e)*e^2*(t-1)^2*(a^5/120 + a^4/24 + a^3*d2/12 + a^3*e/12 + a^3/12 + a^2*d2/4 + a^2*d3/6 + a^2*e^2/6 + a^2*e/4 + a^2/12 + a*d2^2/8 + a*d2*e/4 + a*d2/4 + a*d3/3 + a*d4/4 + a*e^3/4 + 11*a*e^2/24 + a*e/4 + a/24 + d2^2/8 + d2*d3/6 + d2*e^2/6 + d2*e/4 + d2/12 + d3*e/6 + d3/6 + d4/4 + d5/5 + e^4/5 + 5*e^3/12 + 7*e^2/24 + e/12 + 1/120)) := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) (by positivity))
  linarith

end OMA.C62

end MCert

section MBH
open Set Filter Topology PowerSeries
namespace OMA.C62

variable {q : ℝ} {c : ℕ → ℝ} {t : ℝ}

/-- the series `A = ∑_{j≥2} (z^j - z) Q_j`, coefficient of `z^j` -/
noncomputable def Ac (q : ℝ) (c : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then - Rf q c t else Qf q c j t
noncomputable def A1c (q : ℝ) (c : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then - R1f q c t else Q1f q c j t

noncomputable def As (q : ℝ) (c : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ := PowerSeries.mk (Ac q c t)
noncomputable def A1s (q : ℝ) (c : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ := PowerSeries.mk (A1c q c t)
noncomputable def Bs (q : ℝ) (c : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ :=
  C (2:ℝ) - C (3:ℝ) * As q c t + As q c t * As q c t + A1s q c t
noncomputable def bc (q : ℝ) (c : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ := coeff i (Bs q c t)

theorem bc_eq (i : ℕ) : bc q c t i = (if i = 0 then 2 else 0) - 3 * Ac q c t i
    + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, Ac q c t p.1 * Ac q c t p.2 + A1c q c t i := by
  unfold bc Bs
  rw [map_add, map_add, map_sub, coeff_C, coeff_C_mul, coeff_mul]
  simp [As, A1s]

theorem Ac0 : Ac q c t 0 = 0 := by simp [Ac]
theorem Ac1 : Ac q c t 1 = - Rf q c t := by simp [Ac]
theorem Ac_ge {j : ℕ} (hj : 2 ≤ j) : Ac q c t j = Qf q c j t := by
  unfold Ac; rw [if_neg (by omega), if_neg (by omega)]
theorem A1c_ge {j : ℕ} (hj : 2 ≤ j) : A1c q c t j = Q1f q c j t := by
  unfold A1c; rw [if_neg (by omega), if_neg (by omega)]

theorem bc0 : bc q c t 0 = 2 := by
  rw [bc_eq]; simp [Ac0, A1c]
theorem bc1 : bc q c t 1 = 3 * Rf q c t - R1f q c t := by
  rw [bc_eq]; simp [Finset.Nat.antidiagonal_succ, Ac0, Ac1, A1c]; ring
theorem bc2 : bc q c t 2 = Nf q c 2 t + Rf q c t ^ 2 := by
  rw [bc_eq]; simp [Finset.Nat.antidiagonal_succ, Ac0, Ac1, Ac_ge, A1c_ge, Nf]; ring
theorem bc3 : bc q c t 3 = Nf q c 3 t - 2 * Rf q c t * Qf q c 2 t := by
  rw [bc_eq]; simp [Finset.Nat.antidiagonal_succ, Ac0, Ac1, Ac_ge, A1c_ge, Nf]; ring
theorem bc4 : bc q c t 4 = Nf q c 4 t - 2 * Rf q c t * Qf q c 3 t + Qf q c 2 t ^ 2 := by
  rw [bc_eq]; simp [Finset.Nat.antidiagonal_succ, Ac0, Ac1, Ac_ge, A1c_ge, Nf]; ring
theorem bc5 : bc q c t 5 = Nf q c 5 t - 2 * Rf q c t * Qf q c 4 t + 2 * Qf q c 2 t * Qf q c 3 t := by
  rw [bc_eq]; simp [Finset.Nat.antidiagonal_succ, Ac0, Ac1, Ac_ge, A1c_ge, Nf]; ring

theorem Cdata.bc_nonneg (D : Cdata q c) (ht : 0 ≤ t) (ht1 : t ≤ 1) {i : ℕ} (hi : 6 ≤ i) : 0 ≤ bc q c t i := by
  have hq : 0 < q := by linarith [D.hq]
  rw [bc_eq, if_neg (by omega), Ac_ge (by omega), A1c_ge (by omega)]
  have hN : 0 ≤ Nf q c i t := by
    have h := D.N_lower (j := i) (by omega) ht ht1
    have h2 : (0:ℝ) ≤ (i:ℝ) - 3 := by
      have : (6:ℝ) ≤ i := by exact_mod_cast hi
      linarith
    exact le_trans (by positivity) h
  have hS : 0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, Ac q c t p.1 * Ac q c t p.2 := by
    let s : Finset (ℕ × ℕ) := {(1, i-1), (i-1, 1), (2, i-2), (i-2, 2)}
    have hsub : s ⊆ Finset.HasAntidiagonal.antidiagonal i := by
      intro p hp
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega
    have hs : 0 ≤ ∑ p ∈ s, Ac q c t p.1 * Ac q c t p.2 := by
      simp only [s]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [Ac1]
        rw [Ac_ge (j := i-1) (by omega), Ac_ge (j := i-2) (by omega), Ac_ge (j := 2) le_rfl]
        have h := D.cross ht ht1 (i := i-2) (by omega)
        rw [show i-2+1 = i-1 by omega] at h
        linarith
      · simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    refine hs.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    rintro ⟨a, b⟩ hp hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only at hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hn
    by_cases ha : a = 0
    · simp [ha, Ac0]
    by_cases hb : b = 0
    · simp [hb, Ac0]
    have ha1 : a ≠ 1 := by omega
    have hb1 : b ≠ 1 := by omega
    simp only []
    rw [Ac_ge (by omega), Ac_ge (by omega)]
    exact mul_nonneg (D.Q_nonneg _ ht) (D.Q_nonneg _ ht)
  unfold Nf at hN
  linarith

/-- the algebraic data at a point `t` -/
structure Pt (q : ℝ) (t : ℝ) (h P : ℕ → ℝ) : Prop where
  h0 : h 0 = 1
  pos : ∀ k, 0 < h k
  P1 : t ≤ P 1
  Pj : ∀ j, 2 ≤ j → (1/q)^(j-1) * t^j ≤ P j
  newton : ∀ k : ℕ, (k:ℝ) * h k = ∑ j ∈ Finset.Icc 1 k, P j * h (k - j)
  logc : ∀ i : ℕ, ((i:ℝ)+1) * h (i+1)^2 ≤ ((i:ℝ)+2) * h i * h (i+2)

noncomputable def BH (q : ℝ) (c : ℕ → ℝ) (t : ℝ) (h : ℕ → ℝ) (k : ℕ) : ℝ := coeff k (Bs q c t * PowerSeries.mk h)

theorem BH_eq (h : ℕ → ℝ) (k : ℕ) : BH q c t h k = ∑ i ∈ Finset.range (k+1), bc q c t i * h (k-i) := by
  unfold BH
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Bs q c t) * coeff j (PowerSeries.mk h))]
  simp [bc]

theorem Pt.lc8 {h P : ℕ → ℝ} (H : Pt q t h P) (m i a : ℕ) (hm : 3 ≤ m) (hia : i + a = m + 3) (ha : a ≤ 3) :
    ((8:ℝ)-a-1) * h (i+1)^2 ≤ ((8:ℝ)-a) * h i * h (i+2) := by
  have p := H.pos
  have h1 := H.logc i
  have hi : (i:ℝ) = m + 3 - a := by
    have : (i:ℝ) + a = m + 3 := by exact_mod_cast hia
    linarith
  have hmr : (3:ℝ) ≤ m := by exact_mod_cast hm
  have har : (a:ℝ) ≤ 3 := by exact_mod_cast ha
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  rw [hi] at h1
  have hB : 0 < h i * h (i+2) := mul_pos (p _) (p _)
  have hi0 : (0:ℝ) < (m:ℝ)+3-a+1 := by linarith
  have h2 : ((8:ℝ)-a-1) * ((m:ℝ)+3-a+2) ≤ ((m:ℝ)+3-a+1) * ((8:ℝ)-a) := by nlinarith
  have h3 : ((m:ℝ)+3-a+1) * (((8:ℝ)-a-1) * h (i+1)^2) ≤ ((m:ℝ)+3-a+1) * (((8:ℝ)-a) * h i * h (i+2)) := by
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (8:ℝ)-a-1 by linarith)
    have h5 := mul_le_mul_of_nonneg_right h2 hB.le
    calc _ = ((8:ℝ)-a-1) * (((m:ℝ)+3-a+1) * h (i+1)^2) := by ring
      _ ≤ _ := h4
      _ = (((8:ℝ)-a-1) * ((m:ℝ)+3-a+2)) * (h i * h (i+2)) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hi0

set_option maxHeartbeats 2000000 in
theorem Pt.BH_pos {h P : ℕ → ℝ} (D : Cdata q c) (H : Pt q t h P) (ht : 0 < t) (ht1 : t ≤ 1) {k : ℕ} (hk : 3 ≤ k) :
    0 < BH q c t h k := by
  have hq : 0 < q := by linarith [D.hq]
  obtain ⟨he0, he⟩ := D.he
  have p := H.pos
  have b1 : 0 < bc q c t 1 := by rw [bc1]; linarith [D.b1_pos ht ht1]
  have b2 := D.b2 ht.le ht1
  have b3 := D.b3 ht.le ht1
  have b4 := D.b4 ht.le ht1
  have b5 := D.b5 ht.le ht1
  rw [← bc2] at b2; rw [← bc3] at b3; rw [← bc4] at b4; rw [← bc5] at b5
  rw [BH_eq]
  by_cases hk8 : 8 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k-5, by omega⟩
    rw [show m+5+1 = 6 + m by ring, Finset.sum_range_add]
    have hrest : 0 ≤ ∑ x ∈ Finset.range m, bc q c t (6+x) * h (m+5-(6+x)) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (D.bc_nonneg ht.le ht1 (by omega)) (p _).le
    have l1 := H.lc8 m (m+3) 0 (by omega) (by omega) (by omega)
    have l2 := H.lc8 m (m+2) 1 (by omega) (by omega) (by omega)
    have l3 := H.lc8 m (m+1) 2 (by omega) (by omega) (by omega)
    have l4 := H.lc8 m m 3 (by omega) (by omega) (by omega)
    norm_num at l1 l2 l3 l4
    have hc := bh8 (1/q) t (h (m+5)) (h (m+4)) (h (m+3)) (h (m+2)) (h (m+1)) (h m) he0 he ht.le ht1
      (p _) (p _) (p _) (p _) (p _) (p _) (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc0, Nat.sub_zero, zero_add]
    rw [show m+5-1 = m+4 by omega, show m+5-2 = m+3 by omega, show m+5-3 = m+2 by omega,
      show m+5-4 = m+1 by omega, show m+5-5 = m by omega]
    have m1 := mul_pos b1 (p (m+4))
    have m2 := mul_le_mul_of_nonneg_right b2 (p (m+3)).le
    have m3 := mul_le_mul_of_nonneg_right b3 (p (m+2)).le
    have m4 := mul_le_mul_of_nonneg_right b4 (p (m+1)).le
    have m5 := mul_le_mul_of_nonneg_right b5 (p m).le
    linarith
  · have n := H.newton
    have P1 := H.P1
    have P2 := H.Pj 2 le_rfl
    have P3 := H.Pj 3 (by norm_num)
    have P4 := H.Pj 4 (by norm_num)
    have P5 := H.Pj 5 (by norm_num)
    have P6 := H.Pj 6 (by norm_num)
    have P7 := H.Pj 7 (by norm_num)
    have n1 := n 1
    have n2 := n 2
    have n3 := n 3
    have n4 := n 4
    have n5 := n 5
    have n6 := n 6
    have n7 := n 7
    have b6 := D.bc_nonneg ht.le ht1 (i := 6) le_rfl
    have b7 := D.bc_nonneg ht.le ht1 (i := 7) (by norm_num)
    have m1 := mul_pos b1 (p (k-1))
    have m2 := mul_le_mul_of_nonneg_right b2 (p (k-2)).le
    have m3 := mul_le_mul_of_nonneg_right b3 (p (k-3)).le
    have m4 := mul_le_mul_of_nonneg_right b4 (p (k-4)).le
    have m5 := mul_le_mul_of_nonneg_right b5 (p (k-5)).le
    have m6 := mul_nonneg b6 (p (k-6)).le
    have m7 := mul_nonneg b7 (p (k-7)).le
    simp only [show Finset.Icc 1 1 = {1} from rfl, show Finset.Icc 1 2 = {1,2} from rfl,
      show Finset.Icc 1 3 = {1,2,3} from rfl, show Finset.Icc 1 4 = {1,2,3,4} from rfl,
      show Finset.Icc 1 5 = {1,2,3,4,5} from rfl, show Finset.Icc 1 6 = {1,2,3,4,5,6} from rfl,
      show Finset.Icc 1 7 = {1,2,3,4,5,6,7} from rfl] at n1 n2 n3 n4 n5 n6 n7
    simp [H.h0] at n1 n2 n3 n4 n5 n6 n7
    simp only [show 2-1=1 from rfl, show 3-1=2 from rfl, show 4-1=3 from rfl, show 5-1=4 from rfl,
      show 6-1=5 from rfl, show 7-1=6 from rfl] at P2 P3 P4 P5 P6 P7
    have hk' : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl
    · have hc := glue3 (1/q) t (P 1) (P 2) (P 3) (h 1) (h 2) (h 3) he0.le he ht ht1 P1 P2 P3
        (by linarith) (by linarith) (by linarith)
      simp [Finset.sum_range_succ, bc0, H.h0] at m1 m2 m3 ⊢
      norm_num at hc
      linarith
    · have hc := glue4 (1/q) t (P 1) (P 2) (P 3) (P 4) (h 1) (h 2) (h 3) (h 4) he0.le he ht ht1 P1 P2 P3 P4
        (by linarith) (by linarith) (by linarith) (by linarith)
      simp [Finset.sum_range_succ, bc0, H.h0] at m1 m2 m3 m4 ⊢
      norm_num at hc
      linarith
    · have hc := glue5 (1/q) t (P 1) (P 2) (P 3) (P 4) (P 5) (h 1) (h 2) (h 3) (h 4) (h 5) he0.le he ht ht1 P1 P2 P3 P4 P5
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      simp [Finset.sum_range_succ, bc0, H.h0] at m1 m2 m3 m4 m5 ⊢
      norm_num at hc
      linarith
    · have hc := glue6 (1/q) t (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) he0.le he ht ht1
        P1 P2 P3 P4 P5 P6 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      simp [Finset.sum_range_succ, bc0, H.h0] at m1 m2 m3 m4 m5 m6 ⊢
      norm_num at hc
      linarith
    · have hc := glue7 (1/q) t (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)
        he0.le he ht ht1 P1 P2 P3 P4 P5 P6 P7
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      simp [Finset.sum_range_succ, bc0, H.h0] at m1 m2 m3 m4 m5 m6 m7 ⊢
      norm_num at hc
      linarith

end OMA.C62

end MBH

section MAn
open Set Filter Topology MeasureTheory
namespace OMA.C62

structure Sys (q : ℝ) (c : ℕ → ℝ) (h P : ℕ → ℝ → ℝ) : Prop where
  D : Cdata q c
  pt : ∀ t, 0 < t → t < 1 → Pt q t (fun k => h k t) (fun j => P j t)
  der : ∀ k t, 0 < t → t < 1 → HasDerivAt (h k) ((∑ j ∈ Finset.Icc 1 k, Qf q c j t * h (k-j) t)/t) t
  Q1R : ∀ t, 0 < t → t < 1 → Qf q c 1 t + Rf q c t = t/(1-t)
  small : ∀ k, ∃ C, ∀ t, 0 < t → t ≤ 1/2 → h k t ≤ C * t^k

variable {q : ℝ} {c : ℕ → ℝ} {h P : ℕ → ℝ → ℝ}

/-! ### sums -/

theorem conv_le (N : ℕ) (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ k ∈ Finset.range (N+1), ∑ j ∈ Finset.Icc 1 k, a j * b (k-j)
      ≤ (∑ j ∈ Finset.Icc 1 N, a j) * ∑ i ∈ Finset.range (N+1), b i := by
  rw [Finset.sum_comm' (t' := Finset.Icc 1 N) (s' := fun j => Finset.Icc j N) (by
    intro k j; simp only [Finset.mem_range, Finset.mem_Icc]; omega)]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ha j)
  rw [Finset.mem_Icc] at hj
  have : ∑ k ∈ Finset.Icc j N, b (k-j) = ∑ i ∈ Finset.range (N+1-j), b i := by
    refine Finset.sum_nbij' (fun k => k - j) (fun i => i + j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro k hk; omega
    · intro k hk; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hb i)

theorem sum_Icc_one (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ Finset.Icc 1 N, f j ≤ f 1 + ∑ i ∈ Finset.range N, f (i+2) := by
  have key : ∀ n, ∑ j ∈ Finset.Icc 1 (n+1), f j = f 1 + ∑ i ∈ Finset.range n, f (i+2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]; ring_nf
  refine le_trans ?_ (key N).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun i _ _ => hf i)

/-! ### Gronwall -/

noncomputable def SN (h : ℕ → ℝ → ℝ) (N : ℕ) (z t : ℝ) : ℝ := ∑ k ∈ Finset.range (N+1), z^k * h k t

theorem Sys.h_pos (H : Sys q c h P) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) : 0 < h k t := (H.pt t ht ht1).pos k

theorem Sys.SN_nonneg (H : Sys q c h P) {t z : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 0 ≤ z) (N : ℕ) : 0 ≤ SN h N z t :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hz k) (H.h_pos ht ht1 k).le

theorem Sys.Q1_nonneg (H : Sys q c h P) {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 ≤ Qf q c j t := H.D.Q_nonneg j ht.le

theorem Sys.SN_der (H : Sys q c h P) {t z : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 0 ≤ z) (hz2 : z ≤ 2) (N : ℕ) :
    ∃ d, HasDerivAt (SN h N z) d t ∧ d ≤ (z/(1-t) + 5/3*t) * SN h N z t := by
  refine ⟨∑ k ∈ Finset.range (N+1), z^k * ((∑ j ∈ Finset.Icc 1 k, Qf q c j t * h (k-j) t)/t), ?_, ?_⟩
  · unfold SN
    exact HasDerivAt.fun_sum fun k _ => (H.der k t ht ht1).const_mul (z^k)
  · have hQ := fun j => H.Q1_nonneg ht j
    have hS := H.SN_nonneg ht ht1 hz N
    have e1 : ∑ k ∈ Finset.range (N+1), z^k * ((∑ j ∈ Finset.Icc 1 k, Qf q c j t * h (k-j) t)/t)
        = (∑ k ∈ Finset.range (N+1), ∑ j ∈ Finset.Icc 1 k, (z^j * Qf q c j t) * (z^(k-j) * h (k-j) t))/t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have : z^k = z^j * z^(k-j) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [e1]
    have h1 := conv_le N (fun j => z^j * Qf q c j t) (fun i => z^i * h i t)
      (fun j => mul_nonneg (pow_nonneg hz j) (hQ j)) (fun i => mul_nonneg (pow_nonneg hz i) (H.h_pos ht ht1 i).le)
    have h2 : ∑ j ∈ Finset.Icc 1 N, z^j * Qf q c j t ≤ z*(t/(1-t)) + 5/3*t^2 := by
      refine (sum_Icc_one N (fun j => z^j * Qf q c j t) (fun j => mul_nonneg (pow_nonneg hz j) (hQ j))).trans ?_
      have h3 := H.D.sum_two_pow ht.le ht1.le N
      have h4 : ∑ i ∈ Finset.range N, z^(i+2) * Qf q c (i+2) t ≤ ∑ i ∈ Finset.range N, (2:ℝ)^(i+2) * Qf q c (i+2) t :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hz2 _) (hQ _)
      have h5 := H.Q1R t ht ht1
      have h6 := H.D.R_pos ht ht1.le
      have h7 : z * Qf q c 1 t ≤ z * (t/(1-t)) := mul_le_mul_of_nonneg_left (by linarith) hz
      simp only [pow_one]
      linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hS)
    rw [div_le_iff₀ ht]
    refine h3.trans (le_of_eq ?_)
    have : 1 - t ≠ 0 := by linarith
    unfold SN
    field_simp

theorem Sys.h_tendsto_zero (H : Sys q c h P) {k : ℕ} (hk : 1 ≤ k) : Tendsto (h k) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := H.small k
  have h1 : Tendsto (fun t : ℝ => C * t^k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => C * t^k) (𝓝 0) (𝓝 (C * 0^k)) := by
      apply Continuous.tendsto; fun_prop
    rw [zero_pow (by omega), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
    exact (H.h_pos ht.1 (by linarith [ht.2]) k).le
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
    exact hC t ht.1 ht.2.le

theorem Sys.SN_tendsto (H : Sys q c h P) (z : ℝ) (N : ℕ) : Tendsto (SN h N z) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t => ∑ k ∈ Finset.range (N+1), z^k * h k t) (𝓝[>] 0)
      (𝓝 (∑ k ∈ Finset.range (N+1), if k = 0 then (1:ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, one_mul, if_true]
      refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      exact ((H.pt t ht.1 ht.2).h0).symm
    · rw [if_neg (by omega)]
      simpa using (H.h_tendsto_zero hk).const_mul (z^k)
  have h2 : (∑ k ∈ Finset.range (N+1), if k = 0 then (1:ℝ) else 0) = 1 := by simp
  rw [h2] at h1
  exact h1

theorem Sys.SN_le (H : Sys q c h P) {t z : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 0 ≤ z) (hz2 : z ≤ 2) (N : ℕ) :
    SN h N z t ≤ 3 * (1-t)^(-z) := by
  let φ : ℝ → ℝ := fun s => SN h N z s * ((1-s)^z * Real.exp (-(5/6)*s^2))
  have hder : ∀ s ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivAt φ d s ∧ d ≤ 0 := by
    intro s hs
    obtain ⟨d, hd, hle⟩ := H.SN_der hs.1 hs.2 hz hz2 N
    have hu : 0 < 1 - s := by linarith [hs.2]
    have e1 : HasDerivAt (fun s : ℝ => (1-s)^z) (-1 * z * (1-s)^(z-1)) s :=
      ((hasDerivAt_id s).const_sub 1).rpow_const (Or.inl hu.ne')
    have e2 : HasDerivAt (fun s : ℝ => Real.exp (-(5/6)*s^2)) (Real.exp (-(5/6)*s^2) * (-(5/6)*(2*s))) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (-(5/6:ℝ))).exp
      simpa using this
    have e3 := hd.mul (e1.mul e2)
    refine ⟨_, e3, ?_⟩
    have e4 : (1-s)^(z-1) = (1-s)^z/(1-s) := by rw [Real.rpow_sub_one hu.ne']
    simp only [Pi.mul_apply]
    rw [e4]
    have hw : 0 < (1-s)^z * Real.exp (-(5/6)*s^2) := mul_pos (Real.rpow_pos_of_pos hu z) (Real.exp_pos _)
    have : d * ((1-s)^z * Real.exp (-(5/6)*s^2)) + SN h N z s * (-1 * z * ((1-s)^z/(1-s)) * Real.exp (-(5/6)*s^2)
        + (1-s)^z * (Real.exp (-(5/6)*s^2) * (-(5/6)*(2*s))))
        = (d - (z/(1-s) + 5/3*s) * SN h N z s) * ((1-s)^z * Real.exp (-(5/6)*s^2)) := by
      field_simp; ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  have hanti : AntitoneOn φ (Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · intro s hs
      obtain ⟨d, hd, _⟩ := hder s hs
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      obtain ⟨d, hd, _⟩ := hder s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      obtain ⟨d, hd, hle⟩ := hder s hs
      rw [hd.deriv]; exact hle
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    have h1 := H.SN_tendsto z N
    have h2 : Tendsto (fun s : ℝ => (1-s)^z * Real.exp (-(5/6)*s^2)) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun s : ℝ => (1-s)^z * Real.exp (-(5/6)*s^2)) 0 := by
        refine ContinuousAt.mul ?_ (by fun_prop)
        exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
      have h3 := this.tendsto
      simp at h3
      exact (this.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
    have h4 := h1.mul h2
    rw [mul_one] at h4
    exact h4
  have h1 : φ t ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht1⟩ ⟨ht, ht1⟩ hs.2.le
  have hu : 0 < 1 - t := by linarith
  have hup : 0 < (1-t)^z := Real.rpow_pos_of_pos hu z
  have he : Real.exp ((5/6)*t^2) ≤ 3 := by
    have : (5/6)*t^2 ≤ 1 := by nlinarith
    have h2 := Real.exp_le_exp.2 this
    have h3 := Real.exp_one_lt_d9
    linarith
  rw [Real.rpow_neg hu.le]
  have e5 : SN h N z t = φ t * Real.exp ((5/6)*t^2) * ((1-t)^z)⁻¹ := by
    simp only [φ]
    have : Real.exp (-(5/6)*t^2) * Real.exp ((5/6)*t^2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc SN h N z t = SN h N z t * (Real.exp (-(5/6)*t^2) * Real.exp ((5/6)*t^2)) * ((1-t)^z * ((1-t)^z)⁻¹) := by
          rw [this, mul_inv_cancel₀ hup.ne']; ring
      _ = _ := by ring
  rw [e5]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hup).le
  calc φ t * Real.exp ((5/6)*t^2) ≤ 1 * 3 := mul_le_mul h1 he (Real.exp_pos _).le (by norm_num)
    _ = 3 := by norm_num

theorem Sys.h_le (H : Sys q c h P) {t z : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 0 ≤ z) (hz2 : z ≤ 2) (k : ℕ) :
    z^k * h k t ≤ 3 * (1-t)^(-z) := by
  refine le_trans ?_ (H.SN_le ht ht1 hz hz2 k)
  exact Finset.single_le_sum (f := fun k => z^k * h k t) (fun i _ => mul_nonneg (pow_nonneg hz i) (H.h_pos ht ht1 i).le)
    (Finset.mem_range.2 (Nat.lt_succ_self k))

/-- the master bound -/
theorem Sys.h_bound (H : Sys q c h P) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 < t → t < 1 → h k t ≤ C * t^k * (1-t)^(-(1/2:ℝ)) := by
  obtain ⟨C1, hC1⟩ := H.small k
  refine ⟨|C1| + 3*4^k, by positivity, fun t ht ht1 => ?_⟩
  have hu : 0 < 1 - t := by linarith
  have hw : 1 ≤ (1-t)^(-(1/2:ℝ)) := by
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu (by linarith) (by norm_num)
  rcases le_total t (1/2) with h2 | h2
  · have h3 := hC1 t ht h2
    have h4 : C1 * t^k ≤ (|C1| + 3*4^k) * t^k := by
      have : C1 ≤ |C1| + 3*4^k := (le_abs_self C1).trans (by linarith [show (0:ℝ) ≤ 3*4^k by positivity])
      gcongr
    have h5 : 0 ≤ (|C1| + 3*4^k) * t^k := by positivity
    nlinarith
  · have h3 := H.h_le ht ht1 (z := 1/2) (by norm_num) (by norm_num) k
    have h4 : (1:ℝ) ≤ 2^k * t^k := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    have h5 : h k t ≤ 3*2^k * (1-t)^(-(1/2:ℝ)) := by
      have e : h k t = 2^k * ((1/2)^k * h k t) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rw [e]
      calc 2^k * ((1/2)^k * h k t) ≤ 2^k * (3 * (1-t)^(-(1/2:ℝ))) := by gcongr
        _ = _ := by ring
    have h6 : (3:ℝ)*2^k ≤ (|C1| + 3*4^k) * t^k := by
      have e4 : (4:ℝ)^k = 2^k*2^k := by rw [← mul_pow]; norm_num
      have a1 : 0 ≤ |C1| * t^k := by positivity
      have a2 : (3:ℝ)*2^k*1 ≤ 3*2^k*(2^k * t^k) := by gcongr
      rw [e4]; nlinarith
    exact h5.trans (mul_le_mul_of_nonneg_right h6 (by linarith))

end OMA.C62

end MAn

section MInt
open Set Filter Topology MeasureTheory
namespace OMA.C62

variable {q : ℝ} {c : ℕ → ℝ} {h P : ℕ → ℝ → ℝ}

/-! ### integrability -/

theorem integrable_rpow {s : ℝ} (hs : s < 1) : IntegrableOn (fun t : ℝ => (1-t)^(-s)) (Ioo 0 1) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x^(-s)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := (h1.comp_sub_left 1)
  simp only [sub_zero, sub_self] at h2
  have h3 := h2.symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h3
  exact h3

theorem integrable_of_bound {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo 0 1)) {C : ℝ}
    (hb : ∀ t, 0 < t → t < 1 → |f t| ≤ C * (1-t)^(-(1/2:ℝ))) : IntegrableOn f (Ioo 0 1) := by
  refine Integrable.mono' ((integrable_rpow (s := 1/2) (by norm_num)).const_mul C)
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact hb t ht.1 ht.2

/-! ### the functions -/

theorem Sys.h_cont (H : Sys q c h P) (k : ℕ) : ContinuousOn (h k) (Ioo 0 1) := fun t ht =>
  (H.der k t ht.1 ht.2).continuousAt.continuousWithinAt

theorem Cdata.Ac_hasDerivAt (D : Cdata q c) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (j : ℕ) :
    HasDerivAt (fun t => Ac q c t j) (A1c q c t j / t) t := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · simp only [Ac0, A1c, if_true, zero_div]; exact hasDerivAt_const t 0
    · simp only [Ac1, A1c]
      have := (D.R_hasDerivAt ht ht1).neg
      refine this.congr_deriv ?_
      simp [neg_div]
  · simp only [Ac_ge hj, A1c_ge hj]
    exact D.Q_hasDerivAt hj ht ht1

theorem Cdata.Ac_abs (D : Cdata q c) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) : |Ac q c t j| ≤ t^j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · simp [Ac0]
    · rw [Ac1, abs_neg, abs_of_nonneg ((D.Q_nonneg 2 ht).trans (D.R_lower ht ht1)), pow_one]
      have := D.R_le ht ht1
      nlinarith
  · rw [Ac_ge hj, abs_of_nonneg (D.Q_nonneg j ht)]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j-2, by omega⟩
    refine (D.Q_le_pow i ht ht1).trans ?_
    have h1 : (t/5)^i ≤ t^i := pow_le_pow_left₀ (by positivity) (by linarith) i
    calc 1/4*t^2*(t/5)^i ≤ 1*t^2*t^i := by gcongr; norm_num
      _ = t^(i+2) := by ring

/-- `g_k = [(1-A)H]_k` -/
noncomputable def gk (q : ℝ) (c : ℕ → ℝ) (h : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  h k t - ∑ i ∈ Finset.range (k+1), Ac q c t i * h (k-i) t

theorem gk_eq (k : ℕ) (t : ℝ) : gk q c h k t
    = PowerSeries.coeff k ((1 - As q c t) * PowerSeries.mk (fun k => h k t)) := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (As q c t) * PowerSeries.coeff j (PowerSeries.mk (fun k => h k t)))]
  simp [gk, As]

theorem Sys.der_sum (H : Sys q c h P) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k+1), Qf q c j t * h (k+1-j) t
      = t/(1-t) * h k t + ∑ i ∈ Finset.range (k+2), Ac q c t i * h (k+1-i) t := by
  have h1 : ∑ i ∈ Finset.range (k+2), Ac q c t i * h (k+1-i) t = ∑ i ∈ Finset.Icc 1 (k+1), Ac q c t i * h (k+1-i) t := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Ac0, zero_mul, zero_add]
    rfl
  rw [h1, ← Finset.add_sum_Ioc_eq_sum_Icc (by omega), ← Finset.add_sum_Ioc_eq_sum_Icc (by omega), Ac1]
  have h2 : ∑ j ∈ Finset.Ioc 1 (k+1), Qf q c j t * h (k+1-j) t = ∑ j ∈ Finset.Ioc 1 (k+1), Ac q c t j * h (k+1-j) t := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ioc] at hj
    rw [Ac_ge (by omega)]
  rw [h2, ← H.Q1R t ht ht1, Nat.add_sub_cancel]
  ring

theorem Sys.der_coeff (H : Sys q c h P) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, Qf q c j t * h (k-j) t
      = PowerSeries.coeff k ((PowerSeries.X * PowerSeries.C (t/(1-t)) + As q c t) * PowerSeries.mk (fun k => h k t)) := by
  have e : (PowerSeries.X * PowerSeries.C (t/(1-t)) + As q c t) * PowerSeries.mk (fun k => h k t)
      = PowerSeries.X * (PowerSeries.C (t/(1-t)) * PowerSeries.mk (fun k => h k t)) + As q c t * PowerSeries.mk (fun k => h k t) := by ring
  rw [e, map_add, PowerSeries.coeff_mul (φ := As q c t) ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (As q c t) * PowerSeries.coeff j (PowerSeries.mk (fun k => h k t)))]
  cases k with
  | zero => simp [As, Ac0]
  | succ k =>
    rw [H.der_sum ht ht1 k, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp [As]

theorem Sys.gk_hasDerivAt (H : Sys q c h P) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    HasDerivAt (gk q c h (k+1)) ((t/(1-t) * gk q c h k t
      + PowerSeries.coeff (k+1) (((1 - As q c t) * As q c t - A1s q c t) * PowerSeries.mk (fun k => h k t)))/t) t := by
  have hd : HasDerivAt (gk q c h (k+1))
      ((∑ j ∈ Finset.Icc 1 (k+1), Qf q c j t * h (k+1-j) t)/t - ∑ i ∈ Finset.range (k+2),
        (A1c q c t i / t * h (k+1-i) t + Ac q c t i * ((∑ j ∈ Finset.Icc 1 (k+1-i), Qf q c j t * h (k+1-i-j) t)/t))) t := by
    unfold gk
    exact (H.der (k+1) t ht ht1).sub (HasDerivAt.fun_sum fun i _ => (H.D.Ac_hasDerivAt ht ht1 i).mul (H.der (k+1-i) t ht ht1))
  refine hd.congr_deriv ?_
  let Hs := PowerSeries.mk (fun k => h k t)
  let DH := (PowerSeries.X * PowerSeries.C (t/(1-t)) + As q c t) * Hs
  have e1 : ∑ i ∈ Finset.range (k+2), (A1c q c t i / t * h (k+1-i) t + Ac q c t i * ((∑ j ∈ Finset.Icc 1 (k+1-i), Qf q c j t * h (k+1-i-j) t)/t))
      = PowerSeries.coeff (k+1) (A1s q c t * Hs + As q c t * DH) / t := by
    rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (A1s q c t) * PowerSeries.coeff j Hs),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (As q c t) * PowerSeries.coeff j DH),
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [DH, Hs]
    rw [← H.der_coeff ht ht1]
    simp only [As, A1s, PowerSeries.coeff_mk]
    field_simp
  rw [e1, H.der_coeff ht ht1, gk_eq, ← sub_div, ← map_sub]
  congr 1
  have e2 : DH - (A1s q c t * Hs + As q c t * DH)
      = PowerSeries.X * (PowerSeries.C (t/(1-t)) * ((1 - As q c t) * Hs)) + ((1 - As q c t) * As q c t - A1s q c t) * Hs := by
    simp only [DH]; ring
  change PowerSeries.coeff (k+1) (DH - (A1s q c t * Hs + As q c t * DH)) = _
  rw [e2, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]

theorem Sys.gk_cont (H : Sys q c h P) (k : ℕ) : ContinuousOn (gk q c h k) (Ioo 0 1) := by
  intro t ht
  unfold gk
  refine ContinuousAt.continuousWithinAt ?_
  refine ((H.der k t ht.1 ht.2).continuousAt).sub ?_
  exact tendsto_finsetSum _ fun i _ => ((H.D.Ac_hasDerivAt ht.1 ht.2 i).mul (H.der (k-i) t ht.1 ht.2)).continuousAt

theorem Sys.gk_bound (H : Sys q c h P) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 < t → t < 1 → |gk q c h k t| ≤ C * t^k * (1-t)^(-(1/2:ℝ)) := by
  choose C hC0 hC using fun k => H.h_bound k
  refine ⟨C k + ∑ i ∈ Finset.range (k+1), C (k-i), add_nonneg (hC0 k) (Finset.sum_nonneg fun i _ => hC0 _), fun t ht ht1 => ?_⟩
  unfold gk
  have hw : 0 < (1-t)^(-(1/2:ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (H.h_pos ht ht1 k), add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (hC k t ht ht1) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_))
  rw [Finset.mem_range] at hi
  rw [abs_mul, abs_of_pos (H.h_pos ht ht1 _)]
  have h1 := H.D.Ac_abs ht.le ht1.le i
  have h2 := hC (k-i) t ht ht1
  have e : t^k = t^i * t^(k-i) := by rw [← pow_add]; congr 1; omega
  calc |Ac q c t i| * h (k-i) t ≤ t^i * (C (k-i) * t^(k-i) * (1-t)^(-(1/2:ℝ))) :=
        mul_le_mul h1 h2 (H.h_pos ht ht1 _).le (by positivity)
    _ = _ := by rw [e]; ring

/-! ### `F` and `W` -/

noncomputable def Fi (h : ℕ → ℝ → ℝ) (k : ℕ) : ℝ := ∫ t in Ioo (0:ℝ) 1, h k t / t
noncomputable def wk (q : ℝ) (c : ℕ → ℝ) (h : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := (1-t)/t^2 * gk q c h k t

theorem Sys.F_integrable (H : Sys q c h P) {k : ℕ} (hk : 1 ≤ k) : IntegrableOn (fun t => h k t / t) (Ioo 0 1) := by
  obtain ⟨C, hC0, hC⟩ := H.h_bound k
  refine integrable_of_bound (C := C) ((H.h_cont k).div continuousOn_id (fun t ht => ht.1.ne')) fun t ht ht1 => ?_
  have hw : 0 < (1-t)^(-(1/2:ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  rw [abs_of_pos (div_pos (H.h_pos ht ht1 k) ht), div_le_iff₀ ht]
  refine (hC t ht ht1).trans ?_
  have : t^k ≤ t := by
    calc t^k ≤ t^1 := pow_le_pow_of_le_one ht.le ht1.le hk
      _ = t := pow_one t
  calc C * t^k * (1-t)^(-(1/2:ℝ)) ≤ C * t * (1-t)^(-(1/2:ℝ)) := by gcongr
    _ = _ := by ring

theorem Sys.w_cont (H : Sys q c h P) (k : ℕ) : ContinuousOn (wk q c h k) (Ioo 0 1) := by
  refine ContinuousOn.mul ?_ (H.gk_cont k)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => pow_ne_zero 2 ht.1.ne')

theorem Sys.w_integrable (H : Sys q c h P) {k : ℕ} (hk : 2 ≤ k) : IntegrableOn (wk q c h k) (Ioo 0 1) := by
  obtain ⟨C, hC0, hC⟩ := H.gk_bound k
  refine integrable_of_bound (C := C) (H.w_cont k) fun t ht ht1 => ?_
  have hw : 0 < (1-t)^(-(1/2:ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  unfold wk
  rw [abs_mul, abs_of_pos (div_pos (by linarith) (by positivity))]
  have h1 := hC t ht ht1
  have h2 : t^k ≤ t^2 := pow_le_pow_of_le_one ht.le ht1.le hk
  calc (1-t)/t^2 * |gk q c h k t| ≤ (1-t)/t^2 * (C * t^2 * (1-t)^(-(1/2:ℝ))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (div_nonneg (by linarith) (by positivity))
        gcongr
    _ = (1-t) * (C * (1-t)^(-(1/2:ℝ))) := by field_simp
    _ ≤ 1 * (C * (1-t)^(-(1/2:ℝ))) := by gcongr; linarith
    _ = _ := one_mul _

theorem tendsto_of_sqrt_bound {f : ℝ → ℝ} {C : ℝ} (hb : ∀ t, 0 < t → t < 1 → |f t| ≤ C * (1-t)^(1/2:ℝ)) :
    Tendsto f (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => C * (1-t)^(1/2:ℝ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C * (1-t)^(1/2:ℝ)) 1 := by
      refine ContinuousAt.mul continuousAt_const ?_
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inr (by norm_num))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact hb t ht.1 ht.2

theorem tendsto_of_lin_bound {f : ℝ → ℝ} {C : ℝ} (hb : ∀ t, 0 < t → t < 1/2 → |f t| ≤ C * t) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C * t) 0 := by fun_prop
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  exact hb t ht.1 ht.2

theorem rpow_half_le {t : ℝ} (ht1 : t < 1/2) : (1-t)^(-(1/2:ℝ)) ≤ 2 := by
  have h1 : (1/2:ℝ) ≤ 1 - t := by linarith
  have h2 : (1-t)^(-(1/2:ℝ)) ≤ (1/2:ℝ)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
  have h3 : (1/2:ℝ)^(-(1/2:ℝ)) ≤ (1/2:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1/2:ℝ)^(-(1:ℝ)) = 2 := by rw [Real.rpow_neg_one]; norm_num
  linarith

theorem u_rpow {t : ℝ} (ht1 : t < 1) : (1-t) * (1-t)^(-(1/2:ℝ)) = (1-t)^(1/2:ℝ) := by
  have hu : 0 < 1 - t := by linarith
  nth_rewrite 1 [← Real.rpow_one (1-t)]
  rw [← Real.rpow_add hu]; norm_num

/-- Step 1 -/
theorem Sys.W_eq (H : Sys q c h P) {k : ℕ} (hk : 1 ≤ k) :
    Fi h k - Fi h (k+1) = ∫ t in Ioo (0:ℝ) 1, wk q c h (k+1) t := by
  obtain ⟨C, hC0, hC⟩ := H.h_bound (k+1)
  let Φ : ℝ → ℝ := fun t => (1-t)/t * h (k+1) t
  have hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Φ ((h k t / t - h (k+1) t / t) - wk q c h (k+1) t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hu : 1 - t ≠ 0 := by linarith [ht.2]
    have e1 : HasDerivAt (fun t : ℝ => (1-t)/t) ((-1 * t - (1-t)*1)/t^2) t :=
      ((hasDerivAt_id t).const_sub 1).div (hasDerivAt_id t) ht0
    have e2 := e1.mul (H.der (k+1) t ht.1 ht.2)
    refine HasDerivAt.congr_deriv (f := Φ) e2 ?_
    rw [H.der_sum ht.1 ht.2 k]
    unfold wk gk
    field_simp
    ring
  have hint : IntegrableOn (fun t => (h k t / t - h (k+1) t / t) - wk q c h (k+1) t) (Ioo 0 1) :=
    ((H.F_integrable hk).sub (H.F_integrable (by omega))).sub (H.w_integrable (by omega))
  have hu1 : ∀ t, 0 < t → t < 1 → |Φ t| ≤ C * t^k * (1-t)^(1/2:ℝ) := by
    intro t ht ht1
    simp only [Φ]
    rw [abs_mul, abs_of_pos (div_pos (by linarith) ht), abs_of_pos (H.h_pos ht ht1 _), ← u_rpow ht1]
    calc (1-t)/t * h (k+1) t ≤ (1-t)/t * (C * t^(k+1) * (1-t)^(-(1/2:ℝ))) :=
          mul_le_mul_of_nonneg_left (hC t ht ht1) (div_nonneg (by linarith) ht.le)
      _ = _ := by rw [pow_succ]; field_simp
  have l0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_lin_bound (C := C) fun t ht ht1 => (hu1 t ht (by linarith)).trans ?_
    have a1 : (1-t)^(1/2:ℝ) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    have a2 : t^k ≤ t := by
      calc t^k ≤ t^1 := pow_le_pow_of_le_one ht.le (by linarith) hk
        _ = t := pow_one t
    have a3 : 0 ≤ (1-t)^(1/2:ℝ) := Real.rpow_nonneg (by linarith) _
    calc C * t^k * (1-t)^(1/2:ℝ) ≤ C * t * 1 := by gcongr
      _ = _ := mul_one _
  have l1 : Tendsto Φ (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_sqrt_bound (C := C) fun t ht ht1 => (hu1 t ht ht1).trans ?_
    have a2 : t^k ≤ 1 := pow_le_one₀ ht.le ht1.le
    have a3 : 0 ≤ (1-t)^(1/2:ℝ) := Real.rpow_nonneg (by linarith) _
    calc C * t^k * (1-t)^(1/2:ℝ) ≤ C * 1 * (1-t)^(1/2:ℝ) := by gcongr
      _ = _ := by rw [mul_one]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0:ℝ) < 1) hder
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hint) l0 l1
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, sub_self,
    integral_sub (f := fun t => h k t / t - h (k+1) t / t) (g := wk q c h (k+1))
      ((H.F_integrable hk).sub (H.F_integrable (by omega))) (H.w_integrable (by omega)),
    integral_sub (f := fun t => h k t / t) (g := fun t => h (k+1) t / t) (H.F_integrable hk) (H.F_integrable (by omega))] at hftc
  unfold Fi
  linarith

/-- Step 2: `W_{k-1} - 2 W_k > 0`. -/
theorem Sys.U_pos (H : Sys q c h P) {k : ℕ} (hk : 2 ≤ k) :
    2 * ∫ t in Ioo (0:ℝ) 1, wk q c h (k+1) t < ∫ t in Ioo (0:ℝ) 1, wk q c h k t := by
  obtain ⟨C, hC0, hC⟩ := H.gk_bound (k+1)
  let Φ : ℝ → ℝ := fun t => (1-t)^2/t^2 * gk q c h (k+1) t
  let w : ℝ → ℝ := fun t => wk q c h k t - 2 * wk q c h (k+1) t
  have hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Φ (w t - (1-t)^2/t^3 * BH q c t (fun k => h k t) (k+1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hu : 1 - t ≠ 0 := by linarith [ht.2]
    have e1 : HasDerivAt (fun t : ℝ => (1-t)^2/t^2) ((((2:ℕ):ℝ) * (1-t)^(2-1) * (-1) * t^2 - (1-t)^2 * (((2:ℕ):ℝ) * t^(2-1) * 1))/(t^2)^2) t :=
      (((hasDerivAt_id t).const_sub 1).pow 2).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht0)
    have e2 := e1.mul (H.gk_hasDerivAt ht.1 ht.2 k)
    refine HasDerivAt.congr_deriv (f := Φ) e2 ?_
    have e3 : BH q c t (fun k => h k t) (k+1) = 2 * gk q c h (k+1) t
        - PowerSeries.coeff (k+1) (((1 - As q c t) * As q c t - A1s q c t) * PowerSeries.mk (fun k => h k t)) := by
      rw [gk_eq, ← PowerSeries.coeff_C_mul, ← map_sub]
      unfold BH
      congr 1
      unfold Bs
      have : PowerSeries.C (3:ℝ) = PowerSeries.C (2:ℝ) + 1 := by
        rw [← map_one (PowerSeries.C (R := ℝ)), ← map_add]; norm_num
      rw [this]; ring
    rw [e3]
    simp only [w, wk]
    field_simp
    ring
  have hwi : IntegrableOn w (Ioo 0 1) := (H.w_integrable hk).sub ((H.w_integrable (by omega)).const_mul 2)
  have hwc : ContinuousOn w (Ioo 0 1) := (H.w_cont k).sub (continuousOn_const.mul (H.w_cont (k+1)))
  have hwI : IntervalIntegrable w volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hwi
  let Θ : ℝ → ℝ := fun t => Φ t - ∫ s in (0:ℝ)..t, w s
  have hΘ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Θ (-((1-t)^2/t^3 * BH q c t (fun k => h k t) (k+1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, w s) (w t) t := by
      refine intervalIntegral.integral_hasDerivAt_right (hwI.mono_set ?_) ?_ (hwc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
      · rw [uIcc_of_le ht.1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right ht.2.le
      · exact hwc.stronglyMeasurableAtFilter isOpen_Ioo t ht
    refine ((hder t ht).sub h1).congr_deriv ?_
    ring
  have hanti : StrictAntiOn Θ (Ioo 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    · exact fun t ht => (hΘ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hΘ t ht).deriv, neg_lt_zero]
      refine mul_pos (div_pos (pow_pos (by linarith [ht.2]) 2) (pow_pos ht.1 3)) ?_
      exact (H.pt t ht.1 ht.2).BH_pos H.D ht.1 ht.2.le (by omega)
  have hu1 : ∀ t, 0 < t → t < 1 → |Φ t| ≤ C * t * (1-t)^(1/2:ℝ) := by
    intro t ht ht1
    simp only [Φ]
    have hw : 0 < (1-t)^(-(1/2:ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hp : 0 < 1 - t := by linarith
    rw [abs_mul, abs_of_pos (div_pos (pow_pos hp 2) (by positivity)), ← u_rpow ht1]
    have a1 : t^(k+1) ≤ t^3 := pow_le_pow_of_le_one ht.le ht1.le (by omega)
    have a2 : (1-t)^2 ≤ 1-t := by nlinarith
    calc (1-t)^2/t^2 * |gk q c h (k+1) t| ≤ (1-t)/t^2 * (C * t^3 * (1-t)^(-(1/2:ℝ))) := by
          refine mul_le_mul ?_ ((hC t ht ht1).trans (by gcongr)) (abs_nonneg _) (by positivity)
          gcongr
      _ = _ := by field_simp
  have hcont := intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := 1) (f := w) (μ := volume) (by
    rw [uIcc_of_le (by norm_num)]; exact (integrableOn_Icc_iff_integrableOn_Ioo).2 hwi)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hcont
  have p0 : Tendsto (fun t => ∫ s in (0:ℝ)..t, w s) (𝓝[>] 0) (𝓝 0) := by
    have := (hcont 0 (by simp)).tendsto
    rw [intervalIntegral.integral_same] at this
    refine this.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have p1 : Tendsto (fun t => ∫ s in (0:ℝ)..t, w s) (𝓝[<] 1) (𝓝 (∫ s in (0:ℝ)..1, w s)) := by
    have := (hcont 1 (by simp)).tendsto
    refine this.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT (show (0:ℝ) < 1 by norm_num)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have l0 : Tendsto Θ (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_lin_bound (C := C) fun t ht ht1 => (hu1 t ht (by linarith)).trans ?_
      have a1 : (1-t)^(1/2:ℝ) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      exact mul_le_of_le_one_right (by positivity) a1
    simpa using h1.sub p0
  have l1 : Tendsto Θ (𝓝[<] 1) (𝓝 (0 - ∫ s in (0:ℝ)..1, w s)) := by
    have h1 : Tendsto Φ (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_of_sqrt_bound (C := C) fun t ht ht1 => (hu1 t ht ht1).trans ?_
      have a3 : 0 ≤ (1-t)^(1/2:ℝ) := Real.rpow_nonneg (by linarith) _
      calc C * t * (1-t)^(1/2:ℝ) ≤ C * 1 * (1-t)^(1/2:ℝ) := by gcongr
        _ = _ := by rw [mul_one]
    exact h1.sub p1
  have m1 : (1/3:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have m2 : (2/3:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have s1 : Θ (1/3) ≤ 0 := by
    refine ge_of_tendsto l0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with t ht
    exact hanti.antitoneOn ⟨ht.1, by linarith [ht.2]⟩ m1 ht.2.le
  have s2 : 0 - ∫ s in (0:ℝ)..1, w s ≤ Θ (2/3) := by
    refine le_of_tendsto l1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (2/3:ℝ) < 1 by norm_num)] with t ht
    exact hanti.antitoneOn m2 ⟨by linarith [ht.1], ht.2⟩ ht.1.le
  have s3 : Θ (2/3) < Θ (1/3) := hanti m1 m2 (by norm_num)
  have e : ∫ s in (0:ℝ)..1, w s = (∫ t in Ioo (0:ℝ) 1, wk q c h k t) - 2 * ∫ t in Ioo (0:ℝ) 1, wk q c h (k+1) t := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_sub (H.w_integrable hk) ((H.w_integrable (by omega)).const_mul 2), integral_const_mul]
  rw [e] at s2
  linarith

end OMA.C62

end MInt

section MAb
open Set Filter Topology MeasureTheory
namespace OMA.C62

variable {q : ℝ} {c : ℕ → ℝ} {h P : ℕ → ℝ → ℝ}

/-- `Q_j` for `j ≥ 2`, zero otherwise -/
noncomputable def Q' (q : ℝ) (c : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ := if j = 1 then 0 else Qf q c j t

theorem gk_succ (k : ℕ) (t : ℝ) : gk q c h (k+1) t = h (k+1) t + Rf q c t * h k t
    - ∑ j ∈ Finset.Icc 1 (k+1), Q' q c j t * h (k+1-j) t := by
  unfold gk
  have h1 : ∑ i ∈ Finset.range (k+2), Ac q c t i * h (k+1-i) t = ∑ i ∈ Finset.Icc 1 (k+1), Ac q c t i * h (k+1-i) t := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Ac0, zero_mul, zero_add]
    rfl
  rw [h1, ← Finset.add_sum_Ioc_eq_sum_Icc (by omega), ← Finset.add_sum_Ioc_eq_sum_Icc (by omega), Ac1]
  have h2 : ∑ j ∈ Finset.Ioc 1 (k+1), Ac q c t j * h (k+1-j) t = ∑ j ∈ Finset.Ioc 1 (k+1), Q' q c j t * h (k+1-j) t := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ioc] at hj
    rw [Ac_ge (by omega), Q', if_neg (by omega)]
  rw [h2]
  simp [Q']
  ring

theorem gk_zero (t : ℝ) : gk q c h 0 t = h 0 t := by simp [gk, Ac0]

/-- `∑_{j} z^j Q_j ≤ 1 + z R` and `≤ (5/3) t^2`. -/
theorem Sys.Qsum (H : Sys q c h P) {t z : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 1 ≤ z) (hz2 : z ≤ 2) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, z^j * Q' q c j t ≤ 1 + z * Rf q c t ∧ ∑ j ∈ Finset.Icc 1 M, z^j * Q' q c j t ≤ 5/3*t^2 := by
  have hz0 : 0 ≤ z := by linarith
  have hQ := fun j => H.Q1_nonneg ht j
  have hQ' : ∀ j, 0 ≤ Q' q c j t := by
    intro j; unfold Q'; split_ifs
    · exact le_rfl
    · exact hQ j
  have h0 := sum_Icc_one M (fun j => z^j * Q' q c j t) (fun j => mul_nonneg (pow_nonneg hz0 j) (hQ' j))
  have e : ∀ i, Q' q c (i+2) t = Qf q c (i+2) t := fun i => by unfold Q'; rw [if_neg (by omega)]
  simp only [e] at h0
  have e1 : Q' q c 1 t = 0 := by simp [Q']
  rw [e1, mul_zero, zero_add] at h0
  constructor
  · refine h0.trans ?_
    have h1 : ∑ i ∈ Finset.range M, Qf q c (i+2) t ≤ Rf q c t :=
      (H.D.summR ht.le ht1.le).sum_le_tsum _ (fun i _ => hQ _)
    have h2 := H.D.S_bound ht.le ht1.le M
    have h3 : ∑ i ∈ Finset.range M, z^(i+2) * Qf q c (i+2) t
        ≤ ∑ i ∈ Finset.range M, (((2:ℝ)^(i+2) - 2) * Qf q c (i+2) t + z * Qf q c (i+2) t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hQ _)
      have a1 : z^(i+1) ≤ 2^(i+1) := pow_le_pow_left₀ hz0 hz2 _
      have a2 : 1 ≤ z^(i+1) := one_le_pow₀ hz
      have a3 : z^(i+2) - z = z*(z^(i+1) - 1) := by ring
      have a4 : (2:ℝ)^(i+2) - 2 = 2*(2^(i+1) - 1) := by ring
      have a5 : z*(z^(i+1) - 1) ≤ 2*(2^(i+1) - 1) := mul_le_mul hz2 (by linarith) (by linarith) (by norm_num)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 hz0
    linarith
  · refine h0.trans (le_trans ?_ (H.D.sum_two_pow ht.le ht1.le M))
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hz2 _) (hQ _)

/-- convolution form of `z^k ∑ Q'_j h_{k-j}` -/
theorem conv_pow (z t : ℝ) (k : ℕ) : z^k * ∑ j ∈ Finset.Icc 1 k, Q' q c j t * h (k-j) t
    = ∑ j ∈ Finset.Icc 1 k, (z^j * Q' q c j t) * (z^(k-j) * h (k-j) t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have : z^k = z^j * z^(k-j) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

/-- pointwise lower bounds for `∑_{k=2}^{M+1} z^k g_k`. -/
theorem Sys.partial_lower (H : Sys q c h P) {t z : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 1 ≤ z) (hz2 : z ≤ 2) (M : ℕ) :
    - (z * Rf q c t * (z^(M+1) * h (M+1) t)) - 1 - z * (h 1 t + Rf q c t)
        ≤ ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t ∧
      - (5/3*t^2 * SN h (M+1) z t) ≤ ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t := by
  have hz0 : 0 ≤ z := by linarith
  have hh := fun k => H.h_pos ht ht1 k
  have hR := H.D.R_pos ht ht1.le
  have hQ' : ∀ j, 0 ≤ Q' q c j t := by
    intro j; unfold Q'; split_ifs
    · exact le_rfl
    · exact H.Q1_nonneg ht j
  have h0 : h 0 t = 1 := (H.pt t ht ht1).h0
  have hS := H.SN_nonneg ht ht1 hz0 (M+1)
  obtain ⟨q1, q2⟩ := H.Qsum ht ht1 hz hz2 (M+1)
  have hc := conv_le (M+1) (fun j => z^j * Q' q c j t) (fun i => z^i * h i t)
      (fun j => mul_nonneg (pow_nonneg hz0 j) (hQ' j)) (fun i => mul_nonneg (pow_nonneg hz0 i) (hh i).le)
  -- sum over k = 0 .. M+1
  have e0 : ∑ k ∈ Finset.range (M+1+1), z^k * gk q c h k t
      = gk q c h 0 t + z * gk q c h 1 t + ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp; ring
  have e1 : ∑ k ∈ Finset.range (M+1+1), z^k * gk q c h k t = SN h (M+1) z t
      + z * Rf q c t * SN h M z t
      - ∑ k ∈ Finset.range (M+1+1), ∑ j ∈ Finset.Icc 1 k, (z^j * Q' q c j t) * (z^(k-j) * h (k-j) t) := by
    unfold SN
    rw [Finset.sum_range_succ' (fun k => z^k * gk q c h k t), Finset.sum_range_succ' (fun k => z^k * h k t) (M+1),
      Finset.sum_range_succ' (fun k => ∑ j ∈ Finset.Icc 1 k, (z^j * Q' q c j t) * (z^(k-j) * h (k-j) t)), Finset.mul_sum]
    have : ∑ k ∈ Finset.range (M+1), z^(k+1) * gk q c h (k+1) t = ∑ k ∈ Finset.range (M+1), z^(k+1) * h (k+1) t
        + ∑ k ∈ Finset.range (M+1), z * Rf q c t * (z^k * h k t)
        - ∑ k ∈ Finset.range (M+1), ∑ j ∈ Finset.Icc 1 (k+1), (z^j * Q' q c j t) * (z^(k+1-j) * h (k+1-j) t) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gk_succ, ← conv_pow]; ring
    rw [this, gk_zero]; simp; ring
  have e2 : SN h (M+1) z t = SN h M z t + z^(M+1) * h (M+1) t := by unfold SN; rw [Finset.sum_range_succ]
  constructor
  · have g1 : gk q c h 1 t = h 1 t + Rf q c t := by
      rw [gk_succ]; simp [Q', h0]
    rw [gk_zero, h0, g1] at e0
    have a1 : (∑ j ∈ Finset.Icc 1 (M+1), z^j * Q' q c j t) * SN h (M+1) z t ≤ (1 + z * Rf q c t) * SN h (M+1) z t :=
      mul_le_mul_of_nonneg_right q1 hS
    change _ ≤ (∑ j ∈ Finset.Icc 1 (M+1), z^j * Q' q c j t) * SN h (M+1) z t at hc
    have a2 : z * Rf q c t * SN h M z t = z * Rf q c t * SN h (M+1) z t - z * Rf q c t * (z^(M+1) * h (M+1) t) := by
      rw [e2]; ring
    linarith
  · have a1 : (∑ j ∈ Finset.Icc 1 (M+1), z^j * Q' q c j t) * SN h (M+1) z t ≤ 5/3*t^2 * SN h (M+1) z t :=
      mul_le_mul_of_nonneg_right q2 hS
    change _ ≤ (∑ j ∈ Finset.Icc 1 (M+1), z^j * Q' q c j t) * SN h (M+1) z t at hc
    have e3 : ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t
        = ∑ k ∈ Finset.range M, (z^(k+2) * h (k+2) t + z^(k+2) * (Rf q c t * h (k+1) t))
        - ∑ k ∈ Finset.range M, ∑ j ∈ Finset.Icc 1 (k+2), (z^j * Q' q c j t) * (z^(k+2-j) * h (k+2-j) t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gk_succ, ← conv_pow]; ring
    have a3 : 0 ≤ ∑ k ∈ Finset.range M, (z^(k+2) * h (k+2) t + z^(k+2) * (Rf q c t * h (k+1) t)) :=
      Finset.sum_nonneg fun k _ => add_nonneg (mul_nonneg (pow_nonneg hz0 _) (hh _).le)
        (mul_nonneg (pow_nonneg hz0 _) (mul_nonneg hR.le (hh _).le))
    have a4 : ∑ k ∈ Finset.range M, ∑ j ∈ Finset.Icc 1 (k+2), (z^j * Q' q c j t) * (z^(k+2-j) * h (k+2-j) t)
        ≤ ∑ k ∈ Finset.range (M+1+1), ∑ j ∈ Finset.Icc 1 k, (z^j * Q' q c j t) * (z^(k-j) * h (k-j) t) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have n1 : ∀ k, 0 ≤ ∑ j ∈ Finset.Icc 1 k, (z^j * Q' q c j t) * (z^(k-j) * h (k-j) t) := fun k =>
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hz0 _) (hQ' _)) (mul_nonneg (pow_nonneg hz0 _) (hh _).le)
      have := n1 0
      have := n1 (0+1)
      linarith
    linarith

/-- Abel-type lower bound -/
theorem Sys.sum_lower (H : Sys q c h P) : ∃ C0 : ℝ, ∀ z z' : ℝ, 1 ≤ z → z < z' → z' < 2 → ∃ K : ℝ, ∀ M : ℕ,
    -C0 - K * (z/z')^(M+1) ≤ ∑ k ∈ Finset.range M, z^(k+2) * ∫ t in Ioo (0:ℝ) 1, wk q c h (k+2) t := by
  obtain ⟨C, hC0, hC⟩ := H.h_bound 1
  let C0 : ℝ := 20 + 4*(3 + 2*C)
  refine ⟨C0, fun z z' hz hzz hz2 => ?_⟩
  have hz0 : 0 < z := by linarith
  have hz'0 : 0 < z' := by linarith
  refine ⟨24 * ∫ t in Ioo (0:ℝ) 1, (1-t)^(-(z'-1)), fun M => ?_⟩
  have hi1 : IntegrableOn (fun t : ℝ => (1-t)^(-(z'-1))) (Ioo 0 1) := integrable_rpow (by linarith)
  have hL : ∀ t ∈ Ioo (0:ℝ) 1, -C0 - (24 * (z/z')^(M+1)) * (1-t)^(-(z'-1)) ≤ ∑ k ∈ Finset.range M, z^(k+2) * wk q c h (k+2) t := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hu : 0 < 1 - t := by linarith
    obtain ⟨p1, p2⟩ := H.partial_lower ht0 ht1 hz (by linarith) M
    have e : ∑ k ∈ Finset.range M, z^(k+2) * wk q c h (k+2) t = (1-t)/t^2 * ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      unfold wk; ring
    rw [e]
    have hpos : 0 ≤ (24 * (z/z')^(M+1)) * (1-t)^(-(z'-1)) := by
      have := Real.rpow_nonneg hu.le (-(z'-1)); positivity
    rcases le_total t (1/2) with h2 | h2
    · have h3 := H.SN_le ht0 ht1 hz0.le (by linarith) (M+1)
      have h4 : (1-t)^(-z) ≤ 4 := by
        have a1 : (1-t)^(-z) ≤ (1/2:ℝ)^(-z) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
        have a2 : (1/2:ℝ)^(-z) ≤ (1/2:ℝ)^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have a3 : (1/2:ℝ)^(-(2:ℝ)) = 4 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        linarith
      have h5 : -(20*t^2) ≤ ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t := by
        have : 5/3*t^2 * SN h (M+1) z t ≤ 5/3*t^2 * 12 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (1-t)/t^2 by positivity)
      have h7 : (1-t)/t^2 * (-(20*t^2)) = -(20*(1-t)) := by field_simp
      rw [h7] at h6
      simp only [C0]
      linarith
    · have hR := H.D.R_le ht0.le ht1.le
      have hR1 : Rf q c t ≤ 1 := by nlinarith
      have hR0 := (H.D.R_pos ht0 ht1.le).le
      have hb0 : 0 ≤ z^(M+1) * h (M+1) t := mul_nonneg (by positivity) (H.h_pos ht0 ht1 _).le
      have hh1 := (H.h_pos ht0 ht1 1).le
      have a1 : z * Rf q c t * (z^(M+1) * h (M+1) t) ≤ 2 * (z^(M+1) * h (M+1) t) := by
        refine mul_le_mul_of_nonneg_right ?_ hb0
        nlinarith
      have a2 : z * (h 1 t + Rf q c t) ≤ 2 * (h 1 t + 1) := by
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have a3 : -(2 * (z^(M+1) * h (M+1) t) + 3 + 2 * h 1 t) ≤ ∑ k ∈ Finset.range M, z^(k+2) * gk q c h (k+2) t := by linarith
      have a4 : (1-t)/t^2 ≤ 4*(1-t) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hu.le (show 0 ≤ t^2 - 1/4 by nlinarith)]
      have a5 : 0 ≤ (1-t)/t^2 := by positivity
      have a6 : 0 ≤ 2 * (z^(M+1) * h (M+1) t) + 3 + 2 * h 1 t := by linarith
      have a7 := mul_le_mul_of_nonneg_left a3 a5
      have a8 := mul_le_mul_of_nonneg_right a4 a6
      -- u h_1 ≤ C, u b ≤ 3 (z/z')^(M+1) u^{1-z'}
      have b1 : (1-t) * h 1 t ≤ C := by
        have c1 := hC t ht0 ht1
        have c2 := mul_le_mul_of_nonneg_left c1 hu.le
        have c3 : (1-t) * (C * t^1 * (1-t)^(-(1/2:ℝ))) = C * t * (1-t)^(1/2:ℝ) := by rw [← u_rpow ht1]; ring
        rw [c3] at c2
        have c4 : (1-t)^(1/2:ℝ) ≤ 1 := Real.rpow_le_one hu.le (by linarith) (by norm_num)
        have c5 : 0 ≤ (1-t)^(1/2:ℝ) := Real.rpow_nonneg hu.le _
        have c6 : C * t * (1-t)^(1/2:ℝ) ≤ C * 1 * 1 := by gcongr
        linarith
      have b2 : (1-t) * (z^(M+1) * h (M+1) t) ≤ 3 * (z/z')^(M+1) * (1-t)^(-(z'-1)) := by
        have c1 := H.h_le ht0 ht1 hz'0.le hz2.le (M+1)
        have c2 : z^(M+1) * h (M+1) t = (z/z')^(M+1) * (z'^(M+1) * h (M+1) t) := by
          rw [div_pow]; field_simp
        have c3 : (1-t)^(-(z'-1)) = (1-t) * (1-t)^(-z') := by
          nth_rewrite 2 [← Real.rpow_one (1-t)]
          rw [← Real.rpow_add hu]; congr 1; ring
        rw [c2, c3]
        calc (1-t) * ((z/z')^(M+1) * (z'^(M+1) * h (M+1) t)) ≤ (1-t) * ((z/z')^(M+1) * (3 * (1-t)^(-z'))) := by gcongr
          _ = _ := by ring
      simp only [C0]
      nlinarith
  have hint : IntegrableOn (fun t => ∑ k ∈ Finset.range M, z^(k+2) * wk q c h (k+2) t) (Ioo 0 1) :=
    integrable_finsetSum _ fun k _ => (H.w_integrable (by omega)).const_mul _
  have hc1 : IntegrableOn (fun _ : ℝ => -C0) (Ioo 0 1) := by
    refine integrableOn_const ?_ ; simp
  have hm := setIntegral_mono_on (hc1.sub (hi1.const_mul (24 * (z/z')^(M+1)))) hint measurableSet_Ioo hL
  rw [integral_finsetSum _ fun k _ => (H.w_integrable (k := k+2) (by omega)).const_mul _] at hm
  simp only [integral_const_mul] at hm
  have e9 : ∫ t in Ioo (0:ℝ) 1, (-C0 - (24 * (z/z')^(M+1)) * (1-t)^(-(z'-1)))
      = -C0 - 24 * (z/z')^(M+1) * ∫ t in Ioo (0:ℝ) 1, (1-t)^(-(z'-1)) := by
    rw [integral_sub hc1 (hi1.const_mul _), integral_const_mul]
    simp
  simp only [Pi.sub_apply] at hm
  rw [e9] at hm
  linarith

/-- the analytic theorem -/
theorem Sys.F_strictAnti (H : Sys q c h P) (k : ℕ) (hk : 1 ≤ k) : Fi h (k+1) < Fi h k := by
  let W : ℕ → ℝ := fun k => ∫ t in Ioo (0:ℝ) 1, wk q c h (k+2) t
  have hU : ∀ k, 2 * W (k+1) < W k := fun k => H.U_pos (k := k+2) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  have hW := H.W_eq (k := m+1) (by omega)
  suffices hpos : 0 < W m by
    have : W m = ∫ t in Ioo (0:ℝ) 1, wk q c h (m+1+1) t := rfl
    rw [← this] at hW
    linarith
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨C0, hC0⟩ := H.sum_lower
  let η : ℝ := -(W (m+1) * 2^(m+1))
  have hη : 0 < η := by
    have : W (m+1) < 0 := by linarith [hU m]
    have h2 : (0:ℝ) < 2^(m+1) := by positivity
    simp only [η]; nlinarith
  have hbound : ∀ i, W (m+1+i) * 2^(m+1+i) ≤ -η := by
    intro i
    induction i with
    | zero => simp [η]
    | succ i ih =>
      have h1 := hU (m+1+i)
      have h2 : (0:ℝ) < 2^(m+1+i) := by positivity
      have h3 : W (m+1+(i+1)) * 2^(m+1+(i+1)) = (2 * W (m+1+i+1)) * 2^(m+1+i) := by
        rw [← add_assoc, pow_succ]; ring
      rw [h3]
      nlinarith
  have hboundk : ∀ k, m+1 ≤ k → W k ≤ -η / 2^k := by
    intro k hk
    obtain ⟨i, rfl⟩ : ∃ i, k = m+1+i := ⟨k-(m+1), by omega⟩
    rw [le_div_iff₀ (by positivity)]
    exact hbound i
  let C1 : ℝ := ∑ k ∈ Finset.range (m+1), (2:ℝ)^(k+2) * |W k|
  -- for all N and z in [1,2)
  have key : ∀ N : ℕ, ∀ z : ℝ, 1 ≤ z → z < 2 →
      -C0 ≤ C1 - η * ∑ i ∈ Finset.range N, 4 * (z/2)^(m+1+i+2) := by
    intro N z hz hz2
    obtain ⟨z', hz1, hz3⟩ := exists_between hz2
    obtain ⟨K, hK⟩ := hC0 z z' hz hz1 hz3
    have hr : z/z' < 1 := (div_lt_one (by linarith)).2 hz1
    have hr0 : 0 ≤ z/z' := div_nonneg (by linarith) (by linarith)
    have hlim : Tendsto (fun M : ℕ => -C0 - K * (z/z')^(M+1)) atTop (𝓝 (-C0)) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp (tendsto_add_atTop_nat 1)
      have h2 := (h1.const_mul K).const_sub (-C0)
      simpa using h2
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (m+1+N)] with M hM
    refine (hK M).trans ?_
    obtain ⟨L, rfl⟩ : ∃ L, M = m+1+(N+L) := ⟨M-(m+1+N), by omega⟩
    change ∑ k ∈ Finset.range (m+1+(N+L)), z^(k+2) * W k ≤ _
    rw [Finset.sum_range_add _ (m+1) (N+L), Finset.sum_range_add _ N L]
    have s1 : ∑ k ∈ Finset.range (m+1), z^(k+2) * W k ≤ C1 := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc z^(k+2) * W k ≤ z^(k+2) * |W k| := mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (by linarith) _)
        _ ≤ 2^(k+2) * |W k| := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hz2.le _) (abs_nonneg _)
    have term : ∀ i, z^(m+1+i+2) * W (m+1+i) ≤ -(η * (4 * (z/2)^(m+1+i+2))) := by
      intro i
      have h1 := mul_le_mul_of_nonneg_left (hboundk (m+1+i) (by omega)) (pow_nonneg (by linarith : 0 ≤ z) (m+1+i+2))
      refine h1.trans (le_of_eq ?_)
      rw [div_pow, pow_add (2:ℝ) (m+1+i) 2]; field_simp; ring
    have s2 : ∑ i ∈ Finset.range N, z^(m+1+i+2) * W (m+1+i) ≤ -(η * ∑ i ∈ Finset.range N, 4 * (z/2)^(m+1+i+2)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => term i
    have s3 : ∑ i ∈ Finset.range L, z^(m+1+(N+i)+2) * W (m+1+(N+i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => (term (N+i)).trans ?_
      have : 0 ≤ (z/2)^(m+1+(N+i)+2) := pow_nonneg (by linarith) _
      have := mul_nonneg hη.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) this)
      linarith
    linarith
  -- let z → 2
  have key2 : ∀ N : ℕ, -C0 ≤ C1 - η * (4 * N) := by
    intro N
    have hcont : Tendsto (fun z : ℝ => C1 - η * ∑ i ∈ Finset.range N, 4 * (z/2)^(m+1+i+2)) (𝓝[<] 2)
        (𝓝 (C1 - η * ∑ i ∈ Finset.range N, 4 * ((2:ℝ)/2)^(m+1+i+2))) := by
      have : Continuous (fun z : ℝ => C1 - η * ∑ i ∈ Finset.range N, 4 * (z/2)^(m+1+i+2)) := by fun_prop
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have e : C1 - η * ∑ i ∈ Finset.range N, 4 * ((2:ℝ)/2)^(m+1+i+2) = C1 - η * (4 * N) := by
      simp only [div_self (two_ne_zero' ℝ), one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [e] at hcont
    refine ge_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < 2 by norm_num)] with z hz
    exact key N z hz.1.le hz.2
  obtain ⟨N, hN⟩ := exists_nat_gt ((C1 + C0)/(4*η))
  rw [div_lt_iff₀ (by positivity)] at hN
  have := key2 N
  linarith

end OMA.C62

end MAb

section MLC
open Polynomial

namespace OMA.C62

/-- `q - b q' ≥ 0` on `[0,∞)` implies `q ≥ 0` on `[0,∞)`. -/
theorem nonneg_of_sub_deriv (b : ℝ) (hb : 0 < b) (q : ℝ[X])
    (h : ∀ x, 0 ≤ x → 0 ≤ (q - C b * derivative q).eval x) : ∀ x, 0 ≤ x → 0 ≤ q.eval x := by
  intro x hx
  let r : ℝ[X] := q.comp (C b * X)
  have hder : ∀ y, HasDerivAt (fun y => r.eval y * Real.exp (-y))
      (-((q - C b * derivative q).eval (b*y)) * Real.exp (-y)) y := by
    intro y
    have h1 := r.hasDerivAt y
    have h2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-y)) y := by
      have := (hasDerivAt_neg y).exp
      convert this using 1; ring
    refine HasDerivAt.congr_deriv (f := fun y => r.eval y * Real.exp (-y)) (h1.mul h2) ?_
    have e1 : r.eval y = q.eval (b*y) := by simp [r]
    have e2 : (derivative r).eval y = b * (derivative q).eval (b*y) := by
      rw [show derivative r = derivative (C b * X) * (derivative q).comp (C b * X) from derivative_comp q (C b * X)]
      simp
    rw [e1, e2]
    simp only [eval_sub, eval_mul, eval_C]
    ring
  have hanti : AntitoneOn (fun y => r.eval y * Real.exp (-y)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun y _ => (hder y).continuousAt.continuousWithinAt
    · exact fun y _ => (hder y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hder y).deriv]
      have := h (b*y) (mul_nonneg hb.le (le_of_lt hy))
      have := mul_nonneg this (Real.exp_pos (-y)).le
      linarith
  have hlim : Filter.Tendsto (fun y => r.eval y * Real.exp (-y)) Filter.atTop (nhds 0) := by
    have := r.tendsto_div_exp_atTop
    refine this.congr (fun y => ?_)
    rw [Real.exp_neg, div_eq_mul_inv]
  have hy0 : (0:ℝ) ≤ x / b := div_nonneg hx hb.le
  have hge : 0 ≤ r.eval (x/b) * Real.exp (-(x/b)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (x/b)] with y hy
    exact hanti hy0 (hy0.trans hy) hy
  have : r.eval (x/b) = q.eval x := by
    simp only [r, eval_comp, eval_mul, eval_C, eval_X]; congr 1; field_simp
  rw [this] at hge
  exact nonneg_of_mul_nonneg_left hge (Real.exp_pos _)

theorem exists_sub_deriv (b : ℝ) (p : ℝ[X]) : ∃ q : ℝ[X], q - C b * derivative q = p := by
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1), C (b^j) * derivative^[j] p, ?_⟩
  have h1 : C b * derivative (∑ j ∈ Finset.range (p.natDegree + 1), C (b^j) * derivative^[j] p)
      = ∑ j ∈ Finset.range (p.natDegree + 1), C (b^(j+1)) * derivative^[j+1] p := by
    rw [derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_C_mul, Function.iterate_succ_apply', pow_succ, C_mul]; ring
  rw [h1, ← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub' (fun j => C (b^j) * derivative^[j] p) (p.natDegree + 1)
  rw [this, iterate_derivative_eq_zero (Nat.lt_succ_self _)]
  simp

/-- the functional `x^i ↦ i! h_i`. -/
noncomputable def L (h : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun i => ((i.factorial : ℝ) * h i) • LinearMap.id

theorem L_monomial (h : ℕ → ℝ) (i : ℕ) (c : ℝ) : L h (monomial i c) = (i.factorial : ℝ) * h i * c := by
  simp [L, Polynomial.lsum_apply]

theorem L_step (b : ℝ) (h h' : ℕ → ℝ) (h0 : h' 0 = h 0) (hs : ∀ k, h' (k+1) = h (k+1) + b * h' k)
    (q : ℝ[X]) : L h' (q - C b * derivative q) = L h q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (L h), ← hp, ← hq, ← map_add]; congr 1; rw [derivative_add]; ring
  | monomial i c =>
    rw [derivative_monomial, C_mul_monomial, map_sub, L_monomial, L_monomial, L_monomial]
    cases i with
    | zero => simp [h0]
    | succ n =>
      rw [hs, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring

def Good (h : ℕ → ℝ) : Prop := ∀ p : ℝ[X], (∀ x, 0 ≤ x → 0 ≤ p.eval x) → 0 ≤ L h p

theorem Good.step {b : ℝ} (hb : 0 < b) {h h' : ℕ → ℝ} (hg : Good h) (h0 : h' 0 = h 0)
    (hs : ∀ k, h' (k+1) = h (k+1) + b * h' k) : Good h' := by
  intro p hp
  obtain ⟨q, rfl⟩ := exists_sub_deriv b p
  rw [L_step b h h' h0 hs]
  exact hg q (nonneg_of_sub_deriv b hb q hp)

theorem good_delta : Good (fun k => if k = 0 then 1 else 0) := by
  intro p hp
  have : L (fun k => if k = 0 then 1 else 0) p = p.eval 0 := by
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, eval_add]
    | monomial i c =>
      rw [L_monomial]
      cases i <;> simp
  rw [this]; exact hp 0 le_rfl

theorem Good.logconvex {h : ℕ → ℝ} (hg : Good h) (i : ℕ) :
    ((i:ℝ)+1) * h (i+1)^2 ≤ ((i:ℝ)+2) * h i * h (i+2) := by
  have key : ∀ l : ℝ, 0 ≤ (i.factorial:ℝ) * (((i:ℝ)+1) * ((i:ℝ)+2) * h (i+2) - 2*l*(((i:ℝ)+1) * h (i+1)) + l^2 * h i) := by
    intro l
    have := hg (monomial (i+2) 1 + monomial (i+1) (-2*l) + monomial i (l^2)) (by
      intro x hx
      simp only [eval_add, eval_monomial]
      have : 1 * x^(i+2) + -2*l*x^(i+1) + l^2*x^i = x^i*(x-l)^2 := by ring
      rw [this]; positivity)
    rw [map_add, map_add, L_monomial, L_monomial, L_monomial, Nat.factorial_succ, Nat.factorial_succ] at this
    push_cast at this
    nlinarith
  have hf : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have key2 : ∀ l : ℝ, 0 ≤ ((i:ℝ)+1) * ((i:ℝ)+2) * h (i+2) - 2*l*(((i:ℝ)+1) * h (i+1)) + l^2 * h i :=
    fun l => nonneg_of_mul_nonneg_right (key l) hf
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hd := discrim_le_zero (a := h i) (b := -2*(((i:ℝ)+1) * h (i+1))) (c := ((i:ℝ)+1) * ((i:ℝ)+2) * h (i+2))
    (fun l => by nlinarith [key2 l])
  unfold discrim at hd
  have h3 : ((i:ℝ)+1) * (((i:ℝ)+1) * h (i+1)^2) ≤ ((i:ℝ)+1) * (((i:ℝ)+2) * h i * h (i+2)) := by nlinarith
  exact le_of_mul_le_mul_left h3 (by linarith)

end OMA.C62

end MLC

section MA
open scoped ENNReal

namespace OMA.C62
variable {ι : Type*}

/-- weight of an exponent vector -/
noncomputable def wt (a : ι → ℝ≥0∞) (v : ι →₀ ℕ) : ℝ≥0∞ := v.prod fun p n => a p ^ n

theorem wt_add (a : ι → ℝ≥0∞) (v w : ι →₀ ℕ) : wt a (v + w) = wt a v * wt a w := by
  classical
  exact Finsupp.prod_add_index' (by simp) (by intros; exact pow_add _ _ _)

theorem wt_single (a : ι → ℝ≥0∞) (p : ι) (j : ℕ) : wt a (Finsupp.single p j) = a p ^ j := by
  classical
  exact Finsupp.prod_single_index (by simp)

/-- complete homogeneous sums -/
noncomputable def hh (a : ι → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := ∑' v : {v : ι →₀ ℕ // v.degree = k}, wt a v.1

/-- generic derivation identity: `w = 1` is Newton, `w = deg` is the derivative. -/
theorem deriv_identity (a w : ι → ℝ≥0∞) (k : ℕ) :
    ∑' v : {v : ι →₀ ℕ // v.degree = k}, (∑' p, w p * (v.1 p : ℝ≥0∞)) * wt a v.1
      = ∑ j ∈ Finset.Icc 1 k, (∑' p, w p * a p ^ j) * hh a (k - j) := by
  classical
  have h1 : ∀ p, ∑' v : {v : ι →₀ ℕ // v.degree = k}, (v.1 p : ℝ≥0∞) * wt a v.1
      = ∑ j ∈ Finset.Icc 1 k, a p ^ j * hh a (k - j) := by
    intro p
    have h2 : ∀ v : {v : ι →₀ ℕ // v.degree = k}, (v.1 p : ℝ≥0∞) * wt a v.1
        = ∑ j ∈ Finset.Icc 1 k, if j ≤ v.1 p then wt a v.1 else 0 := by
      intro v
      have hvp : v.1 p ≤ k := (Finsupp.le_degree p v.1).trans v.2.le
      rw [← Finset.sum_filter, Finset.sum_const]
      have : (Finset.Icc 1 k).filter (fun j => j ≤ v.1 p) = Finset.Icc 1 (v.1 p) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [this, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    simp_rw [h2]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [hh, ← ENNReal.tsum_mul_left]
    -- shift by `single p j`
    let e : {v : ι →₀ ℕ // v.degree = k - j} → {v : ι →₀ ℕ // v.degree = k} :=
      fun v => ⟨v.1 + Finsupp.single p j, by rw [map_add, v.2, Finsupp.degree_single]; omega⟩
    have he : Function.Injective e := by
      intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (add_right_cancel this)
    have hsupp : Function.support (fun v : {v : ι →₀ ℕ // v.degree = k} => if j ≤ v.1 p then wt a v.1 else 0)
        ⊆ Set.range e := by
      intro v hv
      have hj' : j ≤ v.1 p := by
        by_contra h; exact hv (if_neg h)
      have hle : Finsupp.single p j ≤ v.1 := by
        intro i
        by_cases hi : p = i
        · subst hi; simpa using hj'
        · simp [Finsupp.single_apply, hi]
      refine ⟨⟨v.1 - Finsupp.single p j, ?_⟩, Subtype.ext (tsub_add_cancel_of_le hle)⟩
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single, v.2] at this
      omega
    rw [← he.tsum_eq hsupp]
    refine tsum_congr fun v => ?_
    have : j ≤ (e v).1 p := by simp [e]
    rw [if_pos this]
    simp only [e]
    rw [wt_add, wt_single, mul_comm]
  calc _ = ∑' v : {v : ι →₀ ℕ // v.degree = k}, ∑' p, w p * ((v.1 p : ℝ≥0∞) * wt a v.1) := by
        refine tsum_congr fun v => ?_
        rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun p => by ring
    _ = ∑' p, ∑' v : {v : ι →₀ ℕ // v.degree = k}, w p * ((v.1 p : ℝ≥0∞) * wt a v.1) := ENNReal.tsum_comm
    _ = ∑' p, ∑ j ∈ Finset.Icc 1 k, (w p * a p ^ j) * hh a (k - j) := by
        refine tsum_congr fun p => ?_
        rw [ENNReal.tsum_mul_left, h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right

end OMA.C62

end MA

section MOwn
open scoped ENNReal
open Finsupp
namespace OMA.Helpers
universe u
variable {I : Type u}
/-- Degree of an exponent vector. -/
noncomputable def dg (d : I → ℕ) (n : I →₀ ℕ) : ℕ := n.sum fun p k => k * d p

theorem dg_add (d : I → ℕ) (n m : I →₀ ℕ) : dg d (n + m) = dg d n + dg d m := by
  classical
  unfold dg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by ring)

theorem dg_single (d : I → ℕ) (p : I) (k : ℕ) : dg d (single p k) = k * d p := by
  unfold dg
  rw [Finsupp.sum_single_index]
  simp

theorem dg_zero (d : I → ℕ) : dg d 0 = 0 := by simp [dg]

theorem dg_pos {d : I → ℕ} (hd : ∀ p, 1 ≤ d p) {n : I →₀ ℕ} (hn : n ≠ 0) : 1 ≤ dg d n := by
  classical
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 hn
  have hp' : n p ≠ 0 := by simpa using hp
  have hle : single p 1 ≤ n := by
    rw [Finsupp.single_le_iff]; omega
  have : n = single p 1 + (n - single p 1) := (add_tsub_cancel_of_le hle).symm
  rw [this, dg_add, dg_single]
  have := hd p
  omega

theorem dg_tsum (d : I → ℕ) (n : I →₀ ℕ) :
    ∑' p : I, (n p : ℝ≥0∞) * d p = dg d n := by
  classical
  rw [tsum_eq_sum (s := n.support)]
  · unfold dg Finsupp.sum
    push_cast
    rfl
  · intro p hp
    have : n p = 0 := by simpa using hp
    simp [this]

theorem tsum_ite_lt (N : ℕ) (c : ℝ≥0∞) : ∑' k : ℕ, (if k + 1 ≤ N then c else 0) = N * c := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · rw [Finset.sum_congr rfl (fun k hk => if_pos (by simpa using hk))]
    simp
  · intro k hk
    rw [if_neg]
    simpa using hk

theorem dg_tsum2 (d : I → ℕ) (n : I →₀ ℕ) :
    ∑' x : I × ℕ, (if x.2 + 1 ≤ n x.1 then (d x.1 : ℝ≥0∞) else 0) = dg d n := by
  rw [ENNReal.tsum_prod', ← dg_tsum]
  exact tsum_congr fun p => tsum_ite_lt (n p) (d p : ℝ≥0∞)

/-- Sum over the vectors with `k ≤ n p`. -/
theorem tsum_shift (p : I) (k : ℕ) (F : (I →₀ ℕ) → ℝ≥0∞) :
    ∑' n : I →₀ ℕ, (if k ≤ n p then F n else 0) = ∑' m : I →₀ ℕ, F (m + single p k) := by
  classical
  have hinj : Function.Injective fun m : I →₀ ℕ => m + single p k := add_left_injective _
  rw [← hinj.tsum_eq (f := fun n : I →₀ ℕ => if k ≤ n p then F n else 0)]
  · refine tsum_congr fun m => ?_
    simp
  · intro n hn
    have h : k ≤ n p := by
      by_contra h
      simp [h] at hn
    exact ⟨n - single p k, tsub_add_cancel_of_le (by rwa [Finsupp.single_le_iff])⟩

/-- The sum of the von Mangoldt function over the prime powers of degree `j`. -/
noncomputable def Lam (d : I → ℕ) (j : ℕ) : ℝ≥0∞ :=
  ∑' x : I × ℕ, if (x.2 + 1) * d x.1 = j then (d x.1 : ℝ≥0∞) else 0

/-- Summing by degree. -/
theorem tsum_by_degree (d : I → ℕ) (h : ℕ → ℝ≥0∞) :
    ∑' x : I × ℕ, (d x.1 : ℝ≥0∞) * h ((x.2 + 1) * d x.1) = ∑' j, Lam d j * h j := by
  unfold Lam
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single ((x.2 + 1) * d x.1)]
  · simp
  · intro j hj
    rw [if_neg (Ne.symm hj)]
    simp

theorem Lam_zero {d : I → ℕ} (hd : ∀ p, 1 ≤ d p) : Lam d 0 = 0 := by
  unfold Lam
  rw [ENNReal.tsum_eq_zero]
  intro x
  rw [if_neg]
  have := hd x.1
  positivity

variable (d : I → ℕ) (q : ℕ)

/-- There are `q ^ j` vectors of degree `j`. -/
def Count : Prop := ∀ j : ℕ, ∑' n : I →₀ ℕ, (if dg d n = j then (1 : ℝ≥0∞) else 0) = (q : ℝ≥0∞) ^ j

variable {d q}

theorem count_mul (hc : Count d q) (j : ℕ) (p : I) (k : ℕ) :
    ∑' n : I →₀ ℕ, (if dg d n = j ∧ k ≤ n p then (1 : ℝ≥0∞) else 0) =
      if k * d p ≤ j then (q : ℝ≥0∞) ^ (j - k * d p) else 0 := by
  have h1 : ∀ n : I →₀ ℕ, (if dg d n = j ∧ k ≤ n p then (1 : ℝ≥0∞) else 0) =
      if k ≤ n p then (if dg d n = j then (1 : ℝ≥0∞) else 0) else 0 := by
    intro n; split_ifs <;> simp_all
  simp_rw [h1]
  rw [tsum_shift]
  simp_rw [dg_add, dg_single]
  split_ifs with h
  · rw [← hc]
    refine tsum_congr fun m => ?_
    congr 1
    apply propext
    omega
  · rw [ENNReal.tsum_eq_zero]
    intro m
    rw [if_neg]
    omega

theorem mangoldt_conv (hc : Count d q) (j : ℕ) :
    (j : ℝ≥0∞) * (q : ℝ≥0∞) ^ j = ∑ i ∈ Finset.range (j + 1), Lam d i * (q : ℝ≥0∞) ^ (j - i) := by
  classical
  have h1 : (j : ℝ≥0∞) * (q : ℝ≥0∞) ^ j =
      ∑' n : I →₀ ℕ, ∑' x : I × ℕ,
        (d x.1 : ℝ≥0∞) * (if dg d n = j ∧ x.2 + 1 ≤ n x.1 then (1 : ℝ≥0∞) else 0) := by
    rw [← hc j, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : dg d n = j
    · simp only [hn, if_true, true_and, mul_one]
      rw [← hn, ← dg_tsum2]
      refine tsum_congr fun x => ?_
      split_ifs <;> simp
    · simp [hn]
  rw [h1, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, count_mul hc]
  rw [tsum_by_degree d (fun i => if i ≤ j then (q : ℝ≥0∞) ^ (j - i) else 0)]
  rw [tsum_eq_sum (s := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hi)]
  · intro i hi
    rw [if_neg (by simpa [Nat.lt_succ_iff] using hi), mul_zero]

theorem Lam_eq (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (j : ℕ) (hj : 1 ≤ j) :
    Lam d j = (q : ℝ≥0∞) ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := mangoldt_conv hc j
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at h
    have h2 : ∑ i ∈ Finset.range j, Lam d i * (q : ℝ≥0∞) ^ (j - i) =
        ((j - 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞) ^ j := by
      obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      rw [Finset.sum_range_succ', Lam_zero hd, zero_mul, add_zero]
      rw [Finset.sum_congr rfl (g := fun _ => (q : ℝ≥0∞) ^ (l + 1))]
      · simp
      · intro i hi
        have hi' : i < l := by simpa using hi
        rw [ih (i + 1) (by omega) (by omega), ← pow_add]
        congr 1
        omega
    rw [h2] at h
    have hfin : ((j - 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞) ^ j ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    have h3 : (j : ℝ≥0∞) * (q : ℝ≥0∞) ^ j =
        ((j - 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞) ^ j + (q : ℝ≥0∞) ^ j := by
      nth_rewrite 1 [show j = (j - 1) + 1 by omega]
      push_cast
      ring
    rw [h3] at h
    exact ((ENNReal.add_right_inj hfin).1 h).symm

theorem tsum_mangoldt (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (h : ℕ → ℝ≥0∞) :
    ∑' x : I × ℕ, (d x.1 : ℝ≥0∞) * h ((x.2 + 1) * d x.1) =
      ∑' i : ℕ, (q : ℝ≥0∞) ^ (i + 1) * h (i + 1) := by
  rw [tsum_by_degree, tsum_eq_zero_add' ENNReal.summable, Lam_zero hd, zero_mul, zero_add]
  exact tsum_congr fun i => by rw [Lam_eq hd hc (i + 1) (by omega)]
/-! ### The bridge to polynomials -/

section bridge

open Polynomial UniqueFactorizationMonoid

variable {K : Type u} [Field K]

/-- Monic irreducible polynomials. -/
abbrev Irr (K : Type u) [Field K] := {f : K[X] // f.Monic ∧ Irreducible f}

/-- The polynomial with a given exponent vector. -/
noncomputable def poly (n : Irr K →₀ ℕ) : K[X] := n.prod fun p k => (p : K[X]) ^ k

theorem poly_add (n m : Irr K →₀ ℕ) : poly (n + m) = poly n * poly m := by
  classical
  unfold poly
  exact Finsupp.prod_add_index' (fun _ => by simp) (fun _ a b => by ring)

theorem poly_single (p : Irr K) (k : ℕ) : poly (single p k) = (p : K[X]) ^ k := by
  unfold poly
  rw [Finsupp.prod_single_index]
  simp

theorem poly_monic (n : Irr K →₀ ℕ) : (poly n).Monic := by
  unfold poly Finsupp.prod
  exact Polynomial.monic_prod_of_monic _ _ fun p _ => p.2.1.pow _

theorem poly_deg (n : Irr K →₀ ℕ) : (poly n).natDegree = dg (fun p : Irr K => (p : K[X]).natDegree) n := by
  unfold poly dg Finsupp.prod Finsupp.sum
  rw [Polynomial.natDegree_prod_of_monic _ _ fun p _ => p.2.1.pow _]
  exact Finset.sum_congr rfl fun p _ => p.2.1.natDegree_pow _

theorem poly_normalizedFactors [DecidableEq K] (n : Irr K →₀ ℕ) (p : Irr K) :
    (normalizedFactors (poly n)).count (p : K[X]) = n p := by
  classical
  induction n using Finsupp.induction_linear with
  | zero =>
    have : poly (0 : Irr K →₀ ℕ) = 1 := by simp [poly]
    rw [this, normalizedFactors_one]
    simp
  | add f g hf hg =>
    rw [poly_add, normalizedFactors_mul (poly_monic f).ne_zero (poly_monic g).ne_zero, Multiset.count_add,
      hf, hg, Finsupp.add_apply]
  | single r k =>
    rw [poly_single, normalizedFactors_pow, normalizedFactors_irreducible r.2.2,
      Polynomial.Monic.normalize_eq_self r.2.1, Multiset.count_nsmul, Multiset.count_singleton,
      Finsupp.single_apply]
    by_cases h : r = p
    · simp [h]
    · have : ¬ ((p : K[X]) = r) := fun h' => h (Subtype.ext h'.symm)
      simp [h, this]

theorem poly_le_of_dvd (n m : Irr K →₀ ℕ) (h : poly n ∣ poly m) : n ≤ m := by
  classical
  intro p
  rw [← poly_normalizedFactors n p, ← poly_normalizedFactors m p]
  exact Multiset.count_le_of_le _
    ((dvd_iff_normalizedFactors_le_normalizedFactors (poly_monic n).ne_zero (poly_monic m).ne_zero).1 h)

theorem poly_injective : Function.Injective (poly : (Irr K →₀ ℕ) → K[X]) := fun n m h =>
  le_antisymm (poly_le_of_dvd n m (h ▸ dvd_rfl)) (poly_le_of_dvd m n (h ▸ dvd_rfl))

theorem poly_dvd_of_le {n m : Irr K →₀ ℕ} (h : n ≤ m) : poly n ∣ poly m := by
  rw [← add_tsub_cancel_of_le h, poly_add]
  exact dvd_mul_right _ _

theorem poly_surj (f : K[X]) (hf : f.Monic) : ∃ n : Irr K →₀ ℕ, poly n = f := by
  classical
  have key : ∀ s : Multiset K[X], (∀ p ∈ s, p.Monic ∧ Irreducible p) → ∃ n : Irr K →₀ ℕ, poly n = s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, by simp [poly]⟩
    | cons a s ih =>
      intro h
      obtain ⟨n, hn⟩ := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
      refine ⟨single ⟨a, h a (Multiset.mem_cons_self a s)⟩ 1 + n, ?_⟩
      rw [poly_add, poly_single, hn, Multiset.prod_cons, pow_one]
  obtain ⟨n, hn⟩ := key (normalizedFactors f) fun p hp =>
    ⟨(Polynomial.normalize_eq_self_iff_monic (irreducible_of_normalized_factor p hp).ne_zero).1
        (normalize_normalized_factor p hp),
      irreducible_of_normalized_factor p hp⟩
  refine ⟨n, hn.trans ?_⟩
  rw [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]


theorem count_poly [Fintype K] : Count (fun p : Irr K => (p : K[X]).natDegree) (Fintype.card K) := by
  classical
  intro j
  let e1 : {n : Irr K →₀ ℕ // dg (fun p : Irr K => (p : K[X]).natDegree) n = j} ≃
      {f : K[X] // f.Monic ∧ f.natDegree = j} :=
    Equiv.ofBijective (fun n => ⟨poly n.1, poly_monic n.1, (poly_deg n.1).trans n.2⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (poly_injective (congrArg Subtype.val h))
      · intro f
        obtain ⟨n, hn⟩ := poly_surj f.1 f.2.1
        exact ⟨⟨n, by rw [← poly_deg, hn, f.2.2]⟩, Subtype.ext hn⟩)
  let e : {n : Irr K →₀ ℕ // dg (fun p : Irr K => (p : K[X]).natDegree) n = j} ≃ (Fin j → K) :=
    (e1.trans (Polynomial.monicEquivDegreeLT j)).trans (Polynomial.degreeLTEquiv K j).toEquiv
  have h1 : ∑' n : Irr K →₀ ℕ,
      (if dg (fun p : Irr K => (p : K[X]).natDegree) n = j then (1 : ℝ≥0∞) else 0) =
      ∑' _ : {n : Irr K →₀ ℕ // dg (fun p : Irr K => (p : K[X]).natDegree) n = j}, (1 : ℝ≥0∞) := by
    have := tsum_subtype {n : Irr K →₀ ℕ | dg (fun p : Irr K => (p : K[X]).natDegree) n = j}
      (fun _ => (1 : ℝ≥0∞))
    refine Eq.trans ?_ this.symm
    refine tsum_congr fun n => ?_
    simp [Set.indicator_apply]
  rw [h1, ← e.symm.tsum_eq, tsum_fintype]
  simp

end bridge
end OMA.Helpers

end MOwn

section MFin
open scoped ENNReal
open Set Filter Topology MeasureTheory OMA.Helpers
namespace OMA.C62

universe u
variable {I : Type u} {d : I → ℕ} {q : ℕ}

/-! ### ENNReal side -/

/-- `n I_n` -/
noncomputable def cE (d : I → ℕ) (n : ℕ) : ℝ≥0∞ := ∑' p, if d p = n then (d p : ℝ≥0∞) else 0

theorem Lam_split (j : ℕ) : Lam d j = ∑' k : ℕ, ∑' p, if (k+1) * d p = j then (d p : ℝ≥0∞) else 0 := by
  unfold Lam
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]

theorem cE_le (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (n : ℕ) : cE d n ≤ (q : ℝ≥0∞)^n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold cE
    rw [ENNReal.tsum_eq_zero.2]
    · simp
    · intro p; rw [if_neg]; have := hd p; omega
  · rw [← Lam_eq hd hc n hn, Lam_split]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    unfold cE
    simp

theorem cE_ne_top (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (n : ℕ) : cE d n ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (cE_le hd hc n)

theorem cE_zero (hd : ∀ p, 1 ≤ d p) : cE d 0 = 0 := by
  unfold cE
  rw [ENNReal.tsum_eq_zero]
  intro p; rw [if_neg]; have := hd p; omega

theorem inner_zero (hd : ∀ p, 1 ≤ d p) {k j : ℕ} (h : ∀ m, 1 ≤ m → (k+1)*m ≠ j) :
    (∑' p, if (k+1) * d p = j then (d p : ℝ≥0∞) else 0) = 0 := by
  rw [ENNReal.tsum_eq_zero]
  intro p; rw [if_neg (h _ (hd p))]

theorem inner_eq {k j m : ℕ} (h : (k+1)*m = j) :
    (∑' p, if (k+1) * d p = j then (d p : ℝ≥0∞) else 0) = cE d m := by
  unfold cE
  refine tsum_congr fun p => ?_
  have : (k+1) * d p = j ↔ d p = m := by
    rw [← h]; exact ⟨fun e => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) e, fun e => by rw [e]⟩
  simp only [this]

theorem Lam_sum (hd : ∀ p, 1 ≤ d p) (j : ℕ) (hj : 1 ≤ j) :
    Lam d j = ∑ k ∈ Finset.range j, ∑' p, if (k+1) * d p = j then (d p : ℝ≥0∞) else 0 := by
  rw [Lam_split]
  refine tsum_eq_sum fun k hk => ?_
  refine inner_zero hd fun m hm => ?_
  rw [Finset.mem_range, not_lt] at hk
  nlinarith

theorem cE_one (hd : ∀ p, 1 ≤ d p) (hc : Count d q) : cE d 1 = q := by
  have h := Lam_sum hd 1 le_rfl
  rw [Lam_eq hd hc 1 le_rfl, pow_one, Finset.sum_range_one, inner_eq (m := 1) (by norm_num)] at h
  exact h.symm

theorem cE_two (hd : ∀ p, 1 ≤ d p) (hc : Count d q) : (q:ℝ≥0∞)^2 = cE d 2 + q := by
  have h := Lam_sum hd 2 (by norm_num)
  rw [Lam_eq hd hc 2 (by norm_num), Finset.sum_range_succ, Finset.sum_range_one, inner_eq (m := 2) (by norm_num),
    inner_eq (m := 1) (by norm_num), cE_one hd hc] at h
  exact h

theorem cE_three (hd : ∀ p, 1 ≤ d p) (hc : Count d q) : (q:ℝ≥0∞)^3 = cE d 3 + q := by
  have h := Lam_sum hd 3 (by norm_num)
  rw [Lam_eq hd hc 3 (by norm_num), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    inner_eq (m := 3) (by norm_num), inner_zero hd (k := 1) (by intro m _; omega),
    inner_eq (m := 1) (by norm_num), cE_one hd hc, add_zero] at h
  exact h

/-- regrouping by degree -/
theorem regroup (f : ℕ → ℝ≥0∞) : ∑' p, (d p : ℝ≥0∞) * f (d p) = ∑' n, cE d n * f n := by
  unfold cE
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_single (d p)]
  · simp
  · intro n hn; rw [if_neg (Ne.symm hn), zero_mul]

noncomputable def cR (d : I → ℕ) (n : ℕ) : ℝ := (cE d n).toReal

theorem cdata (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 5 ≤ q) : Cdata (q:ℝ) (cR d) where
  hq := by exact_mod_cast hq
  c0 := by rw [cR, cE_zero hd]; rfl
  c1 := by rw [cR, cE_one hd hc]; simp
  c2 := by
    have h := congrArg ENNReal.toReal (cE_two hd hc)
    rw [ENNReal.toReal_add (cE_ne_top hd hc 2) (ENNReal.natCast_ne_top q), ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
    unfold cR; linarith
  c3 := by
    have h := congrArg ENNReal.toReal (cE_three hd hc)
    rw [ENNReal.toReal_add (cE_ne_top hd hc 3) (ENNReal.natCast_ne_top q), ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
    unfold cR; linarith
  nonneg := fun n => ENNReal.toReal_nonneg
  le := fun n => by
    have h := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)) (cE_le hd hc n)
    rwa [ENNReal.toReal_pow, ENNReal.toReal_natCast] at h

/-! ### weights -/

/-- `x = t / q` in ENNReal -/
noncomputable def xE (q : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t/q)
noncomputable def aE (d : I → ℕ) (q : ℕ) (t : ℝ) (p : I) : ℝ≥0∞ := xE q t ^ d p

theorem xE_ne_top (t : ℝ) : xE q t ≠ ∞ := ENNReal.ofReal_ne_top

theorem xE_toReal {t : ℝ} (ht : 0 ≤ t) : (xE q t).toReal = t/q := ENNReal.toReal_ofReal (by positivity)

theorem wt_aE (t : ℝ) (v : I →₀ ℕ) : wt (aE d q t) v = xE q t ^ dg d v := by
  unfold wt aE dg Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [← pow_mul]
  rw [mul_comm]

theorem qx {t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) : (q:ℝ≥0∞) * xE q t = ENNReal.ofReal t := by
  unfold xE
  have : (q:ℝ≥0∞) = ENNReal.ofReal (q:ℝ) := by simp
  rw [this, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (q:ℝ) ≠ 0 := by positivity
  field_simp

/-- sum over all vectors of a function of the degree -/
theorem tsum_deg (hc : Count d q) (f : ℕ → ℝ≥0∞) : ∑' v : I →₀ ℕ, f (dg d v) = ∑' n, (q:ℝ≥0∞)^n * f n := by
  have : ∀ n, (q:ℝ≥0∞)^n * f n = ∑' v : I →₀ ℕ, (if dg d v = n then (1:ℝ≥0∞) else 0) * f n := fun n => by
    rw [ENNReal.tsum_mul_right, hc n]
  simp_rw [this]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v => ?_
  rw [tsum_eq_single (dg d v)]
  · simp
  · intro n hn; rw [if_neg (Ne.symm hn), zero_mul]

theorem total_ne_top (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ∑' v : I →₀ ℕ, wt (aE d q t) v ≠ ∞ := by
  simp_rw [wt_aE]
  rw [tsum_deg hc (fun n => xE q t ^ n)]
  simp_rw [← mul_pow, qx hq ht]
  rw [ENNReal.tsum_geometric]
  refine ENNReal.inv_ne_top.2 ?_
  rw [ne_eq, tsub_eq_zero_iff_le, not_le]
  exact ENNReal.ofReal_lt_one.2 ht1

theorem hh_ne_top (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (k : ℕ) : hh (aE d q t) k ≠ ∞ := by
  refine ne_top_of_le_ne_top (total_ne_top hc hq ht ht1) ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _

/-- `Q_j` in ENNReal -/
noncomputable def QE (d : I → ℕ) (q : ℕ) (j : ℕ) (t : ℝ) : ℝ≥0∞ := ∑' p, (d p : ℝ≥0∞) * aE d q t p ^ j

theorem QE_eq (j : ℕ) (t : ℝ) : QE d q j t = ∑' n, cE d n * xE q t ^ (n*j) := by
  unfold QE aE
  simp_rw [← pow_mul]
  exact regroup (fun n => xE q t ^ (n*j))

theorem QE_toReal (hd : ∀ p, 1 ≤ d p) (hc : Count d q) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (QE d q j t).toReal = Qf q (cR d) j t := by
  rw [QE_eq, ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top (cE_ne_top hd hc n) (ENNReal.pow_ne_top (xE_ne_top t)))]
  unfold Qf cR
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, xE_toReal ht]

theorem sumQE (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    ∑' j : ℕ, QE d q (j+1) t = ∑' n : ℕ, ENNReal.ofReal t ^ (n+1) := by
  unfold QE aE
  simp_rw [← pow_mul]
  rw [ENNReal.tsum_comm]
  have h := tsum_mangoldt hd hc (fun n => xE q t ^ n)
  rw [ENNReal.tsum_prod'] at h
  simp_rw [← mul_pow, qx hq ht] at h
  rw [← h]
  refine tsum_congr fun p => tsum_congr fun j => ?_
  rw [mul_comm (d p) (j+1)]

theorem sumQE_val (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ∑' j : ℕ, QE d q (j+1) t = ENNReal.ofReal (t/(1-t)) := by
  rw [sumQE hd hc hq ht]
  have hs : HasSum (fun n : ℕ => t^(n+1)) (t/(1-t)) := by
    have := (hasSum_geometric_of_lt_one ht ht1).mul_left t
    rw [div_eq_mul_inv]
    have e : (fun n : ℕ => t^(n+1)) = fun n : ℕ => t * t^n := by funext n; rw [pow_succ']
    rw [e]; exact this
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  exact tsum_congr fun n => (ENNReal.ofReal_pow ht _).symm

theorem QE_ne_top (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (j : ℕ) :
    QE d q (j+1) t ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.le_tsum (f := fun j => QE d q (j+1) t) j)
  rw [sumQE_val hd hc hq ht ht1]; exact ENNReal.ofReal_ne_top

/-! ### real functions -/

abbrev Lay (I : Type u) (k : ℕ) := {v : I →₀ ℕ // v.degree = k}

noncomputable def hR (d : I → ℕ) (q : ℕ) (k : ℕ) (t : ℝ) : ℝ := ∑' v : Lay I k, (1/(q:ℝ))^(dg d v.1) * t^(dg d v.1)
noncomputable def PR (d : I → ℕ) (q : ℕ) (j : ℕ) (t : ℝ) : ℝ := (∑' p, aE d q t p ^ j).toReal

theorem wt_toReal {t : ℝ} (ht : 0 ≤ t) (v : I →₀ ℕ) : (wt (aE d q t) v).toReal = (1/(q:ℝ))^(dg d v) * t^(dg d v) := by
  rw [wt_aE, ENNReal.toReal_pow, xE_toReal ht, ← mul_pow]; congr 1; ring

theorem wt_ne_top (t : ℝ) (v : I →₀ ℕ) : wt (aE d q t) v ≠ ∞ := by
  rw [wt_aE]; exact ENNReal.pow_ne_top (xE_ne_top t)

theorem hR_eq {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : hR d q k t = (hh (aE d q t) k).toReal := by
  unfold hR hh
  rw [ENNReal.tsum_toReal_eq (f := fun v : Lay I k => wt (aE d q t) v.1) (fun v => wt_ne_top t v.1)]
  exact tsum_congr fun v => (wt_toReal ht v.1).symm

theorem h_summable (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    Summable fun v : Lay I k => (1/(q:ℝ))^(dg d v.1) * t^(dg d v.1) := by
  have := ENNReal.summable_toReal (hh_ne_top hc hq ht ht1 k)
  exact this.congr fun v => wt_toReal ht v.1

theorem dg_ge (hd : ∀ p, 1 ≤ d p) (v : I →₀ ℕ) : v.degree ≤ dg d v := by
  unfold dg Finsupp.degree Finsupp.sum
  exact Finset.sum_le_sum fun p _ => Nat.le_mul_of_pos_right _ (hd p)

theorem hR_der (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    HasDerivAt (hR d q k) ((∑ j ∈ Finset.Icc 1 k, Qf q (cR d) j t * hR d q (k-j) t)/t) t := by
  have h1 := ps_hasDerivAt (fun v : Lay I k => dg d v.1) (fun v => (1/(q:ℝ))^(dg d v.1)) (fun v => by positivity)
    (fun s hs hs1 => h_summable hc hq hs hs1 k) ht ht1
  refine h1.congr_deriv ?_
  congr 1
  have h2 := congrArg ENNReal.toReal (deriv_identity (aE d q t) (fun p => (d p : ℝ≥0∞)) k)
  rw [ENNReal.tsum_toReal_eq] at h2
  · rw [ENNReal.toReal_sum] at h2
    · refine Eq.trans (tsum_congr fun v => ?_) (h2.trans (Finset.sum_congr rfl fun j _ => ?_))
      · rw [ENNReal.toReal_mul, wt_toReal ht.le]
        have : (∑' p, (d p : ℝ≥0∞) * (v.1 p : ℝ≥0∞)) = dg d v.1 := by
          rw [← dg_tsum]; exact tsum_congr fun p => mul_comm _ _
        rw [this, ENNReal.toReal_natCast]
      · rw [ENNReal.toReal_mul, ← hR_eq ht.le]
        congr 1
        exact QE_toReal hd hc ht.le j
    · intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
      exact ENNReal.mul_ne_top (QE_ne_top hd hc hq ht.le ht1 i) (hh_ne_top hc hq ht.le ht1 _)
  · intro v
    have : (∑' p, (d p : ℝ≥0∞) * (v.1 p : ℝ≥0∞)) = dg d v.1 := by
      rw [← dg_tsum]; exact tsum_congr fun p => mul_comm _ _
    rw [this]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (wt_ne_top t v.1)

theorem PE_le (hd : ∀ p, 1 ≤ d p) (j : ℕ) (t : ℝ) : ∑' p, aE d q t p ^ j ≤ QE d q j t := by
  refine ENNReal.tsum_le_tsum fun p => ?_
  have : (1:ℝ≥0∞) ≤ d p := by exact_mod_cast hd p
  calc aE d q t p ^ j = 1 * aE d q t p ^ j := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left this _

theorem newton (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    (k:ℝ) * hR d q k t = ∑ j ∈ Finset.Icc 1 k, PR d q j t * hR d q (k-j) t := by
  have h2 := congrArg ENNReal.toReal (deriv_identity (aE d q t) (fun _ => 1) k)
  have e1 : ∀ v : Lay I k, (∑' p, (1:ℝ≥0∞) * (v.1 p : ℝ≥0∞)) = k := by
    intro v
    simp_rw [one_mul]
    rw [tsum_eq_sum (s := v.1.support) (fun p hp => by simpa using hp)]
    rw [← Nat.cast_sum]
    congr 1
    exact v.2
  simp_rw [e1, ENNReal.tsum_mul_left, one_mul] at h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum] at h2
  · change (k:ℝ) * (hh (aE d q t) k).toReal = _ at h2
    rw [hR_eq ht.le, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_mul, ← hR_eq ht.le]; rfl
  · intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (QE_ne_top hd hc hq ht.le ht1 i) (PE_le hd _ t)) (hh_ne_top hc hq ht.le ht1 _)

theorem PR_lower (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (j : ℕ) :
    q * (t/q)^(j+1) ≤ PR d q (j+1) t := by
  have h1 : (q:ℝ≥0∞) * xE q t ^ (j+1) ≤ ∑' p, aE d q t p ^ (j+1) := by
    rw [← cE_one hd hc, cE, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with h
    · rw [aE, h]; simp
    · simp
  have h2 := ENNReal.toReal_mono (ne_top_of_le_ne_top (QE_ne_top hd hc hq ht.le ht1 j) (PE_le hd _ t)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, xE_toReal ht.le] at h2

/-! ### log-convexity -/

/-- restriction of the weights to a finite set -/
noncomputable def rs (a : I → ℝ≥0∞) (s : Finset I) (p : I) : ℝ≥0∞ := by
  classical exact if p ∈ s then a p else 0

theorem wt_rs_zero (a : I → ℝ≥0∞) (s : Finset I) (p : I) (hp : p ∉ s) (v : I →₀ ℕ) (hv : v p ≠ 0) : wt (rs a s) v = 0 := by
  classical
  unfold wt Finsupp.prod
  refine Finset.prod_eq_zero (i := p) (by simpa using hv) ?_
  simp [rs, hp, hv]

theorem wt_rs_insert (a : I → ℝ≥0∞) (s : Finset I) (p : I) (v : I →₀ ℕ) (hv : v p = 0) [DecidableEq I] :
    wt (rs a (insert p s)) v = wt (rs a s) v := by
  unfold wt Finsupp.prod
  refine Finset.prod_congr rfl fun i hi => ?_
  have : i ≠ p := by rintro rfl; simp [hv] at hi
  simp [rs, this]

theorem hh_insert [DecidableEq I] (a : I → ℝ≥0∞) (s : Finset I) (p : I) (hp : p ∉ s) (k : ℕ) :
    hh (rs a (insert p s)) (k+1) = hh (rs a s) (k+1) + a p * hh (rs a (insert p s)) k := by
  have h1 : hh (rs a (insert p s)) (k+1) = ∑' v : Lay I (k+1), (wt (rs a s) v.1 + if 1 ≤ v.1 p then wt (rs a (insert p s)) v.1 else 0) := by
    unfold hh
    refine tsum_congr fun v => ?_
    by_cases hv : v.1 p = 0
    · rw [wt_rs_insert a s p v.1 hv, if_neg (by omega), add_zero]
    · rw [wt_rs_zero a s p hp v.1 hv, if_pos (by omega), zero_add]
  rw [h1, ENNReal.tsum_add]
  congr 1
  rw [hh, ← ENNReal.tsum_mul_left]
  let e : Lay I k → Lay I (k+1) := fun v => ⟨v.1 + Finsupp.single p 1, by rw [map_add, v.2, Finsupp.degree_single]⟩
  have he : Function.Injective e := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (add_right_cancel this)
  have hsupp : Function.support (fun v : Lay I (k+1) => if 1 ≤ v.1 p then wt (rs a (insert p s)) v.1 else 0) ⊆ Set.range e := by
    intro v hv
    have hj' : 1 ≤ v.1 p := by
      by_contra h; exact hv (if_neg h)
    have hle : Finsupp.single p 1 ≤ v.1 := by rwa [Finsupp.single_le_iff]
    refine ⟨⟨v.1 - Finsupp.single p 1, ?_⟩, Subtype.ext (tsub_add_cancel_of_le hle)⟩
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, v.2] at this
    omega
  rw [← he.tsum_eq hsupp]
  refine tsum_congr fun v => ?_
  have : 1 ≤ (e v).1 p := by simp [e]
  rw [if_pos this]
  simp only [e]
  rw [wt_add, wt_single, mul_comm, pow_one]
  congr 1
  simp [rs]

theorem wt_zero_vec (a : I → ℝ≥0∞) : wt a 0 = 1 := by simp [wt]

theorem hh_zero (a : I → ℝ≥0∞) : hh a 0 = 1 := by
  unfold hh
  have h0 : (0 : I →₀ ℕ).degree = 0 := by simp
  rw [tsum_eq_single ⟨0, h0⟩]
  · exact wt_zero_vec a
  · rintro ⟨v, hv⟩ hne
    exact absurd (Subtype.ext ((Finsupp.degree_eq_zero_iff v).1 hv)) hne

theorem hh_mono {a b : I → ℝ≥0∞} (hab : ∀ p, a p ≤ b p) (k : ℕ) : hh a k ≤ hh b k := by
  refine ENNReal.tsum_le_tsum fun v => ?_
  unfold wt Finsupp.prod
  exact Finset.prod_le_prod' fun p _ => pow_le_pow_left' (hab p) _

theorem rs_le (a : I → ℝ≥0∞) (s : Finset I) (p : I) : rs a s p ≤ a p := by
  classical
  unfold rs; split_ifs <;> simp

theorem good_finite {a : I → ℝ≥0∞} (hfin : ∀ k, hh a k ≠ ∞) (ha : ∀ p, 0 < (a p).toReal) (s : Finset I) :
    Good (fun k => (hh (rs a s) k).toReal) := by
  classical
  have hf : ∀ s k, hh (rs a s) k ≠ ∞ := fun s k => ne_top_of_le_ne_top (hfin k) (hh_mono (rs_le a s) k)
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun k => (hh (rs a ∅) k).toReal) = fun k => if k = 0 then 1 else 0 := by
      funext k
      cases k with
      | zero => simp [hh_zero]
      | succ k =>
        have : hh (rs a ∅) (k+1) = 0 := by
          unfold hh
          rw [ENNReal.tsum_eq_zero]
          rintro ⟨v, hv⟩
          have : v ≠ 0 := by rintro rfl; simp at hv
          obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 this
          exact wt_rs_zero a ∅ p (by simp) v (by simpa using hp)
        simp [this]
    rw [e]; exact good_delta
  | insert p s hp ih =>
    refine Good.step (ha p) ih ?_ ?_
    · simp [hh_zero]
    · intro k
      change _ = _
      have hap : a p ≠ ∞ := by
        intro h; have := ha p; rw [h] at this; simp at this
      rw [hh_insert a s p hp k, ENNReal.toReal_add (hf s _) (ENNReal.mul_ne_top hap (hf _ _)), ENNReal.toReal_mul]

theorem logc (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (i : ℕ) :
    ((i:ℝ)+1) * hR d q (i+1) t^2 ≤ ((i:ℝ)+2) * hR d q i t * hR d q (i+2) t := by
  classical
  let a := aE d q t
  have hfin : ∀ k, hh a k ≠ ∞ := hh_ne_top hc hq ht.le ht1
  have ha : ∀ p, 0 < (a p).toReal := by
    intro p
    have : (a p).toReal = (t/q)^(d p) := by
      simp only [a, aE]; rw [ENNReal.toReal_pow, xE_toReal ht.le]
    rw [this]; positivity
  have hle : ∀ s k, (hh (rs a s) k).toReal ≤ hR d q k t := fun s k => by
    rw [hR_eq ht.le]; exact ENNReal.toReal_mono (hfin k) (hh_mono (rs_le a s) k)
  have hn : ∀ k, 0 ≤ hR d q k t := fun k => by rw [hR_eq ht.le]; exact ENNReal.toReal_nonneg
  have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
  let B : ℝ := ((i:ℝ)+2) * hR d q i t * hR d q (i+2) t / ((i:ℝ)+1)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hn _)) (hn _)) hi.le
  have hs : ∀ s, (hh (rs a s) (i+1)).toReal ≤ Real.sqrt B := by
    intro s
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hi]
    have h1 := (good_finite hfin ha s).logconvex i
    have h2 : ((i:ℝ)+2) * (hh (rs a s) i).toReal * (hh (rs a s) (i+2)).toReal ≤ ((i:ℝ)+2) * hR d q i t * hR d q (i+2) t := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hle s i) (by positivity)) (hle s _) ENNReal.toReal_nonneg
        (mul_nonneg (by positivity) (hn _))
    linarith
  have hlim : hR d q (i+1) t ≤ Real.sqrt B := by
    unfold hR
    refine (h_summable hc hq ht.le ht1 (i+1)).tsum_le_of_sum_le ?_
    intro T
    let s : Finset I := T.biUnion fun v => v.1.support
    refine le_trans ?_ (hs s)
    have h3 : ∑ v ∈ T, wt a v.1 ≤ hh (rs a s) (i+1) := by
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) (ENNReal.sum_le_tsum T)
      refine le_of_eq ?_
      unfold wt Finsupp.prod
      refine Finset.prod_congr rfl fun p hp => ?_
      have : p ∈ s := Finset.mem_biUnion.2 ⟨v, hv, hp⟩
      simp [rs, this]
    have h4 := ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin _) (hh_mono (rs_le a s) _)) h3
    rw [ENNReal.toReal_sum (fun v _ => wt_ne_top t v.1)] at h4
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h4
    exact (wt_toReal ht.le v.1).symm
  have h5 : hR d q (i+1) t^2 ≤ B := by
    calc hR d q (i+1) t^2 ≤ (Real.sqrt B)^2 := pow_le_pow_left₀ (hn _) hlim 2
      _ = B := Real.sq_sqrt hB
  have h6 := mul_le_mul_of_nonneg_left h5 hi.le
  have h7 : ((i:ℝ)+1) * B = ((i:ℝ)+2) * hR d q i t * hR d q (i+2) t := by
    simp only [B]; field_simp
  linarith

/-! ### the system -/

theorem exists_linear (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) : ∃ p, d p = 1 := by
  by_contra h
  push Not at h
  have h1 := cE_one hd hc
  rw [cE, ENNReal.tsum_eq_zero.2 (fun p => if_neg (h p))] at h1
  have : (q:ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  exact this h1.symm

theorem hR_pos (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 0 < q) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) : 0 < hR d q k t := by
  obtain ⟨p, _⟩ := exists_linear hd hc hq
  refine (h_summable hc hq ht.le ht1 k).tsum_pos (fun v => by positivity) ⟨Finsupp.single p k, Finsupp.degree_single p k⟩ ?_
  have : (0:ℝ) < q := by exact_mod_cast hq
  positivity

theorem sys (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 5 ≤ q) : Sys (q:ℝ) (cR d) (hR d q) (PR d q) where
  D := cdata hd hc hq
  pt := fun t ht ht1 => by
    have hq0 : 0 < q := by omega
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    refine ⟨?_, fun k => hR_pos hd hc hq0 ht ht1 k, ?_, ?_, fun k => newton hd hc hq0 ht ht1 k, fun i => logc hc hq0 ht ht1 i⟩
    · change hR d q 0 t = 1
      rw [hR_eq ht.le, hh_zero]; rfl
    · have h := PR_lower hd hc hq0 ht ht1 0
      have e : (q:ℝ) * (t/q)^(0+1) = t := by rw [zero_add, pow_one]; field_simp
      rw [e] at h
      simpa using h
    · intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
      have h := PR_lower hd hc hq0 ht ht1 i
      refine le_trans (le_of_eq ?_) h
      rw [Nat.add_sub_cancel, div_pow, div_pow, one_pow, pow_succ (q:ℝ)]
      field_simp
  der := fun k t ht ht1 => hR_der hd hc (by omega) ht ht1 k
  Q1R := fun t ht ht1 => by
    have hq0 : 0 < q := by omega
    have h := sumQE_val hd hc hq0 ht.le ht1
    have h2 := congrArg ENNReal.toReal h
    rw [tsum_eq_zero_add' ENNReal.summable, ENNReal.toReal_ofReal (div_nonneg ht.le (by linarith))] at h2
    have hfin : ∑' j : ℕ, QE d q (j+1+1) t ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) (fun j => QE d q (j+1) t))
      rw [h]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_add (QE_ne_top hd hc hq0 ht.le ht1 0) hfin,
      ENNReal.tsum_toReal_eq (fun j => QE_ne_top hd hc hq0 ht.le ht1 (j+1))] at h2
    simp_rw [QE_toReal hd hc ht.le] at h2
    exact h2
  small := fun k => by
    have hq0 : 0 < q := by omega
    refine ⟨2^k * hR d q k (1/2), fun t ht ht2 => ?_⟩
    unfold hR
    rw [mul_right_comm, ← mul_pow, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun v => ?_) (h_summable hc hq0 ht.le (by linarith) k)
      ((h_summable hc hq0 (by norm_num) (by norm_num) k).mul_left _)
    have h1 : k ≤ dg d v.1 := v.2.symm.le.trans (dg_ge hd v.1)
    have h2 : (2*t)^(dg d v.1) ≤ (2*t)^k := pow_le_pow_of_le_one (by linarith) (by linarith) h1
    have h3 : t^(dg d v.1) = (2*t)^(dg d v.1) * (1/2)^(dg d v.1) := by rw [← mul_pow]; congr 1; ring
    rw [h3]
    calc (1/(q:ℝ))^(dg d v.1) * ((2*t)^(dg d v.1) * (1/2)^(dg d v.1))
        ≤ (1/(q:ℝ))^(dg d v.1) * ((2*t)^k * (1/2)^(dg d v.1)) := by gcongr
      _ = _ := by ring

/-! ### the sums -/

noncomputable def wv (d : I → ℕ) (q : ℕ) (v : I →₀ ℕ) : ℝ := 1 / ((dg d v : ℝ) * (q:ℝ)^(dg d v))

theorem lint (q : ℕ) (hq : 0 < q) (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal ((1/(q:ℝ))^n * t^n / t) = ENNReal.ofReal (1 / ((n:ℝ) * (q:ℝ)^n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have e : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal ((1/(q:ℝ))^(m+1) * t^(m+1) / t) = ENNReal.ofReal ((1/(q:ℝ))^(m+1) * t^m) := by
    intro t ht
    congr 1
    have : t ≠ 0 := ht.1.ne'
    rw [pow_succ t]; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo e, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
    simp
  · have : IntegrableOn (fun t : ℝ => (1/(q:ℝ))^(m+1) * t^m) (Icc 0 1) :=
      (by fun_prop : Continuous fun t : ℝ => (1/(q:ℝ))^(m+1) * t^m).continuousOn.integrableOn_Icc
    exact this.mono_set Ioo_subset_Icc_self
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have := ht.1.le
    positivity

theorem sum_eq [Countable I] (hd : ∀ p, 1 ≤ d p) (hc : Count d q) (hq : 5 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun v : Lay I k => wv d q v.1) ∧ ∑' v : Lay I k, wv d q v.1 = Fi (hR d q) k := by
  have hq0 : 0 < q := by omega
  have H := sys hd hc hq
  have hdg : ∀ v : Lay I k, 1 ≤ dg d v.1 := fun v => hk.trans (v.2.symm.le.trans (dg_ge hd v.1))
  have hnn : ∀ v : Lay I k, 0 ≤ wv d q v.1 := fun v => by unfold wv; positivity
  have key : ∑' v : Lay I k, ENNReal.ofReal (wv d q v.1) = ENNReal.ofReal (Fi (hR d q) k) := by
    unfold Fi
    rw [ofReal_integral_eq_lintegral_ofReal (H.F_integrable hk)]
    · have e : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (hR d q k t / t) = ∑' v : Lay I k, ENNReal.ofReal ((1/(q:ℝ))^(dg d v.1) * t^(dg d v.1) / t) := by
        intro t ht
        have hs := (h_summable hc hq0 ht.1.le ht.2 k).div_const t
        unfold hR
        rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg _ hs]
        intro v
        have := ht.1.le
        positivity
      rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_tsum]
      · exact tsum_congr fun v => (lint q hq0 _ (hdg v)).symm
      · intro v
        refine AEMeasurable.ennreal_ofReal ?_
        refine Measurable.aemeasurable ?_
        fun_prop
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      exact (div_pos (H.h_pos ht.1 ht.2 k) ht.1).le
  have hs : Summable (fun v : Lay I k => wv d q v.1) := by
    have h1 : ∑' v : Lay I k, ENNReal.ofReal (wv d q v.1) ≠ ∞ := by rw [key]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal h1).congr fun v => ENNReal.toReal_ofReal (hnn v)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at key
  have hF : 0 ≤ Fi (hR d q) k := by
    unfold Fi
    exact setIntegral_nonneg measurableSet_Ioo fun t ht => (div_pos (H.h_pos ht.1 ht.2 k) ht.1).le
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) hF).1 key

end OMA.C62

end MFin


/-! ### The statement -/

section
open Polynomial UniqueFactorizationMonoid OMA.Helpers

universe u
variable {K : Type u} [Field K]

theorem OMA.C62.poly_card [DecidableEq K] (n : Irr K →₀ ℕ) : (normalizedFactors (poly n)).card = n.degree := by
  classical
  induction n using Finsupp.induction_linear with
  | zero =>
    have : poly (0 : Irr K →₀ ℕ) = 1 := by simp [poly]
    rw [this, normalizedFactors_one]
    simp
  | add f g hf hg =>
    rw [poly_add, normalizedFactors_mul (poly_monic f).ne_zero (poly_monic g).ne_zero, Multiset.card_add, hf, hg, map_add]
  | single r k =>
    rw [poly_single, normalizedFactors_pow, normalizedFactors_irreducible r.2.2, Multiset.card_nsmul,
      Multiset.card_singleton, Finsupp.degree_single]
    simp

theorem OMA.C62.countable_irr [Fintype K] : Countable (Irr K) := by
  have h : Countable K[X] := by
    have hg : ∀ (f : K[X]) (n : ℕ), ((List.range (f.natDegree + 1)).map f.coeff).getD n 0 = f.coeff n := by
      intro f n
      rcases Nat.lt_or_ge n (f.natDegree + 1) with hn | hn
      · simp [List.getD_eq_getElem?_getD, hn]
      · rw [List.getD_eq_default _ _ (by simpa using hn), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have : Function.Injective (fun f : K[X] => (List.range (f.natDegree + 1)).map f.coeff) := by
      intro f g hfg
      ext n
      rw [← hg f n, ← hg g n]
      exact congrArg (fun l => l.getD n 0) hfg
    exact this.countable
  exact Subtype.countable

end

open Polynomial OMA.Helpers OMA.C62 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02301.main := by
  classical
  intro K _ _ hq
  let d : Irr K → ℕ := fun p => (p : K[X]).natDegree
  have hd : ∀ p : Irr K, 1 ≤ d p := fun p => p.2.2.natDegree_pos
  have hc : Count d (Fintype.card K) := count_poly (K := K)
  have hI : Countable (Irr K) := countable_irr
  let e : ∀ k, Lay (Irr K) k ≃ OMA.S_arxiv_2007_02301.Layer K k := fun k =>
    Equiv.ofBijective (fun v => ⟨poly v.1, poly_monic v.1, by
      have h := poly_card v.1
      rw [v.2] at h
      convert h⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (poly_injective (congrArg Subtype.val h))
      · intro f
        obtain ⟨n, hn⟩ := poly_surj f.1 f.2.1
        refine ⟨⟨n, ?_⟩, Subtype.ext hn⟩
        rw [← poly_card n, hn]
        have h := f.2.2
        convert h)
  have hw : ∀ k (v : Lay (Irr K) k), OMA.S_arxiv_2007_02301.weight K (e k v).val = wv d (Fintype.card K) v.1 := by
    intro k v
    change OMA.S_arxiv_2007_02301.weight K (poly v.1) = _
    unfold OMA.S_arxiv_2007_02301.weight wv
    rw [poly_deg]
  have hsum : ∀ k, 0 < k → Summable (fun f : OMA.S_arxiv_2007_02301.Layer K k => OMA.S_arxiv_2007_02301.weight K f.val)
      ∧ ∑' f : OMA.S_arxiv_2007_02301.Layer K k, OMA.S_arxiv_2007_02301.weight K f.val = Fi (hR d (Fintype.card K)) k := by
    intro k hk
    obtain ⟨h1, h2⟩ := sum_eq hd hc hq hk
    constructor
    · rw [← (e k).summable_iff]
      exact h1.congr fun v => (hw k v).symm
    · rw [← (e k).tsum_eq, ← h2]
      exact tsum_congr fun v => hw k v
  refine ⟨fun k hk => (hsum k hk).1, fun k hk => ?_⟩
  rw [(hsum k hk).2, (hsum (k+1) (by omega)).2]
  exact (sys hd hc hq).F_strictAnti k hk
