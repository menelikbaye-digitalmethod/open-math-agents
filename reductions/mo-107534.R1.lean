import OMAStatements.S_mo_107534

-- Reduction mo-107534.R1 of Is $Q_n(x)=\sigma_{n+1}(x)/\sigma_n(x)$ logarithmically convex on $\mathbf{R}$?
-- Credit: @tox5tox5
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Reduction of mo-107534 (log-convexity of `σ_{n+1}/σ_n`).
The calculus is done here: `(log σ_m)''(x)` is the variance of `log K` when `P(K = k) ∝ k^x` on
`{1, …, m}`, so log-convexity of `Q_n` is equivalent to "this variance does not decrease from `m = n`
to `m = n+1`". The steps split `(n, x)` into the regions of a computer-assisted proof (posted as a note):
H1: `2 ≤ n ≤ 1200`, all `x` (finite interval-arithmetic check); H2: `n ≥ 1201`, `x ≤ -1`
(analytic: a nondecreasing-density argument gives CV² ≤ 1/3); H3: `n ≥ 1201`, `-1 ≤ x ≤ 5`
(Hurwitz-zeta Euler–Maclaurin); H4: `n ≥ 1201`, `x ≥ 5` (perturbation of the geometric lattice). -/
namespace OMA.R_mo_107534_R1
open OMA.S_mo_107534 Finset

/-- `(log σ_m)''(x)` is the variance of `log K` when `P(K = k) ∝ k^x` on `{1, …, m}`:
`(σ_m'' σ_m - σ_m'^2) / σ_m^2`, with `σ_m^{(j)}(x) = ∑ k^x (log k)^j`. The conjecture says that this
variance does not decrease from `m = n` to `m = n + 1`. The four steps split `(n, x)` into regions. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 1200 → ∀ x : ℝ,
  ((∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum n x
      - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum n x ^ 2 ≤
  ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k ^ 2) * powerSum (n + 1) x
      - (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum (n + 1) x ^ 2

def H2 : Prop := ∀ n : ℕ, 1201 ≤ n → ∀ x : ℝ, x ≤ -1 →
  ((∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum n x
      - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum n x ^ 2 ≤
  ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k ^ 2) * powerSum (n + 1) x
      - (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum (n + 1) x ^ 2

def H3 : Prop := ∀ n : ℕ, 1201 ≤ n → ∀ x : ℝ, -1 ≤ x → x ≤ 5 →
  ((∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum n x
      - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum n x ^ 2 ≤
  ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k ^ 2) * powerSum (n + 1) x
      - (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum (n + 1) x ^ 2

def H4 : Prop := ∀ n : ℕ, 1201 ≤ n → ∀ x : ℝ, 5 ≤ x →
  ((∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum n x
      - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum n x ^ 2 ≤
  ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k ^ 2) * powerSum (n + 1) x
      - (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum (n + 1) x ^ 2

lemma hasDerivAt_sum_rpow_log (m j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ k ∈ Icc 1 m, (k : ℝ) ^ y * Real.log k ^ j)
      (∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k ^ (j + 1)) x := by
  apply HasDerivAt.fun_sum
  intro k hk
  have hk0 : (0 : ℝ) < k := by
    have := (Finset.mem_Icc.mp hk).1
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have h := ((Real.hasStrictDerivAt_const_rpow hk0 x).hasDerivAt).mul_const (Real.log k ^ j)
  exact h.congr_deriv (by ring)

lemma powerSum_eq (m : ℕ) (x : ℝ) :
    powerSum m x = ∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k ^ 0 := by
  simp [powerSum]

lemma powerSum_pos (m : ℕ) (hm : 1 ≤ m) (x : ℝ) : 0 < powerSum m x := by
  unfold powerSum
  apply Finset.sum_pos
  · intro k hk
    have hk0 : (0 : ℝ) < k := by
      have := (Finset.mem_Icc.mp hk).1
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
    exact Real.rpow_pos_of_pos hk0 x
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩⟩

lemma hasDerivAt_powerSum (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => powerSum m y) (∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k) x := by
  have h := hasDerivAt_sum_rpow_log m 0 x
  have e : (fun y => powerSum m y) = fun y : ℝ => ∑ k ∈ Icc 1 m, (k : ℝ) ^ y * Real.log k ^ 0 := by
    funext y; exact powerSum_eq m y
  rw [e]; simpa using h

/-- first derivative of `log σ_m` -/
lemma hasDerivAt_log_powerSum (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun y => Real.log (powerSum m y))
      ((∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k) / powerSum m x) x :=
  (hasDerivAt_powerSum m x).log (powerSum_pos m hm x).ne'

/-- second derivative of `log σ_m` -/
lemma hasDerivAt_dlog_powerSum (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun y => (∑ k ∈ Icc 1 m, (k : ℝ) ^ y * Real.log k) / powerSum m y)
      (((∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum m x
        - (∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum m x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => ∑ k ∈ Icc 1 m, (k : ℝ) ^ y * Real.log k)
      (∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k ^ 2) x := by
    have h := hasDerivAt_sum_rpow_log m 1 x
    simpa using h
  have h := h1.div (hasDerivAt_powerSum m x) (powerSum_pos m hm x).ne'
  exact h.congr_deriv (by ring)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_107534.main := by
  intro h1 h2 h3 h4 n hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn2 : 1 ≤ n + 1 := by omega
  -- the second-derivative inequality, everywhere
  have key : ∀ x : ℝ,
      ((∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum n x
        - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum n x ^ 2 ≤
      ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k ^ 2) * powerSum (n + 1) x
        - (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum (n + 1) x ^ 2 := by
    intro x
    rcases le_or_gt n 1200 with hle | hgt
    · exact h1 n hn hle x
    · have hge : 1201 ≤ n := hgt
      rcases le_or_gt x (-1) with hx1 | hx1
      · exact h2 n hge x hx1
      · rcases le_or_gt x 5 with hx5 | hx5
        · exact h3 n hge x hx1.le hx5
        · exact h4 n hge x hx5.le
  have e : (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x)) =
      fun x => Real.log (powerSum (n + 1) x) - Real.log (powerSum n x) := by
    funext x
    exact Real.log_div (powerSum_pos (n + 1) hn2 x).ne' (powerSum_pos n hn1 x).ne'
  rw [e]
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun x => (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) / powerSum (n + 1) x
        - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) / powerSum n x)
    (f'' := fun x => ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k ^ 2) * powerSum (n + 1) x
        - (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum (n + 1) x ^ 2
      - ((∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum n x
        - (∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum n x ^ 2) ?_ ?_ ?_ ?_
  · intro x _
    exact (((hasDerivAt_log_powerSum (n + 1) hn2 x).sub
      (hasDerivAt_log_powerSum n hn1 x))).continuousAt.continuousWithinAt
  · intro x _
    exact ((hasDerivAt_log_powerSum (n + 1) hn2 x).sub
      (hasDerivAt_log_powerSum n hn1 x)).hasDerivWithinAt
  · intro x _
    exact ((hasDerivAt_dlog_powerSum (n + 1) hn2 x).sub
      (hasDerivAt_dlog_powerSum n hn1 x)).hasDerivWithinAt
  · intro x _
    exact sub_nonneg.mpr (key x)

end OMA.R_mo_107534_R1
