
import OMAStatements.S_oeis_a129758

-- Reduction oeis-a129758.R1 of A129758.
-- The analytic input is split off: H1 is the Montgomery-Vaughan type bound that the total
-- defect (sum of prime(n+2) minus the chosen near-half prime) is O(N^2/log^2 N); H2 and H3
-- are the elementary comparison and lower bounds for the denominator. `main` derives the
-- limit from them.

open Filter
open scoped BigOperators Topology

namespace OMA.R_oeis_a129758_R1

open OMA.S_oeis_a129758

/-- The total defect is `O(N^2 / log^2 N)`: averaged small-gap Goldbach along the primes. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
  ((∑ n ∈ Finset.Icc 1 N, prime (n + 2) : ℕ) : ℝ) - ((∑ n ∈ Finset.Icc 3 N, a n : ℕ) : ℝ)
    ≤ (N : ℝ) ^ 2 / (Real.log ((N : ℝ) + 2)) ^ 2

/-- The chosen prime never exceeds the corresponding prime, so the ratio is at most one. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
  ((∑ n ∈ Finset.Icc 3 N, a n : ℕ) : ℝ) ≤ ((∑ n ∈ Finset.Icc 1 N, prime (n + 2) : ℕ) : ℝ)

/-- The sum of the first `N` terms of the shifted prime sequence grows at least quadratically. -/
def H3 : Prop := ∀ᶠ N : ℕ in atTop,
  (N : ℝ) ^ 2 / 2 ≤ ((∑ n ∈ Finset.Icc 1 N, prime (n + 2) : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a129758.main := by
  intro h1 h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e : ℝ := min (ε / 2) 1 with he
  have he0 : 0 < e := lt_min (by linarith) zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have hee : e ≤ ε / 2 := min_le_left _ _
  have hlog : ∀ᶠ N : ℕ in atTop, (4 / e) ≤ Real.log ((N : ℝ) + 2) := by
    have ht : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact ht.eventually (eventually_ge_atTop (4 / e))
  apply eventually_atTop.1
  filter_upwards [h1, h2, h3, hlog, eventually_ge_atTop 4] with N h1N h2N h3N hlogN hN
  have hN2 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLpos : 0 < Real.log ((N : ℝ) + 2) := by
    have h4 : (0 : ℝ) < 4 / e := by positivity
    linarith
  have hL4 : (4 : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ 4 / e := by
      rw [le_div_iff₀ he0]
      nlinarith
    linarith
  set P : ℝ := ((∑ n ∈ Finset.Icc 3 N, a n : ℕ) : ℝ) with hP
  set Q : ℝ := ((∑ n ∈ Finset.Icc 1 N, prime (n + 2) : ℕ) : ℝ) with hQ
  set L : ℝ := Real.log ((N : ℝ) + 2) with hL
  have hQpos : 0 < Q := by
    have : (0 : ℝ) < (N : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hXpos : (0 : ℝ) < (N : ℝ) ^ 2 / 2 := by positivity
  have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
  have hratio_le : P / Q ≤ 1 := by
    rw [div_le_one hQpos]
    exact h2N
  have hdist : dist (P / Q) 1 = 1 - P / Q := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith : P / Q - 1 ≤ 0)]
    ring
  rw [hdist]
  have hone : 1 - P / Q = (Q - P) / Q := by
    rw [eq_div_iff hQpos.ne']
    field_simp
  rw [hone]
  have step1 : (Q - P) / Q ≤ ((N : ℝ) ^ 2 / L ^ 2) / Q :=
    div_le_div_of_nonneg_right h1N (le_of_lt hQpos)
  have step2 : ((N : ℝ) ^ 2 / L ^ 2) / Q ≤ ((N : ℝ) ^ 2 / L ^ 2) / ((N : ℝ) ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by positivity) hXpos h3N
  have step3 : ((N : ℝ) ^ 2 / L ^ 2) / ((N : ℝ) ^ 2 / 2) = 2 / L ^ 2 := by
    field_simp
  have step4 : 2 / L ^ 2 ≤ e := by
    rw [div_le_iff₀ hL2pos]
    have hp : (0 : ℝ) < 4 / e := by positivity
    have h4 : (4 / e) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (le_of_lt hp) hlogN 2
    have hmul : e * (4 / e) ^ 2 ≤ e * L ^ 2 := by
      exact mul_le_mul_of_nonneg_left h4 (le_of_lt he0)
    have h16 : 16 ≤ e * (4 / e) ^ 2 := by
      field_simp
      nlinarith
    nlinarith
  have hfin : (Q - P) / Q ≤ e := le_trans (le_trans step1 step2) (le_trans (le_of_eq step3) step4)
  linarith

end OMA.R_oeis_a129758_R1
