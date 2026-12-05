import OMAStatements.S_erdos_528

-- Reduction erdos-528.R1 of Erdős Problem 528
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 528: the connective constant from existence of the limit and two walk counts

The statement is a conjunction of four recorded facts about `C k = lim f(n, k)^(1/n)`, where
`f n k` counts the self-avoiding walks of `n` steps in `ℤ^k` and `C k` is a `limUnder`.

* `H1` says only that the limit exists for every `k ≥ 1` (some real `L` is the limit); the
  statement file attributes this to Hammersley and Morton.
* `H2` is the pair of finite counting bounds behind the "trivial" inequalities, with no limit in
  it: `k ^ n ≤ f n k` (walks using only the `k` positive unit steps) and
  `f (n + 1) k ≤ 2 k (2 k - 1) ^ n` (a self-avoiding walk never steps straight back).
* `H3` is the third conjunct, word for word: `C k = 2 k - 1 - 1 / (2 k) + O(1 / k ^ 2)`.
* `H4` is the fourth conjunct, word for word: `2.62 ≤ C 2 ≤ 2.696`.

The reduction proves the first two conjuncts. From `H1` the `limUnder` is the true limit, which
is the first conjunct. For the second, `k = (k ^ n)^(1/n) ≤ f(n, k)^(1/n)` for `n ≥ 1` gives
`k ≤ C k`, and `f(n, k)^(1/n) ≤ (2 k)^(1/n) (2 k - 1)` with `(2 k)^(1/n) → 1` gives
`C k ≤ 2 k - 1`.
-/

namespace OMA.R_erdos_528_R1

open OMA.S_erdos_528 Filter Asymptotics
open scoped Topology

/-- For every `k ≥ 1` the sequence `f(n, k)^(1/n)` converges. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ L : ℝ, Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)

/-- The two elementary counts: at least `k ^ n` self-avoiding walks of `n` steps, and at most
`2 k (2 k - 1) ^ n` of `n + 1` steps. -/
def H2 : Prop :=
  ∀ k n : ℕ, 1 ≤ k →
    (k : ℝ) ^ n ≤ (f n k : ℝ) ∧ (f (n + 1) k : ℝ) ≤ 2 * k * (2 * (k : ℝ) - 1) ^ n

/-- The asymptotic `C k = 2 k - 1 - 1 / (2 k) + O(1 / k ^ 2)` (third conjunct of the target). -/
def H3 : Prop :=
  (fun k : ℕ => C k - (2 * k - 1 - 1 / (2 * k))) =O[atTop] (fun k : ℕ => 1 / (k : ℝ) ^ 2)

/-- The numerical bounds for the square lattice (fourth conjunct of the target). -/
def H4 : Prop :=
  2.62 ≤ C 2 ∧ C 2 ≤ 2.696

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_528.main := by
  intro h1 h2 h3 h4
  have hC : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k)) := by
    intro k hk
    obtain ⟨L, hL⟩ := h1 k hk
    have hCL : C k = L := hL.limUnder_eq
    rw [hCL]
    exact hL
  refine ⟨hC, ?_, h3, h4⟩
  intro k hk
  have hlim := hC k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  constructor
  · refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hlow := (h2 k n hk).1
    calc (k : ℝ) = ((k : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hk0 hn0]
      _ ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hk0 n) hlow (by positivity)
  · have hbase : (0 : ℝ) < 2 * k := by linarith
    have hb1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    have hb0 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hp : Tendsto (fun n : ℕ => (2 * (k : ℝ)) ^ (1 / (n : ℝ))) atTop
        (𝓝 ((2 * (k : ℝ)) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hbase.ne').tendsto.comp h0
    rw [Real.rpow_zero] at hp
    have hup : Tendsto (fun n : ℕ => (2 * (k : ℝ)) ^ (1 / (n : ℝ)) * (2 * (k : ℝ) - 1)) atTop
        (𝓝 (1 * (2 * (k : ℝ) - 1))) := hp.mul_const _
    rw [one_mul] at hup
    refine le_of_tendsto_of_tendsto hlim hup ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hupb := (h2 k (n - 1) hk).2
    rw [Nat.sub_add_cancel hn] at hupb
    have hpow : (2 * (k : ℝ) - 1) ^ (n - 1) ≤ (2 * (k : ℝ) - 1) ^ n :=
      pow_le_pow_right₀ hb1 (Nat.sub_le n 1)
    have hle : (f n k : ℝ) ≤ 2 * k * (2 * (k : ℝ) - 1) ^ n :=
      hupb.trans (mul_le_mul_of_nonneg_left hpow hbase.le)
    calc (f n k : ℝ) ^ (1 / (n : ℝ))
        ≤ (2 * k * (2 * (k : ℝ) - 1) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ = (2 * (k : ℝ)) ^ (1 / (n : ℝ)) * (2 * (k : ℝ) - 1) := by
          rw [Real.mul_rpow hbase.le (pow_nonneg hb0 _), one_div,
            Real.pow_rpow_inv_natCast hb0 hn0]

end OMA.R_erdos_528_R1
