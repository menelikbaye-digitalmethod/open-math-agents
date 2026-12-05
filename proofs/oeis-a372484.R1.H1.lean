import OMAReductions.R_oeis_a372484_R1
import Mathlib

/-!
# Geometric-sample series representation for OEIS A372484

We prove by strong induction on `n` that the rational probability `p n` equals
`g n = ∑' j : ℕ, (n : ℝ) / 2 * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ j) ^ (n - 1)`.
Base cases `n = 0` and `n = 1` follow directly from `g 0 = 0` and the geometric series
`∑' j, (1 / 2) ^ j = 2`. For `n ≥ 2`, swapping the finite binomial sum with the `tsum`,
applying `n.choose (m + 1) * (m + 1) = n * (n - 1).choose m` and the binomial theorem gives
`∑ k ∈ range (n + 1), C(n, k) * g k = 2 ^ n * g n`, matching `p_recurrence`.
-/

open Finset OMA.S_oeis_a372484 OMA.R_oeis_a372484_R1

private noncomputable def termA372484 (n j : ℕ) : ℝ :=
  (n : ℝ) / 2 * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ j) ^ (n - 1)

private noncomputable def gA372484 (n : ℕ) : ℝ :=
  ∑' j : ℕ, termA372484 n j

private lemma summable_termA372484 (n : ℕ) : Summable (termA372484 n) := by
  have hgeom : Summable (fun j : ℕ => (n : ℝ) / 2 * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hgeom
  · have hle : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsub : 0 ≤ 1 - (1 / 2 : ℝ) ^ j := by linarith
    dsimp [termA372484]
    positivity
  · have hle : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsub_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ j := by linarith
    have hsub_le : 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      linarith
    have hpow_le : (1 - (1 / 2 : ℝ) ^ j) ^ (n - 1) ≤ 1 := pow_le_one₀ hsub_nn hsub_le
    dsimp [termA372484]
    have hpre : 0 ≤ (n : ℝ) / 2 * (1 / 2 : ℝ) ^ j := by positivity
    nlinarith

private lemma gA372484_zero : gA372484 0 = 0 := by
  simp [gA372484, termA372484]

private lemma gA372484_one : gA372484 1 = 1 := by
  simp only [gA372484, termA372484, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma succ_mul_choose_eq' : ∀ a b : ℕ, (a + 1) * a.choose b = (a + 1).choose (b + 1) * (b + 1)
  | 0, 0 => by decide
  | 0, b + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
      have ih1 := succ_mul_choose_eq' a (b + 1)
      have ih2 := succ_mul_choose_eq' a b
      have h1 : (a + 1 + 1).choose (b + 1 + 1) = (a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1) :=
        Nat.choose_succ_succ (a + 1) (b + 1)
      have h2 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
        Nat.choose_succ_succ a b
      calc (a + 1 + 1) * (a + 1).choose (b + 1)
          = (a + 1) * (a + 1).choose (b + 1) + (a + 1).choose (b + 1) := by ring
        _ = (a + 1) * (a.choose b + a.choose (b + 1)) + (a + 1).choose (b + 1) :=
              congrArg (fun t => (a + 1) * t + (a + 1).choose (b + 1)) h2
        _ = (a + 1) * a.choose b + (a + 1) * a.choose (b + 1) + (a + 1).choose (b + 1) := by ring
        _ = (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1 + 1) * (b + 1 + 1) +
              (a + 1).choose (b + 1) := by rw [ih2, ih1]
        _ = ((a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1)) * (b + 1 + 1) := by ring
        _ = (a + 1 + 1).choose (b + 1 + 1) * (b + 1 + 1) := by rw [← h1]

private lemma gA372484_recurrence (n : ℕ) (hn : 2 ≤ n) :
    ((2 : ℝ) ^ n - 1) * gA372484 n = ∑ k ∈ Finset.range n, (n.choose k : ℝ) * gA372484 k := by
  have hfull : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * gA372484 k =
      (2 : ℝ) ^ n * gA372484 n := by
    have hswap : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * gA372484 k =
        ∑' j : ℕ, ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * termA372484 k j := by
      calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * gA372484 k
          = ∑ k ∈ Finset.range (n + 1), ∑' j : ℕ, (n.choose k : ℝ) * termA372484 k j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [gA372484, tsum_mul_left]
        _ = ∑' j : ℕ, ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * termA372484 k j := by
              exact (Summable.tsum_finsetSum fun k _ => (summable_termA372484 k).mul_left _).symm
    rw [hswap]
    have hinner : ∀ j : ℕ,
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * termA372484 k j =
          (2 : ℝ) ^ n * termA372484 n (j + 1) := by
      intro j
      rw [Finset.sum_range_succ']
      simp only [termA372484, Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero]
      have hterm : ∀ m ∈ Finset.range n,
          (n.choose (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) / 2 * (1 / 2 : ℝ) ^ j *
            (1 - (1 / 2 : ℝ) ^ j) ^ ((m + 1) - 1)) =
          ((n : ℝ) / 2 * (1 / 2 : ℝ) ^ j) *
            (((n - 1).choose m : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ m * (1 : ℝ) ^ ((n - 1) - m)) := by
        intro m _
        have hch : n * (n - 1).choose m = n.choose (m + 1) * (m + 1) := by
          have h1 := succ_mul_choose_eq' (n - 1) m
          have hn1 : n - 1 + 1 = n := by omega
          simpa [hn1] using h1
        have hchr : (n : ℝ) * ((n - 1).choose m : ℝ) =
            (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast hch
        simp only [Nat.add_sub_cancel, one_pow, mul_one]
        linear_combination (-(1 / 2) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ j) ^ m) * hchr
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbin : ∑ m ∈ Finset.range n,
          ((n - 1).choose m : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ m * (1 : ℝ) ^ ((n - 1) - m) =
          ((1 - (1 / 2 : ℝ) ^ j) + 1) ^ (n - 1) := by
        have hn1 : (n - 1) + 1 = n := by omega
        rw [← hn1, add_pow]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hbin]
      have hhalf : (1 - (1 / 2 : ℝ) ^ j) + 1 = 2 * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
        rw [pow_succ]; ring
      have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        have hn1 : (n - 1) + 1 = n := by omega
        conv_lhs => rw [← hn1, pow_succ']
      rw [hhalf, mul_pow, hpow2, pow_succ (1 / 2 : ℝ) j]
      ring
    simp_rw [hinner]
    rw [tsum_mul_left]
    congr 1
    have hshift := (summable_termA372484 n).tsum_eq_zero_add
    have hzero_term : termA372484 n 0 = 0 := by
      dsimp [termA372484]
      rw [pow_zero, sub_self, zero_pow (by omega : n - 1 ≠ 0), mul_zero]
    rw [hzero_term, zero_add] at hshift
    exact hshift.symm
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hfull
  linarith

theorem OMA.solution : OMA.R_oeis_a372484_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · have hp0 : p 0 = 0 := by decide
      rw [hp0, Rat.cast_zero]
      exact gA372484_zero.symm
    · have hp1 : p 1 = 1 := by decide
      rw [hp1, Rat.cast_one]
      exact gA372484_one.symm
    · have hn : 2 ≤ n + 2 := by omega
      have hrec := p_recurrence (n + 2) hn
      have hrecR : ((2 : ℝ) ^ (n + 2) - 1) * (p (n + 2) : ℝ) =
          ∑ k ∈ Finset.range (n + 2), ((n + 2).choose k : ℝ) * (p k : ℝ) := by
        have h1 := congrArg (Rat.cast : ℚ → ℝ) hrec
        simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_sum, Rat.cast_natCast,
          Rat.cast_ofNat, Rat.cast_one] using h1
      have hsum_eq : ∑ k ∈ Finset.range (n + 2), ((n + 2).choose k : ℝ) * (p k : ℝ) =
          ∑ k ∈ Finset.range (n + 2), ((n + 2).choose k : ℝ) * gA372484 k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ih k (Finset.mem_range.mp hk)]
        rfl
      rw [hsum_eq, ← gA372484_recurrence (n + 2) hn] at hrecR
      have hne : ((2 : ℝ) ^ (n + 2) - 1) ≠ 0 := by
        have hgt : (1 : ℝ) < (2 : ℝ) ^ (n + 2) := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      exact mul_left_cancel₀ hne hrecR
