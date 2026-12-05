import OMAStatements.S_oeis_a107055
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Exp

-- OEIS A107055. The section proofs derive the inverse-triangle asymptotic.

open Filter Finset Topology

namespace InversePowerTriangle

/-- The diagonal part of forward substitution, with one at row zero. -/
noncomputable def diagonal (x : ℝ) (k : ℕ) : ℝ := (x / (k : ℝ)) ^ k

/-- The inverse of the power triangle applied to the column `(x^k)_k`. -/
noncomputable def row (x : ℝ) (k : ℕ) : ℝ :=
  diagonal x k - ∑ j : Fin k, ((k : ℝ)⁻¹) ^ (k - j.val) * row x j.val
termination_by k
decreasing_by exact j.isLt

theorem row_step (x : ℝ) (k : ℕ) :
    row x k = diagonal x k - ∑ j ∈ range k, ((k : ℝ)⁻¹) ^ (k - j) * row x j := by
  rw [row]
  exact congrArg (diagonal x k - ·)
    (Fin.sum_univ_eq_sum_range (fun j => ((k : ℝ)⁻¹) ^ (k - j) * row x j) k)

theorem row_zero (x : ℝ) : row x 0 = 1 := by rw [row_step]; simp [diagonal]

/-- The inverse-row definition recovers the exact forward equations of A079901. -/
theorem row_forward (x : ℝ) (k : ℕ) :
    (∑ j ∈ range (k + 1), (k : ℝ) ^ j * row x j) = x ^ k := by
  cases k with
  | zero => simp [row_zero]
  | succ n =>
    let k := n + 1
    have hk : (k : ℝ) ≠ 0 := by dsimp [k]; positivity
    change (∑ j ∈ range (k + 1), (k : ℝ) ^ j * row x j) = x ^ k
    have hdiag : (k : ℝ) ^ k * diagonal x k = x ^ k := by
      rw [diagonal, div_pow, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hk)]
    have hsum : (k : ℝ) ^ k * (∑ j ∈ range k, ((k : ℝ)⁻¹) ^ (k - j) * row x j) =
        ∑ j ∈ range k, (k : ℝ) ^ j * row x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hsplit : (k : ℝ) ^ k = (k : ℝ) ^ j * (k : ℝ) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hj).le]
      calc
        _ = ((k : ℝ) ^ j * (k : ℝ) ^ (k - j)) *
            (((k : ℝ)⁻¹) ^ (k - j) * row x j) := by
          conv_lhs => lhs; rw [hsplit]
        _ = _ := by rw [inv_pow, mul_assoc, ← mul_assoc ((k : ℝ) ^ (k - j)),
            mul_inv_cancel₀ (pow_ne_zero _ hk), one_mul]
    rw [sum_range_succ, row_step x k, mul_sub, hdiag, hsum]
    ring

/-- Conversely, the forward equations uniquely determine the rows. -/
theorem row_unique (x : ℝ) (g : ℕ → ℝ)
    (h : ∀ k, (∑ j ∈ range (k + 1), (k : ℝ) ^ j * g j) = x ^ k) :
    g = row x := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have heq := (h k).trans (row_forward x k).symm
    rw [sum_range_succ, sum_range_succ] at heq
    have hterms : (∑ j ∈ range k, (k : ℝ) ^ j * g j) =
        ∑ j ∈ range k, (k : ℝ) ^ j * row x j := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj)]
    rw [hterms] at heq
    have hk : (k : ℝ) ^ k ≠ 0 := by
      cases k
      · simp
      · positivity
    exact mul_left_cancel₀ hk (add_left_cancel heq)

private theorem tail_row_error_le (x : ℝ) {K k : ℕ} (hK : 0 < K) (hk : K ≤ k) :
    |row x k - diagonal x k| ≤ ∑ j ∈ range k, ((K : ℝ)⁻¹) ^ (k - j) * |row x j| := by
  have h : row x k - diagonal x k =
      -(∑ j ∈ range k, ((k : ℝ)⁻¹) ^ (k - j) * row x j) := by
    rw [row_step]
    ring
  rw [h, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ)⁻¹) ^ (k - j))]
  gcongr

private theorem geometric_gaps_le {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (j L : ℕ) :
    (∑ k ∈ range L, if j < k then q ^ (k - j) else 0) ≤ q / (1 - q) := by
  let s := (range L).filter (fun k => j < k)
  have hmap : Set.InjOn (fun k : ℕ => k - (j + 1)) (s : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp (show a ∈ s from ha)).2
    have hb' := (mem_filter.mp (show b ∈ s from hb)).2
    change a - (j + 1) = b - (j + 1) at hab
    omega
  rw [← sum_filter]
  change (∑ k ∈ s, q ^ (k - j)) ≤ _
  have hg := (hasSum_geometric_of_lt_one h₀ h₁).mul_right q
  have hs : HasSum (fun n : ℕ => q ^ (n + 1)) (q / (1 - q)) := by
    simpa only [pow_succ, div_eq_mul_inv, mul_comm] using hg
  calc
    _ = ∑ t ∈ s.image (fun k => k - (j + 1)), q ^ (t + 1) := by
      rw [sum_image (fun a ha b hb h => hmap ha hb h)]
      apply sum_congr rfl
      intro a ha
      have ha' := (mem_filter.mp (show a ∈ s from ha)).2
      rw [show a - j = (a - (j + 1)) + 1 by omega]
    _ ≤ _ := hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun _ _ => by positivity)

/-- All rows past a cutoff contribute at most one geometric factor times the
total absolute mass of the finite prefix. -/
theorem tail_error_bound (x : ℝ) {K : ℕ} (hK : 2 ≤ K) (L : ℕ) :
    (∑ k ∈ range L, if K ≤ k then |row x k - diagonal x k| else 0) ≤
      (1 / ((K : ℝ) - 1)) * ∑ j ∈ range L, |row x j| := by
  let q : ℝ := (K : ℝ)⁻¹
  have hKreal : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ hKreal
  have hq : q / (1 - q) = 1 / ((K : ℝ) - 1) := by
    have hk : (K : ℝ) ≠ 0 := by positivity
    have hk1 : (K : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    have hq1 : 1 - q ≠ 0 := ne_of_gt (by linarith)
    dsimp [q] at *
    field_simp
  calc
    _ ≤ ∑ k ∈ range L, ∑ j ∈ range L,
        if j < k then q ^ (k - j) * |row x j| else 0 := by
      apply sum_le_sum
      intro k hk
      by_cases hk' : K ≤ k
      · rw [if_pos hk', ← sum_filter]
        have he : (range L).filter (fun j => j < k) = range k := by
          ext j
          simp only [mem_filter, mem_range]
          have := mem_range.mp hk
          omega
        rw [he]
        exact tail_row_error_le x (by omega) hk'
      · rw [if_neg hk']
        exact sum_nonneg (fun j _ => by split_ifs <;> positivity)
    _ = ∑ j ∈ range L, (∑ k ∈ range L, if j < k then q ^ (k - j) else 0) * |row x j| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hq ▸ geometric_gaps_le hq₀ hq₁ j L) (abs_nonneg _)


/-- The two infinite sums before flooring. -/
noncomputable def fullValue (x : ℝ) : ℝ := ∑' k : ℕ, row x k

noncomputable def diagonalValue (x : ℝ) : ℝ := ∑' k : ℕ, diagonal x k

noncomputable def headError (x : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, |row x k - diagonal x k|

theorem diagonal_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ diagonal x k := by
  unfold diagonal
  positivity

theorem diagonal_summable {x : ℝ} (hx : 0 ≤ x) : Summable (diagonal x) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  apply hg.of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * x)
  filter_upwards [eventually_ge_atTop N] with k hk
  have h : 2 * x < (k : ℝ) := hN.trans_le (by exact_mod_cast hk)
  rw [Real.norm_eq_abs, abs_of_nonneg (diagonal_nonneg hx k), diagonal]
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

private theorem prefix_error_le (x : ℝ) {K : ℕ} (hK : 2 ≤ K) (L : ℕ) :
    (∑ k ∈ range L, |row x k - diagonal x k|) ≤
      headError x K + (1 / ((K : ℝ) - 1)) * ∑ k ∈ range L, |row x k| := by
  have hhead : (∑ k ∈ range L, if k < K then |row x k - diagonal x k| else 0) ≤ headError x K := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simpa only [mem_range] using (mem_filter.mp hk).2
    · intros
      exact abs_nonneg _
  calc
    _ = (∑ k ∈ range L, if k < K then |row x k - diagonal x k| else 0) +
        (∑ k ∈ range L, if K ≤ k then |row x k - diagonal x k| else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      by_cases hk : k < K
      · simp [hk, Nat.not_le_of_gt hk]
      · simp [hk, Nat.le_of_not_gt hk]
    _ ≤ _ := add_le_add hhead (tail_error_bound x hK L)

private theorem prefix_abs_le {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 3 ≤ K) (L : ℕ) :
    (∑ k ∈ range L, |row x k|) ≤
      (diagonalValue x + headError x K) / (1 - 1 / ((K : ℝ) - 1)) := by
  have hk : (2 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hd : 1 / ((K : ℝ) - 1) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
  have htri : (∑ k ∈ range L, |row x k|) ≤
      (∑ k ∈ range L, diagonal x k) + ∑ k ∈ range L, |row x k - diagonal x k| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k _
    calc
      _ = |diagonal x k + (row x k - diagonal x k)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_of_nonneg (diagonal_nonneg hx k)] using
          abs_add_le (diagonal x k) (row x k - diagonal x k)
  have hD : (∑ k ∈ range L, diagonal x k) ≤ diagonalValue x :=
    (diagonal_summable hx).sum_le_tsum _ (fun k _ => diagonal_nonneg hx k)
  linarith [prefix_error_le x (show 2 ≤ K by omega) L]

theorem row_abs_summable {x : ℝ} (hx : 0 ≤ x) : Summable (fun k => |row x k|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) (prefix_abs_le hx (K := 3) (by decide))

theorem row_summable {x : ℝ} (hx : 0 ≤ x) : Summable (row x) :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using row_abs_summable hx)

theorem diagonalValue_ge (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : diagonal x k ≤ diagonalValue x := by
  have h := (diagonal_summable hx).sum_le_tsum ({k} : Finset ℕ) (fun j _ => diagonal_nonneg hx j)
  simpa only [sum_singleton, diagonalValue] using h

theorem diagonalValue_pos {x : ℝ} (hx : 0 ≤ x) : 0 < diagonalValue x :=
  (show 0 < diagonal x 0 by simp [diagonal]).trans_le (diagonalValue_ge x hx 0)

theorem full_error_bound {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 3 ≤ K) :
    |fullValue x - diagonalValue x| ≤
      (headError x K + (1 / ((K : ℝ) - 1)) * diagonalValue x) /
        (1 - 1 / ((K : ℝ) - 1)) := by
  let δ := 1 / ((K : ℝ) - 1)
  have hk : (2 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hd : 0 ≤ δ := div_nonneg zero_le_one (by linarith)
  have hd' : δ < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hY : (∑' k : ℕ, |row x k|) ≤ (diagonalValue x + headError x K) / (1 - δ) :=
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (prefix_abs_le hx hK)
  have he (L : ℕ) : (∑ k ∈ range L, |row x k - diagonal x k|) ≤
      headError x K + δ * (∑' k : ℕ, |row x k|) := by
    refine (prefix_error_le x (show 2 ≤ K by omega) L).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ((row_abs_summable hx).sum_le_tsum _ (fun _ _ => abs_nonneg _)) hd
  have hAbs : Summable (fun k => |row x k - diagonal x k|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) he
  have htotal : |fullValue x - diagonalValue x| ≤ ∑' k : ℕ, |row x k - diagonal x k| := by
    rw [fullValue, diagonalValue, ← (row_summable hx).tsum_sub (diagonal_summable hx)]
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun k => row x k - diagonal x k)
        (by simpa only [Real.norm_eq_abs] using hAbs)
  calc
    _ ≤ headError x K + δ * (∑' k : ℕ, |row x k|) :=
      htotal.trans (hAbs.tsum_le_of_sum_range_le he)
    _ ≤ headError x K + δ * ((diagonalValue x + headError x K) / (1 - δ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hY hd)
    _ = _ := by
      change _ = (headError x K + δ * diagonalValue x) / (1 - δ)
      field_simp [ne_of_gt (sub_pos.mpr hd')]
      ring


end InversePowerTriangle

open Filter Finset Topology

namespace InversePowerTriangle

private theorem diagonal_le_power {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    diagonal x k ≤ x ^ k := by
  cases k with
  | zero => simp [diagonal]
  | succ k =>
    have hx0 : 0 ≤ x := by linarith
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_self (by linarith)
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k) : 1 ≤ k + 1)

private theorem row_growth (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |row x k| ≤ C * x ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    by_cases hk : k = 0
    · subst k
      exact ⟨1, by norm_num, fun _ _ => by simp [row_zero]⟩
    · have hlocal : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          (j < k → ∀ x : ℝ, 1 ≤ x → |row x j| ≤ C * x ^ j) := by
        intro j
        by_cases hj : j < k
        · obtain ⟨C, hC, hC'⟩ := ih j hj
          exact ⟨C, hC, fun _ => hC'⟩
        · exact ⟨0, le_rfl, fun h => (hj h).elim⟩
      choose B hB using hlocal
      have hsum : 0 ≤ ∑ j ∈ range k, B j := sum_nonneg (fun j _ => (hB j).1)
      refine ⟨1 + ∑ j ∈ range k, B j, by linarith, ?_⟩
      intro x hx
      have hx0 : 0 ≤ x := by linarith
      have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hcoeff (j : ℕ) : 0 ≤ ((k : ℝ)⁻¹) ^ (k - j) ∧ ((k : ℝ)⁻¹) ^ (k - j) ≤ 1 :=
        ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk1)⟩
      rw [row_step, add_mul, one_mul, sum_mul]
      calc
        _ ≤ |diagonal x k| + |∑ j ∈ range k, ((k : ℝ)⁻¹) ^ (k - j) * row x j| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (diagonal x k) (-(∑ j ∈ range k, ((k : ℝ)⁻¹) ^ (k - j) * row x j))
        _ ≤ x ^ k + ∑ j ∈ range k, B j * x ^ k := by
          rw [abs_of_nonneg (diagonal_nonneg hx0 k)]
          apply add_le_add (diagonal_le_power hx k)
          apply (abs_sum_le_sum_abs _ _).trans
          apply sum_le_sum
          intro j hj
          have hjk := mem_range.mp hj
          rw [abs_mul, abs_of_nonneg (hcoeff j).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hcoeff j).2).trans
            (((hB j).2 hjk x hx).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hjk.le) (hB j).1))

private theorem headError_growth (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → headError x K ≤ C * x ^ (K - 1) := by
  classical
  choose B hB using row_growth
  refine ⟨∑ j ∈ range K, (B j + 1), sum_nonneg (fun j _ => by linarith [(hB j).1]), ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  rw [headError, sum_mul]
  apply sum_le_sum
  intro j hj
  have hpow : x ^ j ≤ x ^ (K - 1) :=
    pow_le_pow_right₀ hx (by have := mem_range.mp hj; omega)
  calc
    _ ≤ |row x j| + |diagonal x j| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (row x j) (-diagonal x j)
    _ ≤ (B j + 1) * x ^ j := by
      rw [abs_of_nonneg (diagonal_nonneg hx0 j), add_mul, one_mul]
      exact add_le_add ((hB j).2 x hx) (diagonal_le_power hx j)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith [(hB j).1])

theorem headError_relative_tendsto (K : ℕ) (hK : 0 < K) :
    Tendsto (fun x : ℝ => headError x K / diagonalValue x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := headError_growth K
  have hg : Tendsto (fun x : ℝ => C * (K : ℝ) ^ K / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_comm (C * (K : ℝ) ^ K), zero_mul] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).mul_const (C * (K : ℝ) ^ K)
  apply squeeze_zero' _ _ hg
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (diagonalValue_pos hx).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK
    apply (div_le_iff₀ (diagonalValue_pos hx0.le)).mpr
    calc
      _ ≤ C * x ^ (K - 1) := hbound x hx
      _ = C * (K : ℝ) ^ K / x * diagonal x K := by
        unfold diagonal
        rw [div_pow]
        field_simp
        rw [show x ^ K = x ^ (K - 1) * x by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (diagonalValue_ge x hx0.le K) (by positivity)

theorem relative_error_bound {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 3 ≤ K) :
    |fullValue x / diagonalValue x - 1| ≤
      (headError x K / diagonalValue x + 1 / ((K : ℝ) - 1)) /
        (1 - 1 / ((K : ℝ) - 1)) := by
  have hs : diagonalValue x ≠ 0 := (diagonalValue_pos hx).ne'
  have he : fullValue x / diagonalValue x - 1 = (fullValue x - diagonalValue x) / diagonalValue x := by
    rw [sub_div, div_self hs]
  rw [he, abs_div, abs_of_pos (diagonalValue_pos hx)]
  refine (div_le_div_of_nonneg_right (full_error_bound hx hK) (diagonalValue_pos hx).le).trans_eq ?_
  have h : 1 - 1 / ((K : ℝ) - 1) ≠ 0 := by
    have hk : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hh : 1 / ((K : ℝ) - 1) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact ne_of_gt (sub_pos.mpr hh)
  field_simp

/-- The full inverse triangle and its diagonal model have the same leading size. -/
theorem full_div_diagonal_tendsto :
    Tendsto (fun x : ℝ => fullValue x / diagonalValue x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  let K := m + 3
  let δ := 1 / ((K : ℝ) - 1)
  have hK : 3 ≤ K := by dsimp [K]; omega
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKε : 4 / ε < (K : ℝ) - 1 := by dsimp [K]; push_cast; linarith
  have hd : δ ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hdε : δ < ε / 4 := by
    apply (div_lt_iff₀ (by linarith)).mpr
    have := (div_lt_iff₀ hε).mp hKε
    linarith
  have hsm : ∀ᶠ x in atTop, headError x K / diagonalValue x < ε / 4 :=
    (headError_relative_tendsto K (by omega)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hsm] with x hx hsmall
  rw [Real.dist_eq]
  refine (relative_error_bound hx hK).trans_lt ?_
  change (headError x K / diagonalValue x + δ) / (1 - δ) < ε
  apply (div_lt_iff₀ (by linarith)).mpr
  have hr : ε * δ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left hd hε.le
  linarith


end InversePowerTriangle

open Finset

namespace InversePowerTriangle

noncomputable def poissonWeight (rate : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-rate) * (rate ^ k / (k.factorial : ℝ))

theorem poissonWeight_nonneg {rate : ℝ} (hrate : 0 ≤ rate) (k : ℕ) :
    0 ≤ poissonWeight rate k := by
  unfold poissonWeight
  positivity

theorem poisson_hasSum_one (rate : ℝ) : HasSum (poissonWeight rate) 1 := by
  have h : HasSum (fun k : ℕ => rate ^ k / (k.factorial : ℝ)) (Real.exp rate) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp rate
  have he : Real.exp (-rate) * Real.exp rate = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change HasSum (fun k : ℕ => Real.exp (-rate) * (rate ^ k / (k.factorial : ℝ))) 1
  rw [← he]
  exact h.mul_left (Real.exp (-rate))

private theorem factorial_moment (rate : ℝ) (d : ℕ) :
    HasSum (fun k : ℕ => (k.descFactorial d : ℝ) * poissonWeight rate k) (rate ^ d) := by
  have heq (k : ℕ) : ((k + d).descFactorial d : ℝ) * poissonWeight rate (k + d) =
      rate ^ d * poissonWeight rate k := by
    have hfac : (k.factorial : ℝ) * ((k + d).descFactorial d : ℝ) =
        ((k + d).factorial : ℝ) := by
      exact_mod_cast (show k.factorial * (k + d).descFactorial d = (k + d).factorial by
        simpa only [Nat.add_sub_cancel] using
          Nat.factorial_mul_descFactorial (show d ≤ k + d by omega))
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hkd : ((k + d).factorial : ℝ) ≠ 0 := by positivity
    have hquot : (((k + d).descFactorial d : ℝ) / ((k + d).factorial : ℝ)) = (k.factorial : ℝ)⁻¹ := by
      field_simp
      simpa only [mul_comm] using hfac
    unfold poissonWeight
    rw [pow_add]
    calc
      _ = Real.exp (-rate) * rate ^ d * rate ^ k *
          (((k + d).descFactorial d : ℝ) / ((k + d).factorial : ℝ)) := by ring
      _ = _ := by rw [hquot]; ring
  have hs : HasSum (fun k : ℕ => ((k + d).descFactorial d : ℝ) * poissonWeight rate (k + d))
      (rate ^ d) := by
    have h := (poisson_hasSum_one rate).mul_left (rate ^ d)
    rw [mul_one] at h
    exact h.congr_fun heq
  have hprefix : ∑ k ∈ range d, (k.descFactorial d : ℝ) * poissonWeight rate k = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [Nat.descFactorial_of_lt (mem_range.mp hk), Nat.cast_zero, zero_mul]
  apply (hasSum_nat_add_iff' d).mp
  rw [hprefix, sub_zero]
  exact hs

theorem poisson_hasSum_first (rate : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * poissonWeight rate k) rate := by
  simpa only [Nat.descFactorial_one, pow_one] using factorial_moment rate 1

theorem poisson_hasSum_second (rate : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * poissonWeight rate k) (rate ^ 2 + rate) := by
  refine ((factorial_moment rate 2).add (poisson_hasSum_first rate)).congr_fun ?_
  intro k
  rw [Nat.cast_descFactorial_two]
  ring

private theorem sqrt_bounds {t : ℝ} (ht : 0 ≤ t) :
    (3 * t - t ^ 2) / 2 ≤ Real.sqrt t ∧ Real.sqrt t ≤ (1 + t) / 2 := by
  have hs := Real.sq_sqrt ht
  have hn : 0 ≤ Real.sqrt t * (Real.sqrt t - 1) ^ 2 * (Real.sqrt t + 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (by positivity)
  constructor
  · calc
      _ = Real.sqrt t - Real.sqrt t * (Real.sqrt t - 1) ^ 2 * (Real.sqrt t + 2) / 2 := by
        conv_lhs => rw [← hs]
        ring
      _ ≤ _ := by linarith
  · nlinarith [sq_nonneg (Real.sqrt t - 1)]

theorem poisson_hasSum_linear_ratio (rate : ℝ) (hrate : 0 < rate) :
    HasSum (fun k : ℕ => ((k : ℝ) / rate) * poissonWeight rate k) 1 := by
  have h := (poisson_hasSum_first rate).div_const rate
  rw [div_self hrate.ne'] at h
  exact h.congr_fun (fun _ => by ring)

theorem poisson_hasSum_square_ratio (rate : ℝ) (hrate : 0 < rate) :
    HasSum (fun k : ℕ => ((k : ℝ) / rate) ^ 2 * poissonWeight rate k) (1 + 1 / rate) := by
  have h := (poisson_hasSum_second rate).div_const (rate ^ 2)
  have h' : (rate ^ 2 + rate) / rate ^ 2 = 1 + 1 / rate := by field_simp
  rw [h'] at h
  exact h.congr_fun (fun _ => by rw [div_pow]; ring)

private theorem poisson_hasSum_upper_sqrt (rate : ℝ) (hrate : 0 < rate) :
    HasSum (fun k : ℕ => ((1 + (k : ℝ) / rate) / 2) * poissonWeight rate k) 1 := by
  have h := ((poisson_hasSum_one rate).add (poisson_hasSum_linear_ratio rate hrate)).div_const 2
  have h' : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  rw [h'] at h
  exact h.congr_fun (fun _ => by ring)

private theorem poisson_hasSum_lower_sqrt (rate : ℝ) (hrate : 0 < rate) :
    HasSum (fun k : ℕ => ((3 * ((k : ℝ) / rate) - ((k : ℝ) / rate) ^ 2) / 2) * poissonWeight rate k)
      (1 - 1 / (2 * rate)) := by
  have h := (((poisson_hasSum_linear_ratio rate hrate).mul_left 3).sub
    (poisson_hasSum_square_ratio rate hrate)).div_const 2
  have h' : (3 * 1 - (1 + 1 / rate)) / 2 = 1 - 1 / (2 * rate) := by ring
  rw [h'] at h
  exact h.congr_fun (fun _ => by ring)

theorem poisson_sqrt_summable {rate : ℝ} (hrate : 0 < rate) :
    Summable (fun k : ℕ => Real.sqrt ((k : ℝ) / rate) * poissonWeight rate k) := by
  refine Summable.of_nonneg_of_le
    (g := fun k : ℕ => Real.sqrt ((k : ℝ) / rate) * poissonWeight rate k)
    (f := fun k : ℕ => ((1 + (k : ℝ) / rate) / 2) * poissonWeight rate k)
    (fun k => mul_nonneg (Real.sqrt_nonneg _) (poissonWeight_nonneg hrate.le k)) ?_
    (poisson_hasSum_upper_sqrt rate hrate).summable
  intro k
  exact mul_le_mul_of_nonneg_right (sqrt_bounds (by positivity)).2 (poissonWeight_nonneg hrate.le k)

/-- Two moments suffice to squeeze the mean of the normalized square root. -/
theorem poisson_sqrt_bounds {rate : ℝ} (hrate : 0 < rate) :
    1 - 1 / (2 * rate) ≤ ∑' k : ℕ, Real.sqrt ((k : ℝ) / rate) * poissonWeight rate k ∧
      (∑' k : ℕ, Real.sqrt ((k : ℝ) / rate) * poissonWeight rate k) ≤ 1 := by
  have hs := poisson_sqrt_summable hrate
  constructor
  · have hl := poisson_hasSum_lower_sqrt rate hrate
    rw [← hl.tsum_eq]
    exact hl.summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
      (sqrt_bounds (by positivity)).1 (poissonWeight_nonneg hrate.le k)) hs
  · have hu := poisson_hasSum_upper_sqrt rate hrate
    rw [← hu.tsum_eq]
    exact hs.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
      (sqrt_bounds (by positivity)).2 (poissonWeight_nonneg hrate.le k)) hu.summable


end InversePowerTriangle

open Filter Finset Real Topology

namespace InversePowerTriangle

/-- The leading growth, parameterized by the Poisson rate. -/
noncomputable def scale (rate : ℝ) : ℝ :=
  exp rate * (sqrt (2 * π) * sqrt rate)

theorem scale_pos {rate : ℝ} (hrate : 0 < rate) : 0 < scale rate := by
  unfold scale
  positivity

private noncomputable def stirlingRatio (k : ℕ) : ℝ := Stirling.stirlingSeq k / sqrt π

private theorem stirlingRatio_tendsto : Tendsto stirlingRatio atTop (𝓝 1) := by
  have hp : sqrt π ≠ 0 := by positivity
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (sqrt π)
  rw [div_self hp] at h
  exact h

private noncomputable def sqrtWeight (rate : ℝ) (k : ℕ) : ℝ :=
  sqrt ((k : ℝ) / rate) * poissonWeight rate k

private theorem sqrtWeight_nonneg {rate : ℝ} (hrate : 0 < rate) (k : ℕ) :
    0 ≤ sqrtWeight rate k := by
  exact mul_nonneg (sqrt_nonneg _) (poissonWeight_nonneg hrate.le k)

private theorem poissonWeight_le_one {rate : ℝ} (hrate : 0 ≤ rate) (k : ℕ) :
    poissonWeight rate k ≤ 1 := by
  have h := poisson_hasSum_one rate
  simpa only [sum_singleton, h.tsum_eq] using
    h.summable.sum_le_tsum ({k} : Finset ℕ) (fun j _ => poissonWeight_nonneg hrate j)

private theorem stirling_kernel {rate : ℝ} (hrate : 0 < rate) {k : ℕ} (hk : 0 < k) :
    diagonal (Real.exp 1 * rate) k / scale rate = stirlingRatio k * sqrtWeight rate k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hks : sqrt (k : ℝ) ≠ 0 := by positivity
  have hrs : sqrt rate ≠ 0 := by positivity
  have hps : sqrt π ≠ 0 := by positivity
  have h2s : sqrt 2 ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  unfold diagonal scale stirlingRatio sqrtWeight poissonWeight Stirling.stirlingSeq
  simp only [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_div hk'.le, Real.exp_neg,
    div_pow, mul_pow]
  field_simp

private noncomputable def errorConstant (k : ℕ) : ℝ :=
  if k = 0 then (sqrt (2 * π))⁻¹ else sqrt (k : ℝ) * |stirlingRatio k - 1|

private theorem errorConstant_nonneg (k : ℕ) : 0 ≤ errorConstant k := by
  unfold errorConstant
  split_ifs <;> positivity

private theorem kernel_error_eq {rate : ℝ} (hrate : 0 < rate) {k : ℕ} (hk : 0 < k) :
    |diagonal (Real.exp 1 * rate) k / scale rate - sqrtWeight rate k| =
      |stirlingRatio k - 1| * sqrtWeight rate k := by
  rw [stirling_kernel hrate hk, ← sub_one_mul, abs_mul, abs_of_nonneg (sqrtWeight_nonneg hrate k)]

private theorem kernel_error_le {rate : ℝ} (hrate : 0 < rate) (k : ℕ) :
    |diagonal (Real.exp 1 * rate) k / scale rate - sqrtWeight rate k| ≤
      errorConstant k / sqrt rate := by
  cases k with
  | zero =>
    have hprod : 0 < sqrt (2 * π) * sqrt rate := by positivity
    have hscale : sqrt (2 * π) * sqrt rate ≤ scale rate :=
      le_mul_of_one_le_left hprod.le (Real.one_le_exp hrate.le)
    have hInv : (sqrt (2 * π))⁻¹ / sqrt rate = 1 / (sqrt (2 * π) * sqrt rate) := by
      rw [← one_div, div_div]
    simp only [diagonal, pow_zero, sqrtWeight, Nat.cast_zero, zero_div, sqrt_zero, zero_mul,
      sub_zero, errorConstant, ↓reduceIte, abs_of_pos (one_div_pos.mpr (scale_pos hrate)), hInv]
    exact one_div_le_one_div_of_le hprod hscale
  | succ k =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    have hrs : sqrt rate ≠ 0 := by positivity
    rw [kernel_error_eq hrate hk, errorConstant, if_neg (by omega), sqrtWeight,
      Real.sqrt_div (by positivity)]
    calc
      _ = (sqrt ((k + 1 : ℕ) : ℝ) * |stirlingRatio (k + 1) - 1| / sqrt rate) *
          poissonWeight rate (k + 1) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (poissonWeight_le_one hrate.le _)

private theorem normalized_sum_error (ε : ℝ) (hε : 0 ≤ ε) (K : ℕ) (hK : 0 < K)
    (hsmall : ∀ k ≥ K, |stirlingRatio k - 1| ≤ ε) {rate : ℝ} (hrate : 0 < rate) :
    |diagonalValue (exp 1 * rate) / scale rate - (∑' k : ℕ, sqrtWeight rate k)| ≤
      (∑ k ∈ range K, errorConstant k) / sqrt rate + ε := by
  let d := fun k => diagonal (exp 1 * rate) k / scale rate
  have hd : HasSum d (diagonalValue (exp 1 * rate) / scale rate) :=
    (diagonal_summable (x := exp 1 * rate) (by positivity)).hasSum.div_const _
  have hw : Summable (sqrtWeight rate) := poisson_sqrt_summable hrate
  apply le_of_tendsto' (((hd.sub hw.hasSum).tendsto_sum_nat).abs)
  intro L
  calc
    _ ≤ ∑ k ∈ range L, |d k - sqrtWeight rate k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range L, ((if k < K then errorConstant k / sqrt rate else 0) +
        ε * sqrtWeight rate k) := by
      apply sum_le_sum
      intro k _
      by_cases hk : k < K
      · simpa only [if_pos hk] using
          (kernel_error_le hrate k).trans (le_add_of_nonneg_right
            (mul_nonneg hε (sqrtWeight_nonneg hrate k)))
      · rw [if_neg hk, zero_add, kernel_error_eq hrate (by omega : 0 < k)]
        exact mul_le_mul_of_nonneg_right (hsmall k (by omega)) (sqrtWeight_nonneg hrate k)
    _ ≤ _ := by
      have hhead : (∑ k ∈ range L, if k < K then errorConstant k / sqrt rate else 0) ≤
          (∑ k ∈ range K, errorConstant k) / sqrt rate := by
        rw [← sum_filter, sum_div]
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simpa only [mem_range] using (mem_filter.mp hk).2
        · intros
          exact div_nonneg (errorConstant_nonneg _) (sqrt_nonneg _)
      have htail : (∑ k ∈ range L, sqrtWeight rate k) ≤ 1 :=
        (hw.sum_le_tsum _ (fun k _ => sqrtWeight_nonneg hrate k)).trans
          (poisson_sqrt_bounds hrate).2
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add hhead ((mul_le_mul_of_nonneg_left htail hε).trans_eq (mul_one _))

private theorem sqrtWeight_sum_tendsto :
    Tendsto (fun rate : ℝ => ∑' k : ℕ, sqrtWeight rate k) atTop (𝓝 1) := by
  have hInv : Tendsto (fun rate : ℝ => 1 / (2 * rate)) atTop (𝓝 0) := by
    simpa only [one_div, mul_inv_rev, zero_mul] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).mul_const (2 : ℝ)⁻¹
  have hL : Tendsto (fun rate : ℝ => 1 - 1 / (2 * rate)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with rate h
    exact (poisson_sqrt_bounds h).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with rate h
    exact (poisson_sqrt_bounds h).2

theorem diagonal_rate_tendsto :
    Tendsto (fun rate : ℝ => diagonalValue (exp 1 * rate) / scale rate) atTop (𝓝 1) := by
  have he : Tendsto (fun rate : ℝ =>
      diagonalValue (exp 1 * rate) / scale rate - ∑' k : ℕ, sqrtWeight rate k) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := stirlingRatio_tendsto.eventually (Metric.ball_mem_nhds 1 (half_pos hε))
    obtain ⟨K, hK⟩ := eventually_atTop.mp h
    let N := K + 1
    have hsmall : ∀ k ≥ N, |stirlingRatio k - 1| ≤ ε / 2 := by
      intro k hk
      have hmem := hK k (by dsimp [N] at hk; omega)
      exact (show |stirlingRatio k - 1| < ε / 2 from by simpa only [Metric.mem_ball, Real.dist_eq] using hmem).le
    let C := ∑ k ∈ range N, errorConstant k
    have hc : Tendsto (fun rate : ℝ => C / sqrt rate) atTop (𝓝 0) := by
      have hInv := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp tendsto_sqrt_atTop
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_comm C, zero_mul] using hInv.mul_const C
    have hevent : ∀ᶠ rate in atTop, C / sqrt rate < ε / 2 :=
      hc.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hevent] with rate hpos hhead
    rw [Real.dist_eq, sub_zero]
    exact (normalized_sum_error (ε / 2) (half_pos hε).le N (by dsimp [N]; omega) hsmall hpos).trans_lt
      (by dsimp [C] at hhead; linarith)
  have h := he.add sqrtWeight_sum_tendsto
  simp only [zero_add] at h
  exact h.congr (fun _ => sub_add_cancel _ _)


end InversePowerTriangle

open Filter Real Topology

namespace InversePowerTriangle

noncomputable def leading (x : ℝ) : ℝ := scale (x / exp 1)

private theorem leading_pos {x : ℝ} (hx : 0 < x) : 0 < leading x :=
  scale_pos (div_pos hx (exp_pos _))

private theorem rate_tendsto : Tendsto (fun x : ℝ => x / exp 1) atTop atTop := by
  simpa only [div_eq_mul_inv, mul_comm, id_eq] using
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop
      (inv_pos.mpr (exp_pos 1))

/-- The sum of the evaluations of the inverse rows has the claimed leading asymptotic. -/
theorem full_asymptotic : Tendsto (fun x : ℝ => fullValue x / leading x) atTop (𝓝 1) := by
  have hd : Tendsto (fun x : ℝ => diagonalValue x / leading x) atTop (𝓝 1) := by
    refine (diagonal_rate_tendsto.comp rate_tendsto).congr ?_
    intro x
    change diagonalValue (exp 1 * (x / exp 1)) / scale (x / exp 1) =
      diagonalValue x / scale (x / exp 1)
    rw [show exp 1 * (x / exp 1) = x by field_simp [exp_ne_zero 1]]
  have h := full_div_diagonal_tendsto.mul hd
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  field_simp [(diagonalValue_pos hx).ne']

private theorem scale_tendsto_atTop : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_exp_atTop
  have hs : Tendsto (fun r : ℝ => sqrt (2 * π) * sqrt r) atTop atTop :=
    tendsto_sqrt_atTop.const_mul_atTop (by positivity)
  filter_upwards [hs.eventually (eventually_ge_atTop (1 : ℝ))] with r hr
  exact le_mul_of_one_le_right (exp_pos r).le hr

/-- The floor of the sum of the inverse rows. At positive indices this is A107055. -/
noncomputable def sequence (n : ℕ) : ℤ := ⌊fullValue (n : ℝ)⌋

private theorem sequence_asymptotic :
    Tendsto (fun n : ℕ => (sequence n : ℝ) / leading n) atTop (𝓝 1) := by
  have hF := full_asymptotic.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hscale := (scale_tendsto_atTop.comp rate_tendsto).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv : Tendsto (fun n : ℕ => 1 / leading n) atTop (𝓝 0) := by
    rw [show (fun n : ℕ => 1 / leading n) = (fun n : ℕ => (leading n)⁻¹) by
      funext n; rw [one_div]]
    exact tendsto_inv_atTop_zero.comp hscale
  have hlow : Tendsto (fun n : ℕ => fullValue n / leading n - 1 / leading n) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using hF.sub hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hF
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpos := leading_pos (by exact_mod_cast hn : 0 < (n : ℝ))
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    unfold sequence
    linarith [Int.lt_floor_add_one (fullValue (n : ℝ))]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpos := leading_pos (by exact_mod_cast hn : 0 < (n : ℝ))
    exact div_le_div_of_nonneg_right (Int.floor_le _) hpos.le

private theorem leading_ratio :
    Tendsto (fun n : ℕ => leading (n + 1 : ℕ) / leading n) atTop (𝓝 (exp (1 / exp 1))) := by
  have hOne := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hLinear : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hOne
  have hRoot : Tendsto (fun n : ℕ => sqrt (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => sqrt (1 + 1 / (n : ℝ))) atTop (𝓝 (sqrt 1)) :=
      continuous_sqrt.continuousAt.tendsto.comp hLinear
    rwa [sqrt_one] at h
  have hLimit := (tendsto_const_nhds (x := exp (1 / exp 1))).mul hRoot
  simp only [mul_one] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold leading scale
  rw [Nat.cast_add, Nat.cast_one, add_div, exp_add]
  have hroot : sqrt ((n : ℝ) / exp 1 + 1 / exp 1) =
      sqrt (1 + 1 / (n : ℝ)) * sqrt ((n : ℝ) / exp 1) := by
    rw [← sqrt_mul (by positivity : 0 ≤ (1 + 1 / (n : ℝ)))]
    congr 1
    field_simp [hn'.ne', exp_ne_zero 1]
  rw [hroot]
  have hs : sqrt ((n : ℝ) / exp 1) ≠ 0 := by positivity
  have hp : sqrt (2 * π) ≠ 0 := by positivity
  field_simp [hs, hp, exp_ne_zero]

/-- Paul Hanna's conjectured consecutive-term limit for OEIS A107055. -/
theorem hanna_ratio : Tendsto (fun n : ℕ => (sequence (n + 1) : ℝ) / (sequence n : ℝ))
    atTop (𝓝 (exp (1 / exp 1))) := by
  have hShift := sequence_asymptotic.comp (tendsto_add_atTop_nat 1)
  have hNorm := hShift.div sequence_asymptotic one_ne_zero
  have h := hNorm.mul leading_ratio
  simp only [div_one, one_mul] at h
  refine h.congr' ?_
  have hEventually := sequence_asymptotic.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hEventually] with n hn hnorm
  have hL : (leading n) ≠ 0 := (leading_pos (by exact_mod_cast hn : 0 < (n : ℝ))).ne'
  have hL' : (leading (n + 1 : ℕ)) ≠ 0 :=
    (leading_pos (by exact_mod_cast Nat.succ_pos n : 0 < ((n + 1 : ℕ) : ℝ))).ne'
  have hA : (sequence n : ℝ) ≠ 0 := by
    intro hz
    have hp : 0 < (sequence n : ℝ) / leading n := hnorm
    rw [hz, zero_div] at hp
    exact (lt_irrefl 0) hp
  change ((sequence (n + 1) : ℝ) / leading (n + 1 : ℕ)) / ((sequence n : ℝ) / leading n) *
    (leading (n + 1 : ℕ) / leading n) = _
  field_simp [hL, hL', hA]


end InversePowerTriangle

open Finset Filter
open scoped Topology

private theorem exact_inverse_row (x : ℝ) :
    OMA.S_oeis_a107055.inverseRow x = InversePowerTriangle.row x := by
  apply InversePowerTriangle.row_unique
  intro k
  have hpow : (k : ℝ) ^ k ≠ 0 := by
    cases k
    · simp
    · positivity
  rw [sum_range_succ]
  conv_lhs => rhs; rhs; rw [OMA.S_oeis_a107055.inverseRow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (k : ℝ) ^ j * OMA.S_oeis_a107055.inverseRow x j) k]
  field_simp [hpow]
  exact add_sub_cancel _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a107055.main := by
  have h (n : ℕ) : OMA.S_oeis_a107055.a n = InversePowerTriangle.sequence (n + 1) := by
    unfold OMA.S_oeis_a107055.a InversePowerTriangle.sequence InversePowerTriangle.fullValue
    rw [exact_inverse_row]
  have hShift : Tendsto (fun n : ℕ => (InversePowerTriangle.sequence (n + 1 + 1) : ℝ) /
      (InversePowerTriangle.sequence (n + 1) : ℝ)) atTop (𝓝 (Real.exp (1 / Real.exp 1))) :=
    InversePowerTriangle.hanna_ratio.comp (tendsto_add_atTop_nat 1)
  simpa only [h, Real.exp_neg, ← one_div] using hShift
