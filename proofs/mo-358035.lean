import OMAStatements.S_mo_358035
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace OMA.P_mo_358035

open OMA.S_mo_358035 Filter Topology Polynomial

/-! ### Part 1: Generating Function Identity & Coefficient Monotonicity -/

private noncomputable def U_poly (k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range k, X ^ i

private noncomputable def P_poly (k m : ℕ) : Polynomial ℝ :=
  (U_poly k) ^ m

private noncomputable def a_coeff (m n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n + 1), (P_poly (2 * m) m).coeff d * (Nat.choose (n - d + m) m : ℝ)

private lemma coeff_U_nonneg (k d : ℕ) : 0 ≤ (U_poly k).coeff d := by
  simp only [U_poly, finsetSum_coeff, coeff_X_pow]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

private lemma coeff_P_nonneg (k m d : ℕ) : 0 ≤ (P_poly k m).coeff d := by
  induction m generalizing d with
  | zero =>
    simp only [P_poly, pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [P_poly, pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (coeff_U_nonneg k x.2)

private lemma coeff_P_zero (k m : ℕ) (hk : 0 < k) : (P_poly k m).coeff 0 = 1 := by
  induction m with
  | zero => simp [P_poly]
  | succ m ih =>
    rw [P_poly, pow_succ, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hU0 : (U_poly k).coeff 0 = 1 := by
      simp only [U_poly, finsetSum_coeff, coeff_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    rw [← P_poly, ih, hU0, mul_one]

private lemma a_coeff_pos (m n : ℕ) (hm : 0 < m) : 0 < a_coeff m n := by
  rw [a_coeff]
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle : (P_poly (2 * m) m).coeff 0 * (Nat.choose (n - 0 + m) m : ℝ) ≤
      ∑ d ∈ Finset.range (n + 1), (P_poly (2 * m) m).coeff d * (Nat.choose (n - d + m) m : ℝ) :=
    Finset.single_le_sum
      (f := fun d => (P_poly (2 * m) m).coeff d * (Nat.choose (n - d + m) m : ℝ))
      (fun d _ => mul_nonneg (coeff_P_nonneg _ _ _) (Nat.cast_nonneg _)) h0
  rw [coeff_P_zero (2 * m) m (by omega), one_mul, Nat.sub_zero] at hle
  have hc : (1 : ℝ) ≤ (Nat.choose (n + m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ n + m)
  linarith

private lemma a_coeff_mono (m : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    a_coeff m n₁ ≤ a_coeff m n₂ := by
  have h1 : ∑ d ∈ Finset.range (n₁ + 1), (P_poly (2 * m) m).coeff d * (Nat.choose (n₁ - d + m) m : ℝ) ≤
      ∑ d ∈ Finset.range (n₁ + 1), (P_poly (2 * m) m).coeff d * (Nat.choose (n₂ - d + m) m : ℝ) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_range] at hd
    refine mul_le_mul_of_nonneg_left ?_ (coeff_P_nonneg _ _ _)
    exact_mod_cast Nat.choose_le_choose m (by omega)
  have h2 : ∑ d ∈ Finset.range (n₁ + 1), (P_poly (2 * m) m).coeff d * (Nat.choose (n₂ - d + m) m : ℝ) ≤
      ∑ d ∈ Finset.range (n₂ + 1), (P_poly (2 * m) m).coeff d * (Nat.choose (n₂ - d + m) m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
      fun d _ _ => mul_nonneg (coeff_P_nonneg _ _ _) (Nat.cast_nonneg _)
  exact h1.trans h2

private def SamePrefix (M : ℕ) (A B : Polynomial ℝ) : Prop :=
  ∀ r ≤ M, A.coeff r = B.coeff r

private lemma samePrefix_mul_left {M : ℕ} (C : Polynomial ℝ) {A B : Polynomial ℝ}
    (h : SamePrefix M A B) : SamePrefix M (C * A) (C * B) := by
  intro r hr
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [h x.2 (by omega)]

private noncomputable def Q_poly (d M : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (M + 1), (Nat.choose (r + d) d : ℝ) • X ^ r

private lemma samePrefix_one_sub_mul_Q (d M : ℕ) :
    SamePrefix M ((1 - X) * Q_poly (d + 1) M) (Q_poly d M) := by
  intro r hr
  have hQ : ∀ e k, k ≤ M → (Q_poly e M).coeff k = (Nat.choose (k + e) e : ℝ) := by
    intro e k hk
    simp only [Q_poly, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
  rw [sub_mul, one_mul, coeff_sub, hQ d r hr, hQ (d + 1) r hr]
  cases r with
  | zero =>
    rw [mul_coeff_zero, coeff_X_zero, zero_mul, sub_zero]
    simp
  | succ r' =>
    rw [X_mul, coeff_mul_X, hQ (d + 1) r' (by omega)]
    have hch' : (Nat.choose (r' + 1 + (d + 1)) (d + 1) : ℝ) =
        (Nat.choose (r' + (d + 1)) (d + 1) : ℝ) + (Nat.choose (r' + 1 + d) d : ℝ) := by
      have h1 : r' + 1 + (d + 1) = (r' + d + 1) + 1 := by omega
      have h2 : r' + (d + 1) = r' + d + 1 := by omega
      have h3 : r' + 1 + d = r' + d + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ]
      push_cast; ring
    linarith

private lemma samePrefix_pow_mul_Q (m d M : ℕ) :
    SamePrefix M ((1 - X) ^ m * Q_poly (d + m) M) (Q_poly d M) := by
  induction m with
  | zero =>
    intro r _
    simp
  | succ m ih =>
    have heq : (1 - X) ^ (m + 1) * Q_poly (d + (m + 1)) M =
        (1 - X) ^ m * ((1 - X) * Q_poly (d + m + 1) M) := by
      rw [pow_succ, mul_assoc, add_assoc]
    rw [heq]
    have h1 := samePrefix_mul_left ((1 - X) ^ m) (samePrefix_one_sub_mul_Q (d + m) M)
    intro r hr
    exact (h1 r hr).trans (ih r hr)

private lemma S_eq_a_coeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) {m : ℕ}
    (hm : 1 ≤ α * (2 * m : ℝ)) :
    S α m = a_coeff m (Nat.floor (α * (2 * m : ℝ) ^ 2) - 2 * m) := by
  let k := 2 * m
  let N := Nat.floor (α * (2 * (m : ℝ)) ^ 2)
  let M := N - k
  have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by push_cast [k]; ring
  have hk_pos : 0 < k := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hm
    linarith
  have hNk : k ≤ N := by
    have h1 : (2 * (m : ℝ)) ≤ α * (2 * (m : ℝ)) ^ 2 := by
      calc (2 * (m : ℝ)) = 1 * (2 * (m : ℝ)) := (one_mul _).symm
        _ ≤ (α * (2 * (m : ℝ))) * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
        _ = α * (2 * (m : ℝ)) ^ 2 := by ring
    have h2 : ((k : ℕ) : ℝ) ≤ α * (2 * (m : ℝ)) ^ 2 := by rw [hk_cast]; exact h1
    exact Nat.le_floor h2
  have hMN : M + k = N := Nat.sub_add_cancel hNk
  have h1X : (1 - X) * U_poly k = 1 - X ^ k := by
    rw [U_poly, mul_comm, ← neg_sub X 1, mul_neg, geom_sum_mul X k]
    ring
  have h1Xm : (1 - X) ^ m * P_poly k m = (1 - X ^ k) ^ m := by
    rw [P_poly, ← mul_pow, h1X]
  have hsp : SamePrefix M ((1 - X ^ k) ^ m * Q_poly k M) (P_poly k m * Q_poly m M) := by
    have h1 := samePrefix_mul_left (P_poly k m) (samePrefix_pow_mul_Q m m M)
    have heq : P_poly k m * ((1 - X) ^ m * Q_poly (m + m) M) = (1 - X ^ k) ^ m * Q_poly k M := by
      rw [← mul_assoc, mul_comm (P_poly k m), h1Xm, show m + m = k by omega]
    rwa [heq] at h1
  have hM := hsp M le_rfl
  have hRHS : (P_poly k m * Q_poly m M).coeff M = a_coeff m M := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, a_coeff]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    have hQd : (Q_poly m M).coeff (M - d) = (Nat.choose (M - d + m) m : ℝ) := by
      simp only [Q_poly, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole]
      rw [Finset.sum_eq_single (M - d)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
    rw [hQd, show 2 * m = k by rfl]
  have hbin : (1 - (X : Polynomial ℝ) ^ k) ^ m =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) • (X : Polynomial ℝ) ^ (j * k) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← neg_one_mul ((X : Polynomial ℝ) ^ k), mul_pow, ← pow_mul,
      Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, map_natCast, mul_comm k j]
    ring
  have hLHS : ((1 - (X : Polynomial ℝ) ^ k) ^ m * Q_poly k M).coeff M = S α m := by
    rw [hbin, Finset.sum_mul, finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((((-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) • (X : Polynomial ℝ) ^ (j * k)) * Q_poly k M).coeff M =
          if j * k ≤ M then (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (Nat.choose (N - j * k) k : ℝ)
          else 0 := by
      intro j _
      rw [smul_mul_assoc, coeff_smul, coeff_X_pow_mul', smul_eq_mul]
      split_ifs with hj
      · have hQj : (Q_poly k M).coeff (M - j * k) = (Nat.choose (M - j * k + k) k : ℝ) := by
          simp only [Q_poly, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole]
          rw [Finset.sum_eq_single (M - j * k)]
          · simp
          · intro i _ hi; simp [hi.symm]
          · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
        rw [hQj, show M - j * k + k = N - j * k by omega]
      · ring
    rw [Finset.sum_congr rfl hterm]
    let J := Nat.floor (α * (2 * m : ℝ))
    have hJm : J ≤ m := by
      refine Nat.le_of_lt_succ ?_
      have hlt : (J : ℝ) < (m : ℝ) + 1 := by
        calc (J : ℝ) ≤ α * (2 * m : ℝ) := Nat.floor_le (by positivity)
          _ < (1 / 2) * (2 * m : ℝ) := mul_lt_mul_of_pos_right hα1 (by rw [← hk_cast]; exact_mod_cast hk_pos)
          _ = (m : ℝ) := by ring
          _ < (m : ℝ) + 1 := by linarith
      exact_mod_cast hlt
    rw [S]
    change ∑ j ∈ Finset.range (m + 1),
        (if j * k ≤ M then (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (Nat.choose (N - j * k) k : ℝ) else 0) =
      ∑ j ∈ Finset.range (J + 1),
        (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (Nat.choose (N - j * (2 * m)) (2 * m) : ℝ)
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hJm))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      split_ifs with hle
      · simp [k]
      · have hjk' : M < j * (2 * m) := by dsimp only [k] at hle; omega
        have hlt : N - j * (2 * m) < 2 * m := by dsimp only [M, k] at hjk'; omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        ring
    · intro j _ hjJ
      rw [Finset.mem_range, not_lt] at hjJ
      have hjk : M < j * k := by
        have h1 : α * (2 * (m : ℝ)) < (j : ℝ) := by
          have hfl : α * (2 * m : ℝ) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
          have hjR : (J : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjJ
          have heq : (2 * (m : ℝ)) = (2 * m : ℝ) := by ring
          rw [heq]
          exact hfl.trans_le hjR
        have h2 : (N : ℝ) ≤ α * (2 * (m : ℝ)) ^ 2 := Nat.floor_le (by positivity)
        have h3 : α * (2 * (m : ℝ)) ^ 2 < (j : ℝ) * (k : ℝ) := by
          calc α * (2 * (m : ℝ)) ^ 2 = (α * (2 * (m : ℝ))) * (2 * (m : ℝ)) := by ring
            _ < (j : ℝ) * (2 * (m : ℝ)) := mul_lt_mul_of_pos_right h1 (by rw [← hk_cast]; exact_mod_cast hk_pos)
            _ = (j : ℝ) * (k : ℝ) := by rw [hk_cast]
        have hNj : N < j * k := by exact_mod_cast h2.trans_lt h3
        omega
      simp [not_le.mpr hjk]
  rw [← hLHS, hM, hRHS]

/-! ### Part 2: Exact Generating Series Moments & Chebyshev Lower Bound -/

private lemma qbinom_summable_and_eq (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun s : ℕ => (Nat.choose (s + m) m : ℝ) * r ^ s) ∧
      ∑' s : ℕ, (Nat.choose (s + m) m : ℝ) * r ^ s = (1 - r) ^ (-(m + 1 : ℤ)) := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h1r : 1 - r ≠ 0 := by linarith
  induction m with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, zpow_neg,
      zpow_one]
    exact ⟨summable_geometric_of_abs_lt_one hr_abs, tsum_geometric_of_abs_lt_one hr_abs⟩
  | succ m ih =>
    obtain ⟨hs_m, heq_m⟩ := ih
    have hs_geom := summable_geometric_of_abs_lt_one hr_abs
    have hprod_sum : Summable (fun p : ℕ × ℕ => r ^ p.1 * ((Nat.choose (p.2 + m) m : ℝ) * r ^ p.2)) :=
      hs_geom.mul_of_nonneg hs_m (fun _ => pow_nonneg hr0 _)
        (fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
    have hconv := hs_geom.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs_m hprod_sum
    have hterm : ∀ n : ℕ, (∑ kl ∈ Finset.antidiagonal n,
        r ^ kl.1 * ((Nat.choose (kl.2 + m) m : ℝ) * r ^ kl.2)) =
        (Nat.choose (n + (m + 1)) (m + 1) : ℝ) * r ^ n := by
      intro n
      have hsub : ∀ kl ∈ Finset.antidiagonal n,
          r ^ kl.1 * ((Nat.choose (kl.2 + m) m : ℝ) * r ^ kl.2) =
            (Nat.choose (kl.2 + m) m : ℝ) * r ^ n := by
        intro kl hkl
        rw [Finset.mem_antidiagonal] at hkl
        rw [mul_left_comm, ← pow_add, hkl]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum_ch : ∑ x ∈ Finset.range (n + 1), (Nat.choose (n - x + m) m : ℝ) =
          (Nat.choose (n + (m + 1)) (m + 1) : ℝ) := by
        have hrev : ∑ x ∈ Finset.range (n + 1), Nat.choose (n - x + m) m =
            ∑ i ∈ Finset.range (n + 1), Nat.choose (i + m) m := by
          rw [← Finset.sum_range_reflect (fun i => Nat.choose (i + m) m) (n + 1)]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          rw [show n + 1 - 1 - x = n - x by omega]
        exact_mod_cast hrev.trans (Nat.sum_range_add_choose n m)
      rw [hsum_ch]
    have hs_succ : Summable (fun n : ℕ => (Nat.choose (n + (m + 1)) (m + 1) : ℝ) * r ^ n) := by
      refine summable_of_sum_range_le
        (c := ∑' kl : ℕ × ℕ, r ^ kl.1 * ((Nat.choose (kl.2 + m) m : ℝ) * r ^ kl.2))
        (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) ?_
      intro N
      have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) Finset.antidiagonal := by
        intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_antidiagonal] at hp1 hp2
        exact hne (by omega)
      calc ∑ n ∈ Finset.range N, (Nat.choose (n + (m + 1)) (m + 1) : ℝ) * r ^ n
          = ∑ n ∈ Finset.range N, ∑ kl ∈ Finset.antidiagonal n,
              r ^ kl.1 * ((Nat.choose (kl.2 + m) m : ℝ) * r ^ kl.2) := by
              refine Finset.sum_congr rfl fun n _ => (hterm n).symm
        _ = ∑ kl ∈ (Finset.range N).biUnion Finset.antidiagonal,
              r ^ kl.1 * ((Nat.choose (kl.2 + m) m : ℝ) * r ^ kl.2) :=
              (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑' kl : ℕ × ℕ, r ^ kl.1 * ((Nat.choose (kl.2 + m) m : ℝ) * r ^ kl.2) :=
              hprod_sum.sum_le_tsum _ fun p _ =>
                mul_nonneg (pow_nonneg hr0 _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
    refine ⟨hs_succ, ?_⟩
    simp_rw [hterm] at hconv
    rw [← hconv, tsum_geometric_of_abs_lt_one hr_abs, heq_m, ← zpow_neg_one (1 - r), ← zpow_add₀ h1r]
    congr 1; push_cast; ring

private lemma qbinom_first_moment (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun s : ℕ => (s : ℝ) * (Nat.choose (s + m) m : ℝ) * r ^ s) ∧
      ∑' s : ℕ, (s : ℝ) * (Nat.choose (s + m) m : ℝ) * r ^ s =
        ((m + 1 : ℝ) * r / (1 - r)) * (1 - r) ^ (-(m + 1 : ℤ)) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have h_id : ∀ s : ℕ, ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1) =
      ((m + 1 : ℝ) * r) * ((Nat.choose (s + (m + 1)) (m + 1) : ℝ) * r ^ s) := by
    intro s
    have hch : Nat.choose (s + 1 + m) (m + 1) * (m + 1) = Nat.choose (s + 1 + m) m * (s + 1) := by
      simpa [show s + 1 + m - m = s + 1 by omega] using Nat.choose_succ_right_eq (s + 1 + m) m
    have hchR : ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 1 + m) m : ℝ) =
        (m + 1 : ℝ) * (Nat.choose (s + (m + 1)) (m + 1) : ℝ) := by
      have h1 : s + 1 + m = s + (m + 1) := by omega
      have hNat : (s + 1) * Nat.choose (s + 1 + m) m = (m + 1) * Nat.choose (s + (m + 1)) (m + 1) := by
        rw [← h1]
        nlinarith [hch]
      exact_mod_cast hNat
    calc ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1)
        = (m + 1 : ℝ) * (Nat.choose (s + (m + 1)) (m + 1) : ℝ) * (r * r ^ s) := by
            rw [hchR, pow_succ']
      _ = ((m + 1 : ℝ) * r) * ((Nat.choose (s + (m + 1)) (m + 1) : ℝ) * r ^ s) := by ring
  obtain ⟨hs_m1, heq_m1⟩ := qbinom_summable_and_eq (m + 1) hr0 hr1
  have hs_shift : Summable (fun s : ℕ =>
      ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1)) := by
    simp_rw [h_id]
    exact hs_m1.mul_left _
  have hs : Summable (fun s : ℕ => (s : ℝ) * (Nat.choose (s + m) m : ℝ) * r ^ s) :=
    (summable_nat_add_iff (f := fun s : ℕ => (s : ℝ) * (Nat.choose (s + m) m : ℝ) * r ^ s) 1).mp
      (by simpa using hs_shift)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have heq_f : (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1)) =
      fun s : ℕ => ((m + 1 : ℝ) * r) * ((Nat.choose (s + (m + 1)) (m + 1) : ℝ) * r ^ s) :=
    funext h_id
  have hts : ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1) =
      ((m + 1 : ℝ) * r) * (1 - r) ^ (-(m + 2 : ℤ)) := by
    rw [heq_f, tsum_mul_left, heq_m1, show -(↑(m + 1) + 1 : ℤ) = -(m + 2 : ℤ) by push_cast; ring]
  rw [hts]
  rw [show -(m + 2 : ℤ) = -((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
    zpow_sub₀ h1r, zpow_one, show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
  ring

private lemma qbinom_second_moment (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun s : ℕ => (s : ℝ) ^ 2 * (Nat.choose (s + m) m : ℝ) * r ^ s) ∧
      ∑' s : ℕ, ((s : ℝ) - (m + 1 : ℝ) * r / (1 - r)) ^ 2 * (Nat.choose (s + m) m : ℝ) * r ^ s =
        ((m + 1 : ℝ) * r / (1 - r) ^ 2) * (1 - r) ^ (-(m + 1 : ℤ)) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have h_id2 : ∀ s : ℕ, ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) *
      (Nat.choose (s + 2 + m) m : ℝ) * r ^ (s + 2) =
      ((m + 1 : ℝ) * (m + 2 : ℝ) * r ^ 2) * ((Nat.choose (s + (m + 2)) (m + 2) : ℝ) * r ^ s) := by
    intro s
    have hch1 : Nat.choose (s + 2 + m) (m + 1) * (m + 1) = Nat.choose (s + 2 + m) m * (s + 2) := by
      simpa [show s + 2 + m - m = s + 2 by omega] using Nat.choose_succ_right_eq (s + 2 + m) m
    have hch2 : Nat.choose (s + 2 + m) (m + 2) * (m + 2) = Nat.choose (s + 2 + m) (m + 1) * (s + 1) := by
      simpa [show s + 2 + m - (m + 1) = s + 1 by omega] using Nat.choose_succ_right_eq (s + 2 + m) (m + 1)
    have hchR : ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 2 + m) m : ℝ) =
        (m + 1 : ℝ) * (m + 2 : ℝ) * (Nat.choose (s + (m + 2)) (m + 2) : ℝ) := by
      have hs2 : s + 2 + m = s + (m + 2) := by omega
      have hNat : (s + 2) * (s + 1) * Nat.choose (s + 2 + m) m =
          (m + 1) * (m + 2) * Nat.choose (s + (m + 2)) (m + 2) := by
        rw [← hs2]
        calc (s + 2) * (s + 1) * Nat.choose (s + 2 + m) m
            = (s + 1) * (Nat.choose (s + 2 + m) m * (s + 2)) := by ring
          _ = (s + 1) * (Nat.choose (s + 2 + m) (m + 1) * (m + 1)) := by rw [hch1]
          _ = (m + 1) * (Nat.choose (s + 2 + m) (m + 1) * (s + 1)) := by ring
          _ = (m + 1) * (Nat.choose (s + 2 + m) (m + 2) * (m + 2)) := by rw [hch2]
          _ = (m + 1) * (m + 2) * Nat.choose (s + 2 + m) (m + 2) := by ring
      exact_mod_cast hNat
    calc ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 2 + m) m : ℝ) * r ^ (s + 2)
        = ((m + 1 : ℝ) * (m + 2 : ℝ) * (Nat.choose (s + (m + 2)) (m + 2) : ℝ)) * (r ^ 2 * r ^ s) := by
            rw [hchR, pow_add, mul_comm (r ^ s) (r ^ 2)]
      _ = ((m + 1 : ℝ) * (m + 2 : ℝ) * r ^ 2) * ((Nat.choose (s + (m + 2)) (m + 2) : ℝ) * r ^ s) := by
            ring
  obtain ⟨hs_m2, heq_m2⟩ := qbinom_summable_and_eq (m + 2) hr0 hr1
  obtain ⟨hs_0, heq_0⟩ := qbinom_summable_and_eq m hr0 hr1
  obtain ⟨hs_1, heq_1⟩ := qbinom_first_moment m hr0 hr1
  have hs_ff_shift : Summable (fun s : ℕ =>
      ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * (Nat.choose (s + 2 + m) m : ℝ) * r ^ (s + 2)) := by
    simp_rw [h_id2]
    exact hs_m2.mul_left _
  have hs_ff : Summable (fun s : ℕ => (s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (s + m) m : ℝ) * r ^ s) := by
    refine (summable_nat_add_iff
      (f := fun s : ℕ => (s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (s + m) m : ℝ) * r ^ s) 2).mp ?_
    refine hs_ff_shift.congr fun s => ?_
    push_cast; ring
  have hs_sq : Summable (fun s : ℕ => (s : ℝ) ^ 2 * (Nat.choose (s + m) m : ℝ) * r ^ s) := by
    have hadd := hs_ff.add hs_1
    refine hadd.congr fun s => ?_
    ring
  refine ⟨hs_sq, ?_⟩
  have hts_ff : ∑' s : ℕ, (s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (s + m) m : ℝ) * r ^ s =
      ((m + 1 : ℝ) * (m + 2 : ℝ) * r ^ 2 / (1 - r) ^ 2) * (1 - r) ^ (-(m + 1 : ℤ)) := by
    rw [hs_ff.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hs_ff1 : Summable (fun s : ℕ =>
        ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) * (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1)) :=
      (summable_nat_add_iff (f := fun s : ℕ => (s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (s + m) m : ℝ) * r ^ s) 1).mpr hs_ff
    have hshift1 : (∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) *
        (Nat.choose (s + 1 + m) m : ℝ) * r ^ (s + 1)) =
        ∑' s : ℕ, ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) *
          (Nat.choose (s + 2 + m) m : ℝ) * r ^ (s + 2) := by
      rw [hs_ff1.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul]
      refine tsum_congr fun s => ?_
      push_cast; ring
    rw [hshift1]
    simp_rw [h_id2]
    rw [tsum_mul_left, heq_m2]
    rw [show -(↑(m + 2) + 1 : ℤ) = -((m + 1 : ℤ)) - 2 by push_cast; ring,
      zpow_sub₀ h1r, show ((1 - r) ^ (2 : ℕ)) = (1 - r) ^ 2 by rfl]
    simp only [zpow_two]
    ring
  let μQ := (m + 1 : ℝ) * r / (1 - r)
  have hexp : (fun s : ℕ => ((s : ℝ) - μQ) ^ 2 * (Nat.choose (s + m) m : ℝ) * r ^ s) =
      fun s : ℕ =>
        ((s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (s + m) m : ℝ) * r ^ s +
          (1 - 2 * μQ) * ((s : ℝ) * (Nat.choose (s + m) m : ℝ) * r ^ s)) +
          μQ ^ 2 * ((Nat.choose (s + m) m : ℝ) * r ^ s) := by
    ext s; ring
  rw [hexp, (hs_ff.add (hs_1.mul_left _)).tsum_add (hs_0.mul_left _),
    hs_ff.tsum_add (hs_1.mul_left _), tsum_mul_left, tsum_mul_left, hts_ff, heq_1, heq_0]
  dsimp only [μQ]
  field_simp [h1r]
  ring

private lemma finite_conv_moments {D₁ D₂ : ℕ} (w₁ w₂ : ℕ → ℝ) :
    let w : ℕ → ℝ := fun d => ∑ x ∈ Finset.antidiagonal d, w₁ x.1 * w₂ x.2
    let Z₁ := ∑ d ∈ Finset.range D₁, w₁ d
    let Z₂ := ∑ d ∈ Finset.range D₂, w₂ d
    let M₁ := ∑ d ∈ Finset.range D₁, (d : ℝ) * w₁ d
    let M₂ := ∑ d ∈ Finset.range D₂, (d : ℝ) * w₂ d
    (∀ d, D₁ ≤ d → w₁ d = 0) →
    (∀ d, D₂ ≤ d → w₂ d = 0) →
    Z₁ ≠ 0 → Z₂ ≠ 0 →
    (∀ d, D₁ + D₂ ≤ d → w d = 0) ∧
    (∑ d ∈ Finset.range (D₁ + D₂), w d) = Z₁ * Z₂ ∧
    (∑ d ∈ Finset.range (D₁ + D₂), (d : ℝ) * w d) = (M₁ / Z₁ + M₂ / Z₂) * (Z₁ * Z₂) ∧
    (∑ d ∈ Finset.range (D₁ + D₂), ((d : ℝ) - (M₁ / Z₁ + M₂ / Z₂)) ^ 2 * w d) =
      (∑ d ∈ Finset.range D₁, ((d : ℝ) - M₁ / Z₁) ^ 2 * w₁ d) * Z₂ +
      Z₁ * (∑ d ∈ Finset.range D₂, ((d : ℝ) - M₂ / Z₂) ^ 2 * w₂ d) := by
  intro w Z₁ Z₂ M₁ M₂ hw₁ hw₂ hZ₁ hZ₂
  have hsupp : ∀ d, D₁ + D₂ ≤ d → w d = 0 := by
    intro d hd
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : D₁ ≤ x.1
    · rw [hw₁ x.1 h1, zero_mul]
    · have h2 : D₂ ≤ x.2 := by omega
      rw [hw₂ x.2 h2, mul_zero]
  have hsum_fn : ∀ f : ℕ → ℝ,
      (∑ d ∈ Finset.range (D₁ + D₂), f d * w d) =
        ∑ d₁ ∈ Finset.range D₁, ∑ d₂ ∈ Finset.range D₂, f (d₁ + d₂) * (w₁ d₁ * w₂ d₂) := by
    intro f
    have h1 : ∑ d ∈ Finset.range (D₁ + D₂), f d * w d =
        ∑ d ∈ Finset.range (D₁ + D₂), ∑ x ∈ Finset.antidiagonal d, f (x.1 + x.2) * (w₁ x.1 * w₂ x.2) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [hx]
    rw [h1]
    have hbij : ∑ d ∈ Finset.range (D₁ + D₂), ∑ x ∈ Finset.antidiagonal d,
          f (x.1 + x.2) * (w₁ x.1 * w₂ x.2) =
        ∑ p ∈ Finset.range D₁ ×ˢ Finset.range D₂, f (p.1 + p.2) * (w₁ p.1 * w₂ p.2) := by
      let B := Finset.range (D₁ + D₂) ×ˢ Finset.range (D₁ + D₂)
      have hpad : ∀ d ∈ Finset.range (D₁ + D₂),
          (∑ x ∈ Finset.antidiagonal d, f (x.1 + x.2) * (w₁ x.1 * w₂ x.2)) =
            ∑ p ∈ B, if p.1 + p.2 = d then f (p.1 + p.2) * (w₁ p.1 * w₂ p.2) else 0 := by
        intro d hd
        rw [Finset.mem_range] at hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (Finset.ext fun p => ?_) (fun _ _ => rfl)
        simp only [Finset.mem_antidiagonal, Finset.mem_filter, B, Finset.mem_product,
          Finset.mem_range]
        constructor
        · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
        · intro h; exact h.2
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      have hinner : ∀ p ∈ B,
          (∑ d ∈ Finset.range (D₁ + D₂),
            if p.1 + p.2 = d then f (p.1 + p.2) * (w₁ p.1 * w₂ p.2) else 0) =
            if p.1 < D₁ ∧ p.2 < D₂ then f (p.1 + p.2) * (w₁ p.1 * w₂ p.2) else 0 := by
        intro p _
        by_cases hp : p.1 < D₁ ∧ p.2 < D₂
        · rw [if_pos hp, Finset.sum_eq_single (p.1 + p.2)]
          · simp
          · intro d _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [if_neg hp]
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs with heq
          · have h0 : w₁ p.1 * w₂ p.2 = 0 := by
              by_cases h1 : D₁ ≤ p.1
              · rw [hw₁ p.1 h1, zero_mul]
              · have h2 : D₂ ≤ p.2 := by omega
                rw [hw₂ p.2 h2, mul_zero]
            rw [h0, mul_zero]
          · rfl
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun p => ?_) (fun _ _ => rfl)
      simp only [Finset.mem_filter, B, Finset.mem_product, Finset.mem_range]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
    rw [hbij, Finset.sum_product]
  refine ⟨hsupp, ?_, ?_, ?_⟩
  · have h0 := hsum_fn (fun _ => (1 : ℝ))
    simp only [one_mul, ← Finset.sum_mul, ← Finset.mul_sum] at h0
    exact h0
  · have h1 := hsum_fn (fun d => (d : ℝ))
    have h1' : ∑ d₁ ∈ Finset.range D₁, ∑ d₂ ∈ Finset.range D₂,
          ((d₁ + d₂ : ℕ) : ℝ) * (w₁ d₁ * w₂ d₂) =
        (∑ d₁ ∈ Finset.range D₁, (d₁ : ℝ) * w₁ d₁) * Z₂ +
        Z₁ * (∑ d₂ ∈ Finset.range D₂, (d₂ : ℝ) * w₂ d₂) := by
      have hexp : ∀ d₁ d₂ : ℕ, ((d₁ + d₂ : ℕ) : ℝ) * (w₁ d₁ * w₂ d₂) =
          ((d₁ : ℝ) * w₁ d₁) * w₂ d₂ + w₁ d₁ * ((d₂ : ℝ) * w₂ d₂) := by
        intro d₁ d₂; push_cast; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    rw [h1, h1']
    change M₁ * Z₂ + Z₁ * M₂ = (M₁ / Z₁ + M₂ / Z₂) * (Z₁ * Z₂)
    field_simp [hZ₁, hZ₂]
  · let μ₁ := M₁ / Z₁
    let μ₂ := M₂ / Z₂
    have h2 := hsum_fn (fun d => ((d : ℝ) - (μ₁ + μ₂)) ^ 2)
    have hZ1_zero : ∑ d₁ ∈ Finset.range D₁, ((d₁ : ℝ) - μ₁) * w₁ d₁ = 0 := by
      have : ∀ d₁ : ℕ, ((d₁ : ℝ) - μ₁) * w₁ d₁ = (d₁ : ℝ) * w₁ d₁ - μ₁ * w₁ d₁ := fun d₁ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change M₁ - μ₁ * Z₁ = 0
      dsimp only [μ₁]; field_simp [hZ₁]; ring
    have hZ2_zero : ∑ d₂ ∈ Finset.range D₂, ((d₂ : ℝ) - μ₂) * w₂ d₂ = 0 := by
      have : ∀ d₂ : ℕ, ((d₂ : ℝ) - μ₂) * w₂ d₂ = (d₂ : ℝ) * w₂ d₂ - μ₂ * w₂ d₂ := fun d₂ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change M₂ - μ₂ * Z₂ = 0
      dsimp only [μ₂]; field_simp [hZ₂]; ring
    have hexp : ∀ d₁ d₂ : ℕ, (((d₁ + d₂ : ℕ) : ℝ) - (μ₁ + μ₂)) ^ 2 * (w₁ d₁ * w₂ d₂) =
        (((d₁ : ℝ) - μ₁) ^ 2 * w₁ d₁) * w₂ d₂ +
        2 * (((d₁ : ℝ) - μ₁) * w₁ d₁) * (((d₂ : ℝ) - μ₂) * w₂ d₂) +
        w₁ d₁ * (((d₂ : ℝ) - μ₂) ^ 2 * w₂ d₂) := by
      intro d₁ d₂; push_cast; ring
    rw [h2]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hZ2_zero, mul_zero, add_zero]

private lemma U_moments {k : ℕ} (hk : 0 < k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let w : ℕ → ℝ := fun i => if i < k then r ^ i else 0
    let Z := (1 - r ^ k) / (1 - r)
    let μ := r / (1 - r) - (k : ℝ) * r ^ k / (1 - r ^ k)
    (∀ i, k ≤ i → w i = 0) ∧
    (∑ i ∈ Finset.range k, w i) = Z ∧
    (∑ i ∈ Finset.range k, (i : ℝ) * w i) = μ * Z ∧
    (∑ i ∈ Finset.range k, ((i : ℝ) - μ) ^ 2 * w i) ≤ (r / (1 - r) ^ 2) * Z := by
  intro w Z μ
  have hrk : r ^ k < 1 := pow_lt_one₀ hr0.le hr1 hk.ne'
  have h1r : 1 - r ≠ 0 := by linarith
  have h1rk : 1 - r ^ k ≠ 0 := by linarith
  have hw0 : ∀ i, k ≤ i → w i = 0 := fun i hi => if_neg (not_lt.mpr hi)
  have hZ : ∑ i ∈ Finset.range k, w i = Z := by
    have h1 : ∑ i ∈ Finset.range k, w i = ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
    rw [h1, geom_sum_eq hr1.ne k]
    dsimp only [Z]
    field_simp [h1r, show r - 1 ≠ 0 by linarith]; ring
  let F : ℝ → ℝ := fun x => ∑ i ∈ Finset.range k, x ^ i
  let G : ℝ → ℝ := fun x => (1 - x ^ k) / (1 - x)
  have hFG : F =ᶠ[nhds r] G := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr0 hr1) fun x hx => ?_
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hx1 : x ≠ 1 := by linarith [hx.2]
    dsimp [F, G]
    rw [geom_sum_eq hx1 k]
    field_simp [h1x, sub_ne_zero.mpr hx1]; ring
  have hF1 : HasDerivAt F (∑ i ∈ Finset.range k, (i : ℝ) * r ^ (i - 1)) r := by
    simpa [F] using HasDerivAt.fun_sum fun i _ => (hasDerivAt_id r).pow i
  have hG1 : HasDerivAt G ((-(k : ℝ) * r ^ (k - 1) * (1 - r) - (1 - r ^ k) * (-1)) / (1 - r) ^ 2) r := by
    have hnum : HasDerivAt (fun x : ℝ => 1 - x ^ k) (-(k : ℝ) * r ^ (k - 1)) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id r).fun_pow k)
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    exact hnum.fun_div hden h1r
  have hderiv1 : deriv F r = deriv G r := hFG.deriv_eq
  rw [hF1.deriv, hG1.deriv] at hderiv1
  have hM1 : ∑ i ∈ Finset.range k, (i : ℝ) * w i = μ * Z := by
    have h1 : ∑ i ∈ Finset.range k, (i : ℝ) * w i = r * ∑ i ∈ Finset.range k, (i : ℝ) * r ^ (i - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [w]
      rw [if_pos (Finset.mem_range.mp hi)]
      cases i with
      | zero => simp
      | succ i' => rw [Nat.succ_sub_one, pow_succ']; ring
    rw [h1, hderiv1]
    have hrk' : r * r ^ (k - 1) = r ^ k := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.succ_sub_one, pow_succ']
    dsimp only [μ, Z]
    field_simp [h1r, h1rk]
    rw [← hrk']
    ring
  have hF_eq_near : ∀ᶠ x in nhds r, F x ≠ 0 := by
    refine Filter.mem_of_superset (Ioo_mem_nhds hr0 hr1) fun x hx => ?_
    have h1le : 1 ≤ F x := by
      dsimp [F]
      have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
      have := Finset.single_le_sum (fun i _ => pow_nonneg hx.1.le i) h0
      simpa using this
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one h1le)
  have hderiv_eq : (fun x => x * deriv F x / F x) =ᶠ[nhds r]
      fun x => x / (1 - x) - (k : ℝ) * x ^ k / (1 - x ^ k) := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr0 hr1) fun x hx => ?_
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1x : 1 - x ≠ 0 := by linarith
    have hx1k : 1 - x ^ k ≠ 0 := by linarith [pow_lt_one₀ hx0.le hx1 hk.ne']
    have hFGx : F =ᶠ[nhds x] G := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy => ?_
      have h1y : 1 - y ≠ 0 := by linarith [hy.2]
      have hy1 : y ≠ 1 := by linarith [hy.2]
      dsimp [F, G]
      rw [geom_sum_eq hy1 k]
      field_simp [h1y, sub_ne_zero.mpr hy1]; ring
    have hFx : HasDerivAt F (∑ i ∈ Finset.range k, (i : ℝ) * x ^ (i - 1)) x := by
      simpa [F] using HasDerivAt.fun_sum fun i _ => (hasDerivAt_id x).pow i
    have hGx : HasDerivAt G ((-(k : ℝ) * x ^ (k - 1) * (1 - x) - (1 - x ^ k) * (-1)) / (1 - x) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => 1 - y ^ k) (-(k : ℝ) * x ^ (k - 1)) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).fun_pow k)
      have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      exact hnum.fun_div hden h1x
    have hFx_val : F x = (1 - x ^ k) / (1 - x) := by
      dsimp [F]
      rw [geom_sum_eq (by linarith : x ≠ 1) k]
      field_simp [h1x, show x - 1 ≠ 0 by linarith]; ring
    rw [hFGx.deriv_eq, hGx.deriv, hFx_val]
    have hxk' : x * x ^ (k - 1) = x ^ k := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.succ_sub_one, pow_succ']
    field_simp [h1x, hx1k]
    rw [← hxk']
    ring
  have hLHS_d : HasDerivAt (fun x => x * (∑ i ∈ Finset.range k, (i : ℝ) * x ^ (i - 1)) / F x)
      ((∑ i ∈ Finset.range k, ((i : ℝ) - μ) ^ 2 * w i) / (r * Z)) r := by
    have hnum_fn : (fun x => x * ∑ i ∈ Finset.range k, (i : ℝ) * x ^ (i - 1)) =
        fun x => ∑ i ∈ Finset.range k, (i : ℝ) * x ^ i := by
      ext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i with
      | zero => simp
      | succ i' => rw [Nat.succ_sub_one, pow_succ']; ring
    have hnum_d : HasDerivAt (fun x => x * ∑ i ∈ Finset.range k, (i : ℝ) * x ^ (i - 1))
        (∑ i ∈ Finset.range k, (i : ℝ) ^ 2 * r ^ (i - 1)) r := by
      rw [hnum_fn]
      have hs := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range k) =>
        ((hasDerivAt_id r).fun_pow i).const_mul (i : ℝ)
      refine hs.congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ => by simp only [id_eq]; ring
    have hF_ne : F r ≠ 0 := by
      have : F r = Z := by
        have := hFG.eq_of_nhds; exact this
      rw [this]; exact div_ne_zero h1rk h1r
    have hq := hnum_d.fun_div hF1 hF_ne
    refine hq.congr_deriv ?_
    have hFr : F r = Z := hFG.eq_of_nhds
    have hF1r : r * ∑ i ∈ Finset.range k, (i : ℝ) * r ^ (i - 1) = μ * Z := by
      rw [← hM1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [w]
      rw [if_pos (Finset.mem_range.mp hi)]
      cases i with
      | zero => simp
      | succ i' => rw [Nat.succ_sub_one, pow_succ']; ring
    have hnum2 : r * ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 * r ^ (i - 1) =
        ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [w]
      rw [if_pos (Finset.mem_range.mp hi)]
      cases i with
      | zero => simp
      | succ i' => rw [Nat.succ_sub_one, pow_succ']; ring
    have hexp2 : ∑ i ∈ Finset.range k, ((i : ℝ) - μ) ^ 2 * w i =
        ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 * w i - 2 * μ * (μ * Z) + μ ^ 2 * Z := by
      have : ∀ i : ℕ, ((i : ℝ) - μ) ^ 2 * w i = (i : ℝ) ^ 2 * w i - 2 * μ * ((i : ℝ) * w i) + μ ^ 2 * w i :=
        fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hZ, hM1]
    rw [hexp2, hFr, ← hnum2]
    have hFr' : (∑ i ∈ Finset.range k, (i : ℝ) * r ^ (i - 1)) = μ * Z / r := by
      rw [← hF1r]; field_simp [hr0.ne']
    rw [hFr']
    field_simp [hr0.ne', h1r, h1rk]
    ring
  have hLHS_eq : (fun x => x * deriv F x / F x) =ᶠ[nhds r]
      fun x => x * (∑ i ∈ Finset.range k, (i : ℝ) * x ^ (i - 1)) / F x := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hFx : HasDerivAt F (∑ i ∈ Finset.range k, (i : ℝ) * x ^ (i - 1)) x := by
      simpa [F] using HasDerivAt.fun_sum fun i _ => (hasDerivAt_id x).pow i
    dsimp only
    rw [hFx.deriv]
  have hRHS_d : HasDerivAt (fun x => x / (1 - x) - (k : ℝ) * x ^ k / (1 - x ^ k))
      (1 / (1 - r) ^ 2 - (k : ℝ) ^ 2 * r ^ (k - 1) / (1 - r ^ k) ^ 2) r := by
    have hd1 : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - r) ^ 2) r := by
      have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) r :=
        ((hasDerivAt_id r).const_sub 1).congr_deriv (by ring)
      refine ((hasDerivAt_id r).fun_div hden h1r).congr_deriv ?_
      simp only [id_eq]
      field_simp [h1r]; ring
    have hd2 : HasDerivAt (fun x : ℝ => (k : ℝ) * x ^ k / (1 - x ^ k))
        ((k : ℝ) ^ 2 * r ^ (k - 1) / (1 - r ^ k) ^ 2) r := by
      have hnum : HasDerivAt (fun x : ℝ => (k : ℝ) * x ^ k) ((k : ℝ) * ((k : ℝ) * r ^ (k - 1))) r :=
        (((hasDerivAt_id r).fun_pow k).const_mul (k : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      have hden : HasDerivAt (fun x : ℝ => 1 - x ^ k) (-(k : ℝ) * r ^ (k - 1)) r :=
        (((hasDerivAt_id r).fun_pow k).const_sub 1).congr_deriv (by simp only [id_eq]; ring)
      refine (hnum.fun_div hden h1rk).congr_deriv ?_
      field_simp [h1rk]; ring
    exact hd1.fun_sub hd2
  have hd_eq : (∑ i ∈ Finset.range k, ((i : ℝ) - μ) ^ 2 * w i) / (r * Z) =
      1 / (1 - r) ^ 2 - (k : ℝ) ^ 2 * r ^ (k - 1) / (1 - r ^ k) ^ 2 := by
    rw [← hLHS_d.deriv, ← hLHS_eq.deriv_eq, hderiv_eq.deriv_eq, hRHS_d.deriv]
  have hle : (∑ i ∈ Finset.range k, ((i : ℝ) - μ) ^ 2 * w i) / (r * Z) ≤ 1 / (1 - r) ^ 2 := by
    rw [hd_eq]
    have hnonneg : 0 ≤ (k : ℝ) ^ 2 * r ^ (k - 1) / (1 - r ^ k) ^ 2 := by positivity
    linarith
  have hZpos : 0 < r * Z := mul_pos hr0 (div_pos (sub_pos.mpr hrk) (sub_pos.mpr hr1))
  refine ⟨hw0, hZ, hM1, ?_⟩
  have hmul := (div_le_iff₀ hZpos).mp hle
  calc ∑ i ∈ Finset.range k, ((i : ℝ) - μ) ^ 2 * w i
      ≤ 1 / (1 - r) ^ 2 * (r * Z) := hmul
    _ = r / (1 - r) ^ 2 * Z := by ring

private lemma P_moments (k m : ℕ) (hk : 0 < k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let Z := ((1 - r ^ k) / (1 - r)) ^ m
    let μ := (m : ℝ) * (r / (1 - r) - (k : ℝ) * r ^ k / (1 - r ^ k))
    (∀ d, m * k + 1 ≤ d → (P_poly k m).coeff d * r ^ d = 0) ∧
    (∑ d ∈ Finset.range (m * k + 1), (P_poly k m).coeff d * r ^ d) = Z ∧
    (∑ d ∈ Finset.range (m * k + 1), (d : ℝ) * ((P_poly k m).coeff d * r ^ d)) = μ * Z ∧
    (∑ d ∈ Finset.range (m * k + 1), ((d : ℝ) - μ) ^ 2 * ((P_poly k m).coeff d * r ^ d)) ≤
      (m : ℝ) * (r / (1 - r) ^ 2) * Z := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, P_poly, pow_zero,
      coeff_one_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero, zero_pow two_ne_zero]
    refine ⟨fun d hd => ?_, trivial, trivial, le_rfl⟩
    cases d with
    | zero => omega
    | succ d' => simp [coeff_one]
  | succ m ih =>
    obtain ⟨hsupp_m, hZ_m, hM_m, hV_m⟩ := ih
    obtain ⟨hsupp_u, hZ_u, hM_u, hV_u⟩ := U_moments hk hr0 hr1
    let w₁ : ℕ → ℝ := fun d => (P_poly k m).coeff d * r ^ d
    let w₂ : ℕ → ℝ := fun i => if i < k then r ^ i else 0
    have hw_eq : ∀ d : ℕ, (P_poly k (m + 1)).coeff d * r ^ d =
        ∑ x ∈ Finset.antidiagonal d, w₁ x.1 * w₂ x.2 := by
      intro d
      rw [P_poly, pow_succ, ← P_poly, coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hxk : x.2 < k
      · have hUx : (U_poly k).coeff x.2 = 1 := by
          simp only [U_poly, finsetSum_coeff, coeff_X_pow]
          rw [Finset.sum_eq_single x.2]
          · simp
          · intro i _ hi; simp [hi.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr hxk) hmem
        simp only [w₁, w₂, if_pos hxk, hUx, mul_one]
        rw [← hx, pow_add]; ring
      · have hUx : (U_poly k).coeff x.2 = 0 := by
          simp only [U_poly, finsetSum_coeff, coeff_X_pow]
          exact Finset.sum_eq_zero fun i hi => by
            rw [if_neg (by rw [Finset.mem_range] at hi; omega)]
        simp [w₂, if_neg hxk, hUx]
    have hZ_u_pos : (1 - r ^ k) / (1 - r) ≠ 0 := by
      have hrk : r ^ k < 1 := pow_lt_one₀ hr0.le hr1 hk.ne'
      exact (div_pos (sub_pos.mpr hrk) (sub_pos.mpr hr1)).ne'
    have hZ_m_pos : ((1 - r ^ k) / (1 - r)) ^ m ≠ 0 := pow_ne_zero m hZ_u_pos
    have hZ_m_ne : (∑ d ∈ Finset.range (m * k + 1), w₁ d) ≠ 0 := by rw [hZ_m]; exact hZ_m_pos
    have hZ_u_ne : (∑ i ∈ Finset.range k, w₂ i) ≠ 0 := by rw [hZ_u]; exact hZ_u_pos
    have hsupp_m' : ∀ d, m * k + 1 ≤ d → w₁ d = 0 := hsupp_m
    obtain ⟨hsupp_c, hZ_c, hM_c, hV_c⟩ :=
      finite_conv_moments w₁ w₂ hsupp_m' hsupp_u hZ_m_ne hZ_u_ne
    simp_rw [← hw_eq] at hsupp_c hZ_c hM_c hV_c
    have hmk1 : m * k + 1 + k = (m + 1) * k + 1 := by ring
    rw [hmk1] at hsupp_c hZ_c hM_c hV_c
    refine ⟨hsupp_c, ?_, ?_, ?_⟩
    · rw [hZ_c, hZ_m, hZ_u, pow_succ]
    · rw [hM_c, hM_m, hZ_m, hM_u, hZ_u,
        mul_div_cancel_right₀ _ hZ_m_pos, mul_div_cancel_right₀ _ hZ_u_pos, pow_succ]
      push_cast; ring
    · have hμ_eq : (∑ d ∈ Finset.range (m * k + 1), (d : ℝ) * w₁ d) /
            (∑ d ∈ Finset.range (m * k + 1), w₁ d) +
          (∑ d ∈ Finset.range k, (d : ℝ) * w₂ d) / (∑ d ∈ Finset.range k, w₂ d) =
          ((m + 1 : ℕ) : ℝ) * (r / (1 - r) - (k : ℝ) * r ^ k / (1 - r ^ k)) := by
        rw [hM_m, hZ_m, hM_u, hZ_u,
          mul_div_cancel_right₀ _ hZ_m_pos, mul_div_cancel_right₀ _ hZ_u_pos]
        push_cast; ring
      rw [← hμ_eq, hV_c]
      have hdiv_m : (∑ d ∈ Finset.range (m * k + 1), (d : ℝ) * w₁ d) /
            (∑ d ∈ Finset.range (m * k + 1), w₁ d) =
          (m : ℝ) * (r / (1 - r) - (k : ℝ) * r ^ k / (1 - r ^ k)) := by
        rw [hM_m, hZ_m, mul_div_cancel_right₀ _ hZ_m_pos]
      have hdiv_u : (∑ d ∈ Finset.range k, (d : ℝ) * w₂ d) / (∑ d ∈ Finset.range k, w₂ d) =
          r / (1 - r) - (k : ℝ) * r ^ k / (1 - r ^ k) := by
        rw [hM_u, hZ_u, mul_div_cancel_right₀ _ hZ_u_pos]
      rw [hdiv_m, hdiv_u, hZ_m, hZ_u]
      have hV1 : _ ≤ (m : ℝ) * (r / (1 - r) ^ 2) * (((1 - r ^ k) / (1 - r)) ^ m) * ((1 - r ^ k) / (1 - r)) :=
        mul_le_mul_of_nonneg_right hV_m (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) (sub_nonneg.mpr hr1.le))
      have hV2 : _ ≤ (((1 - r ^ k) / (1 - r)) ^ m) * ((r / (1 - r) ^ 2) * ((1 - r ^ k) / (1 - r))) :=
        mul_le_mul_of_nonneg_left hV_u (pow_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) (sub_nonneg.mpr hr1.le)) m)
      exact (add_le_add hV1 hV2).trans_eq (by rw [pow_succ]; push_cast; ring)

private lemma a_coeff_moments (m : ℕ) (hm : 0 < m) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let k := 2 * m
    let F := ((1 - r ^ k) / (1 - r)) ^ m * (1 - r) ^ (-(m + 1 : ℤ))
    let μ := (k + 1 : ℝ) * r / (1 - r) - (m : ℝ) * (k : ℝ) * r ^ k / (1 - r ^ k)
    Summable (fun n : ℕ => a_coeff m n * r ^ n) ∧
    Summable (fun n : ℕ => (n : ℝ) * a_coeff m n * r ^ n) ∧
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * a_coeff m n * r ^ n) ∧
    (∑' n : ℕ, a_coeff m n * r ^ n) = F ∧
    (∑' n : ℕ, (n : ℝ) * a_coeff m n * r ^ n) = μ * F ∧
    (∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * a_coeff m n * r ^ n) ≤ ((k + 1 : ℝ) * r / (1 - r) ^ 2) * F := by
  intro k F μ
  let D := m * k + 1
  obtain ⟨hsupp_P, hZ_P, hM_P, hV_P⟩ := P_moments k m (by omega) hr0 hr1
  obtain ⟨hs0, heq0⟩ := qbinom_summable_and_eq m hr0.le hr1
  obtain ⟨hs1, heq1⟩ := qbinom_first_moment m hr0.le hr1
  obtain ⟨hs2, heq2⟩ := qbinom_second_moment m hr0.le hr1
  let wP : ℕ → ℝ := fun d => (P_poly k m).coeff d * r ^ d
  let wQ : ℕ → ℝ := fun s => (Nat.choose (s + m) m : ℝ) * r ^ s
  have ha_eq : ∀ n : ℕ, a_coeff m n * r ^ n =
      ∑ d ∈ Finset.range D, if d ≤ n then wP d * wQ (n - d) else 0 := by
    intro n
    rw [a_coeff, Finset.sum_mul]
    have hterm : ∀ d ∈ Finset.range (n + 1),
        (P_poly k m).coeff d * (Nat.choose (n - d + m) m : ℝ) * r ^ n =
          if d ≤ n then wP d * wQ (n - d) else 0 := by
      intro d hd
      rw [Finset.mem_range] at hd
      rw [if_pos (by omega)]
      simp only [wP, wQ]
      have hpow : r ^ n = r ^ d * r ^ (n - d) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : d ≤ n)]
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hDn : D ≤ n + 1
    · rw [← Finset.sum_subset (Finset.range_mono hDn)]
      intro d _ hdD
      rw [Finset.mem_range, not_lt] at hdD
      split_ifs with hdn
      · simp [wP, hsupp_P d (by omega : m * k + 1 ≤ d)]
      · rfl
    · rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ D))]
      intro d _ hdn
      rw [Finset.mem_range, not_lt] at hdn
      rw [if_neg (by omega)]
  have hshift_sum : ∀ (d : ℕ) (g : ℕ → ℝ), Summable g →
      Summable (fun n : ℕ => if d ≤ n then g (n - d) else 0) ∧
      (∑' n : ℕ, if d ≤ n then g (n - d) else 0) = ∑' s : ℕ, g s := by
    intro d g hg
    have hs' : Summable (fun n : ℕ => if d ≤ n then g (n - d) else 0) := by
      rw [← summable_nat_add_iff d]
      refine hg.congr fun s => ?_
      simp
    refine ⟨hs', ?_⟩
    rw [← hs'.sum_add_tsum_nat_add d]
    have h0 : ∑ n ∈ Finset.range d, (if d ≤ n then g (n - d) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => if_neg (not_le.mpr (Finset.mem_range.mp hn))
    rw [h0, zero_add]
    refine tsum_congr fun s => by simp
  have hsumm_gen : ∀ (f : ℕ → ℝ)
      (hf : ∀ d : ℕ, Summable (fun s : ℕ => f (d + s) * wQ s)),
      Summable (fun n : ℕ => f n * (a_coeff m n * r ^ n)) ∧
      (∑' n : ℕ, f n * (a_coeff m n * r ^ n)) =
        ∑ d ∈ Finset.range D, wP d * ∑' s : ℕ, f (d + s) * wQ s := by
    intro f hf
    have hterm : ∀ n : ℕ, f n * (a_coeff m n * r ^ n) =
        ∑ d ∈ Finset.range D, if d ≤ n then wP d * (f (d + (n - d)) * wQ (n - d)) else 0 := by
      intro n
      rw [ha_eq n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hdn
      · rw [Nat.add_sub_cancel' hdn]; ring
      · rw [mul_zero]
    have hsumm_d : ∀ d ∈ Finset.range D,
        Summable (fun n : ℕ => if d ≤ n then wP d * (f (d + (n - d)) * wQ (n - d)) else 0) := by
      intro d _
      have hs := (hshift_sum d (fun s => wP d * (f (d + s) * wQ s)) ((hf d).mul_left (wP d))).1
      refine hs.congr fun n => ?_
      split_ifs <;> rfl
    have hsumm_tot : Summable (fun n : ℕ => f n * (a_coeff m n * r ^ n)) := by
      simp_rw [hterm]
      exact summable_sum hsumm_d
    refine ⟨hsumm_tot, ?_⟩
    simp_rw [hterm]
    have htsum_fin : ∀ (s : Finset ℕ) (G : ℕ → ℕ → ℝ),
        (∀ d ∈ s, Summable (G d)) →
        (∑' n : ℕ, ∑ d ∈ s, G d n) = ∑ d ∈ s, ∑' n : ℕ, G d n := by
      intro s G hG
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert d s hds ih =>
        have hsum_s : Summable (fun n : ℕ => ∑ d' ∈ s, G d' n) :=
          summable_sum fun d' hd' => hG d' (Finset.mem_insert_of_mem hd')
        have hGd : Summable (G d) := hG d (Finset.mem_insert_self d s)
        simp_rw [Finset.sum_insert hds]
        rw [hGd.tsum_add hsum_s, ih fun d' hd' => hG d' (Finset.mem_insert_of_mem hd')]
    rw [htsum_fin (Finset.range D) _ hsumm_d]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsd := (hshift_sum d (fun s => wP d * (f (d + s) * wQ s)) ((hf d).mul_left (wP d))).2
    rw [hsd, tsum_mul_left]
  obtain ⟨hsa0_1, hts0⟩ := hsumm_gen (fun _ => (1 : ℝ)) (fun d => by simpa using hs0)
  have hsa0 : Summable (fun n : ℕ => a_coeff m n * r ^ n) := hsa0_1.congr fun n => one_mul _
  have hts0' : ∑' n : ℕ, a_coeff m n * r ^ n = F := by
    have h1 : (∑' n : ℕ, a_coeff m n * r ^ n) = ∑' n : ℕ, 1 * (a_coeff m n * r ^ n) :=
      tsum_congr fun n => (one_mul _).symm
    rw [h1, hts0]
    simp only [one_mul, ← Finset.sum_mul]
    rw [show ∑ d ∈ Finset.range D, wP d = ((1 - r ^ k) / (1 - r)) ^ m from hZ_P,
      show ∑' s : ℕ, wQ s = (1 - r) ^ (-(m + 1 : ℤ)) from heq0]
  have hsa1_gen := hsumm_gen (fun n => (n : ℝ)) fun d => by
    have h1 : (fun s : ℕ => ((d + s : ℕ) : ℝ) * wQ s) =
        fun s : ℕ => (d : ℝ) * wQ s + (s : ℝ) * wQ s := by
      ext s; push_cast; ring
    rw [h1]
    have hs1' : Summable (fun s : ℕ => (s : ℝ) * wQ s) := by simpa [wQ, mul_assoc] using hs1
    exact (hs0.mul_left _).add hs1'
  have hsa1 : Summable (fun n : ℕ => (n : ℝ) * a_coeff m n * r ^ n) := by
    refine hsa1_gen.1.congr fun n => by ring
  have hts1 : ∑' n : ℕ, (n : ℝ) * a_coeff m n * r ^ n = μ * F := by
    have h := hsa1_gen.2
    have hrew : (∑' n : ℕ, (n : ℝ) * a_coeff m n * r ^ n) =
        ∑' n : ℕ, (n : ℝ) * (a_coeff m n * r ^ n) := tsum_congr fun n => by ring
    rw [hrew, h]
    have hinner : ∀ d ∈ Finset.range D,
        wP d * (∑' s : ℕ, ((d + s : ℕ) : ℝ) * wQ s) =
          (d : ℝ) * wP d * (1 - r) ^ (-(m + 1 : ℤ)) +
          wP d * (((m + 1 : ℝ) * r / (1 - r)) * (1 - r) ^ (-(m + 1 : ℤ))) := by
      intro d _
      have h1 : (fun s : ℕ => ((d + s : ℕ) : ℝ) * wQ s) =
          fun s : ℕ => (d : ℝ) * wQ s + (s : ℝ) * wQ s := by
        ext s; push_cast; ring
      have hs1' : Summable (fun s : ℕ => (s : ℝ) * wQ s) := by simpa [wQ, mul_assoc] using hs1
      have hq1 : ∑' s : ℕ, (s : ℝ) * wQ s = ((m + 1 : ℝ) * r / (1 - r)) * (1 - r) ^ (-(m + 1 : ℤ)) := by
        simpa [wQ, mul_assoc] using heq1
      have hq0 : ∑' s : ℕ, wQ s = (1 - r) ^ (-(m + 1 : ℤ)) := by
        simpa [wQ] using heq0
      rw [h1, (hs0.mul_left _).tsum_add hs1', tsum_mul_left, hq0, hq1]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hM_P, hZ_P]
    dsimp only [μ, F, k]
    have h1r : 1 - r ≠ 0 := by linarith
    have h1rk : 1 - r ^ (2 * m) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 2 * m ≠ 0)]
    field_simp [h1r, h1rk]
    push_cast; ring
  let μP := (m : ℝ) * (r / (1 - r) - (k : ℝ) * r ^ k / (1 - r ^ k))
  let μQ := (m + 1 : ℝ) * r / (1 - r)
  have hμ_split : μ = μP + μQ := by
    dsimp only [μ, μP, μQ, k]
    push_cast; ring
  have hsa2_gen := hsumm_gen (fun n => (n : ℝ) ^ 2) fun d => by
    have hs1' : Summable (fun s : ℕ => (s : ℝ) * wQ s) := by simpa [wQ, mul_assoc] using hs1
    have hs2' : Summable (fun s : ℕ => (s : ℝ) ^ 2 * wQ s) := by simpa [wQ, mul_assoc] using hs2
    have h1 : (fun s : ℕ => ((d + s : ℕ) : ℝ) ^ 2 * wQ s) =
        fun s : ℕ => ((d : ℝ) ^ 2 * wQ s + 2 * (d : ℝ) * ((s : ℝ) * wQ s)) + (s : ℝ) ^ 2 * wQ s := by
      ext s; push_cast; ring
    rw [h1]
    exact ((hs0.mul_left _).add (hs1'.mul_left _)).add hs2'
  have hsa2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * a_coeff m n * r ^ n) :=
    hsa2_gen.1.congr fun n => by ring
  have hcent_gen := hsumm_gen (fun n => ((n : ℝ) - μ) ^ 2) fun d => by
    have hs1' : Summable (fun s : ℕ => (s : ℝ) * wQ s) := by simpa [wQ, mul_assoc] using hs1
    have hs2' : Summable (fun s : ℕ => (s : ℝ) ^ 2 * wQ s) := by simpa [wQ, mul_assoc] using hs2
    have h1 : (fun s : ℕ => (((d + s : ℕ) : ℝ) - μ) ^ 2 * wQ s) =
        fun s : ℕ => (((d : ℝ) - μ) ^ 2 * wQ s + 2 * ((d : ℝ) - μ) * ((s : ℝ) * wQ s)) +
          (s : ℝ) ^ 2 * wQ s := by
      ext s; push_cast; ring
    rw [h1]
    exact ((hs0.mul_left _).add (hs1'.mul_left _)).add hs2'
  have hcent_le : ∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * a_coeff m n * r ^ n ≤
      ((k + 1 : ℝ) * r / (1 - r) ^ 2) * F := by
    have hrew : (∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * a_coeff m n * r ^ n) =
        ∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * (a_coeff m n * r ^ n) := tsum_congr fun n => by ring
    rw [hrew, hcent_gen.2]
    have hs1' : Summable (fun s : ℕ => (s : ℝ) * wQ s) := by simpa [wQ, mul_assoc] using hs1
    have hs2' : Summable (fun s : ℕ => (s : ℝ) ^ 2 * wQ s) := by simpa [wQ, mul_assoc] using hs2
    have hq0 : ∑' s : ℕ, wQ s = (1 - r) ^ (-(m + 1 : ℤ)) := by simpa [wQ] using heq0
    have hq1 : ∑' s : ℕ, (s : ℝ) * wQ s = μQ * (1 - r) ^ (-(m + 1 : ℤ)) := by
      simpa [wQ, mul_assoc, μQ] using heq1
    have hq2 : ∑' s : ℕ, ((s : ℝ) - μQ) ^ 2 * wQ s =
        ((m + 1 : ℝ) * r / (1 - r) ^ 2) * (1 - r) ^ (-(m + 1 : ℤ)) := by
      simpa [wQ, mul_assoc, μQ] using heq2
    have hinner : ∀ d ∈ Finset.range D,
        wP d * (∑' s : ℕ, (((d + s : ℕ) : ℝ) - μ) ^ 2 * wQ s) =
          (((d : ℝ) - μP) ^ 2 * wP d) * (1 - r) ^ (-(m + 1 : ℤ)) +
          2 * (((d : ℝ) - μP) * wP d) * (∑' s : ℕ, ((s : ℝ) - μQ) * wQ s) +
          wP d * (∑' s : ℕ, ((s : ℝ) - μQ) ^ 2 * wQ s) := by
      intro d _
      have hs_lin : Summable (fun s : ℕ => ((s : ℝ) - μQ) * wQ s) :=
        (hs1'.sub (hs0.mul_left μQ)).congr fun s => by ring
      have hs_quad : Summable (fun s : ℕ => ((s : ℝ) - μQ) ^ 2 * wQ s) :=
        ((hs2'.sub (hs1'.mul_left (2 * μQ))).add (hs0.mul_left (μQ ^ 2))).congr fun s => by ring
      have hexp : (fun s : ℕ => (((d + s : ℕ) : ℝ) - μ) ^ 2 * wQ s) =
          fun s : ℕ => (((d : ℝ) - μP) ^ 2 * wQ s + 2 * ((d : ℝ) - μP) * (((s : ℝ) - μQ) * wQ s)) +
            ((s : ℝ) - μQ) ^ 2 * wQ s := by
        ext s; rw [hμ_split]; push_cast; ring
      rw [hexp, ((hs0.mul_left _).add (hs_lin.mul_left _)).tsum_add hs_quad,
        (hs0.mul_left _).tsum_add (hs_lin.mul_left _), tsum_mul_left, tsum_mul_left, hq0]
      ring
    have hQ1_zero : ∑' s : ℕ, ((s : ℝ) - μQ) * wQ s = 0 := by
      have hsub : (fun s : ℕ => ((s : ℝ) - μQ) * wQ s) =
          fun s : ℕ => (s : ℝ) * wQ s - μQ * wQ s :=
        funext fun s : ℕ => by ring
      rw [hsub, hs1'.tsum_sub (hs0.mul_left μQ), tsum_mul_left, hq1, hq0, sub_self]
    rw [Finset.sum_congr rfl hinner]
    simp_rw [hQ1_zero, mul_zero, add_zero]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hq2, hZ_P]
    have hP_nonneg : 0 ≤ ((1 - r ^ k) / (1 - r)) ^ m :=
      pow_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) (sub_nonneg.mpr hr1.le)) m
    have hQ_nonneg : 0 ≤ (1 - r) ^ (-(m + 1 : ℤ)) := zpow_nonneg (sub_nonneg.mpr hr1.le) _
    have h1 := mul_le_mul_of_nonneg_right hV_P hQ_nonneg
    have hle : _ ≤ (m : ℝ) * (r / (1 - r) ^ 2) * ((1 - r ^ k) / (1 - r)) ^ m * (1 - r) ^ (-(m + 1 : ℤ)) +
        ((1 - r ^ k) / (1 - r)) ^ m * (((m + 1 : ℝ) * r / (1 - r) ^ 2) * (1 - r) ^ (-(m + 1 : ℤ))) :=
      add_le_add h1 le_rfl
    refine hle.trans_eq ?_
    dsimp only [F, k]
    push_cast; ring
  exact ⟨hsa0, hsa1, hsa2, hts0', hts1, hcent_le⟩

/-! ### Part 3: Saddle-Point Calculus & Asymptotic Limit -/

private noncomputable def gSaddle (t : ℝ) : ℝ :=
  1 / t - 1 / (2 * (Real.exp t - 1))

private lemma exp_sub_inv_exp_ge (t : ℝ) (ht : 0 ≤ t) :
    t ≤ Real.exp (t / 2) - Real.exp (-t / 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (x / 2) - Real.exp (-x / 2) - x
  have hderiv : ∀ x, HasDerivAt f ((Real.exp (x / 2) + Real.exp (-x / 2)) / 2 - 1) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (y / 2)) (Real.exp (x / 2) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).exp.congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (Real.exp (-x / 2) * (-1 / 2)) x := by
      have hfun : (fun y : ℝ => Real.exp (-y / 2)) = fun y => Real.exp (y * (-1 / 2)) := by
        ext y; ring_nf
      rw [hfun]
      exact (((hasDerivAt_id x).mul_const (-1 / 2)).exp).congr_deriv
        (by simp only [id_eq]; rw [show x * (-1 / 2) = -x / 2 by ring]; ring)
    exact ((h1.sub h2).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).hasDerivWithinAt) fun x _ => ?_
    have hsq : 0 ≤ (Real.exp (x / 4) - Real.exp (-x / 4)) ^ 2 := sq_nonneg _
    have hid : Real.exp (x / 2) + Real.exp (-x / 2) - 2 =
        (Real.exp (x / 4) - Real.exp (-x / 4)) ^ 2 := by
      rw [sub_sq, sq, sq, mul_assoc (2 : ℝ), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        show x / 4 + x / 4 = x / 2 by ring, show -x / 4 + -x / 4 = -x / 2 by ring,
        show x / 4 + -x / 4 = 0 by ring, Real.exp_zero]
      ring
    linarith
  have h0 : f 0 = 0 := by simp [f]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  rw [h0] at hge
  linarith [hge]

private lemma gSaddle_strictAntiOn : StrictAntiOn gSaddle (Set.Ioi 0) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt gSaddle
      (-(1 / t ^ 2) + Real.exp t / (2 * (Real.exp t - 1) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hexp : Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht]
    have hd1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id t) ht0).congr_deriv ?_
      simp only [id_eq]; ring
    have hd2 : HasDerivAt (fun x : ℝ => 1 / (2 * (Real.exp x - 1)))
        (-(Real.exp t / (2 * (Real.exp t - 1) ^ 2))) t := by
      have hden : HasDerivAt (fun x : ℝ => 2 * (Real.exp x - 1)) (2 * Real.exp t) t :=
        (((hasDerivAt_id t).exp.sub_const 1).const_mul 2).congr_deriv (by simp only [id_eq]; ring)
      refine ((hasDerivAt_const t (1 : ℝ)).fun_div hden (mul_ne_zero two_ne_zero hexp)).congr_deriv ?_
      field_simp [hexp]; ring
    exact (hd1.fun_sub hd2).congr_deriv (by ring)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht0 : (0 : ℝ) < t := interior_subset ht
  have hexp : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
  have hsinh := exp_sub_inv_exp_ge t ht0.le
  have hsq : t ^ 2 ≤ (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 :=
    pow_le_pow_left₀ ht0.le hsinh 2
  have hid : Real.exp t * (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 = (Real.exp t - 1) ^ 2 := by
    have hsq_id : (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 = Real.exp t + Real.exp (-t) - 2 := by
      rw [sub_sq, sq, sq, mul_assoc (2 : ℝ), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        show t / 2 + t / 2 = t by ring, show -t / 2 + -t / 2 = -t by ring,
        show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
      ring
    calc Real.exp t * (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2
        = Real.exp t * (Real.exp t + Real.exp (-t) - 2) := by rw [hsq_id]
      _ = Real.exp t ^ 2 + Real.exp t * Real.exp (-t) - 2 * Real.exp t := by ring
      _ = Real.exp t ^ 2 + 1 - 2 * Real.exp t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (Real.exp t - 1) ^ 2 := by ring
  have hcomp : t ^ 2 * Real.exp t < 2 * (Real.exp t - 1) ^ 2 := by
    have h1 : t ^ 2 * Real.exp t ≤ (Real.exp t - 1) ^ 2 := by
      rw [← hid, mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos t).le
    have h2 : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos hexp
    linarith
  have hdenom : 0 < 2 * t ^ 2 * (Real.exp t - 1) ^ 2 := by positivity
  have hrew : -(1 / t ^ 2) + Real.exp t / (2 * (Real.exp t - 1) ^ 2) =
      (t ^ 2 * Real.exp t - 2 * (Real.exp t - 1) ^ 2) / (2 * t ^ 2 * (Real.exp t - 1) ^ 2) := by
    field_simp [ht0.ne', hexp.ne']; ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hcomp) hdenom

private lemma saddleObj_bddBelow {α : ℝ} (hα : 0 < α) :
    BddBelow (saddleObj α '' Set.Ioi 0) := by
  refine ⟨min (-(1 / 2 : ℝ) * Real.log 2) ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-1)) - Real.log (2 / α)), ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := ht
  dsimp only [saddleObj]
  by_cases ht1 : t < 1
  · refine (min_le_left _ _).trans ?_
    have hexp : 1 - Real.exp (-t) ≥ t / (1 + t) := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h2 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      rw [h2, ge_iff_le]
      have hdiv : t / (1 + t) = 1 - 1 / (1 + t) := by
        have hne : 1 + t ≠ 0 := by linarith
        field_simp [hne]
        ring
      rw [hdiv, sub_le_sub_iff_left, one_div]
      exact inv_anti₀ (by linarith) h1
    have hlog1 : Real.log (t / (1 + t)) ≤ Real.log (1 - Real.exp (-t)) :=
      Real.log_le_log (div_pos ht_pos (by linarith)) hexp
    have hlog2 : Real.log (t / (1 + t)) = Real.log t - Real.log (1 + t) :=
      Real.log_div ht_pos.ne' (by linarith)
    have hlog3 : Real.log (1 + t) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht1.le
    have hpos : 0 ≤ α * t := mul_nonneg hα.le ht_pos.le
    linarith
  · push Not at ht1
    refine (min_le_right _ _).trans ?_
    have h1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ -1)]
    have hlog1 : Real.log (1 - Real.exp (-1)) ≤ Real.log (1 - Real.exp (-t)) :=
      Real.log_le_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) h1
    have hlogt : Real.log (α / 2 * t) ≤ α / 2 * t - 1 := by
      linarith [Real.log_le_sub_one_of_pos (mul_pos (div_pos hα two_pos) ht_pos)]
    have hlogt2 : Real.log (α / 2 * t) = Real.log (α / 2) + Real.log t :=
      Real.log_mul (div_pos hα two_pos).ne' ht_pos.ne'
    have hlog_inv : -Real.log (2 / α) = Real.log (α / 2) := by
      rw [← Real.log_inv, inv_div]
    have h_half : α / 2 * t ≤ α * t := by nlinarith
    linarith

private lemma saddleObj_min {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ t_star : ℝ, 0 < t_star ∧ gSaddle t_star = α ∧ c α = saddleObj α t_star := by
  have hg1 : 1 / 2 ≤ gSaddle 1 := by
    have h1 : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : 1 / (2 * (Real.exp 1 - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    dsimp [gSaddle]; linarith
  have hg2 : gSaddle (2 / α) ≤ α / 2 := by
    have ht2 : 0 < 2 / α := div_pos two_pos hα0
    have hexp : 0 < 1 / (2 * (Real.exp (2 / α) - 1)) := by
      have : 1 < Real.exp (2 / α) := Real.one_lt_exp_iff.mpr ht2
      positivity
    dsimp [gSaddle]
    rw [one_div_div]
    linarith
  have hcont : ContinuousOn gSaddle (Set.Icc 1 (2 / α)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hexp : Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [ht.1] : 0 < t)]
    have h_id : ContinuousAt (fun x : ℝ => x) t := continuousAt_id
    have h_one : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t := continuousAt_const
    have h_two : ContinuousAt (fun _ : ℝ => (2 : ℝ)) t := continuousAt_const
    have h_exp : ContinuousAt (fun x : ℝ => Real.exp x) t := Real.continuous_exp.continuousAt
    exact ((h_one.div h_id ht0).sub
      (h_one.div (h_two.mul (h_exp.sub h_one)) (mul_ne_zero two_ne_zero hexp))).continuousWithinAt
  have hα_mem : α ∈ Set.Icc (gSaddle (2 / α)) (gSaddle 1) := ⟨hg2.trans (by linarith), hα1.le.trans hg1⟩
  have hivt := intermediate_value_Icc' (by rw [le_div_iff₀ hα0]; linarith : (1 : ℝ) ≤ 2 / α) hcont hα_mem
  obtain ⟨t_star, ht_mem, ht_eq⟩ := hivt
  have ht_pos : 0 < t_star := by linarith [ht_mem.1]
  have hd_sad : ∀ t : ℝ, 0 < t → HasDerivAt (saddleObj α) (α - gSaddle t) t := by
    intro t ht
    have h1et : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hd_log : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
        (Real.exp (-t) / (1 - Real.exp (-t))) t := by
      have hexp_neg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
      have hinner : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t :=
        (hexp_neg.const_sub 1).congr_deriv (by ring)
      exact hinner.log h1et.ne'
    have h_eq : Real.exp (-t) / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) := by
      have hexp0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hexp1 : Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht]
      rw [Real.exp_neg]
      field_simp [hexp0, hexp1]
    have hd_all := (((hasDerivAt_id t).const_mul α).add (hd_log.const_mul (1 / 2 : ℝ))).sub
      ((hasDerivAt_id t).log ht.ne')
    refine hd_all.congr_deriv ?_
    have hexp1 : Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht]
    rw [h_eq]
    dsimp [gSaddle]
    field_simp [ht.ne', hexp1]
    ring
  have hmin : ∀ t : ℝ, 0 < t → saddleObj α t_star ≤ saddleObj α t := by
    intro t ht
    rcases le_total t t_star with hle | hle
    · have hanti : AntitoneOn (saddleObj α) (Set.Ioc 0 t_star) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 t_star)
          (fun x hx => (hd_sad x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hd_sad x (interior_subset hx).1).hasDerivWithinAt) fun x hx => ?_
        have hx_mem : x ∈ Set.Ioc 0 t_star := interior_subset hx
        have hgt : α ≤ gSaddle x := by
          rw [← ht_eq]
          exact (gSaddle_strictAntiOn.antitoneOn hx_mem.1 ht_pos hx_mem.2)
        linarith
      exact hanti ⟨ht, hle⟩ ⟨ht_pos, le_rfl⟩ hle
    · have hmono : MonotoneOn (saddleObj α) (Set.Ici t_star) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t_star)
          (fun x hx => (hd_sad x (lt_of_lt_of_le ht_pos hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hd_sad x (lt_of_lt_of_le ht_pos (interior_subset hx))).hasDerivWithinAt) fun x hx => ?_
        have hx_mem : x ∈ Set.Ici t_star := interior_subset hx
        have hlt : gSaddle x ≤ α := by
          rw [← ht_eq]
          exact (gSaddle_strictAntiOn.antitoneOn ht_pos (lt_of_lt_of_le ht_pos hx_mem) hx_mem)
        linarith
      exact hmono (Set.mem_Ici.mpr le_rfl) hle hle
  have hc : c α = saddleObj α t_star := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (saddleObj_bddBelow hα0) ⟨t_star, ht_pos, rfl⟩
    · refine le_csInf ⟨saddleObj α t_star, ⟨t_star, ht_pos, rfl⟩⟩ ?_
      rintro y ⟨t, ht, rfl⟩
      exact hmin t ht
  exact ⟨t_star, ht_pos, ht_eq, hc⟩

private lemma tendsto_mul_one_sub_exp_div (t : ℝ) :
    Tendsto (fun m : ℕ => (2 * (m : ℝ)) * (1 - Real.exp (-t / (2 * (m : ℝ))))) atTop (nhds t) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-t * x)) t 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (-t)).exp).const_sub 1
    refine h.congr_deriv ?_
    simp
  have hslope := hd.tendsto_slope_zero
  have hinv : Tendsto (fun m : ℕ => (2 * (m : ℝ))⁻¹) atTop (nhdsWithin 0 ({0}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have hcomp := hslope.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (2 * (m : ℝ)) ≠ 0 := by positivity
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  rw [mul_zero, Real.exp_zero, sub_self, sub_zero, inv_inv, div_eq_mul_inv]

private lemma tendsto_log_one_sub_exp_div (t : ℝ) (ht : 0 < t) :
    Tendsto (fun m : ℕ => Real.log ((2 * (m : ℝ)) * (1 - Real.exp (-t / (2 * (m : ℝ))))))
      atTop (nhds (Real.log t)) :=
  (Real.continuousAt_log ht.ne').tendsto.comp (tendsto_mul_one_sub_exp_div t)

private lemma tendsto_log_nat_div :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (nhds 0) := by
  have hle : ∀ᶠ k : ℕ in atTop, 0 ≤ Real.log (k : ℝ) / (k : ℝ) ∧
      Real.log (k : ℝ) / (k : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
    have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hlog_sq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      have hmul : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := (Real.mul_self_sqrt hk0.le).symm
      conv_lhs => rw [hmul]
      rw [Real.log_mul hs0.ne' hs0.ne', two_mul]
    have hlog_le : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hs0]
    have hdiv : Real.log (k : ℝ) / (k : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
      calc Real.log (k : ℝ) / (k : ℝ)
          ≤ (2 * Real.sqrt (k : ℝ)) / (k : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hk0.le
        _ = (2 * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
              rw [Real.mul_self_sqrt hk0.le]
        _ = 2 / Real.sqrt (k : ℝ) := by field_simp [hs0.ne']
    exact ⟨div_nonneg hlog0 hk0.le, hdiv⟩
  have h2sqrt : Tendsto (fun k : ℕ => 2 / Real.sqrt (k : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N * N + 1, fun k hk => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq : (N : ℝ) ^ 2 < (Real.sqrt (k : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hk_pos.le]
      exact_mod_cast (by nlinarith : N ^ 2 < k)
    have hNN : (N : ℝ) < Real.sqrt (k : ℝ) := lt_of_pow_lt_pow_left₀ 2 hs_pos.le hsq
    have hbound : 2 / Real.sqrt (k : ℝ) < ε := by
      rw [div_lt_iff₀ hs_pos]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg two_pos.le hs_pos.le)]
    exact hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sqrt
    (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)

private noncomputable def F_saddle (m : ℕ) (t : ℝ) : ℝ :=
  let r := Real.exp (-t / (2 * (m : ℝ)))
  ((1 - r ^ (2 * m)) / (1 - r)) ^ m * (1 - r) ^ (-(m + 1 : ℤ))

private lemma log_F_saddle_eq {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    let k := 2 * (m : ℝ)
    let r := Real.exp (-t / k)
    0 < F_saddle m t ∧
    Real.log (F_saddle m t) / k - Real.log k =
      (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) -
        ((k + 1) / k) * Real.log (k * (1 - r)) + Real.log k / k := by
  intro k r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk_pos : 0 < k := by positivity
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hk_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hrk : r ^ (2 * m) = Real.exp (-t) := by
    dsimp only [r, k]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hm_pos.ne']
  have h1et_pos : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hF_pos : 0 < F_saddle m t := by
    dsimp only [F_saddle]
    rw [show Real.exp (-t / (2 * (m : ℝ))) = r by rfl, hrk]
    exact mul_pos (pow_pos (div_pos h1et_pos h1r_pos) m) (zpow_pos h1r_pos _)
  refine ⟨hF_pos, ?_⟩
  have hlogF : Real.log (F_saddle m t) =
      (m : ℝ) * Real.log (1 - Real.exp (-t)) - (k + 1) * Real.log (1 - r) := by
    dsimp only [F_saddle]
    rw [show Real.exp (-t / (2 * (m : ℝ))) = r by rfl, hrk]
    rw [Real.log_mul (pow_pos (div_pos h1et_pos h1r_pos) m).ne' (zpow_pos h1r_pos _).ne',
      Real.log_pow, Real.log_div h1et_pos.ne' h1r_pos.ne', Real.log_zpow]
    push_cast [k]
    ring
  have hlog_kr : Real.log (k * (1 - r)) = Real.log k + Real.log (1 - r) :=
    Real.log_mul hk_pos.ne' h1r_pos.ne'
  have hlog1r : Real.log (1 - r) = Real.log (k * (1 - r)) - Real.log k := by linarith
  rw [hlogF, hlog1r]
  dsimp only [k]
  field_simp [hm_pos.ne']
  ring

private lemma tendsto_log_F_saddle {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => Real.log (F_saddle m t) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ)))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t)) := by
  have h_even : Tendsto (fun m : ℕ => Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) atTop (nhds 0) := by
    have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
    refine (tendsto_log_nat_div.comp h2).congr fun m => by simp [Function.comp_apply, Nat.cast_mul]
  have hk_ratio : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * (m : ℝ))) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (2 * (m : ℝ))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (2 * (m : ℝ)) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
    field_simp [hm0]
  have hlim : Tendsto (fun m : ℕ => (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) -
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) *
        Real.log ((2 * (m : ℝ)) * (1 - Real.exp (-t / (2 * (m : ℝ))))) +
      Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) atTop
      (nhds ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t)) := by
    have hc : Tendsto (fun _ : ℕ => (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t))) atTop
        (nhds ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)))) := tendsto_const_nhds
    have h := (hc.sub (hk_ratio.mul (tendsto_log_one_sub_exp_div t ht))).add h_even
    simpa [one_mul, add_zero] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact ((log_F_saddle_eq hm ht).2).symm

private lemma tendsto_saddle_upper {α t ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      Real.log (S α m) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ)) ≤ saddleObj α t + ε := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (2 * α))
  have hF_ev := (tendsto_log_F_saddle ht).eventually (eventually_le_nhds (by linarith :
    (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t <
      (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t + ε))
  filter_upwards [hF_ev, eventually_ge_atTop (max N0 1)] with m hmF hm_ge
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm_ge)
  have hmN0 : N0 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_floor : 1 ≤ α * (2 * (m : ℝ)) := by
    have h1 : 1 / (2 * α) < (m : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hmN0)
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  let N := Nat.floor (α * (2 * (m : ℝ)) ^ 2)
  let M := N - 2 * m
  let r := Real.exp (-t / (2 * (m : ℝ)))
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hk_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hk_pos)
  have hS_eq : S α m = a_coeff m M := S_eq_a_coeff hα0 hα1 hm_floor
  have hS_pos : 0 < S α m := by rw [hS_eq]; exact a_coeff_pos m M hm_pos
  obtain ⟨hsa0, _, _, hts0, _, _⟩ := a_coeff_moments m hm_pos hr0 hr1
  have hF_eq : ((1 - r ^ (2 * m)) / (1 - r)) ^ m * (1 - r) ^ (-(m + 1 : ℤ)) = F_saddle m t := rfl
  rw [hF_eq] at hts0
  have hterm_le : S α m * r ^ M ≤ F_saddle m t := by
    rw [hS_eq, ← hts0]
    exact hsa0.le_tsum M fun n _ => mul_nonneg (a_coeff_pos m n hm_pos).le (pow_nonneg hr0.le n)
  have hlog_le : Real.log (S α m) + (M : ℝ) * (-t / (2 * (m : ℝ))) ≤ Real.log (F_saddle m t) := by
    have h1 := Real.log_le_log (mul_pos hS_pos (pow_pos hr0 M)) hterm_le
    rw [Real.log_mul hS_pos.ne' (pow_pos hr0 M).ne', Real.log_pow, Real.log_exp] at h1
    exact h1
  have hdiv_le : Real.log (S α m) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ)) ≤
      (Real.log (F_saddle m t) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ))) +
        ((M : ℝ) / (2 * (m : ℝ)) ^ 2) * t := by
    have h := div_le_div_of_nonneg_right hlog_le hk_pos.le
    rw [add_div] at h
    have hident : (M : ℝ) * (-t / (2 * (m : ℝ))) / (2 * (m : ℝ)) =
        -(((M : ℝ) / (2 * (m : ℝ)) ^ 2) * t) := by
      field_simp [hm_real.ne']
    linarith
  have hM_le : ((M : ℝ) / (2 * (m : ℝ)) ^ 2) * t ≤ α * t := by
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (2 * m)
    have hN_le : (N : ℝ) ≤ α * (2 * (m : ℝ)) ^ 2 := Nat.floor_le (by positivity)
    have hMk : (M : ℝ) / (2 * (m : ℝ)) ^ 2 ≤ α := by
      rw [div_le_iff₀ (sq_pos_of_pos hk_pos)]
      exact hMN.trans hN_le
    exact mul_le_mul_of_nonneg_right hMk ht.le
  dsimp only [saddleObj]
  linarith

private lemma gSaddle_pos {t : ℝ} (ht : 0 < t) : 0 < gSaddle t := by
  have hexp : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have h1 : 1 / (2 * (Real.exp t - 1)) ≤ 1 / (2 * t) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (2 * t) < 1 / t := by
    rw [div_lt_div_iff₀ (by linarith) ht]
    linarith
  dsimp only [gSaddle]
  linarith

private lemma chebyshev_window_bound {m : ℕ} (hm : 0 < m) {r μ F σ2 d1 d2 : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hF0 : 0 ≤ F) (hd1 : 0 < d1) (hd2 : 0 < d2)
    {L M : ℕ} (hg1 : d1 ≤ μ - (L : ℝ)) (hg2 : d2 ≤ (M : ℝ) - μ)
    (hsa0 : Summable (fun n : ℕ => a_coeff m n * r ^ n))
    (hsa1 : Summable (fun n : ℕ => (n : ℝ) * a_coeff m n * r ^ n))
    (hsa2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * a_coeff m n * r ^ n))
    (hts0 : ∑' n : ℕ, a_coeff m n * r ^ n = F)
    (hcent_le : ∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * a_coeff m n * r ^ n ≤ σ2 * F)
    (hσ1 : σ2 ≤ (1 / 4 : ℝ) * d1 ^ 2) (hσ2 : σ2 ≤ (1 / 4 : ℝ) * d2 ^ 2) :
    (1 / 2 : ℝ) * F ≤ ((M : ℝ) + 1) * (a_coeff m M * r ^ L) := by
  have hL_lt_μ : (L : ℝ) < μ := by linarith
  have hμ_lt_M : μ < (M : ℝ) := by linarith
  have hLM : L ≤ M := by exact_mod_cast (lt_trans hL_lt_μ hμ_lt_M).le
  let f : ℕ → ℝ := fun n => a_coeff m n * r ^ n
  let g : ℕ → ℝ := fun n => ((n : ℝ) - μ) ^ 2 * f n
  have hf_nn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (a_coeff_pos m n hm).le (pow_nonneg hr0.le n)
  have hg_nn : ∀ n, 0 ≤ g n := fun n => mul_nonneg (sq_nonneg _) (hf_nn n)
  have hg_summ : Summable g := by
    refine ((hsa2.sub (hsa1.mul_left (2 * μ))).add (hsa0.mul_left (μ ^ 2))).congr fun n => ?_
    dsimp only [g, f]
    ring
  have hcent_g : ∑' n : ℕ, g n ≤ σ2 * F := by
    refine (le_of_eq ?_).trans hcent_le
    refine tsum_congr fun n => ?_
    dsimp only [g, f]
    ring
  have hhead : ∑ n ∈ Finset.range L, f n ≤ (1 / 4 : ℝ) * F := by
    let C1 := d1 ^ 2
    have hC1_pos : 0 < C1 := sq_pos_of_pos hd1
    have hterm : ∀ n ∈ Finset.range L, C1 * f n ≤ g n := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hnL : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hn.le
      have hdiff : d1 ≤ μ - (n : ℝ) := by linarith
      have hsq : C1 ≤ ((n : ℝ) - μ) ^ 2 := by
        calc C1 = d1 ^ 2 := rfl
          _ ≤ (μ - (n : ℝ)) ^ 2 := pow_le_pow_left₀ hd1.le hdiff 2
          _ = ((n : ℝ) - μ) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hsq (hf_nn n)
    have hsum1 : C1 * (∑ n ∈ Finset.range L, f n) ≤ ∑ n ∈ Finset.range L, g n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsum2 : ∑ n ∈ Finset.range L, g n ≤ ∑' n, g n := hg_summ.sum_le_tsum _ fun n _ => hg_nn n
    have hsum3 : C1 * (∑ n ∈ Finset.range L, f n) ≤ σ2 * F := hsum1.trans (hsum2.trans hcent_g)
    have hsum4 : C1 * (∑ n ∈ Finset.range L, f n) ≤ ((1 / 4 : ℝ) * C1) * F :=
      hsum3.trans (mul_le_mul_of_nonneg_right hσ1 hF0)
    exact le_of_mul_le_mul_left (hsum4.trans_eq (by ring)) hC1_pos
  have htail : ∑' s : ℕ, f (s + (M + 1)) ≤ (1 / 4 : ℝ) * F := by
    let C2 := d2 ^ 2
    have hC2_pos : 0 < C2 := sq_pos_of_pos hd2
    have hf_shift : Summable (fun s : ℕ => f (s + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hsa0
    have hg_shift : Summable (fun s : ℕ => g (s + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hg_summ
    have hterm : ∀ s : ℕ, C2 * f (s + (M + 1)) ≤ g (s + (M + 1)) := by
      intro s
      have hdiff : d2 ≤ ((s + (M + 1) : ℕ) : ℝ) - μ := by
        have : (M : ℝ) ≤ ((s + (M + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ s + (M + 1))
        linarith
      have hsq : C2 ≤ (((s + (M + 1) : ℕ) : ℝ) - μ) ^ 2 := pow_le_pow_left₀ hd2.le hdiff 2
      exact mul_le_mul_of_nonneg_right hsq (hf_nn _)
    have hts1 : C2 * (∑' s : ℕ, f (s + (M + 1))) ≤ ∑' s : ℕ, g (s + (M + 1)) := by
      rw [← tsum_mul_left]
      exact (hf_shift.mul_left C2).tsum_le_tsum hterm hg_shift
    have hts2 : ∑' s : ℕ, g (s + (M + 1)) ≤ ∑' n : ℕ, g n := by
      have hsplit := hg_summ.sum_add_tsum_nat_add (M + 1)
      have hnn : 0 ≤ ∑ n ∈ Finset.range (M + 1), g n := Finset.sum_nonneg fun n _ => hg_nn n
      linarith
    have hts3 : C2 * (∑' s : ℕ, f (s + (M + 1))) ≤ ((1 / 4 : ℝ) * C2) * F :=
      (hts1.trans (hts2.trans hcent_g)).trans (mul_le_mul_of_nonneg_right hσ2 hF0)
    exact le_of_mul_le_mul_left (hts3.trans_eq (by ring)) hC2_pos
  have hsplit_tot : (∑ n ∈ Finset.range L, f n) + (∑ n ∈ Finset.Ico L (M + 1), f n) +
      (∑' s : ℕ, f (s + (M + 1))) = F := by
    have h1 := hsa0.sum_add_tsum_nat_add (M + 1)
    have h2 : ∑ n ∈ Finset.range (M + 1), f n =
        (∑ n ∈ Finset.range L, f n) + ∑ n ∈ Finset.Ico L (M + 1), f n :=
      (Finset.sum_range_add_sum_Ico f (by omega : L ≤ M + 1)).symm
    rw [h2] at h1
    simpa [f, hts0] using h1
  have hmid_ge : (1 / 2 : ℝ) * F ≤ ∑ n ∈ Finset.Ico L (M + 1), f n := by linarith
  have hmid_le : ∑ n ∈ Finset.Ico L (M + 1), f n ≤ ((M : ℝ) + 1) * (a_coeff m M * r ^ L) := by
    have hterm : ∀ n ∈ Finset.Ico L (M + 1), f n ≤ a_coeff m M * r ^ L := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have ha : a_coeff m n ≤ a_coeff m M := a_coeff_mono m (by omega)
      have hr : r ^ n ≤ r ^ L := pow_le_pow_of_le_one hr0.le hr1.le hn.1
      exact mul_le_mul ha hr (pow_nonneg hr0.le n) (a_coeff_pos m M hm).le
    have h1 : ∑ n ∈ Finset.Ico L (M + 1), f n ≤
        ((Finset.Ico L (M + 1)).card : ℝ) * (a_coeff m M * r ^ L) := by
      simpa using Finset.sum_le_card_nsmul (Finset.Ico L (M + 1)) f (a_coeff m M * r ^ L) hterm
    have hcard : ((Finset.Ico L (M + 1)).card : ℝ) ≤ (M : ℝ) + 1 := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : M + 1 - L ≤ M + 1)
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (mul_nonneg (a_coeff_pos m M hm).le (pow_nonneg hr0.le L)))
  exact hmid_ge.trans hmid_le

private lemma tendsto_saddle_lower {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      c α - ε ≤ Real.log (S α m) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ)) := by
  obtain ⟨t_star, ht_star_pos, ht_star_eq, hc_eq⟩ := saddleObj_min hα0 hα1
  let φ : ℝ → ℝ := fun t => gSaddle t * t + (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t
  have hφ_cont : ContinuousAt φ t_star := by
    have ht0 : t_star ≠ 0 := ht_star_pos.ne'
    have hexp1 : Real.exp t_star - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht_star_pos]
    have h1et : 1 - Real.exp (-t_star) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_star_pos))).ne'
    have h_id : ContinuousAt (fun x : ℝ => x) t_star := continuousAt_id
    have h_one : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t_star := continuousAt_const
    have h_two : ContinuousAt (fun _ : ℝ => (2 : ℝ)) t_star := continuousAt_const
    have h_exp : ContinuousAt (fun x : ℝ => Real.exp x) t_star := Real.continuous_exp.continuousAt
    have h_neg_exp : ContinuousAt (fun x : ℝ => Real.exp (-x)) t_star :=
      Real.continuous_exp.continuousAt.comp h_id.neg
    have hg_cont : ContinuousAt gSaddle t_star :=
      (h_one.div h_id ht0).sub
        (h_one.div (h_two.mul (h_exp.sub h_one)) (mul_ne_zero two_ne_zero hexp1))
    have hl1 : ContinuousAt (fun x : ℝ => Real.log (1 - Real.exp (-x))) t_star :=
      ContinuousAt.log (h_one.sub h_neg_exp) h1et
    exact ((hg_cont.mul h_id).add (hl1.const_mul _)).sub (Real.continuousAt_log ht0)
  have hφ_val : φ t_star = c α := by
    rw [hc_eq]
    dsimp only [φ, saddleObj]
    rw [ht_star_eq]
  rw [Metric.continuousAt_iff] at hφ_cont
  obtain ⟨η, hη, hη_ball⟩ := hφ_cont (ε / 4) (by linarith)
  let t := t_star + η / 2
  have ht_gt : t_star < t := by dsimp only [t]; linarith
  have ht_pos : 0 < t := lt_trans ht_star_pos ht_gt
  have hφ_t : c α - ε / 4 < φ t := by
    have hdist : dist t t_star < η := by
      rw [Real.dist_eq]
      dsimp only [t]
      rw [show t_star + η / 2 - t_star = η / 2 by ring, abs_of_pos (half_pos hη)]
      linarith
    have hfd := hη_ball hdist
    rw [Real.dist_eq, hφ_val, abs_lt] at hfd
    linarith
  have hg_lt_α : gSaddle t < α := by
    rw [← ht_star_eq]
    exact gSaddle_strictAntiOn ht_star_pos ht_pos ht_gt
  have hg_pos : 0 < gSaddle t := gSaddle_pos ht_pos
  let δ := min (gSaddle t / 2) (ε / (4 * t))
  have hδ_pos : 0 < δ := lt_min (half_pos hg_pos) (div_pos hε (by positivity))
  have hδ_lt : δ < gSaddle t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hg_pos)
  have hδt : δ * t ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * t) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
    refine h2.trans_eq ?_
    field_simp [ht_pos.ne']
  let β := gSaddle t - δ
  have hβ_pos : 0 < β := sub_pos.mpr hδ_lt
  have hβ_lt : β < gSaddle t := sub_lt_self _ hδ_pos
  let γ := α - gSaddle t
  have hγ_pos : 0 < γ := sub_pos.mpr hg_lt_α
  have hφ_gap : c α - ε / 2 < β * t + (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t := by
    have heq : β * t = gSaddle t * t - δ * t := by dsimp only [β]; ring
    dsimp only [φ] at hφ_t
    linarith
  let rFn : ℕ → ℝ := fun m => Real.exp (-t / (2 * (m : ℝ)))
  let μFn : ℕ → ℝ := fun m =>
    (2 * (m : ℝ) + 1) * rFn m / (1 - rFn m) -
      (m : ℝ) * (2 * (m : ℝ)) * (rFn m) ^ (2 * m) / (1 - (rFn m) ^ (2 * m))
  let σ2Fn : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * rFn m / (1 - rFn m) ^ 2
  have hr_lim : Tendsto rFn atTop (nhds 1) := by
    have harg : Tendsto (fun m : ℕ => -t / (2 * (m : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
    simp only [Function.comp_def, Real.exp_zero] at hexp
    exact hexp
  have hk_ratio : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * (m : ℝ))) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (2 * (m : ℝ))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (2 * (m : ℝ)) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
    field_simp [hm0]
  have hμ_lim : Tendsto (fun m : ℕ => μFn m / (2 * (m : ℝ)) ^ 2) atTop (nhds (gSaddle t)) := by
    have hterm1 : Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) *
        (rFn m / ((2 * (m : ℝ)) * (1 - rFn m)))) atTop (nhds (1 / t)) := by
      have h := hk_ratio.mul (hr_lim.div (tendsto_mul_one_sub_exp_div t) ht_pos.ne')
      simpa [one_mul] using h
    have hexp_eq : (1 / 2 : ℝ) * (Real.exp (-t) / (1 - Real.exp (-t))) = 1 / (2 * (Real.exp t - 1)) := by
      have hexp0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hexp1 : Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht_pos]
      rw [Real.exp_neg]
      field_simp [hexp0, hexp1]
    have hlim : Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) *
        (rFn m / ((2 * (m : ℝ)) * (1 - rFn m))) -
        (1 / 2 : ℝ) * (Real.exp (-t) / (1 - Real.exp (-t)))) atTop (nhds (gSaddle t)) := by
      rw [gSaddle, ← hexp_eq]
      exact hterm1.sub tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hrk : (rFn m) ^ (2 * m) = Real.exp (-t) := by
      dsimp only [rFn]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; field_simp [hm_pos.ne']
    have h1r : 1 - rFn m ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht_pos)
        (by positivity)))).ne'
    have h1et : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos))).ne'
    dsimp only [μFn]
    rw [hrk]
    field_simp [hm_pos.ne', h1r, h1et]
  have hM_lim : Tendsto (fun m : ℕ => ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) /
      (2 * (m : ℝ)) ^ 2) atTop (nhds α) := by
    have hlo : Tendsto (fun m : ℕ => α - 1 / (2 * (m : ℝ)) ^ 2 - 1 / (2 * (m : ℝ))) atTop (nhds α) := by
      have h2 : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      have h1 : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ)) ^ 2) atTop (nhds 0) := by
        simpa using (h2.pow 2).congr fun m => by ring
      have hcα : Tendsto (fun _ : ℕ => α) atTop (nhds α) := tendsto_const_nhds
      simpa using (hcα.sub h1).sub h2
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (2 * α))
    have hle : ∀ᶠ m : ℕ in atTop,
        α - 1 / (2 * (m : ℝ)) ^ 2 - 1 / (2 * (m : ℝ)) ≤
          ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) / (2 * (m : ℝ)) ^ 2 ∧
        ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) / (2 * (m : ℝ)) ^ 2 ≤ α := by
      filter_upwards [eventually_ge_atTop (max N0 1)] with m hm_ge
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm_ge))
      have hkm : 1 ≤ α * (2 * (m : ℝ)) := by
        have h1 : 1 / (2 * α) < (m : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast (le_trans (le_max_left _ _) hm_ge))
        linarith [(div_lt_iff₀ (by positivity)).mp h1]
      have hNk : 2 * m ≤ Nat.floor (α * (2 * (m : ℝ)) ^ 2) := by
        refine Nat.le_floor ?_
        have h1 : (2 * (m : ℝ)) ≤ (α * (2 * (m : ℝ))) * (2 * (m : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hkm
        have h2 : ((2 * m : ℕ) : ℝ) ≤ α * (2 * (m : ℝ)) ^ 2 := by
          push_cast
          nlinarith
        exact h2
      have hcast : ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) =
          (Nat.floor (α * (2 * (m : ℝ)) ^ 2) : ℝ) - 2 * (m : ℝ) := by
        rw [Nat.cast_sub hNk]; push_cast; ring
      have hN_lo : α * (2 * (m : ℝ)) ^ 2 - 1 < (Nat.floor (α * (2 * (m : ℝ)) ^ 2) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hN_hi : (Nat.floor (α * (2 * (m : ℝ)) ^ 2) : ℝ) ≤ α * (2 * (m : ℝ)) ^ 2 :=
        Nat.floor_le (by positivity)
      have hsq : 0 < (2 * (m : ℝ)) ^ 2 := by positivity
      rw [hcast]
      constructor
      · rw [le_div_iff₀ hsq]
        have hmul : (α - 1 / (2 * (m : ℝ)) ^ 2 - 1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) ^ 2 =
            α * (2 * (m : ℝ)) ^ 2 - 1 - 2 * (m : ℝ) := by
          field_simp [hm_pos.ne']
        rw [hmul]
        linarith
      · rw [div_le_iff₀ hsq]
        linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have hL_lim : Tendsto (fun m : ℕ => ((Nat.floor (β * (2 * (m : ℝ)) ^ 2) : ℕ) : ℝ) /
      (2 * (m : ℝ)) ^ 2) atTop (nhds β) := by
    have hlo : Tendsto (fun m : ℕ => β - 1 / (2 * (m : ℝ)) ^ 2) atTop (nhds β) := by
      have h2 : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      have h1 : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ)) ^ 2) atTop (nhds 0) := by
        simpa using (h2.pow 2).congr fun m => by ring
      have hcβ : Tendsto (fun _ : ℕ => β) atTop (nhds β) := tendsto_const_nhds
      simpa using hcβ.sub h1
    have hle : ∀ᶠ m : ℕ in atTop,
        β - 1 / (2 * (m : ℝ)) ^ 2 ≤ ((Nat.floor (β * (2 * (m : ℝ)) ^ 2) : ℕ) : ℝ) / (2 * (m : ℝ)) ^ 2 ∧
        ((Nat.floor (β * (2 * (m : ℝ)) ^ 2) : ℕ) : ℝ) / (2 * (m : ℝ)) ^ 2 ≤ β := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hsq : 0 < (2 * (m : ℝ)) ^ 2 := by positivity
      have hL_lo : β * (2 * (m : ℝ)) ^ 2 - 1 < (Nat.floor (β * (2 * (m : ℝ)) ^ 2) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hL_hi : (Nat.floor (β * (2 * (m : ℝ)) ^ 2) : ℝ) ≤ β * (2 * (m : ℝ)) ^ 2 :=
        Nat.floor_le (by positivity)
      constructor
      · rw [le_div_iff₀ hsq]
        have hmul : (β - 1 / (2 * (m : ℝ)) ^ 2) * (2 * (m : ℝ)) ^ 2 = β * (2 * (m : ℝ)) ^ 2 - 1 := by
          field_simp [hm_pos.ne']
        linarith
      · rw [div_le_iff₀ hsq]
        exact hL_hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have hσ_lim : ∀ c_gap : ℝ, 0 < c_gap →
      Tendsto (fun m : ℕ => σ2Fn m / (c_gap * (2 * (m : ℝ)) ^ 2) ^ 2) atTop (nhds 0) := by
    intro c_gap hc_gap
    have hleft : Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) * rFn m /
        ((2 * (m : ℝ)) * (1 - rFn m)) ^ 2) atTop (nhds (1 / t ^ 2)) := by
      have h := (hk_ratio.mul hr_lim).div ((tendsto_mul_one_sub_exp_div t).pow 2) (pow_ne_zero 2 ht_pos.ne')
      rw [one_mul] at h
      exact h.congr fun m => by dsimp only [rFn]; rfl
    have hright : Tendsto (fun m : ℕ => 1 / (c_gap ^ 2 * (2 * (m : ℝ)))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).const_mul_atTop (sq_pos_of_pos hc_gap))
    have hprod := hleft.mul hright
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h1r : 1 - rFn m ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht_pos)
        (by positivity)))).ne'
    dsimp only [σ2Fn]
    field_simp [hm_pos.ne', h1r, hc_gap.ne']
  have hlogM_lim : Tendsto (fun m : ℕ =>
      Real.log (((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1) / (2 * (m : ℝ)))
      atTop (nhds 0) := by
    have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
    have h_even2 : Tendsto (fun m : ℕ => 2 * (Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)))) atTop (nhds 0) := by
      have h := (tendsto_log_nat_div.comp h2).const_mul 2
      simpa [Function.comp_apply, Nat.cast_mul] using h
    have hle : ∀ᶠ m : ℕ in atTop,
        0 ≤ Real.log (((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) ∧
        Real.log (((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) ≤
          2 * (Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hk1 : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      have hsq4 : (4 : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
      have hM_le : ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1 ≤ (2 * (m : ℝ)) ^ 2 := by
        have h1 : ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) ≤
            (Nat.floor (α * (2 * (m : ℝ)) ^ 2) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        have h2 : (Nat.floor (α * (2 * (m : ℝ)) ^ 2) : ℝ) ≤ α * (2 * (m : ℝ)) ^ 2 :=
          Nat.floor_le (by positivity)
        nlinarith
      have hpos1 : (1 : ℝ) ≤ ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg _ : 0 ≤ ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ))]
      have hlog_le : Real.log (((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1) ≤
          2 * Real.log (2 * (m : ℝ)) := by
        calc Real.log (((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) + 1)
            ≤ Real.log ((2 * (m : ℝ)) ^ 2) := Real.log_le_log (by linarith) hM_le
          _ = 2 * Real.log (2 * (m : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      constructor
      · exact div_nonneg (Real.log_nonneg hpos1) (by positivity)
      · rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog_le (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_even2
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have hloghalf_lim : Tendsto (fun m : ℕ => Real.log (1 / 2 : ℝ) / (2 * (m : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (2 * α))
  have h_gap1 : Tendsto (fun m : ℕ => μFn m / (2 * (m : ℝ)) ^ 2 -
      ((Nat.floor (β * (2 * (m : ℝ)) ^ 2) : ℕ) : ℝ) / (2 * (m : ℝ)) ^ 2) atTop (nhds δ) := by
    have h := hμ_lim.sub hL_lim
    rwa [show gSaddle t - β = δ by dsimp only [β]; ring] at h
  have h_gap2 : Tendsto (fun m : ℕ =>
      ((Nat.floor (α * (2 * (m : ℝ)) ^ 2) - 2 * m : ℕ) : ℝ) / (2 * (m : ℝ)) ^ 2 -
      μFn m / (2 * (m : ℝ)) ^ 2) atTop (nhds γ) := hM_lim.sub hμ_lim
  have hev_g1 := h_gap1.eventually (eventually_ge_nhds (half_lt_self hδ_pos))
  have hev_g2 := h_gap2.eventually (eventually_ge_nhds (half_lt_self hγ_pos))
  have hev_s1 := (hσ_lim (δ / 2) (half_pos hδ_pos)).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_s2 := (hσ_lim (γ / 2) (half_pos hγ_pos)).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_F := (tendsto_log_F_saddle ht_pos).eventually (eventually_ge_nhds
    (by linarith : (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t - ε / 8 <
      (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t))
  have hev_l2 := hloghalf_lim.eventually (eventually_ge_nhds (by linarith : -(ε / 8) < 0))
  have hev_lM := hlogM_lim.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 8))
  have hev_Lt := (hL_lim.mul_const t).eventually (eventually_ge_nhds
    (by linarith : β * t - ε / 8 < β * t))
  filter_upwards [eventually_ge_atTop (max N0 1), hev_g1, hev_g2, hev_s1, hev_s2,
    hev_F, hev_l2, hev_lM, hev_Lt] with m hm_ge hg1 hg2 hs1 hs2 hF_lo hl2 hlM hLt
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm_ge)
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmN0 : N0 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_floor : 1 ≤ α * (2 * (m : ℝ)) := by
    have h1 : 1 / (2 * α) < (m : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hmN0)
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  let N := Nat.floor (α * (2 * (m : ℝ)) ^ 2)
  let M := N - 2 * m
  let L := Nat.floor (β * (2 * (m : ℝ)) ^ 2)
  let r := rFn m
  let μ := μFn m
  have hk_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht_pos) hk_pos)
  have hS_eq : S α m = a_coeff m M := S_eq_a_coeff hα0 hα1 hm_floor
  have hS_pos : 0 < S α m := by rw [hS_eq]; exact a_coeff_pos m M hm_pos
  obtain ⟨hsa0, hsa1, hsa2, hts0, _, hcent_le⟩ := a_coeff_moments m hm_pos hr0 hr1
  have hF_eq : ((1 - r ^ (2 * m)) / (1 - r)) ^ m * (1 - r) ^ (-(m + 1 : ℤ)) = F_saddle m t := rfl
  have hμ_eq : ((2 * m : ℕ) + 1 : ℝ) * r / (1 - r) -
      (m : ℝ) * ((2 * m : ℕ) : ℝ) * r ^ (2 * m) / (1 - r ^ (2 * m)) = μ := by
    simp only [μ, μFn, r, rFn, Nat.cast_mul, Nat.cast_ofNat]
  have hσ_eq : ((2 * m : ℕ) + 1 : ℝ) * r / (1 - r) ^ 2 = σ2Fn m := by
    simp only [σ2Fn, r, rFn, Nat.cast_mul, Nat.cast_ofNat]
  rw [hF_eq] at hts0 hcent_le
  rw [hμ_eq] at hcent_le
  rw [hσ_eq] at hcent_le
  have hF_pos : 0 < F_saddle m t := (log_F_saddle_eq hm_pos ht_pos).1
  have hg1' : (δ / 2) * (2 * (m : ℝ)) ^ 2 ≤ μ - (L : ℝ) := by
    have := mul_le_mul_of_nonneg_right hg1 (by positivity : 0 ≤ (2 * (m : ℝ)) ^ 2)
    refine this.trans_eq ?_
    dsimp only [L, μ]
    rw [sub_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hg2' : (γ / 2) * (2 * (m : ℝ)) ^ 2 ≤ (M : ℝ) - μ := by
    have := mul_le_mul_of_nonneg_right hg2 (by positivity : 0 ≤ (2 * (m : ℝ)) ^ 2)
    refine this.trans_eq ?_
    dsimp only [M, N, μ]
    rw [sub_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hσ1' : σ2Fn m ≤ (1 / 4 : ℝ) * ((δ / 2) * (2 * (m : ℝ)) ^ 2) ^ 2 := by
    have hpos : 0 < ((δ / 2) * (2 * (m : ℝ)) ^ 2) ^ 2 := by positivity
    rwa [div_le_iff₀ hpos] at hs1
  have hσ2' : σ2Fn m ≤ (1 / 4 : ℝ) * ((γ / 2) * (2 * (m : ℝ)) ^ 2) ^ 2 := by
    have hpos : 0 < ((γ / 2) * (2 * (m : ℝ)) ^ 2) ^ 2 := by positivity
    rwa [div_le_iff₀ hpos] at hs2
  have hineq' : (1 / 2 : ℝ) * F_saddle m t ≤ ((M : ℝ) + 1) * (a_coeff m M * r ^ L) :=
    chebyshev_window_bound hm_pos hr0 hr1 hF_pos.le (by positivity) (by positivity)
      hg1' hg2' hsa0 hsa1 hsa2 hts0 hcent_le hσ1' hσ2'
  have hineq : (1 / 2 : ℝ) * F_saddle m t ≤ ((M : ℝ) + 1) * (S α m * r ^ L) := by
    rwa [hS_eq]
  have hlog_ineq : Real.log (1 / 2 : ℝ) + Real.log (F_saddle m t) ≤
      Real.log ((M : ℝ) + 1) + Real.log (S α m) + (L : ℝ) * (-t / (2 * (m : ℝ))) := by
    have hposL : 0 < (1 / 2 : ℝ) * F_saddle m t := by positivity
    have h1 := Real.log_le_log hposL hineq
    rw [Real.log_mul (by norm_num) hF_pos.ne',
      Real.log_mul (by positivity) (mul_pos hS_pos (pow_pos hr0 L)).ne',
      Real.log_mul hS_pos.ne' (pow_pos hr0 L).ne', Real.log_pow, Real.log_exp] at h1
    linarith
  have hdiv_ge : Real.log (1 / 2 : ℝ) / (2 * (m : ℝ)) - Real.log ((M : ℝ) + 1) / (2 * (m : ℝ)) +
      (Real.log (F_saddle m t) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ))) +
      ((L : ℝ) / (2 * (m : ℝ)) ^ 2) * t ≤
      Real.log (S α m) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ)) := by
    have h := div_le_div_of_nonneg_right hlog_ineq hk_pos.le
    have hident : (L : ℝ) * (-t / (2 * (m : ℝ))) / (2 * (m : ℝ)) =
        -(((L : ℝ) / (2 * (m : ℝ)) ^ 2) * t) := by
      field_simp [hm_real.ne']
    rw [add_div, add_div, add_div, hident] at h
    linarith
  have hlM' : Real.log ((M : ℝ) + 1) / (2 * (m : ℝ)) ≤ ε / 8 := by
    simpa [M, N] using hlM
  have hLt' : β * t - ε / 8 ≤ ((L : ℝ) / (2 * (m : ℝ)) ^ 2) * t := by
    simpa [L] using hLt
  linarith

end OMA.P_mo_358035

theorem OMA.solution : type_of% @OMA.S_mo_358035.main := by
  intro α hα0 hα1
  refine ⟨?_, ?_, ?_⟩
  · have ht_pos : 0 < 1 / α := div_pos one_pos hα0
    have hc_le : OMA.S_mo_358035.c α ≤ OMA.S_mo_358035.saddleObj α (1 / α) :=
      csInf_le (OMA.P_mo_358035.saddleObj_bddBelow hα0) ⟨1 / α, ht_pos, rfl⟩
    have hlog_neg : Real.log (1 - Real.exp (-(1 / α))) < 0 :=
      Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)))
        (sub_lt_self _ (Real.exp_pos _))
    have hval : OMA.S_mo_358035.saddleObj α (1 / α) =
        1 + (1 / 2 : ℝ) * Real.log (1 - Real.exp (-(1 / α))) + Real.log α := by
      dsimp only [OMA.S_mo_358035.saddleObj]
      rw [mul_one_div_cancel hα0.ne', Real.log_div one_ne_zero hα0.ne', Real.log_one]
      ring
    linarith
  · obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (2 * α))
    filter_upwards [Filter.eventually_ge_atTop (max N0 1)] with m hm_ge
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm_ge)
    have hmN0 : N0 ≤ m := le_trans (le_max_left _ _) hm_ge
    have hm_floor : 1 ≤ α * (2 * (m : ℝ)) := by
      have h1 : 1 / (2 * α) < (m : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hmN0)
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    rw [OMA.P_mo_358035.S_eq_a_coeff hα0 hα1 hm_floor]
    exact OMA.P_mo_358035.a_coeff_pos m _ hm_pos
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t_star, ht_star_pos, _, hc_eq⟩ := OMA.P_mo_358035.saddleObj_min hα0 hα1
    have hup := OMA.P_mo_358035.tendsto_saddle_upper hα0 hα1 ht_star_pos (half_pos hε)
    have hlo := OMA.P_mo_358035.tendsto_saddle_lower hα0 hα1 (half_pos hε)
    rw [← hc_eq] at hup
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hup
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlo
    refine ⟨max N1 N2, fun m hm => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hN1 m (le_of_max_le_left hm)
    have h2 := hN2 m (le_of_max_le_right hm)
    constructor <;> linarith
