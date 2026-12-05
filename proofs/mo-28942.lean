import OMAStatements.S_mo_28942

namespace MO28942Proof

open MeasureTheory Real Filter
open scoped FourierTransform ENNReal Topology

open OMA.S_mo_28942

/-! ### Step 1: Elementary sequences, harmonic sum, and geometric tail bounds -/

private def sgn (b : Bool) : ℂ := if b then 1 else -1

private lemma norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by
  cases b <;> simp [sgn]

private lemma star_sgn (b : Bool) : starRingEnd ℂ (sgn b) = sgn b := by
  cases b <;> simp [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private noncomputable def amp (k : ℕ) : ℝ := (Real.sqrt (k + 1 : ℝ))⁻¹

private noncomputable def freq (k : ℕ) : ℝ := 10 * (k + 1 : ℝ)

private noncomputable def H (N : ℕ) : ℝ := ∑ k : Fin N, ((k.1 + 1 : ℝ))⁻¹

private noncomputable def q4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

private lemma one_le_abs_sub_nat {j k : ℕ} (hjk : j ≠ k) :
    (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
  rcases lt_or_gt_of_ne hjk with h | h
  · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

private lemma amp_pos (k : ℕ) : 0 < amp k := by
  unfold amp
  positivity

private lemma amp_le_one (k : ℕ) : amp k ≤ 1 := by
  unfold amp
  have h1 : (1 : ℝ) ≤ Real.sqrt (k + 1 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact inv_le_one_of_one_le₀ h1

private lemma amp_sq (k : ℕ) : (amp k) ^ 2 = ((k + 1 : ℝ))⁻¹ := by
  unfold amp
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private lemma amp_ratio_le {j k : ℕ} (hjk : j ≠ k) :
    amp j ≤ 2 * |(j : ℝ) - (k : ℝ)| * amp k := by
  have hd_pos : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := one_le_abs_sub_nat hjk
  have hle : (k + 1 : ℝ) ≤ (j + 1 : ℝ) * (2 * |(j : ℝ) - (k : ℝ)|) ^ 2 := by
    have h1 : (k : ℝ) - (j : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : (k + 1 : ℝ) ≤ (j + 1 : ℝ) + |(j : ℝ) - (k : ℝ)| := by linarith
    have hj1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd2 : 1 + |(j : ℝ) - (k : ℝ)| ≤ (2 * |(j : ℝ) - (k : ℝ)|) ^ 2 := by nlinarith
    nlinarith
  have hsqrt : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (j + 1 : ℝ) * (2 * |(j : ℝ) - (k : ℝ)|) := by
    have hrhs_nn : 0 ≤ Real.sqrt (j + 1 : ℝ) * (2 * |(j : ℝ) - (k : ℝ)|) := by positivity
    rw [← Real.sqrt_sq hrhs_nn, mul_pow, Real.sq_sqrt (by positivity)]
    exact Real.sqrt_le_sqrt hle
  unfold amp
  have hjpos : 0 < Real.sqrt (j + 1 : ℝ) := by positivity
  have hkpos : 0 < Real.sqrt (k + 1 : ℝ) := by positivity
  rw [← mul_le_mul_iff_left₀ hkpos]
  calc (Real.sqrt (j + 1 : ℝ))⁻¹ * Real.sqrt (k + 1 : ℝ)
      ≤ (Real.sqrt (j + 1 : ℝ))⁻¹ * (Real.sqrt (j + 1 : ℝ) * (2 * |(j : ℝ) - (k : ℝ)|)) := by
        gcongr
    _ = 2 * |(j : ℝ) - (k : ℝ)| := by field_simp
    _ = 2 * |(j : ℝ) - (k : ℝ)| * (Real.sqrt (k + 1 : ℝ))⁻¹ * Real.sqrt (k + 1 : ℝ) := by
        field_simp

private lemma H_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ H N := by
  unfold H
  let k0 : Fin N := ⟨0, hN⟩
  have hle : ((k0.1 + 1 : ℝ))⁻¹ ≤ ∑ k : Fin N, ((k.1 + 1 : ℝ))⁻¹ :=
    Finset.single_le_sum (f := fun k : Fin N => ((k.1 + 1 : ℝ))⁻¹)
      (fun k _ => by positivity) (Finset.mem_univ k0)
  simpa [k0] using hle

private lemma H_pos {N : ℕ} (hN : 1 ≤ N) : 0 < H N :=
  lt_of_lt_of_le zero_lt_one (H_ge_one hN)

private lemma H_succ (N : ℕ) : H (N + 1) = H N + ((N + 1 : ℝ))⁻¹ := by
  unfold H
  rw [Fin.sum_univ_castSucc]
  simp

private lemma H_ge_log (N : ℕ) : Real.log (N + 1 : ℝ) ≤ H N := by
  induction N with
  | zero => simp [H]
  | succ n ih =>
    rw [H_succ]
    have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hlog : Real.log ((n + 2 : ℝ) / (n + 1 : ℝ)) ≤ ((n + 1 : ℝ))⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have h2 : (n + 2 : ℝ) / (n + 1 : ℝ) - 1 = ((n + 1 : ℝ))⁻¹ := by field_simp; ring
      linarith
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma H_le_one_add_log {N : ℕ} (hN : 1 ≤ N) : H N ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [H]
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have ihm := ih hm
      rw [H_succ]
      have hpos1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      have hlog : Real.log ((m + 1 : ℝ) / (m + 2 : ℝ)) ≤ -((m + 2 : ℝ))⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        have h2 : (m + 1 : ℝ) / (m + 2 : ℝ) - 1 = -((m + 2 : ℝ))⁻¹ := by field_simp; ring
        linarith
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast1] at ihm
      rw [hcast2, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
      linarith

private lemma sum_amp_le (N : ℕ) : ∑ k : Fin N, amp k.1 ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep : 2 * Real.sqrt (n : ℝ) + amp n ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      unfold amp
      have hpos : 0 < Real.sqrt (n + 1 : ℝ) := by positivity
      have hsq : (2 * Real.sqrt (n : ℝ) * Real.sqrt (n + 1 : ℝ)) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      have hmul : 2 * Real.sqrt (n : ℝ) * Real.sqrt (n + 1 : ℝ) ≤ 2 * (n : ℝ) + 1 :=
        le_of_sq_le_sq hsq (by positivity)
      have hdiv : 2 * Real.sqrt (n : ℝ) + (Real.sqrt (n + 1 : ℝ))⁻¹ ≤
          2 * Real.sqrt (n + 1 : ℝ) := by
        rw [← mul_le_mul_iff_left₀ hpos]
        have hsq1 : Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) = (n : ℝ) + 1 :=
          Real.mul_self_sqrt (by positivity)
        calc (2 * Real.sqrt (n : ℝ) + (Real.sqrt (n + 1 : ℝ))⁻¹) * Real.sqrt (n + 1 : ℝ)
            = 2 * Real.sqrt (n : ℝ) * Real.sqrt (n + 1 : ℝ) + 1 := by field_simp
          _ ≤ 2 * ((n : ℝ) + 1) := by linarith
          _ = 2 * Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) := by
              rw [mul_assoc, hsq1]
      simpa [Nat.cast_add, Nat.cast_one] using hdiv
    linarith

private lemma q4_nonneg (x : ℝ) : 0 ≤ q4 x := Real.sqrt_nonneg _

private lemma q4_pos {x : ℝ} (hx : 0 < x) : 0 < q4 x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

private lemma q4_pow_four {x : ℝ} (hx : 0 ≤ x) : (q4 x) ^ 4 = x := by
  unfold q4
  calc (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
    _ = x := Real.sq_sqrt hx

private lemma q4_mul {x y : ℝ} (hx : 0 ≤ x) : q4 (x * y) = q4 x * q4 y := by
  unfold q4
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

private lemma sum_inv_q4_le (M : ℕ) :
    ∑ k : Fin M, (q4 (k.1 + 1 : ℝ))⁻¹ ≤ 2 * q4 ((M : ℝ) ^ 3) := by
  induction M with
  | zero => simp [q4]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpos : 0 < q4 (m + 1 : ℝ) := q4_pos (by positivity)
    have hpow4 : (2 * q4 ((m : ℝ) ^ 3) * q4 (m + 1 : ℝ)) ^ 4 ≤ (2 * (m : ℝ) + 1) ^ 4 := by
      rw [mul_pow, mul_pow, q4_pow_four (by positivity), q4_pow_four (by positivity)]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [sq_nonneg (m : ℝ), sq_nonneg ((m : ℝ) ^ 2)]
    have hprod : 2 * q4 ((m : ℝ) ^ 3) * q4 (m + 1 : ℝ) ≤ 2 * (m : ℝ) + 1 :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
    have hq4_eq : q4 (((m + 1 : ℝ) ^ 3)) * q4 (m + 1 : ℝ) = (m : ℝ) + 1 := by
      rw [← q4_mul (by positivity)]
      have h4 : (m + 1 : ℝ) ^ 3 * (m + 1 : ℝ) = ((m + 1 : ℝ) ^ 2) ^ 2 := by ring
      rw [h4, q4, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have hstep : 2 * q4 ((m : ℝ) ^ 3) + (q4 (m + 1 : ℝ))⁻¹ ≤ 2 * q4 (((m + 1 : ℕ) : ℝ) ^ 3) := by
      rw [Nat.cast_add, Nat.cast_one, ← mul_le_mul_iff_left₀ hpos]
      calc (2 * q4 ((m : ℝ) ^ 3) + (q4 (m + 1 : ℝ))⁻¹) * q4 (m + 1 : ℝ)
          = 2 * q4 ((m : ℝ) ^ 3) * q4 (m + 1 : ℝ) + 1 := by field_simp
        _ ≤ 2 * ((m : ℝ) + 1) := by linarith
        _ = 2 * q4 ((m + 1 : ℝ) ^ 3) * q4 (m + 1 : ℝ) := by rw [mul_assoc, hq4_eq]
    linarith

private lemma exp_neg_four_le : Real.exp (-4) ≤ 1 / 5 := by
  have h1 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private lemma sum_geom_fifth_le (M : ℕ) :
    ∑ d ∈ Finset.range M, (1 / 5 : ℝ) ^ (d + 1) ≤ 1 / 4 := by
  have h1 : (∑ d ∈ Finset.range M, (1 / 5 : ℝ) ^ (d + 1)) =
      (1 / 5 : ℝ) * ∑ d ∈ Finset.range M, (1 / 5 : ℝ) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [h1, geom_sum_eq (by norm_num)]
  have h2 : (1 / 5 : ℝ) * (((1 / 5 : ℝ) ^ M - 1) / (1 / 5 - 1)) = (1 - (1 / 5 : ℝ) ^ M) / 4 := by
    ring
  rw [h2]
  have hnn : 0 ≤ (1 / 5 : ℝ) ^ M := by positivity
  linarith

private lemma sum_offdiag_exp_le (N : ℕ) (k : Fin N) :
    ∑ j ∈ Finset.univ.erase k, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤ 1 / 2 := by
  have hterm : ∀ j ∈ Finset.univ.erase k,
      Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤ (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) := by
    intro j _
    have habs : |(j.1 : ℝ) - (k.1 : ℝ)| = (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) := by
      have h1 : |((j.1 : ℤ) - (k.1 : ℤ) : ℤ)| = (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℤ) :=
        Int.abs_eq_natAbs _
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] at h2
      exact h2
    rw [habs, show -4 * (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) =
        (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) * (-4) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_four_le _
  let S_lt := (Finset.univ.erase k).filter (fun j : Fin N => j.1 < k.1)
  let S_gt := (Finset.univ.erase k).filter (fun j : Fin N => k.1 < j.1)
  have hunion : Finset.univ.erase k = S_lt ∪ S_gt := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, S_lt, S_gt]
    constructor
    · intro hne
      have hval : j.1 ≠ k.1 := Fin.val_ne_of_ne hne
      omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
    omega
  have hle_lt : ∑ j ∈ S_lt, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) ≤ 1 / 4 := by
    have hinj : Set.InjOn (fun j : Fin N => k.1 - j.1 - 1) S_lt := by
      intro j₁ h₁ j₂ h₂ heq
      have h₁' : j₁.1 < k.1 := (Finset.mem_filter.mp h₁).2
      have h₂' : j₂.1 < k.1 := (Finset.mem_filter.mp h₂).2
      dsimp at heq
      ext
      omega
    have hmaps : ∀ j ∈ S_lt, k.1 - j.1 - 1 ∈ Finset.range N := by
      intro j hj
      have hj' : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]
      omega
    have hval : ∀ j ∈ S_lt,
        (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = (1 / 5 : ℝ) ^ ((k.1 - j.1 - 1) + 1) := by
      intro j hj
      have hj' : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      congr 1
      omega
    calc ∑ j ∈ S_lt, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ))
        = ∑ j ∈ S_lt, (1 / 5 : ℝ) ^ ((k.1 - j.1 - 1) + 1) := Finset.sum_congr rfl hval
      _ = ∑ d ∈ S_lt.image (fun j : Fin N => k.1 - j.1 - 1), (1 / 5 : ℝ) ^ (d + 1) :=
          (Finset.sum_image (f := fun d => (1 / 5 : ℝ) ^ (d + 1)) hinj).symm
      _ ≤ ∑ d ∈ Finset.range N, (1 / 5 : ℝ) ^ (d + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
      _ ≤ 1 / 4 := sum_geom_fifth_le N
  have hle_gt : ∑ j ∈ S_gt, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) ≤ 1 / 4 := by
    have hinj : Set.InjOn (fun j : Fin N => j.1 - k.1 - 1) S_gt := by
      intro j₁ h₁ j₂ h₂ heq
      have h₁' : k.1 < j₁.1 := (Finset.mem_filter.mp h₁).2
      have h₂' : k.1 < j₂.1 := (Finset.mem_filter.mp h₂).2
      dsimp at heq
      ext
      omega
    have hmaps : ∀ j ∈ S_gt, j.1 - k.1 - 1 ∈ Finset.range N := by
      intro j hj
      have hj' : k.1 < j.1 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]
      omega
    have hval : ∀ j ∈ S_gt,
        (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = (1 / 5 : ℝ) ^ ((j.1 - k.1 - 1) + 1) := by
      intro j hj
      have hj' : k.1 < j.1 := (Finset.mem_filter.mp hj).2
      congr 1
      omega
    calc ∑ j ∈ S_gt, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ))
        = ∑ j ∈ S_gt, (1 / 5 : ℝ) ^ ((j.1 - k.1 - 1) + 1) := Finset.sum_congr rfl hval
      _ = ∑ d ∈ S_gt.image (fun j : Fin N => j.1 - k.1 - 1), (1 / 5 : ℝ) ^ (d + 1) :=
          (Finset.sum_image (f := fun d => (1 / 5 : ℝ) ^ (d + 1)) hinj).symm
      _ ≤ ∑ d ∈ Finset.range N, (1 / 5 : ℝ) ^ (d + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
      _ ≤ 1 / 4 := sum_geom_fifth_le N
  calc ∑ j ∈ Finset.univ.erase k, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)
      ≤ ∑ j ∈ Finset.univ.erase k, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ S_lt, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ))) +
        (∑ j ∈ S_gt, (1 / 5 : ℝ) ^ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ))) := by
        rw [hunion, Finset.sum_union hdisj]
    _ ≤ 1 / 4 + 1 / 4 := add_le_add hle_lt hle_gt
    _ = 1 / 2 := by norm_num

/-! ### Step 2: Modulated Gaussian packets `g` and their Fourier transforms `ghat` -/

private noncomputable def P (N : ℕ) (ε : Fin N → Bool) (x : ℝ) : ℂ :=
  ∑ k : Fin N, sgn (ε k) * (amp k.1 : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))

private noncomputable def g (N : ℕ) (ε : Fin N → Bool) (x : ℝ) : ℂ :=
  (Real.exp (-Real.pi * x ^ 2) : ℂ) * P N ε x

private noncomputable def ghat (N : ℕ) (ε : Fin N → Bool) (ξ : ℝ) : ℂ :=
  ∑ k : Fin N, sgn (ε k) * (amp k.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ)

private lemma continuous_P (N : ℕ) (ε : Fin N → Bool) : Continuous (P N ε) := by
  unfold P
  fun_prop

private lemma continuous_g (N : ℕ) (ε : Fin N → Bool) : Continuous (g N ε) := by
  unfold g
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_P N ε)

private lemma continuous_ghat (N : ℕ) (ε : Fin N → Bool) : Continuous (ghat N ε) := by
  unfold ghat
  fun_prop

private lemma integrable_g_term (ω : ℝ) :
    Integrable (fun x : ℝ =>
      Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2 + 2 * Real.pi * (Complex.I * (ω : ℂ)) * (x : ℂ))) := by
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  simpa [neg_mul] using integrable_cexp_quadratic hb (2 * Real.pi * (Complex.I * (ω : ℂ))) 0

private lemma integrable_g (N : ℕ) (ε : Fin N → Bool) : Integrable (g N ε) := by
  have hEq : g N ε = fun x : ℝ => ∑ k : Fin N, (sgn (ε k) * (amp k.1 : ℂ)) *
      Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (freq k.1 : ℂ)) * (x : ℂ)) := by
    ext x
    unfold g P
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_exp, ← mul_assoc, mul_comm (Complex.exp _) (sgn (ε k) * _), mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hEq]
  exact integrable_finsetSum _ fun k _ => (integrable_g_term (freq k.1)).const_mul _

private lemma integrable_ghat_term (ω : ℝ) :
    Integrable (fun ξ : ℝ => (Real.exp (-Real.pi * (ξ - ω) ^ 2) : ℂ)) := by
  have h1 : Integrable (fun ξ : ℝ => Real.exp (-Real.pi * (ξ - ω) ^ 2)) :=
    (integrable_exp_neg_mul_sq Real.pi_pos).comp_sub_right ω
  exact Complex.ofRealCLM.integrable_comp h1

private lemma integrable_ghat (N : ℕ) (ε : Fin N → Bool) : Integrable (ghat N ε) := by
  unfold ghat
  exact integrable_finsetSum _ fun k _ => (integrable_ghat_term (freq k.1)).const_mul _

private lemma fourier_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) (w : ℝ) :
    𝓕 (fun x => ∑ i ∈ s, F i x) w = ∑ i ∈ s, 𝓕 (F i) w := by
  simp only [fourier_real_eq_integral_exp_smul, smul_eq_mul, Finset.mul_sum]
  refine integral_finsetSum s fun i hi => ?_
  have hbd : ∀ x : ℝ, ‖Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * F i x‖ = ‖F i x‖ := by
    intro x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Integrable.mono' (hF i hi).norm ?_ (Filter.Eventually.of_forall fun x => (hbd x).le)
  exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul (hF i hi).aestronglyMeasurable)

private lemma fourier_const_mul (c : ℂ) (F : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun x => c * F x) w = c * 𝓕 F w := by
  simp only [fourier_real_eq_integral_exp_smul, smul_eq_mul]
  have hEq : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * (c * F x)) =
      fun x : ℝ => c * (Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * F x) := by
    ext x; ring
  rw [hEq, integral_const_mul]

private lemma fourier_g (N : ℕ) (ε : Fin N → Bool) : 𝓕 (g N ε) = ghat N ε := by
  ext ξ
  have hEq : g N ε = fun x : ℝ => ∑ k : Fin N, (sgn (ε k) * (amp k.1 : ℂ)) *
      Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (freq k.1 : ℂ)) * (x : ℂ)) := by
    ext x
    unfold g P
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_exp, ← mul_assoc, mul_comm (Complex.exp _) (sgn (ε k) * _), mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hEq, fourier_finset_sum _ _ (fun k _ => (integrable_g_term (freq k.1)).const_mul _)]
  unfold ghat
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_const_mul]
  have hgauss := congrFun (fourier_gaussian_pi' (b := (1 : ℂ)) (by simp)
    (Complex.I * (freq k.1 : ℂ))) ξ
  rw [hgauss]
  congr 1
  simp only [Complex.one_cpow, div_one, one_mul]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by simp [Complex.I_sq]
  ring_nf
  simp only [Complex.I_sq, hI4]
  ring

private lemma fourier_ghat (N : ℕ) (ε : Fin N → Bool) (x : ℝ) :
    𝓕 (ghat N ε) x = g N ε (-x) := by
  unfold ghat
  rw [fourier_finset_sum _ _ (fun k _ => (integrable_ghat_term (freq k.1)).const_mul _)]
  unfold g P
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_const_mul]
  have hsplit : (fun ξ : ℝ => (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ)) =
      fun ξ : ℝ => Complex.exp (-Real.pi * (freq k.1 : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (1 : ℂ) * (ξ : ℂ) ^ 2 + 2 * Real.pi * (freq k.1 : ℂ) * (ξ : ℂ)) := by
    ext ξ
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, fourier_const_mul]
  have hgauss := congrFun (fourier_gaussian_pi' (b := (1 : ℂ)) (by simp) (freq k.1 : ℂ)) x
  rw [hgauss]
  simp only [Complex.one_cpow, div_one, one_mul]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  have hrhs : Complex.exp ((-Real.pi * (-x) ^ 2 : ℝ) : ℂ) *
      (sgn (ε k) * (amp k.1 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * ((-x : ℝ) : ℂ))) =
      sgn (ε k) * (amp k.1 : ℂ) *
        Complex.exp (((-Real.pi * (-x) ^ 2 : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (freq k.1 : ℂ) * ((-x : ℝ) : ℂ)) := by
    rw [Complex.exp_add]
    ring
  rw [hrhs]
  refine congrArg ((sgn (ε k) * (amp k.1 : ℂ)) * ·) (congrArg Complex.exp ?_)
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma volume_comp_neg (f : ℝ → ℂ) (t : ℝ) :
    volume {x : ℝ | t < ‖f (-x)‖} = volume {x : ℝ | t < ‖f x‖} := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hpre : {x : ℝ | t < ‖f (-x)‖} = (MeasurableEquiv.neg ℝ) ⁻¹' {x : ℝ | t < ‖f x‖} := rfl
  rw [hpre]
  exact hmp.measure_preimage_equiv {x : ℝ | t < ‖f x‖}

private lemma lorentz2Norm_comp_neg (q : ℝ) (f : ℝ → ℂ) :
    lorentz2Norm q (fun x => f (-x)) = lorentz2Norm q f := by
  unfold lorentz2Norm
  simp_rw [volume_comp_neg]

private lemma lorentz2InfNorm_comp_neg (f : ℝ → ℂ) :
    lorentz2InfNorm (fun x => f (-x)) = lorentz2InfNorm f := by
  unfold lorentz2InfNorm
  simp_rw [volume_comp_neg]

/-! ### Step 3: Khintchine 4th-moment induction, pigeonhole `ε₀`, and `L¹`/`L²`/`L⁴`/Paley-Zygmund -/

private lemma complex_norm_add_sub_sq (A B : ℂ) :
    ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 = 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma complex_norm_add_sub_fourth (A B : ℂ) :
    ‖A + B‖ ^ 4 + ‖A - B‖ ^ 4 ≤ 2 * (‖A‖ ^ 4 + 6 * ‖A‖ ^ 2 * ‖B‖ ^ 2 + ‖B‖ ^ 4) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := fun z => by ring
  rw [hsq, hsq, hsq, hsq, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (A.re * B.im - A.im * B.re)]

private def finConsBool (n : ℕ) (b : Bool) (ε : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ => Bool) b ε

private def finConsBoolEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := finConsBool n p.1 p.2
  invFun ε := (ε 0, fun i => ε i.succ)
  left_inv p := by ext <;> simp [finConsBool]
  right_inv ε := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [finConsBool]

private lemma khintchine_sq_and_fourth : ∀ (n : ℕ) (z : Fin n → ℂ),
    (∑ ε : Fin n → Bool, ‖∑ k : Fin n, sgn (ε k) * z k‖ ^ 2 =
      (2 : ℝ) ^ n * ∑ k : Fin n, ‖z k‖ ^ 2) ∧
    (∑ ε : Fin n → Bool, ‖∑ k : Fin n, sgn (ε k) * z k‖ ^ 4 ≤
      3 * (2 : ℝ) ^ n * (∑ k : Fin n, ‖z k‖ ^ 2) ^ 2)
  | 0, z => by simp
  | n + 1, z => by
    let z' : Fin n → ℂ := fun i => z i.succ
    obtain ⟨ih2, ih4⟩ := khintchine_sq_and_fourth n z'
    let A : (Fin n → Bool) → ℂ := fun ε => ∑ k : Fin n, sgn (ε k) * z' k
    let T : ℝ := ∑ k : Fin n, ‖z' k‖ ^ 2
    have hsplit_sum : ∀ (b : Bool) (ε : Fin n → Bool),
        (∑ k : Fin (n + 1), sgn (finConsBool n b ε k) * z k) = sgn b * z 0 + A ε := by
      intro b ε
      rw [Fin.sum_univ_succ]
      simp [A, z', finConsBool]
    have hsum_eq : ∀ F : (Fin (n + 1) → Bool) → ℝ,
        (∑ ε : Fin (n + 1) → Bool, F ε) =
          ∑ ε : Fin n → Bool, (F (finConsBool n true ε) + F (finConsBool n false ε)) := by
      intro F
      rw [← (finConsBoolEquiv n).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ε _ => ?_
      simp [finConsBoolEquiv, add_comm]
    have hT_eq : (∑ k : Fin (n + 1), ‖z k‖ ^ 2) = ‖z 0‖ ^ 2 + T := by
      rw [Fin.sum_univ_succ]
    constructor
    · rw [hsum_eq, hT_eq]
      have hterm : ∀ ε : Fin n → Bool,
          ‖∑ k : Fin (n + 1), sgn (finConsBool n true ε k) * z k‖ ^ 2 +
            ‖∑ k : Fin (n + 1), sgn (finConsBool n false ε k) * z k‖ ^ 2 =
              2 * (‖A ε‖ ^ 2 + ‖z 0‖ ^ 2) := by
        intro ε
        rw [hsplit_sum true ε, hsplit_sum false ε]
        simp only [sgn, ↓reduceIte, one_mul, Bool.false_eq_true, neg_mul,
          add_comm (z 0) (A ε), neg_add_eq_sub]
        exact complex_norm_add_sub_sq (A ε) (z 0)
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [ih2]
      ring
    · rw [hsum_eq, hT_eq]
      have hterm : ∀ ε : Fin n → Bool,
          ‖∑ k : Fin (n + 1), sgn (finConsBool n true ε k) * z k‖ ^ 4 +
            ‖∑ k : Fin (n + 1), sgn (finConsBool n false ε k) * z k‖ ^ 4 ≤
              2 * (‖A ε‖ ^ 4 + 6 * ‖A ε‖ ^ 2 * ‖z 0‖ ^ 2 + ‖z 0‖ ^ 4) := by
        intro ε
        rw [hsplit_sum true ε, hsplit_sum false ε]
        simp only [sgn, ↓reduceIte, one_mul, Bool.false_eq_true, neg_mul,
          add_comm (z 0) (A ε), neg_add_eq_sub]
        exact complex_norm_add_sub_fourth (A ε) (z 0)
      calc ∑ ε : Fin n → Bool,
            (‖∑ k : Fin (n + 1), sgn (finConsBool n true ε k) * z k‖ ^ 4 +
              ‖∑ k : Fin (n + 1), sgn (finConsBool n false ε k) * z k‖ ^ 4)
          ≤ ∑ ε : Fin n → Bool, 2 * (‖A ε‖ ^ 4 + 6 * ‖A ε‖ ^ 2 * ‖z 0‖ ^ 2 + ‖z 0‖ ^ 4) :=
            Finset.sum_le_sum fun ε _ => hterm ε
        _ = 2 * ((∑ ε : Fin n → Bool, ‖A ε‖ ^ 4) +
            6 * (∑ ε : Fin n → Bool, ‖A ε‖ ^ 2) * ‖z 0‖ ^ 2 +
            (2 : ℝ) ^ n * ‖z 0‖ ^ 4) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ 2 * (3 * (2 : ℝ) ^ n * T ^ 2 + 6 * ((2 : ℝ) ^ n * T) * ‖z 0‖ ^ 2 +
            (2 : ℝ) ^ n * ‖z 0‖ ^ 4) := by
            rw [ih2]
            gcongr
        _ ≤ 3 * (2 : ℝ) ^ (n + 1) * (‖z 0‖ ^ 2 + T) ^ 2 := by
            have hnn : 0 ≤ (2 : ℝ) ^ n * ‖z 0‖ ^ 4 := by positivity
            rw [pow_succ (2 : ℝ) n]
            nlinarith

private lemma norm_P_le (N : ℕ) (ε : Fin N → Bool) (x : ℝ) :
    ‖P N ε x‖ ≤ N := by
  unfold P
  calc ‖∑ k : Fin N, sgn (ε k) * (amp k.1 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))‖
      ≤ ∑ k : Fin N, ‖sgn (ε k) * (amp k.1 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))‖ = 1 := by
          have h1 : 2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ) =
              ((2 * Real.pi * freq k.1 * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_sgn, hexp, one_mul, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (amp_pos k.1)]
        exact amp_le_one k.1
    _ = N := by simp

private lemma integrable_weighted_P_pow (N : ℕ) (ε : Fin N → Bool) (m : ℕ) :
    Integrable fun x : ℝ => Real.exp (-Real.pi * x ^ 2) * ‖P N ε x‖ ^ m := by
  have hbd : ∀ x : ℝ, ‖Real.exp (-Real.pi * x ^ 2) * ‖P N ε x‖ ^ m‖ ≤
      (N : ℝ) ^ m * Real.exp (-Real.pi * x ^ 2) := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
    gcongr
    exact norm_P_le N ε x
  refine Integrable.mono' ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul ((N : ℝ) ^ m)) ?_
    (Filter.Eventually.of_forall hbd)
  exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    ((continuous_norm.comp (continuous_P N ε)).pow m).aestronglyMeasurable)

private lemma integral_exp_neg_pi_sq : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) = 1 := by
  rw [integral_gaussian Real.pi, div_self Real.pi_pos.ne', Real.sqrt_one]

private lemma exists_good_signs (N : ℕ) :
    ∃ ε₀ : Fin N → Bool,
      ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2 := by
  have hpt : ∀ x : ℝ, ∑ ε : Fin N → Bool, Real.exp (-Real.pi * x ^ 2) * ‖P N ε x‖ ^ 4 ≤
      3 * (2 : ℝ) ^ N * (H N) ^ 2 * Real.exp (-Real.pi * x ^ 2) := by
    intro x
    rw [← Finset.mul_sum]
    let z : Fin N → ℂ := fun k => (amp k.1 : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))
    have hP : ∀ ε : Fin N → Bool, P N ε x = ∑ k : Fin N, sgn (ε k) * z k := by
      intro ε
      unfold P
      refine Finset.sum_congr rfl fun k _ => by simp [z, mul_assoc]
    have hZ : ∑ k : Fin N, ‖z k‖ ^ 2 = H N := by
      unfold H
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))‖ = 1 := by
        have h1 : 2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ) =
            ((2 * Real.pi * freq k.1 * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [show z k = _ from rfl, norm_mul, hexp, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (amp_pos k.1), amp_sq]
    have hkh := (khintchine_sq_and_fourth N z).2
    simp_rw [hP]
    rw [hZ] at hkh
    calc Real.exp (-Real.pi * x ^ 2) * ∑ ε : Fin N → Bool, ‖∑ k : Fin N, sgn (ε k) * z k‖ ^ 4
        ≤ Real.exp (-Real.pi * x ^ 2) * (3 * (2 : ℝ) ^ N * (H N) ^ 2) := by gcongr
      _ = 3 * (2 : ℝ) ^ N * (H N) ^ 2 * Real.exp (-Real.pi * x ^ 2) := by ring
  have hint_sum : ∑ ε : Fin N → Bool, ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε x‖ ^ 4 ≤
      ∑ _ε : Fin N → Bool, (3 * (H N) ^ 2) := by
    have hcard : ∑ _ε : Fin N → Bool, (3 * (H N) ^ 2) = 3 * (2 : ℝ) ^ N * (H N) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hcard, ← integral_finsetSum _ (fun ε _ => integrable_weighted_P_pow N ε 4)]
    calc ∫ x : ℝ, ∑ ε : Fin N → Bool, Real.exp (-Real.pi * x ^ 2) * ‖P N ε x‖ ^ 4
        ≤ ∫ x : ℝ, 3 * (2 : ℝ) ^ N * (H N) ^ 2 * Real.exp (-Real.pi * x ^ 2) :=
          integral_mono (integrable_finsetSum _ fun ε _ => integrable_weighted_P_pow N ε 4)
            ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul _) hpt
      _ = 3 * (2 : ℝ) ^ N * (H N) ^ 2 := by
          rw [integral_const_mul, integral_exp_neg_pi_sq, mul_one]
  have hne : (Finset.univ : Finset (Fin N → Bool)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨ε₀, -, hε₀⟩ := Finset.exists_le_of_sum_le hne hint_sum
  exact ⟨ε₀, hε₀⟩

private lemma integrable_norm_g_pow (N : ℕ) (ε : Fin N → Bool) (m : ℕ) (hm : 1 ≤ m) :
    Integrable fun x : ℝ => ‖g N ε x‖ ^ m := by
  have hbd : ∀ x : ℝ, ‖‖g N ε x‖ ^ m‖ ≤ Real.exp (-Real.pi * x ^ 2) * ‖P N ε x‖ ^ m := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), g, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
    have hexp : Real.exp (-Real.pi * x ^ 2) ^ m ≤ Real.exp (-Real.pi * x ^ 2) := by
      have hle1 : Real.exp (-Real.pi * x ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
      calc Real.exp (-Real.pi * x ^ 2) ^ m
          ≤ Real.exp (-Real.pi * x ^ 2) ^ 1 := pow_le_pow_of_le_one (Real.exp_nonneg _) hle1 hm
        _ = Real.exp (-Real.pi * x ^ 2) := pow_one _
    gcongr
  refine Integrable.mono' (integrable_weighted_P_pow N ε m) ?_ (Filter.Eventually.of_forall hbd)
  exact ((continuous_norm.comp (continuous_g N ε)).pow m).aestronglyMeasurable

private lemma integral_norm_g_pow_four_le {N : ℕ} {ε₀ : Fin N → Bool}
    (hε₀ : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2) :
    ∫ x : ℝ, ‖g N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2 := by
  calc ∫ x : ℝ, ‖g N ε₀ x‖ ^ 4
      ≤ ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 := by
        refine integral_mono (integrable_norm_g_pow N ε₀ 4 (by norm_num))
          (integrable_weighted_P_pow N ε₀ 4) fun x => ?_
        rw [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
        have hle1 : Real.exp (-Real.pi * x ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
        have hpow : Real.exp (-Real.pi * x ^ 2) ^ 4 ≤ Real.exp (-Real.pi * x ^ 2) := by
          calc Real.exp (-Real.pi * x ^ 2) ^ 4
              ≤ Real.exp (-Real.pi * x ^ 2) ^ 1 :=
                pow_le_pow_of_le_one (Real.exp_nonneg _) hle1 (by norm_num)
            _ = Real.exp (-Real.pi * x ^ 2) := pow_one _
        gcongr
    _ ≤ 3 * (H N) ^ 2 := hε₀

private lemma integral_norm_g_le {N : ℕ} (hN : 1 ≤ N) {ε₀ : Fin N → Bool}
    (hε₀ : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2) :
    ∫ x : ℝ, ‖g N ε₀ x‖ ≤ 4 * Real.sqrt (H N) := by
  have hH : 0 < H N := H_pos hN
  set A : ℝ := Real.sqrt (H N)
  have hA : 0 < A := Real.sqrt_pos.mpr hH
  have hpt : ∀ x : ℝ, ‖g N ε₀ x‖ ≤
      A * Real.exp (-Real.pi * x ^ 2) +
        (A ^ 3)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4) := by
    intro x
    rw [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hu : ‖P N ε₀ x‖ ≤ A + (A ^ 3)⁻¹ * ‖P N ε₀ x‖ ^ 4 := by
      by_cases hle : ‖P N ε₀ x‖ ≤ A
      · linarith [show 0 ≤ (A ^ 3)⁻¹ * ‖P N ε₀ x‖ ^ 4 by positivity]
      · push Not at hle
        have h3 : A ^ 3 ≤ ‖P N ε₀ x‖ ^ 3 := pow_le_pow_left₀ hA.le hle.le 3
        have h1 : ‖P N ε₀ x‖ ≤ (A ^ 3)⁻¹ * ‖P N ε₀ x‖ ^ 4 := by
          rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < A ^ 3)]
          calc A ^ 3 * ‖P N ε₀ x‖ ≤ ‖P N ε₀ x‖ ^ 3 * ‖P N ε₀ x‖ := by gcongr
            _ = ‖P N ε₀ x‖ ^ 4 := by ring
            _ = A ^ 3 * ((A ^ 3)⁻¹ * ‖P N ε₀ x‖ ^ 4) := by field_simp
        linarith
    have hexp : 0 ≤ Real.exp (-Real.pi * x ^ 2) := Real.exp_nonneg _
    nlinarith
  have hint_rhs : Integrable fun x : ℝ =>
      A * Real.exp (-Real.pi * x ^ 2) +
        (A ^ 3)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4) :=
    ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul A).add
      ((integrable_weighted_P_pow N ε₀ 4).const_mul (A ^ 3)⁻¹)
  calc ∫ x : ℝ, ‖g N ε₀ x‖
      ≤ ∫ x : ℝ, (A * Real.exp (-Real.pi * x ^ 2) +
          (A ^ 3)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4)) :=
        integral_mono (integrable_g N ε₀).norm hint_rhs hpt
    _ = A * (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2)) +
        (A ^ 3)⁻¹ * (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4) := by
        rw [integral_add ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul A)
          ((integrable_weighted_P_pow N ε₀ 4).const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ A * 1 + (A ^ 3)⁻¹ * (3 * (H N) ^ 2) := by
        rw [integral_exp_neg_pi_sq]
        gcongr
    _ = 4 * A := by
        have hAsq : A ^ 2 = H N := Real.sq_sqrt hH.le
        have hHsq : (H N) ^ 2 = A ^ 4 := by rw [← hAsq]; ring
        rw [hHsq]
        field_simp
        ring

private lemma integral_gaussian_two_pi (Δ : ℝ) :
    (∫ x : ℝ, Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (Δ : ℂ) * (x : ℂ))).re =
      (Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * Δ ^ 2 / 2) := by
  have hb : (0 : ℝ) < (2 * Real.pi : ℂ).re := by
    have : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    linarith [Real.pi_pos]
  have hEq : (fun x : ℝ => Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (Δ : ℂ) * (x : ℂ))) =
      fun x : ℝ => Complex.exp (Complex.I * (2 * Real.pi * (Δ : ℂ)) * (x : ℂ)) *
        Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hEq, fourierIntegral_gaussian hb (2 * Real.pi * (Δ : ℂ))]
  have hdiv : ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp
  have hpow : (((2⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.inv_rpow (by positivity), Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(2 * Real.pi * (Δ : ℂ)) ^ 2 / (4 * (2 * Real.pi : ℂ))) =
      (Real.exp (-Real.pi * Δ ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp
    ring
  rw [hdiv, hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_norm_g_sq_ge (N : ℕ) (ε : Fin N → Bool) :
    (1 / 4 : ℝ) * H N ≤ ∫ x : ℝ, ‖g N ε x‖ ^ 2 := by
  have hterm_int : ∀ j k : Fin N, Integrable fun x : ℝ =>
      sgn (ε j) * sgn (ε k) * ((amp j.1 * amp k.1 : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * ((freq j.1 - freq k.1 : ℝ) : ℂ) * (x : ℂ)) := by
    intro j k
    have hb : (0 : ℝ) < (2 * Real.pi : ℂ).re := by
      have : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
      linarith [Real.pi_pos]
    have h1 := integrable_cexp_quadratic hb (2 * Real.pi * Complex.I * ((freq j.1 - freq k.1 : ℝ) : ℂ)) 0
    have h2 : (fun x : ℝ => Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I * ((freq j.1 - freq k.1 : ℝ) : ℂ)) * (x : ℂ) + 0)) =
        fun x : ℝ => Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * ((freq j.1 - freq k.1 : ℝ) : ℂ) * (x : ℂ)) := by
      ext x; simp
    rw [h2] at h1
    exact h1.const_mul _
  have hnorm_sq : ∀ x : ℝ, (‖g N ε x‖ ^ 2 : ℝ) =
      (∑ j : Fin N, ∑ k : Fin N, sgn (ε j) * sgn (ε k) * ((amp j.1 * amp k.1 : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * ((freq j.1 - freq k.1 : ℝ) : ℂ) * (x : ℂ))).re := by
    intro x
    have hmul : ((‖g N ε x‖ ^ 2 : ℝ) : ℂ) = g N ε x * starRingEnd ℂ (g N ε x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : ‖g N ε x‖ ^ 2 = (g N ε x * starRingEnd ℂ (g N ε x)).re := by
      rw [← hmul, Complex.ofReal_re]
    rw [hre]
    congr 1
    have hconjP : starRingEnd ℂ (P N ε x) =
        ∑ k : Fin N, sgn (ε k) * (amp k.1 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))) := by
      unfold P
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, star_sgn, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [map_mul, Complex.conj_I, map_ofNat]
    have hg_mul : g N ε x * starRingEnd ℂ (g N ε x) =
        ((Real.exp (-Real.pi * x ^ 2) : ℂ) * (Real.exp (-Real.pi * x ^ 2) : ℂ)) *
          (P N ε x * starRingEnd ℂ (P N ε x)) := by
      unfold g
      rw [map_mul, Complex.conj_ofReal]
      ring
    rw [hg_mul, hconjP]
    unfold P
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp2 : (Real.exp (-Real.pi * x ^ 2) : ℂ) * (Real.exp (-Real.pi * x ^ 2) : ℂ) =
        Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp2]
    calc Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2) *
          (sgn (ε j) * (amp j.1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (freq j.1 : ℂ) * (x : ℂ)) *
          (sgn (ε k) * (amp k.1 : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ)))))
        = sgn (ε j) * sgn (ε k) * ((amp j.1 * amp k.1 : ℝ) : ℂ) *
          (Complex.exp (-(2 * Real.pi : ℂ) * (x : ℂ) ^ 2) *
            (Complex.exp (2 * Real.pi * Complex.I * (freq j.1 : ℂ) * (x : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (freq k.1 : ℂ) * (x : ℂ))))) := by
          push_cast; ring
      _ = _ := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hint_eq : ∫ x : ℝ, ‖g N ε x‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N,
        (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
    simp_rw [hnorm_sq]
    have hre_int := Complex.reCLM.integral_comp_comm
      (integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ =>
        integrable_finsetSum (Finset.univ : Finset (Fin N)) fun k _ => hterm_int j k)
    change (∫ x : ℝ, Complex.reCLM _) = _
    rw [hre_int, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hterm_int j k),
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => hterm_int j k), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have hsgn_im : (sgn (ε j) * sgn (ε k)).im = 0 := by
      cases ε j <;> cases ε k <;> simp [sgn]
    have hcoeff_im : (sgn (ε j) * sgn (ε k) * ((amp j.1 * amp k.1 : ℝ) : ℂ)).im = 0 := by
      simp [Complex.mul_im, hsgn_im]
    have hcoeff_re : (sgn (ε j) * sgn (ε k) * ((amp j.1 * amp k.1 : ℝ) : ℂ)).re =
        (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) := by
      simp [Complex.mul_re, hsgn_im]
    change ((sgn (ε j) * sgn (ε k) * ((amp j.1 * amp k.1 : ℝ) : ℂ)) * _).re = _
    rw [Complex.mul_re, hcoeff_im, zero_mul, sub_zero, hcoeff_re, integral_gaussian_two_pi]
  rw [hint_eq]
  have hsplit : (∑ j : Fin N, ∑ k : Fin N,
      (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
        ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2))) =
      (Real.sqrt 2)⁻¹ * H N +
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
    have h1 : ∀ j : Fin N,
        (∑ k : Fin N, (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2))) =
        (Real.sqrt 2)⁻¹ * ((j.1 + 1 : ℝ))⁻¹ +
        ∑ k ∈ Finset.univ.erase j,
          (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
            ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [sgn_mul_self, Complex.one_re, one_mul, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        Real.exp_zero, mul_one]
      rw [← sq, amp_sq, mul_comm]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hsplit]
  have hoff : -( (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * H N ) ≤
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
    have hneg_le : ∀ j : Fin N, ∀ k ∈ Finset.univ.erase j,
        -((Real.sqrt 2)⁻¹ * (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) *
          Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)) ≤
        (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
      intro j k hk
      have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1.symm
      have hd1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := one_le_abs_sub_nat hne
      have hexp : Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2) ≤
          Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        apply Real.exp_le_exp.mpr
        have hdiff : freq j.1 - freq k.1 = 10 * ((j.1 : ℝ) - (k.1 : ℝ)) := by unfold freq; ring
        rw [hdiff, mul_pow, ← sq_abs ((j.1 : ℝ) - (k.1 : ℝ))]
        nlinarith [Real.pi_gt_three]
      have ham : amp j.1 * amp k.1 ≤ ((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2 := by
        nlinarith [sq_nonneg (amp j.1 - amp k.1)]
      have hsgn_ge : (-1 : ℝ) ≤ (sgn (ε j) * sgn (ε k)).re := by
        cases ε j <;> cases ε k <;> simp [sgn]
      have hprod_nn : 0 ≤ (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
        have := amp_pos j.1
        have := amp_pos k.1
        positivity
      have hstep1 : -((amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2))) ≤
          (sgn (ε j) * sgn (ε k)).re * (amp j.1 * amp k.1) *
            ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) := by
        nlinarith
      have hstep2 : (amp j.1 * amp k.1) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2)) ≤
          (Real.sqrt 2)⁻¹ * (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) *
            Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        have h1 : (amp j.1 * amp k.1) * Real.exp (-Real.pi * (freq j.1 - freq k.1) ^ 2 / 2) ≤
            (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
          have := amp_pos j.1
          have := amp_pos k.1
          exact mul_le_mul ham hexp (Real.exp_nonneg _) (by positivity)
        have hsq2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
        nlinarith
      linarith
    have hsum_sym : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) =
        ∑ j : Fin N, (amp j.1) ^ 2 *
          ∑ k ∈ Finset.univ.erase j, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
      have h1 : ∀ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) =
          (1 / 2 : ℝ) * (∑ k ∈ Finset.univ.erase j, (amp j.1) ^ 2 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)) +
          (1 / 2 : ℝ) * (∑ k ∈ Finset.univ.erase j, (amp k.1) ^ 2 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)) := by
        intro j
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            (amp k.1) ^ 2 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)) =
          ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            (amp j.1) ^ 2 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        have hite : ∀ f : Fin N → Fin N → ℝ,
            (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, f j k) =
            ∑ j : Fin N, ∑ k : Fin N, if k = j then 0 else f j k := by
          intro f
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_neg (Finset.mem_erase.mp hk).1]
        rw [hite, hite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [if_neg (Ne.symm hkj), if_neg hkj, abs_sub_comm]
      rw [hswap]
      simp_rw [← Finset.mul_sum]
      ring
    have hbound : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        (Real.sqrt 2)⁻¹ * (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) *
          Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤
        (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * H N := by
      have hfactor : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          (Real.sqrt 2)⁻¹ * (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) *
            Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) =
          (Real.sqrt 2)⁻¹ * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            (((amp j.1) ^ 2 + (amp k.1) ^ 2) / 2) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfactor, hsum_sym]
      have hsum_le : ∑ j : Fin N, (amp j.1) ^ 2 *
            ∑ k ∈ Finset.univ.erase j, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤
          (1 / 2 : ℝ) * H N := by
        calc ∑ j : Fin N, (amp j.1) ^ 2 *
              ∑ k ∈ Finset.univ.erase j, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)
            ≤ ∑ j : Fin N, (amp j.1) ^ 2 * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hnn : 0 ≤ (amp j.1) ^ 2 := sq_nonneg _
              have hoff_j : ∑ k ∈ Finset.univ.erase j, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤
                  1 / 2 := by
                simpa only [abs_sub_comm] using sum_offdiag_exp_le N j
              exact mul_le_mul_of_nonneg_left hoff_j hnn
          _ = (1 / 2 : ℝ) * H N := by
              rw [← Finset.sum_mul, mul_comm]
              congr 1
              unfold H
              exact Finset.sum_congr rfl fun j _ => amp_sq j.1
      have hsq2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
      calc (Real.sqrt 2)⁻¹ * ∑ j : Fin N, (amp j.1) ^ 2 *
            ∑ k ∈ Finset.univ.erase j, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)
          ≤ (Real.sqrt 2)⁻¹ * ((1 / 2 : ℝ) * H N) := by gcongr
        _ = (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * H N := by ring
    have hsum_neg := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k hk => hneg_le j k hk
    simp only [Finset.sum_neg_distrib] at hsum_neg
    linarith
  have hsqrt2 : (1 / 4 : ℝ) ≤ (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) := by
    have h1 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hpos : 0 < Real.sqrt 2 := by positivity
    rw [← mul_le_mul_iff_left₀ hpos]
    calc (1 / 4 : ℝ) * Real.sqrt 2 ≤ (1 / 4 : ℝ) * 2 := by gcongr
      _ = (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * Real.sqrt 2 := by field_simp; norm_num
  have hHnn : 0 ≤ H N := Finset.sum_nonneg fun k _ => by positivity
  nlinarith

private lemma meas_g_lower {N : ℕ} (hN : 1 ≤ N) {ε₀ : Fin N → Bool}
    (hε₀ : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2) :
    ENNReal.ofReal (1 / 600) ≤ volume {x : ℝ | Real.sqrt (H N / 80) < ‖g N ε₀ x‖} := by
  have hH : 0 < H N := H_pos hN
  have htail : ∫ x in (Set.Icc (-2 : ℝ) 2)ᶜ, ‖g N ε₀ x‖ ^ 2 ≤ (1 / 20 : ℝ) * H N := by
    have hexp4pi : 4 * Real.exp (-4 * Real.pi) ≤ 1 / 20 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h81 : (81 : ℝ) ≤ Real.exp (4 * Real.pi) := by
        calc (81 : ℝ) = 3 ^ 4 := by norm_num
          _ ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
          _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (4 * Real.pi) := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
      rw [show -4 * Real.pi = -(4 * Real.pi) by ring, Real.exp_neg]
      have hinv : (Real.exp (4 * Real.pi))⁻¹ ≤ (81 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h81
      linarith
    have hpt : ∀ x : ℝ, (Set.Icc (-2 : ℝ) 2)ᶜ.indicator (fun y => ‖g N ε₀ y‖ ^ 2) x ≤
        Real.exp (-4 * Real.pi) *
          (H N * Real.exp (-Real.pi * x ^ 2) +
            (H N)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4)) := by
      intro x
      by_cases hx : x ∈ (Set.Icc (-2 : ℝ) 2)ᶜ
      · rw [Set.indicator_of_mem hx]
        have hx2 : 4 ≤ x ^ 2 := by
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
          rcases hx with h | h <;> nlinarith
        have hexp_le : Real.exp (-Real.pi * x ^ 2) ^ 2 ≤
            Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * x ^ 2) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (Real.exp_nonneg _)
        have hu2 : ‖P N ε₀ x‖ ^ 2 ≤ H N + (H N)⁻¹ * ‖P N ε₀ x‖ ^ 4 := by
          have hsq : 0 ≤ (H N - ‖P N ε₀ x‖ ^ 2) ^ 2 := sq_nonneg _
          have h2 : H N * ‖P N ε₀ x‖ ^ 2 ≤ (H N) ^ 2 + ‖P N ε₀ x‖ ^ 4 := by
            nlinarith [sq_nonneg ‖P N ε₀ x‖]
          rw [← mul_le_mul_iff_right₀ hH]
          calc H N * ‖P N ε₀ x‖ ^ 2 ≤ (H N) ^ 2 + ‖P N ε₀ x‖ ^ 4 := h2
            _ = H N * (H N + (H N)⁻¹ * ‖P N ε₀ x‖ ^ 4) := by field_simp
        rw [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
        calc Real.exp (-Real.pi * x ^ 2) ^ 2 * ‖P N ε₀ x‖ ^ 2
            ≤ (Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * x ^ 2)) *
                (H N + (H N)⁻¹ * ‖P N ε₀ x‖ ^ 4) :=
              mul_le_mul hexp_le hu2 (sq_nonneg _) (by positivity)
          _ = Real.exp (-4 * Real.pi) *
                (H N * Real.exp (-Real.pi * x ^ 2) +
                  (H N)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4)) := by ring
      · rw [Set.indicator_of_notMem hx]
        positivity
    have hint_l : Integrable ((Set.Icc (-2 : ℝ) 2)ᶜ.indicator fun y => ‖g N ε₀ y‖ ^ 2) :=
      (integrable_norm_g_pow N ε₀ 2 (by norm_num)).indicator measurableSet_Icc.compl
    have hint_r : Integrable fun x : ℝ => Real.exp (-4 * Real.pi) *
        (H N * Real.exp (-Real.pi * x ^ 2) +
          (H N)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4)) :=
      (((integrable_exp_neg_mul_sq Real.pi_pos).const_mul (H N)).add
        ((integrable_weighted_P_pow N ε₀ 4).const_mul (H N)⁻¹)).const_mul _
    rw [← integral_indicator measurableSet_Icc.compl]
    calc ∫ x : ℝ, (Set.Icc (-2 : ℝ) 2)ᶜ.indicator (fun y => ‖g N ε₀ y‖ ^ 2) x
        ≤ ∫ x : ℝ, Real.exp (-4 * Real.pi) *
            (H N * Real.exp (-Real.pi * x ^ 2) +
              (H N)⁻¹ * (Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4)) :=
          integral_mono hint_l hint_r hpt
      _ = Real.exp (-4 * Real.pi) *
            (H N * (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2)) +
              (H N)⁻¹ * (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4)) := by
          rw [integral_const_mul, integral_add ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul _)
            ((integrable_weighted_P_pow N ε₀ 4).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ Real.exp (-4 * Real.pi) * (H N * 1 + (H N)⁻¹ * (3 * (H N) ^ 2)) := by
          rw [integral_exp_neg_pi_sq]
          gcongr
      _ = (4 * Real.exp (-4 * Real.pi)) * H N := by field_simp; ring
      _ ≤ (1 / 20 : ℝ) * H N := by gcongr
  have hIcc : (1 / 5 : ℝ) * H N ≤ ∫ x in Set.Icc (-2 : ℝ) 2, ‖g N ε₀ x‖ ^ 2 := by
    have hsplit := integral_add_compl (s := Set.Icc (-2 : ℝ) 2) measurableSet_Icc
      (integrable_norm_g_pow N ε₀ 2 (by norm_num))
    have htot := integral_norm_g_sq_ge N ε₀
    linarith
  set t₀ : ℝ := Real.sqrt (H N / 80)
  set M : ℝ := Real.sqrt (60 * H N)
  have ht₀_sq : t₀ ^ 2 = H N / 80 := Real.sq_sqrt (by positivity)
  have hM_sq : M ^ 2 = 60 * H N := Real.sq_sqrt (by positivity)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  let E : Set ℝ := {x : ℝ | t₀ < ‖g N ε₀ x‖}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_norm.comp (continuous_g N ε₀)).measurable
  have hpt_enn : ∀ x : ℝ, ENNReal.ofReal (‖g N ε₀ x‖ ^ 2) ≤
      ENNReal.ofReal (t₀ ^ 2) + E.indicator (fun _ => ENNReal.ofReal (M ^ 2)) x +
        ENNReal.ofReal ((M ^ 2)⁻¹ * ‖g N ε₀ x‖ ^ 4) := by
    intro x
    by_cases h1 : ‖g N ε₀ x‖ ≤ t₀
    · calc ENNReal.ofReal (‖g N ε₀ x‖ ^ 2)
          ≤ ENNReal.ofReal (t₀ ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (g N ε₀ x)])
        _ ≤ _ := le_trans le_self_add le_self_add
    · push Not at h1
      have hxE : x ∈ E := h1
      by_cases h2 : ‖g N ε₀ x‖ ≤ M
      · rw [Set.indicator_of_mem hxE]
        calc ENNReal.ofReal (‖g N ε₀ x‖ ^ 2)
            ≤ ENNReal.ofReal (M ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (g N ε₀ x)])
          _ ≤ ENNReal.ofReal (t₀ ^ 2) + ENNReal.ofReal (M ^ 2) := le_add_self
          _ ≤ _ := le_self_add
      · push Not at h2
        have hsq : ‖g N ε₀ x‖ ^ 2 ≤ (M ^ 2)⁻¹ * ‖g N ε₀ x‖ ^ 4 := by
          rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < M ^ 2)]
          calc M ^ 2 * ‖g N ε₀ x‖ ^ 2 ≤ ‖g N ε₀ x‖ ^ 2 * ‖g N ε₀ x‖ ^ 2 := by
                have : M ^ 2 ≤ ‖g N ε₀ x‖ ^ 2 := by nlinarith [hM_pos]
                gcongr
            _ = ‖g N ε₀ x‖ ^ 4 := by ring
            _ = M ^ 2 * ((M ^ 2)⁻¹ * ‖g N ε₀ x‖ ^ 4) := by
                have hMne : M ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < M ^ 2).ne'
                field_simp
        exact (ENNReal.ofReal_le_ofReal hsq).trans le_add_self
  have hlint_lower : ENNReal.ofReal ((1 / 5 : ℝ) * H N) ≤
      ∫⁻ x in Set.Icc (-2 : ℝ) 2, ENNReal.ofReal (‖g N ε₀ x‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_g_pow N ε₀ 2 (by norm_num)).integrableOn
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hIcc
  have hvol_Icc : volume (Set.Icc (-2 : ℝ) 2) = ENNReal.ofReal 4 := by
    rw [Real.volume_Icc]
    norm_num
  have hlint_upper : ∫⁻ x in Set.Icc (-2 : ℝ) 2, ENNReal.ofReal (‖g N ε₀ x‖ ^ 2) ≤
      ENNReal.ofReal ((1 / 20 : ℝ) * H N) + ENNReal.ofReal (60 * H N) * volume E +
        ENNReal.ofReal ((1 / 20 : ℝ) * H N) := by
    have h1 := lintegral_mono (μ := volume.restrict (Set.Icc (-2 : ℝ) 2)) hpt_enn
    have hmeas1 : Measurable fun _ : ℝ => ENNReal.ofReal (t₀ ^ 2) := measurable_const
    have hmeas12 : Measurable fun x : ℝ =>
        ENNReal.ofReal (t₀ ^ 2) + E.indicator (fun _ => ENNReal.ofReal (M ^ 2)) x :=
      hmeas1.add (measurable_const.indicator hE_meas)
    rw [lintegral_add_left hmeas12, lintegral_add_left hmeas1] at h1
    refine h1.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [lintegral_const, Measure.restrict_apply_univ, hvol_Icc, ht₀_sq,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [lintegral_indicator hE_meas, lintegral_const, Measure.restrict_apply_univ, hM_sq,
        Measure.restrict_apply hE_meas]
      gcongr
      exact Set.inter_subset_left
    · calc ∫⁻ x in Set.Icc (-2 : ℝ) 2, ENNReal.ofReal ((M ^ 2)⁻¹ * ‖g N ε₀ x‖ ^ 4)
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((M ^ 2)⁻¹ * ‖g N ε₀ x‖ ^ 4) :=
            setLIntegral_le_lintegral (Set.Icc (-2 : ℝ) 2) _
        _ = ENNReal.ofReal (∫ x : ℝ, (M ^ 2)⁻¹ * ‖g N ε₀ x‖ ^ 4) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrable_norm_g_pow N ε₀ 4 (by norm_num)).const_mul _)
              (Filter.Eventually.of_forall fun _ => by positivity)).symm
        _ ≤ ENNReal.ofReal ((1 / 20 : ℝ) * H N) := by
            rw [integral_const_mul, hM_sq]
            apply ENNReal.ofReal_le_ofReal
            calc (60 * H N)⁻¹ * ∫ x : ℝ, ‖g N ε₀ x‖ ^ 4
                ≤ (60 * H N)⁻¹ * (3 * (H N) ^ 2) := by
                  gcongr
                  exact integral_norm_g_pow_four_le hε₀
              _ = (1 / 20 : ℝ) * H N := by field_simp; ring
  have hcomb := hlint_lower.trans hlint_upper
  by_contra hlt
  push Not at hlt
  have hstrict : ENNReal.ofReal ((1 / 20 : ℝ) * H N) + ENNReal.ofReal (60 * H N) * volume E +
      ENNReal.ofReal ((1 / 20 : ℝ) * H N) < ENNReal.ofReal ((1 / 5 : ℝ) * H N) := by
    have hmul : ENNReal.ofReal (60 * H N) * volume E <
        ENNReal.ofReal (60 * H N) * ENNReal.ofReal (1 / 600) := by
      rw [mul_comm (ENNReal.ofReal (60 * H N)), mul_comm (ENNReal.ofReal (60 * H N))]
      refine ENNReal.mul_lt_mul_left ?_ ENNReal.ofReal_ne_top hlt
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    calc ENNReal.ofReal ((1 / 20 : ℝ) * H N) + ENNReal.ofReal (60 * H N) * volume E +
          ENNReal.ofReal ((1 / 20 : ℝ) * H N)
        < ENNReal.ofReal ((1 / 20 : ℝ) * H N) +
            ENNReal.ofReal (60 * H N) * ENNReal.ofReal (1 / 600) +
            ENNReal.ofReal ((1 / 20 : ℝ) * H N) := by
          refine ENNReal.add_lt_add_right ENNReal.ofReal_ne_top ?_
          exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hmul
      _ = ENNReal.ofReal ((1 / 5 : ℝ) * H N) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  exact hstrict.not_ge hcomb

/-! ### Step 4: Pointwise and distribution-function bounds for `ghat` -/

private lemma tail_sum_ratio_le (N : ℕ) (k : Fin N) {c : ℝ} (hc : 10 ≤ c) :
    ∑ j ∈ Finset.univ.erase k,
      amp j.1 * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤ (1 / 4 : ℝ) * amp k.1 := by
  have h1 : ∀ j ∈ Finset.univ.erase k,
      amp j.1 * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤
        (1 / 2 : ℝ) * amp k.1 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
    intro j hj
    have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
    have hd1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := one_le_abs_sub_nat hjk
    have hrat := amp_ratio_le hjk
    have hexp_dom : 2 * |(j.1 : ℝ) - (k.1 : ℝ)| * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤
        (1 / 2 : ℝ) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
      have h6 : 4 * |(j.1 : ℝ) - (k.1 : ℝ)| ≤ Real.exp (6 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        linarith [Real.add_one_le_exp (6 * |(j.1 : ℝ) - (k.1 : ℝ)|)]
      have hc6 : Real.exp (6 * |(j.1 : ℝ) - (k.1 : ℝ)|) ≤
          Real.exp ((c - 4) * |(j.1 : ℝ) - (k.1 : ℝ)|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpos : 0 < Real.exp (c * |(j.1 : ℝ) - (k.1 : ℝ)|) := Real.exp_pos _
      rw [← mul_le_mul_iff_left₀ hpos]
      have hL : 2 * |(j.1 : ℝ) - (k.1 : ℝ)| * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|) *
          Real.exp (c * |(j.1 : ℝ) - (k.1 : ℝ)|) = 2 * |(j.1 : ℝ) - (k.1 : ℝ)| := by
        rw [mul_assoc, ← Real.exp_add]
        have : -c * |(j.1 : ℝ) - (k.1 : ℝ)| + c * |(j.1 : ℝ) - (k.1 : ℝ)| = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      have hR : (1 / 2 : ℝ) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) *
          Real.exp (c * |(j.1 : ℝ) - (k.1 : ℝ)|) =
          (1 / 2 : ℝ) * Real.exp ((c - 4) * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hL, hR]
      linarith
    calc amp j.1 * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|)
        ≤ (2 * |(j.1 : ℝ) - (k.1 : ℝ)| * amp k.1) * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|) :=
          mul_le_mul_of_nonneg_right hrat (Real.exp_nonneg _)
      _ = amp k.1 * (2 * |(j.1 : ℝ) - (k.1 : ℝ)| * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|)) := by ring
      _ ≤ amp k.1 * ((1 / 2 : ℝ) * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hexp_dom (amp_pos k.1).le
      _ = (1 / 2 : ℝ) * amp k.1 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by ring
  calc ∑ j ∈ Finset.univ.erase k, amp j.1 * Real.exp (-c * |(j.1 : ℝ) - (k.1 : ℝ)|)
      ≤ ∑ j ∈ Finset.univ.erase k,
          (1 / 2 : ℝ) * amp k.1 * Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) :=
        Finset.sum_le_sum h1
    _ = (1 / 2 : ℝ) * amp k.1 *
          ∑ j ∈ Finset.univ.erase k, Real.exp (-4 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * amp k.1 * (1 / 2 : ℝ) := by
        have := amp_pos k.1
        gcongr
        exact sum_offdiag_exp_le N k
    _ = (1 / 4 : ℝ) * amp k.1 := by ring

private lemma norm_ghat_lower_on_peak (N : ℕ) (ε : Fin N → Bool) (k : Fin N) {ξ : ℝ}
    (hξ : |ξ - freq k.1| ≤ 1 / 4) :
    (1 / 4 : ℝ) * amp k.1 ≤ ‖ghat N ε ξ‖ := by
  unfold ghat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hmain : (1 / 2 : ℝ) * amp k.1 ≤
      ‖sgn (ε k) * (amp k.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_sgn, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (amp_pos k.1), abs_of_pos (Real.exp_pos _)]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) := by
      have hsq : (ξ - freq k.1) ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (ξ - freq k.1)]
      have h1 : 1 - Real.pi * (ξ - freq k.1) ^ 2 ≤ Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) := by
        linarith [Real.add_one_le_exp (-Real.pi * (ξ - freq k.1) ^ 2)]
      nlinarith [Real.pi_lt_four]
    nlinarith [amp_pos k.1]
  have hrest : ‖∑ j ∈ Finset.univ.erase k,
      sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)‖ ≤
      (1 / 4 : ℝ) * amp k.1 := by
    calc ‖∑ j ∈ Finset.univ.erase k,
          sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)‖
        ≤ ∑ j ∈ Finset.univ.erase k,
          ‖sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, amp j.1 * Real.exp (-10 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_mul, norm_sgn, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (amp_pos j.1),
            abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (amp_pos j.1).le
          have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          have hd1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := one_le_abs_sub_nat hjk
          have hdist : 9 * |(j.1 : ℝ) - (k.1 : ℝ)| ≤ |ξ - freq j.1| := by
            have htri : |freq j.1 - freq k.1| ≤ |ξ - freq j.1| + |ξ - freq k.1| := by
              have h1 : freq j.1 - freq k.1 = (ξ - freq k.1) - (ξ - freq j.1) := by ring
              rw [h1]
              have := abs_sub (ξ - freq k.1) (ξ - freq j.1)
              linarith
            have hf : |freq j.1 - freq k.1| = 10 * |(j.1 : ℝ) - (k.1 : ℝ)| := by
              have h1 : freq j.1 - freq k.1 = 10 * ((j.1 : ℝ) - (k.1 : ℝ)) := by unfold freq; ring
              rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
            linarith
          have hsq : (9 * |(j.1 : ℝ) - (k.1 : ℝ)|) ^ 2 ≤ (ξ - freq j.1) ^ 2 := by
            rw [← sq_abs (ξ - freq j.1)]
            nlinarith [abs_nonneg (ξ - freq j.1)]
          nlinarith [Real.pi_gt_three]
      _ ≤ (1 / 4 : ℝ) * amp k.1 := tail_sum_ratio_le N k le_rfl
  have htri := norm_add_le
    (sgn (ε k) * (amp k.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ) +
      ∑ j ∈ Finset.univ.erase k,
        sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ))
    (-(∑ j ∈ Finset.univ.erase k,
        sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)))
  simp only [add_neg_cancel_right, norm_neg] at htri
  linarith

private lemma meas_ghat_lower {N : ℕ} (hN : 1 ≤ N) (ε : Fin N → Bool) {t : ℝ}
    (ht1 : (4 * Real.sqrt (N : ℝ))⁻¹ < t) (ht2 : t < 1 / 8) :
    ENNReal.ofReal ((100 * t ^ 2)⁻¹) ≤ volume {ξ : ℝ | t < ‖ghat N ε ξ‖} := by
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht1
  set M : ℕ := Nat.floor ((25 * t ^ 2)⁻¹)
  have h25 : 2 < (25 * t ^ 2)⁻¹ := by
    have hsq : 25 * t ^ 2 < 25 * (1 / 8 : ℝ) ^ 2 := by nlinarith
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  have hM_ge : (50 * t ^ 2)⁻¹ ≤ (M : ℝ) := by
    have hfl : (25 * t ^ 2)⁻¹ - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (50 * t ^ 2)⁻¹ = (25 * t ^ 2)⁻¹ / 2 := by ring
    linarith
  have hM_le_N : M ≤ N := by
    have hlt_N : (25 * t ^ 2)⁻¹ < (N : ℝ) := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq : (16 * (N : ℝ))⁻¹ < t ^ 2 := by
        have h1 : ((4 * Real.sqrt (N : ℝ))⁻¹) ^ 2 < t ^ 2 := by
          nlinarith [ht1, show (0 : ℝ) ≤ (4 * Real.sqrt (N : ℝ))⁻¹ by positivity]
        have h2 : ((4 * Real.sqrt (N : ℝ))⁻¹) ^ 2 = (16 * (N : ℝ))⁻¹ := by
          rw [inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          norm_num
        linarith
      have hinv : (t ^ 2)⁻¹ < 16 * (N : ℝ) := by
        rw [inv_lt_comm₀ (by positivity) (by positivity)]
        exact hsq
      have h25eq : (25 * t ^ 2)⁻¹ = (25 : ℝ)⁻¹ * (t ^ 2)⁻¹ := by ring
      rw [h25eq]
      nlinarith
    exact Nat.floor_le_of_le hlt_N.le
  let I : ℕ → Set ℝ := fun k => Set.Icc (freq k - 1 / 4) (freq k + 1 / 4)
  have hsub : (⋃ k ∈ Finset.range M, I k) ⊆ {ξ : ℝ | t < ‖ghat N ε ξ‖} := by
    intro ξ hξ
    simp only [Set.mem_iUnion, Finset.mem_range] at hξ
    rcases hξ with ⟨k, hkM, hkI⟩
    have hkN : k < N := lt_of_lt_of_le hkM hM_le_N
    have habs : |ξ - freq k| ≤ 1 / 4 := by
      rw [abs_le]
      simp only [I, Set.mem_Icc] at hkI
      constructor <;> linarith
    have hpeak := norm_ghat_lower_on_peak N ε ⟨k, hkN⟩ habs
    have ht_lt : t < (1 / 4 : ℝ) * amp k := by
      have hk1 : (k + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
      have hM_le : (M : ℝ) ≤ (25 * t ^ 2)⁻¹ := Nat.floor_le (by positivity)
      have hk_lt : (k + 1 : ℝ) < (16 * t ^ 2)⁻¹ := by
        have h1 : (25 * t ^ 2)⁻¹ < (16 * t ^ 2)⁻¹ := by
          rw [inv_lt_inv₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hsqrt_lt : Real.sqrt (k + 1 : ℝ) < (4 * t)⁻¹ := by
        rw [Real.sqrt_lt' (by positivity), inv_pow]
        have : (4 * t) ^ 2 = 16 * t ^ 2 := by ring
        rw [this]
        exact hk_lt
      unfold amp
      have hinv_gt : 4 * t < (Real.sqrt (k + 1 : ℝ))⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) (by positivity)]
        exact hsqrt_lt
      linarith
    exact lt_of_lt_of_le ht_lt hpeak
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) I := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro ξ hξj hξk
    simp only [I, Set.mem_Icc] at hξj hξk
    have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := one_le_abs_sub_nat hjk
    have hf : |freq j - freq k| = 10 * |(j : ℝ) - (k : ℝ)| := by
      have : freq j - freq k = 10 * ((j : ℝ) - (k : ℝ)) := by unfold freq; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hle : |freq j - freq k| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hvol_union : volume (⋃ k ∈ Finset.range M, I k) = ENNReal.ofReal ((M : ℝ) / 2) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Icc)]
    have hterm : ∀ k ∈ Finset.range M, volume (I k) = ENNReal.ofReal (1 / 2) := by
      intro k _
      rw [Real.volume_Icc]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    congr 1; ring
  calc ENNReal.ofReal ((100 * t ^ 2)⁻¹)
      ≤ ENNReal.ofReal ((M : ℝ) / 2) := by
        apply ENNReal.ofReal_le_ofReal
        have : (100 * t ^ 2)⁻¹ = (50 * t ^ 2)⁻¹ / 2 := by ring
        linarith
    _ = volume (⋃ k ∈ Finset.range M, I k) := hvol_union.symm
    _ ≤ volume {ξ : ℝ | t < ‖ghat N ε ξ‖} := measure_mono hsub

private lemma norm_ghat_exists_peak_bound {N : ℕ} (hN : 1 ≤ N) (ε : Fin N → Bool) (ξ : ℝ) :
    ∃ k : Fin N, ‖ghat N ε ξ‖ ≤ 2 * amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨k, -, hk_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin N => |ξ - freq j.1|) hne
  refine ⟨k, ?_⟩
  unfold ghat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hmain : ‖sgn (ε k) * (amp k.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ)‖ ≤
      amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) := by
    rw [norm_mul, norm_mul, norm_sgn, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (amp_pos k.1), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg (ξ - freq k.1)]))
      (amp_pos k.1).le
  have hrest : ‖∑ j ∈ Finset.univ.erase k,
      sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)‖ ≤
      (1 / 4 : ℝ) * amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) := by
    calc ‖∑ j ∈ Finset.univ.erase k,
          sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)‖
        ≤ ∑ j ∈ Finset.univ.erase k,
          ‖sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k,
          Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) *
            (amp j.1 * Real.exp (-10 * |(j.1 : ℝ) - (k.1 : ℝ)|)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_mul, norm_sgn, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (amp_pos j.1),
            abs_of_pos (Real.exp_pos _)]
          rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (amp_pos j.1).le
          have hu_le_v : |ξ - freq k.1| ≤ |ξ - freq j.1| := hk_min j (Finset.mem_univ j)
          have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          have hd1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := one_le_abs_sub_nat hjk
          have h5d : 5 * |(j.1 : ℝ) - (k.1 : ℝ)| ≤ |ξ - freq j.1| := by
            have htri : |freq j.1 - freq k.1| ≤ |ξ - freq j.1| + |ξ - freq k.1| := by
              have h1 : freq j.1 - freq k.1 = (ξ - freq k.1) - (ξ - freq j.1) := by ring
              rw [h1]
              have := abs_sub (ξ - freq k.1) (ξ - freq j.1)
              linarith
            have hf : |freq j.1 - freq k.1| = 10 * |(j.1 : ℝ) - (k.1 : ℝ)| := by
              have h1 : freq j.1 - freq k.1 = 10 * ((j.1 : ℝ) - (k.1 : ℝ)) := by unfold freq; ring
              rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
            linarith
          have hv2 : (ξ - freq k.1) ^ 2 / 2 + 12 * |(j.1 : ℝ) - (k.1 : ℝ)| ^ 2 ≤
              (ξ - freq j.1) ^ 2 := by
            have h1 : (ξ - freq k.1) ^ 2 ≤ (ξ - freq j.1) ^ 2 := by
              rw [← sq_abs (ξ - freq k.1), ← sq_abs (ξ - freq j.1)]
              nlinarith [abs_nonneg (ξ - freq k.1)]
            have h2 : (5 * |(j.1 : ℝ) - (k.1 : ℝ)|) ^ 2 ≤ (ξ - freq j.1) ^ 2 := by
              rw [← sq_abs (ξ - freq j.1)]
              nlinarith [abs_nonneg (ξ - freq j.1)]
            nlinarith
          nlinarith [Real.pi_gt_three]
      _ = Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) *
            ∑ j ∈ Finset.univ.erase k, amp j.1 * Real.exp (-10 * |(j.1 : ℝ) - (k.1 : ℝ)|) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) * ((1 / 4 : ℝ) * amp k.1) := by
          gcongr
          exact tail_sum_ratio_le N k le_rfl
      _ = (1 / 4 : ℝ) * amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) := by ring
  have htri := norm_add_le
    (sgn (ε k) * (amp k.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ))
    (∑ j ∈ Finset.univ.erase k,
      sgn (ε j) * (amp j.1 : ℂ) * (Real.exp (-Real.pi * (ξ - freq j.1) ^ 2) : ℂ))
  have hnn : 0 ≤ amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) :=
    mul_nonneg (amp_pos k.1).le (Real.exp_nonneg _)
  linarith

private lemma norm_ghat_le_two {N : ℕ} (hN : 1 ≤ N) (ε : Fin N → Bool) (ξ : ℝ) :
    ‖ghat N ε ξ‖ ≤ 2 := by
  obtain ⟨k, hk⟩ := norm_ghat_exists_peak_bound hN ε ξ
  have hexp : Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (ξ - freq k.1)])
  have hamp : amp k.1 ≤ 1 := amp_le_one k.1
  have hamp_nn : 0 ≤ amp k.1 := (amp_pos k.1).le
  nlinarith

private lemma meas_ghat_upper_sq {N : ℕ} (hN : 1 ≤ N) (ε : Fin N → Bool) {t : ℝ} (ht : 0 < t) :
    volume {ξ : ℝ | t < ‖ghat N ε ξ‖} ≤ ENNReal.ofReal (16 / t ^ 2) := by
  set M : ℕ := Nat.floor (4 / t ^ 2)
  let rad : ℕ → ℝ := fun k => Real.sqrt 2 * (Real.sqrt t)⁻¹ * (q4 (k + 1 : ℝ))⁻¹
  have hsub : {ξ : ℝ | t < ‖ghat N ε ξ‖} ⊆
      ⋃ k ∈ Finset.range M, Set.Icc (freq k - rad k) (freq k + rad k) := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ
    obtain ⟨k, hk⟩ := norm_ghat_exists_peak_bound hN ε ξ
    have ht_lt : t < 2 * amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) :=
      lt_of_lt_of_le hξ hk
    have hexp_le1 : Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (ξ - freq k.1)])
    have hk_lt_M : k.1 < M := by
      have h1 : t < 2 * amp k.1 := by nlinarith [amp_pos k.1]
      unfold amp at h1
      have h2 : Real.sqrt (k.1 + 1 : ℝ) < 2 / t := by
        have hpos : 0 < Real.sqrt (k.1 + 1 : ℝ) := by positivity
        rw [← mul_lt_mul_iff_left₀ ht]
        calc Real.sqrt (k.1 + 1 : ℝ) * t < Real.sqrt (k.1 + 1 : ℝ) * (2 * (Real.sqrt (k.1 + 1 : ℝ))⁻¹) := by
              gcongr
          _ = 2 := by field_simp
          _ = 2 / t * t := by field_simp
      have h3 : (k.1 + 1 : ℝ) < 4 / t ^ 2 := by
        have hsq : (Real.sqrt (k.1 + 1 : ℝ)) ^ 2 < (2 / t) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (k.1 + 1 : ℝ)]
        rw [Real.sq_sqrt (by positivity), div_pow] at hsq
        norm_num at hsq
        exact hsq
      have hle_M : k.1 + 1 ≤ M := Nat.le_floor (by exact_mod_cast h3.le)
      omega
    have hrad_bound : |ξ - freq k.1| ≤ rad k.1 := by
      have hexp_inv : Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) ≤
          (1 + (ξ - freq k.1) ^ 2)⁻¹ := by
        have h1 : 1 + (ξ - freq k.1) ^ 2 ≤ Real.exp ((Real.pi / 2) * (ξ - freq k.1) ^ 2) := by
          have h2 := Real.add_one_le_exp ((Real.pi / 2) * (ξ - freq k.1) ^ 2)
          nlinarith [Real.pi_gt_three, sq_nonneg (ξ - freq k.1)]
        rw [show -(Real.pi / 2) * (ξ - freq k.1) ^ 2 = -((Real.pi / 2) * (ξ - freq k.1) ^ 2) by ring,
          Real.exp_neg]
        exact inv_anti₀ (by positivity) h1
      have hu2 : (ξ - freq k.1) ^ 2 ≤ 2 * amp k.1 / t := by
        have h1 : t < 2 * amp k.1 * (1 + (ξ - freq k.1) ^ 2)⁻¹ := by
          have := amp_pos k.1
          calc t < 2 * amp k.1 * Real.exp (-(Real.pi / 2) * (ξ - freq k.1) ^ 2) := ht_lt
            _ ≤ 2 * amp k.1 * (1 + (ξ - freq k.1) ^ 2)⁻¹ := by gcongr
        have hpos : 0 < 1 + (ξ - freq k.1) ^ 2 := by positivity
        have h2 : t * (1 + (ξ - freq k.1) ^ 2) < 2 * amp k.1 := by
          calc t * (1 + (ξ - freq k.1) ^ 2)
              < 2 * amp k.1 * (1 + (ξ - freq k.1) ^ 2)⁻¹ * (1 + (ξ - freq k.1) ^ 2) := by gcongr
            _ = 2 * amp k.1 := by field_simp
        rw [le_div_iff₀ ht]
        nlinarith
      have hrad_sq : (rad k.1) ^ 2 = 2 * amp k.1 / t := by
        dsimp [rad]
        rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt ht.le]
        unfold q4 amp
        rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        ring
      have hrad_nn : 0 ≤ rad k.1 := by
        dsimp [rad]
        have := q4_nonneg (k.1 + 1 : ℝ)
        positivity
      rw [← sq_abs] at hu2
      rw [← hrad_sq] at hu2
      exact le_of_sq_le_sq hu2 hrad_nn
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Icc]
    refine ⟨k.1, hk_lt_M, ?_⟩
    rw [abs_le] at hrad_bound
    constructor <;> linarith
  calc volume {ξ : ℝ | t < ‖ghat N ε ξ‖}
      ≤ volume (⋃ k ∈ Finset.range M, Set.Icc (freq k - rad k) (freq k + rad k)) :=
        measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range M, volume (Set.Icc (freq k - rad k) (freq k + rad k)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ k ∈ Finset.range M, ENNReal.ofReal (2 * rad k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.volume_Icc]
        congr 1; ring
    _ = ENNReal.ofReal (∑ k ∈ Finset.range M, 2 * rad k) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        dsimp [rad]
        have := q4_nonneg (k + 1 : ℝ)
        positivity
    _ ≤ ENNReal.ofReal (16 / t ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hsum_eq : ∑ k ∈ Finset.range M, 2 * rad k =
            2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ * ∑ k : Fin M, (q4 (k.1 + 1 : ℝ))⁻¹ := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (q4 (k + 1 : ℝ))⁻¹) M, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [rad]; ring
        rw [hsum_eq]
        have hM_le : (M : ℝ) ≤ 4 / t ^ 2 := Nat.floor_le (by positivity)
        have hq4_M : q4 ((M : ℝ) ^ 3) ≤ 2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ ^ 3 := by
          have hpow : (q4 ((M : ℝ) ^ 3)) ^ 4 ≤ (2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ ^ 3) ^ 4 := by
            rw [q4_pow_four (by positivity), mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul]
            have hsq2 : (Real.sqrt 2) ^ 4 = 4 := by
              calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
                _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            have hsqt : (Real.sqrt t) ^ 12 = t ^ 6 := by
              calc (Real.sqrt t) ^ 12 = ((Real.sqrt t) ^ 2) ^ 6 := by ring
                _ = t ^ 6 := by rw [Real.sq_sqrt ht.le]
            rw [hsq2, hsqt]
            have hcube : (M : ℝ) ^ 3 ≤ (4 / t ^ 2) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 3
            calc (M : ℝ) ^ 3 ≤ (4 / t ^ 2) ^ 3 := hcube
              _ = 2 ^ 4 * 4 * (t ^ 6)⁻¹ := by field_simp; ring
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
        calc 2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ * ∑ k : Fin M, (q4 (k.1 + 1 : ℝ))⁻¹
            ≤ 2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ * (2 * q4 ((M : ℝ) ^ 3)) := by
              gcongr
              exact sum_inv_q4_le M
          _ ≤ 2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ * (2 * (2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ ^ 3)) := by
              gcongr
          _ = 16 / t ^ 2 := by
              have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
              have hsqt : (Real.sqrt t) ^ 4 = t ^ 2 := by
                calc (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
                  _ = t ^ 2 := by rw [Real.sq_sqrt ht.le]
              calc 2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ * (2 * (2 * Real.sqrt 2 * (Real.sqrt t)⁻¹ ^ 3))
                  = 8 * (Real.sqrt 2 * Real.sqrt 2) * ((Real.sqrt t) ^ 4)⁻¹ := by
                    rw [inv_pow]; ring
                _ = 16 / t ^ 2 := by rw [hsq2, hsqt]; ring

private lemma integral_norm_ghat_le (N : ℕ) (ε : Fin N → Bool) :
    ∫ ξ : ℝ, ‖ghat N ε ξ‖ ≤ 2 * Real.sqrt (N : ℝ) := by
  have hpt : ∀ ξ : ℝ, ‖ghat N ε ξ‖ ≤
      ∑ k : Fin N, amp k.1 * Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) := by
    intro ξ
    unfold ghat
    calc ‖∑ k : Fin N, sgn (ε k) * (amp k.1 : ℂ) *
          (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ)‖
        ≤ ∑ k : Fin N, ‖sgn (ε k) * (amp k.1 : ℂ) *
          (Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ k : Fin N, amp k.1 * Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, norm_sgn, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (amp_pos k.1),
            abs_of_pos (Real.exp_pos _)]
  have hint_term : ∀ k : Fin N, Integrable fun ξ : ℝ =>
      amp k.1 * Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) := fun k =>
    ((integrable_exp_neg_mul_sq Real.pi_pos).comp_sub_right (freq k.1)).const_mul _
  calc ∫ ξ : ℝ, ‖ghat N ε ξ‖
      ≤ ∫ ξ : ℝ, ∑ k : Fin N, amp k.1 * Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) :=
        integral_mono (integrable_ghat N ε).norm (integrable_finsetSum _ fun k _ => hint_term k) hpt
    _ = ∑ k : Fin N, amp k.1 * ∫ ξ : ℝ, Real.exp (-Real.pi * (ξ - freq k.1) ^ 2) := by
        rw [integral_finsetSum _ fun k _ => hint_term k]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ = ∑ k : Fin N, amp k.1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_sub_right_eq_self (fun ξ => Real.exp (-Real.pi * ξ ^ 2)) (freq k.1),
          integral_exp_neg_pi_sq, mul_one]
    _ ≤ 2 * Real.sqrt (N : ℝ) := sum_amp_le N

private lemma chebyshev_volume_le {f : ℝ → ℂ} (hf : Continuous f) (hfi : Integrable f)
    {B : ℝ} (hB : ∫ x : ℝ, ‖f x‖ ≤ B) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < ‖f x‖} ≤ ENNReal.ofReal (B / t) := by
  have h1 : ENNReal.ofReal t * volume {x : ℝ | t < ‖f x‖} ≤
      ∫⁻ x : ℝ, ENNReal.ofReal ‖f x‖ := by
    calc ENNReal.ofReal t * volume {x : ℝ | t < ‖f x‖}
        ≤ ENNReal.ofReal t * volume {x : ℝ | ENNReal.ofReal t ≤ ENNReal.ofReal ‖f x‖} :=
          mul_le_mul_right (measure_mono fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)) _
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ‖f x‖ :=
          mul_meas_ge_le_lintegral₀ (continuous_norm.comp hf).measurable.ennreal_ofReal.aemeasurable _
  rw [← ofReal_integral_eq_lintegral_ofReal hfi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)] at h1
  have h2 : ENNReal.ofReal t * volume {x : ℝ | t < ‖f x‖} ≤ ENNReal.ofReal B :=
    h1.trans (ENNReal.ofReal_le_ofReal hB)
  have ht_ne0 : ENNReal.ofReal t ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ht
  calc volume {x : ℝ | t < ‖f x‖}
      = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * volume {x : ℝ | t < ‖f x‖}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal B := mul_le_mul_right h2 _
    _ = ENNReal.ofReal (B / t) := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos ht]

private lemma chebyshev_pow4_volume_le {f : ℝ → ℂ} (hf : Continuous f)
    (hfi : Integrable fun x : ℝ => ‖f x‖ ^ 4) {B : ℝ} (hB : ∫ x : ℝ, ‖f x‖ ^ 4 ≤ B)
    {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < ‖f x‖} ≤ ENNReal.ofReal (B / t ^ 4) := by
  have ht4 : 0 < t ^ 4 := by positivity
  have hmeas : AEMeasurable (fun x : ℝ => ENNReal.ofReal (‖f x‖ ^ 4)) volume :=
    (((continuous_norm.comp hf).measurable.pow_const 4).ennreal_ofReal).aemeasurable
  have h1 : ENNReal.ofReal (t ^ 4) * volume {x : ℝ | t < ‖f x‖} ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 4) := by
    calc ENNReal.ofReal (t ^ 4) * volume {x : ℝ | t < ‖f x‖}
        ≤ ENNReal.ofReal (t ^ 4) * volume {x : ℝ | ENNReal.ofReal (t ^ 4) ≤ ENNReal.ofReal (‖f x‖ ^ 4)} :=
          mul_le_mul_right
            (measure_mono fun x hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le (le_of_lt hx) 4)) _
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 4) :=
          mul_meas_ge_le_lintegral₀ hmeas _
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun _ => by positivity)] at h1
  have h2 : ENNReal.ofReal (t ^ 4) * volume {x : ℝ | t < ‖f x‖} ≤ ENNReal.ofReal B :=
    h1.trans (ENNReal.ofReal_le_ofReal hB)
  have ht4_ne0 : ENNReal.ofReal (t ^ 4) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ht4
  calc volume {x : ℝ | t < ‖f x‖}
      = (ENNReal.ofReal (t ^ 4))⁻¹ * (ENNReal.ofReal (t ^ 4) * volume {x : ℝ | t < ‖f x‖}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht4_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (t ^ 4))⁻¹ * ENNReal.ofReal B := mul_le_mul_right h2 _
    _ = ENNReal.ofReal (B / t ^ 4) := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos ht4]

/-! ### Step 5: 1D `lintegral` evaluations and the Lorentz norm bounds -/

private lemma measurable_ofReal_rpow (α : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ α) :=
  (measurable_id.pow_const α).ennreal_ofReal

private lemma measurable_ofReal_inv :
    Measurable fun t : ℝ => ENNReal.ofReal (t⁻¹) :=
  measurable_inv.ennreal_ofReal

private lemma lintegral_Ioc_rpow {a α : ℝ} (ha : 0 < a) (hα : -1 < α) :
    ∫⁻ t in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ α) =
      ENNReal.ofReal (a ^ (α + 1) / (α + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) a)] fun t : ℝ => t ^ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le α
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl hα)]
  have h0 : (0 : ℝ) ^ (α + 1) = 0 := Real.zero_rpow (by linarith)
  rw [h0, sub_zero]

private lemma lintegral_Ioi_rpow {a α : ℝ} (ha : 0 < a) (hα : α < -1) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (t ^ α) =
      ENNReal.ofReal (-a ^ (α + 1) / (α + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hα ha
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] fun t : ℝ => t ^ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (lt_trans ha ht).le α
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hα ha]

private lemma lintegral_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (t⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine intervalIntegral.intervalIntegrable_inv (fun x hx => ?_) continuousOn_id
    rw [Set.uIcc_of_le hab] at hx
    exact (lt_of_lt_of_le ha hx.1).ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun t : ℝ => t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (lt_trans ha ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha hb]

private lemma lorentz2Norm_g_le {q : ℝ} (hq : 1 ≤ q) {N : ℕ} (hN : 1 ≤ N)
    {ε₀ : Fin N → Bool}
    (hε₀ : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2) :
    lorentz2Norm q (g N ε₀) ≤
      ENNReal.ofReal ((2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) ^ (1 / q) * Real.sqrt (H N)) := by
  have hq_pos : 0 < q := by linarith
  have hH : 0 < H N := H_pos hN
  set S : ℝ := Real.sqrt (H N)
  have hS : 0 < S := Real.sqrt_pos.mpr hH
  have hL1 := integral_norm_g_le hN hε₀
  have hL4 := integral_norm_g_pow_four_le hε₀
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) S ∪ Set.Ioi S := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases hle : t ≤ S
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (not_le.mp hle)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_trans hS ht
  have hint_le : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) ≤
      ENNReal.ofReal ((2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) * S ^ q) := by
    rw [hIoi]
    refine (lintegral_union_le _ _ _).trans ?_
    have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) S,
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) ≤
        ENNReal.ofReal (2 * (4 : ℝ) ^ (q / 2) * S ^ q) := by
      have hmono : ∫⁻ t in Set.Ioc (0 : ℝ) S,
          ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) S,
            ENNReal.ofReal (q * (4 * S) ^ (q / 2)) * ENNReal.ofReal (t ^ (q / 2 - 1)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
        have ht_pos : 0 < t := ht.1
        have hcheb := chebyshev_volume_le (continuous_g N ε₀) (integrable_g N ε₀) hL1 ht_pos
        calc ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2)
            ≤ ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal (4 * S / t)) ^ (q / 2) := by
              gcongr
          _ = ENNReal.ofReal (q * (4 * S) ^ (q / 2)) * ENNReal.ofReal (t ^ (q / 2 - 1)) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 4 * S / t),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.div_rpow (by positivity) ht_pos.le]
              have hrpow : t ^ (q - 1) / t ^ (q / 2) = t ^ (q / 2 - 1) := by
                rw [← Real.rpow_sub ht_pos]
                congr 1; ring
              calc q * t ^ (q - 1) * ((4 * S) ^ (q / 2) / t ^ (q / 2))
                  = q * (4 * S) ^ (q / 2) * (t ^ (q - 1) / t ^ (q / 2)) := by ring
                _ = q * (4 * S) ^ (q / 2) * t ^ (q / 2 - 1) := by rw [hrpow]
      refine hmono.trans ?_
      rw [lintegral_const_mul _ (measurable_ofReal_rpow (q / 2 - 1)),
        lintegral_Ioc_rpow hS (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show q / 2 - 1 + 1 = q / 2 by ring, Real.mul_rpow (by norm_num) hS.le]
      have hSpow : S ^ (q / 2) * S ^ (q / 2) = S ^ q := by
        rw [← Real.rpow_add hS]; congr 1; ring
      have hqne : q ≠ 0 := hq_pos.ne'
      have heq1 : q * ((4 : ℝ) ^ (q / 2) * S ^ (q / 2)) * (S ^ (q / 2) / (q / 2)) =
          2 * (4 : ℝ) ^ (q / 2) * S ^ q := by
        calc q * ((4 : ℝ) ^ (q / 2) * S ^ (q / 2)) * (S ^ (q / 2) / (q / 2))
            = 2 * (4 : ℝ) ^ (q / 2) * (S ^ (q / 2) * S ^ (q / 2)) := by field_simp
          _ = 2 * (4 : ℝ) ^ (q / 2) * S ^ q := by rw [hSpow]
      exact le_of_eq heq1
    have hpart2 : ∫⁻ t in Set.Ioi S,
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (q / 2) * S ^ q) := by
      have hmono : ∫⁻ t in Set.Ioi S,
          ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) ≤
          ∫⁻ t in Set.Ioi S,
            ENNReal.ofReal (q * (3 * (H N) ^ 2) ^ (q / 2)) * ENNReal.ofReal (t ^ (-q - 1)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t ht => ?_)
        have ht_pos : 0 < t := lt_trans hS ht
        have hcheb := chebyshev_pow4_volume_le (continuous_g N ε₀)
          (integrable_norm_g_pow N ε₀ 4 (by norm_num)) hL4 ht_pos
        calc ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2)
            ≤ ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal (3 * (H N) ^ 2 / t ^ 4)) ^ (q / 2) := by
              gcongr
          _ = ENNReal.ofReal (q * (3 * (H N) ^ 2) ^ (q / 2)) * ENNReal.ofReal (t ^ (-q - 1)) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 3 * (H N) ^ 2 / t ^ 4),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.div_rpow (by positivity) (by positivity)]
              have ht4 : (t ^ 4 : ℝ) ^ (q / 2) = t ^ (2 * q) := by
                rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht_pos.le]
                congr 1; norm_num; ring
              have hrpow : t ^ (q - 1) / t ^ (2 * q) = t ^ (-q - 1) := by
                rw [← Real.rpow_sub ht_pos]
                congr 1; ring
              rw [ht4]
              calc q * t ^ (q - 1) * ((3 * (H N) ^ 2) ^ (q / 2) / t ^ (2 * q))
                  = q * (3 * (H N) ^ 2) ^ (q / 2) * (t ^ (q - 1) / t ^ (2 * q)) := by ring
                _ = q * (3 * (H N) ^ 2) ^ (q / 2) * t ^ (-q - 1) := by rw [hrpow]
      refine hmono.trans ?_
      rw [lintegral_const_mul _ (measurable_ofReal_rpow (-q - 1)),
        lintegral_Ioi_rpow hS (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show -q - 1 + 1 = -q by ring, Real.mul_rpow (by norm_num) (by positivity)]
      have hHpow : ((H N) ^ 2) ^ (q / 2) = S ^ (2 * q) := by
        have hS2 : H N = S ^ 2 := (Real.sq_sqrt hH.le).symm
        rw [hS2, ← pow_mul, ← Real.rpow_natCast S 4, ← Real.rpow_mul hS.le]
        congr 1; norm_num; ring
      have hSpow : S ^ (2 * q) * S ^ (-q) = S ^ q := by
        rw [← Real.rpow_add hS]; congr 1; ring
      have hqne : q ≠ 0 := hq_pos.ne'
      rw [hHpow]
      have heq2 : q * ((3 : ℝ) ^ (q / 2) * S ^ (2 * q)) * (-S ^ (-q) / -q) =
          (3 : ℝ) ^ (q / 2) * S ^ q := by
        calc q * ((3 : ℝ) ^ (q / 2) * S ^ (2 * q)) * (-S ^ (-q) / -q)
            = (3 : ℝ) ^ (q / 2) * (S ^ (2 * q) * S ^ (-q)) := by field_simp
          _ = (3 : ℝ) ^ (q / 2) * S ^ q := by rw [hSpow]
      exact le_of_eq heq2
    calc (∫⁻ t in Set.Ioc (0 : ℝ) S, _) + (∫⁻ t in Set.Ioi S, _)
        ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ (q / 2) * S ^ q) +
            ENNReal.ofReal ((3 : ℝ) ^ (q / 2) * S ^ q) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal ((2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) * S ^ q) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  unfold lorentz2Norm
  calc (∫⁻ t in Set.Ioi (0 : ℝ), _) ^ (1 / q)
      ≤ (ENNReal.ofReal ((2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) * S ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ENNReal.ofReal ((2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) ^ (1 / q) * S) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity :
            0 < (2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) * S ^ q),
          Real.mul_rpow (by positivity) (by positivity),
          one_div q, Real.rpow_rpow_inv hS.le hq_pos.ne']

private lemma lorentz2Norm_g_ge {q : ℝ} (hq : 1 ≤ q) {N : ℕ} (hN : 1 ≤ N)
    {ε₀ : Fin N → Bool}
    (hε₀ : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2) :
    ENNReal.ofReal (Real.sqrt (H N) / Real.sqrt 48000) ≤ lorentz2Norm q (g N ε₀) := by
  have hq_pos : 0 < q := by linarith
  have hH : 0 < H N := H_pos hN
  set t₀ : ℝ := Real.sqrt (H N / 80)
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr (by positivity)
  have hmeas := meas_g_lower hN hε₀
  have hint_ge : ENNReal.ofReal ((t₀ / Real.sqrt 600) ^ q) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) := by
    calc ENNReal.ofReal ((t₀ / Real.sqrt 600) ^ q)
        = ENNReal.ofReal (q * (1 / 600 : ℝ) ^ (q / 2)) *
            ∫⁻ t in Set.Ioc (0 : ℝ) t₀, ENNReal.ofReal (t ^ (q - 1)) := by
          rw [lintegral_Ioc_rpow ht₀ (by linarith), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show q - 1 + 1 = q by ring, Real.div_rpow ht₀.le (by positivity),
            one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 600), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 600), show (1 / 2 : ℝ) * q = q / 2 by ring]
          field_simp
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) t₀,
            ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal (1 / 600)) ^ (q / 2) := by
          rw [← lintegral_const_mul _ (measurable_ofReal_rpow (q - 1))]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          have ht_pos : 0 < t := ht.1
          rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 600),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) t₀,
            ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) := by
          refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
          have hsub : {x : ℝ | t₀ < ‖g N ε₀ x‖} ⊆ {x : ℝ | t < ‖g N ε₀ x‖} :=
            fun x hx => lt_of_le_of_lt ht.2 hx
          gcongr
          exact hmeas.trans (measure_mono hsub)
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖g N ε₀ x‖}) ^ (q / 2) :=
          lintegral_mono_set Set.Ioc_subset_Ioi_self
  unfold lorentz2Norm
  have heq : Real.sqrt (H N) / Real.sqrt 48000 = t₀ / Real.sqrt 600 := by
    dsimp [t₀]
    rw [Real.sqrt_div hH.le, div_div, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [heq]
  calc ENNReal.ofReal (t₀ / Real.sqrt 600)
      = (ENNReal.ofReal ((t₀ / Real.sqrt 600) ^ q)) ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (t₀ / Real.sqrt 600) ^ q),
          one_div, Real.rpow_rpow_inv (by positivity) hq_pos.ne']
    _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ), _) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint_ge (by positivity)

private lemma lorentz2InfNorm_g_ge {N : ℕ} (hN : 1 ≤ N) {ε₀ : Fin N → Bool}
    (hε₀ : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) * ‖P N ε₀ x‖ ^ 4 ≤ 3 * (H N) ^ 2) :
    ENNReal.ofReal (Real.sqrt (H N) / Real.sqrt 48000) ≤ lorentz2InfNorm (g N ε₀) := by
  have hH : 0 < H N := H_pos hN
  set t₀ : ℝ := Real.sqrt (H N / 80)
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr (by positivity)
  have hmeas := meas_g_lower hN hε₀
  unfold lorentz2InfNorm
  refine le_iSup_of_le ⟨t₀, ht₀⟩ ?_
  have heq : Real.sqrt (H N) / Real.sqrt 48000 = t₀ * (1 / 600 : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [t₀]
    rw [Real.sqrt_div hH.le, one_div (600 : ℝ), Real.inv_rpow (by norm_num), ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, div_div, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [heq, ENNReal.ofReal_mul ht₀.le, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 600)]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hmeas (by norm_num)) _

private lemma lorentz2Norm_ghat_ge {q : ℝ} (hq : 1 ≤ q) {N : ℕ} (hN : 64 ≤ N) (ε : Fin N → Bool) :
    ENNReal.ofReal ((1 / 10 : ℝ) * (Real.log (Real.sqrt (N : ℝ) / 2)) ^ (1 / q)) ≤
      lorentz2Norm q (ghat N ε) := by
  have hq_pos : 0 < q := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN_ge : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrtN : 8 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  set a : ℝ := (4 * Real.sqrt (N : ℝ))⁻¹
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ 1 / 8 := by
    dsimp [a]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hlog_pos : 0 < Real.log (Real.sqrt (N : ℝ) / 2) := by
    apply Real.log_pos
    linarith
  have hint_ge : ENNReal.ofReal (q * (1 / 10 : ℝ) ^ q * Real.log (Real.sqrt (N : ℝ) / 2)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) := by
    calc ENNReal.ofReal (q * (1 / 10 : ℝ) ^ q * Real.log (Real.sqrt (N : ℝ) / 2))
        = ENNReal.ofReal (q * (1 / 10 : ℝ) ^ q) *
            ∫⁻ t in Set.Ioc a (1 / 8), ENNReal.ofReal (t⁻¹) := by
          rw [lintegral_Ioc_inv ha_pos hab, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          dsimp [a]
          field_simp
          ring
      _ = ∫⁻ t in Set.Ioc a (1 / 8),
            ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal ((100 * t ^ 2)⁻¹)) ^ (q / 2) := by
          rw [← lintegral_const_mul _ measurable_ofReal_inv]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          have ht_pos : 0 < t := lt_trans ha_pos ht.1
          rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (100 * t ^ 2)⁻¹),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
          have h100 : (100 : ℝ) ^ (q / 2) = (10 : ℝ) ^ q := by
            rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (10 : ℝ) 2,
              ← Real.rpow_mul (by norm_num)]
            congr 1; norm_num; ring
          have ht2 : (t ^ 2 : ℝ) ^ (q / 2) = t ^ q := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
            congr 1; norm_num; ring
          have htrpow : t ^ (q - 1) * (t ^ q)⁻¹ = t⁻¹ := by
            rw [← div_eq_mul_inv, ← Real.rpow_sub ht_pos, show q - 1 - q = -1 by ring,
              Real.rpow_neg_one]
          rw [h100, ht2, one_div (10 : ℝ), Real.inv_rpow (by norm_num), mul_inv]
          calc q * ((10 : ℝ) ^ q)⁻¹ * t⁻¹
              = q * ((10 : ℝ) ^ q)⁻¹ * (t ^ (q - 1) * (t ^ q)⁻¹) := by rw [htrpow]
            _ = q * t ^ (q - 1) * (((10 : ℝ) ^ q)⁻¹ * (t ^ q)⁻¹) := by ring
      _ ≤ ∫⁻ t in Set.Ioc a (1 / 8),
            ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) := by
          have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc a (1 / 8))), t ∈ Set.Ioo a (1 / 8) := by
            have hdiff : Set.Ioc a (1 / 8) \ Set.Ioo a (1 / 8) ⊆ ({(1 / 8 : ℝ)} : Set ℝ) := by
              intro x hx
              simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hx
              exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (hx.2 hx.1.1))
            rw [ae_restrict_iff' measurableSet_Ioc]
            have hnull : volume (Set.Ioc a (1 / 8) \ Set.Ioo a (1 / 8)) = 0 :=
              measure_mono_null hdiff (measure_singleton _)
            filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
            by_contra hnot
            exact ht ⟨hmem, hnot⟩
          refine setLIntegral_mono_ae' measurableSet_Ioc ?_
          rw [ae_restrict_iff' measurableSet_Ioc] at hae
          filter_upwards [hae] with t ht hmem
          have ht' := ht hmem
          gcongr
          exact meas_ghat_lower hN1 ε ht'.1 ht'.2
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) :=
          lintegral_mono_set fun t ht => lt_trans ha_pos ht.1
  have h1le : (1 : ℝ) ≤ q ^ (1 / q) := Real.one_le_rpow hq (by positivity)
  unfold lorentz2Norm
  calc ENNReal.ofReal ((1 / 10 : ℝ) * (Real.log (Real.sqrt (N : ℝ) / 2)) ^ (1 / q))
      ≤ ENNReal.ofReal (q ^ (1 / q) * ((1 / 10 : ℝ) * (Real.log (Real.sqrt (N : ℝ) / 2)) ^ (1 / q))) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [Real.rpow_nonneg hlog_pos.le (1 / q)]
    _ = (ENNReal.ofReal (q * (1 / 10 : ℝ) ^ q * Real.log (Real.sqrt (N : ℝ) / 2))) ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity :
            0 < q * (1 / 10 : ℝ) ^ q * Real.log (Real.sqrt (N : ℝ) / 2)),
          Real.mul_rpow (by positivity) hlog_pos.le,
          Real.mul_rpow hq_pos.le (by positivity),
          one_div q, Real.rpow_rpow_inv (by norm_num) hq_pos.ne', mul_assoc]
    _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ), _) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint_ge (by positivity)

private lemma lorentz2Norm_ghat_le {q : ℝ} (hq : 1 ≤ q) {N : ℕ} (hN : 1 ≤ N) (ε : Fin N → Bool) :
    lorentz2Norm q (ghat N ε) ≤
      ENNReal.ofReal ((2 * (2 : ℝ) ^ (q / 2) + q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ))) ^ (1 / q)) := by
  have hq_pos : 0 < q := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have ha_pos : 0 < a := by positivity
  have ha_le2 : a ≤ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hN
    have : a ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hIoi : Set.Ioi (0 : ℝ) = (Set.Ioc (0 : ℝ) a ∪ Set.Ioc a 2) ∪ Set.Ioi 2 := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h1 : t ≤ a
      · exact Or.inl (Or.inl ⟨ht, h1⟩)
      · by_cases h2 : t ≤ 2
        · exact Or.inl (Or.inr ⟨not_le.mp h1, h2⟩)
        · exact Or.inr (not_le.mp h2)
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ht)
      · exact ht
      · exact lt_trans ha_pos ht
      · linarith
  have hint_le : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (q / 2) + q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ))) := by
    rw [hIoi]
    refine (lintegral_union_le _ _ _).trans ?_
    have hpart3 : ∫⁻ t in Set.Ioi (2 : ℝ),
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) = 0 := by
      have h0 : ∀ t ∈ Set.Ioi (2 : ℝ),
          ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) = 0 := by
        intro t ht
        have hempty : {ξ : ℝ | t < ‖ghat N ε ξ‖} = ∅ := by
          ext ξ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (norm_ghat_le_two hN ε ξ).trans (le_of_lt ht)
        rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
    rw [hpart3, add_zero]
    refine (lintegral_union_le _ _ _).trans ?_
    have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) a,
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ (q / 2)) := by
      have hL1 := integral_norm_ghat_le N ε
      have hmono : ∫⁻ t in Set.Ioc (0 : ℝ) a,
          ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) a,
            ENNReal.ofReal (q * (2 * Real.sqrt (N : ℝ)) ^ (q / 2)) * ENNReal.ofReal (t ^ (q / 2 - 1)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
        have ht_pos : 0 < t := ht.1
        have hcheb := chebyshev_volume_le (continuous_ghat N ε) (integrable_ghat N ε) hL1 ht_pos
        calc ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2)
            ≤ ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal (2 * Real.sqrt (N : ℝ) / t)) ^ (q / 2) := by
              gcongr
          _ = ENNReal.ofReal (q * (2 * Real.sqrt (N : ℝ)) ^ (q / 2)) * ENNReal.ofReal (t ^ (q / 2 - 1)) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * Real.sqrt (N : ℝ) / t),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.div_rpow (by positivity) ht_pos.le]
              have hrpow : t ^ (q - 1) / t ^ (q / 2) = t ^ (q / 2 - 1) := by
                rw [← Real.rpow_sub ht_pos]; congr 1; ring
              calc q * t ^ (q - 1) * ((2 * Real.sqrt (N : ℝ)) ^ (q / 2) / t ^ (q / 2))
                  = q * (2 * Real.sqrt (N : ℝ)) ^ (q / 2) * (t ^ (q - 1) / t ^ (q / 2)) := by ring
                _ = q * (2 * Real.sqrt (N : ℝ)) ^ (q / 2) * t ^ (q / 2 - 1) := by rw [hrpow]
      refine hmono.trans ?_
      rw [lintegral_const_mul _ (measurable_ofReal_rpow (q / 2 - 1)),
        lintegral_Ioc_rpow ha_pos (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show q / 2 - 1 + 1 = q / 2 by ring, Real.mul_rpow (by norm_num) (by positivity)]
      have hcancel : (Real.sqrt (N : ℝ)) ^ (q / 2) * a ^ (q / 2) = 1 := by
        dsimp [a]
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_inv_cancel₀ (by positivity),
          Real.one_rpow]
      have hqne : q ≠ 0 := hq_pos.ne'
      have heq1 : q * ((2 : ℝ) ^ (q / 2) * (Real.sqrt (N : ℝ)) ^ (q / 2)) * (a ^ (q / 2) / (q / 2)) =
          2 * (2 : ℝ) ^ (q / 2) := by
        calc q * ((2 : ℝ) ^ (q / 2) * (Real.sqrt (N : ℝ)) ^ (q / 2)) * (a ^ (q / 2) / (q / 2))
            = 2 * (2 : ℝ) ^ (q / 2) * ((Real.sqrt (N : ℝ)) ^ (q / 2) * a ^ (q / 2)) := by
              field_simp
          _ = 2 * (2 : ℝ) ^ (q / 2) := by rw [hcancel, mul_one]
      exact le_of_eq heq1
    have hpart2 : ∫⁻ t in Set.Ioc a 2,
        ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) ≤
        ENNReal.ofReal (q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ))) := by
      have hmono : ∫⁻ t in Set.Ioc a 2,
          ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2) ≤
          ∫⁻ t in Set.Ioc a 2,
            ENNReal.ofReal (q * (4 : ℝ) ^ q) * ENNReal.ofReal (t⁻¹) := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
        have ht_pos : 0 < t := lt_trans ha_pos ht.1
        have hsq := meas_ghat_upper_sq hN ε ht_pos
        calc ENNReal.ofReal (q * t ^ (q - 1)) * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (q / 2)
            ≤ ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal (16 / t ^ 2)) ^ (q / 2) := by
              gcongr
          _ = ENNReal.ofReal (q * (4 : ℝ) ^ q) * ENNReal.ofReal (t⁻¹) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 16 / t ^ 2),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.div_rpow (by norm_num) (by positivity)]
              have h16 : (16 : ℝ) ^ (q / 2) = (4 : ℝ) ^ q := by
                rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 2,
                  ← Real.rpow_mul (by norm_num)]
                congr 1; norm_num; ring
              have ht2 : (t ^ 2 : ℝ) ^ (q / 2) = t ^ q := by
                rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
                congr 1; norm_num; ring
              have htrpow : t ^ (q - 1) / t ^ q = t⁻¹ := by
                rw [← Real.rpow_sub ht_pos, show q - 1 - q = -1 by ring, Real.rpow_neg_one]
              rw [h16, ht2]
              calc q * t ^ (q - 1) * ((4 : ℝ) ^ q / t ^ q)
                  = q * (4 : ℝ) ^ q * (t ^ (q - 1) / t ^ q) := by ring
                _ = q * (4 : ℝ) ^ q * t⁻¹ := by rw [htrpow]
      refine hmono.trans ?_
      rw [lintegral_const_mul _ measurable_ofReal_inv,
        lintegral_Ioc_inv ha_pos ha_le2, ← ENNReal.ofReal_mul (by positivity)]
      dsimp [a]
      rw [div_inv_eq_mul]
    have hlog_nn : 0 ≤ Real.log (2 * Real.sqrt (N : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast hN
      linarith
    calc (∫⁻ t in Set.Ioc (0 : ℝ) a, _) + (∫⁻ t in Set.Ioc a 2, _)
        ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (q / 2)) +
            ENNReal.ofReal (q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ))) :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (2 * (2 : ℝ) ^ (q / 2) +
            q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hpos_rhs : 0 < 2 * (2 : ℝ) ^ (q / 2) +
      q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (2 * Real.sqrt (N : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast hN
      linarith
    positivity
  unfold lorentz2Norm
  calc (∫⁻ t in Set.Ioi (0 : ℝ), _) ^ (1 / q)
      ≤ (ENNReal.ofReal (2 * (2 : ℝ) ^ (q / 2) +
          q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ)))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ENNReal.ofReal ((2 * (2 : ℝ) ^ (q / 2) +
          q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ))) ^ (1 / q)) :=
        ENNReal.ofReal_rpow_of_pos hpos_rhs

private lemma lorentz2InfNorm_ghat_le {N : ℕ} (hN : 1 ≤ N) (ε : Fin N → Bool) :
    lorentz2InfNorm (ghat N ε) ≤ ENNReal.ofReal 4 := by
  unfold lorentz2InfNorm
  refine iSup_le fun ⟨t, ht⟩ => ?_
  calc ENNReal.ofReal t * (volume {ξ : ℝ | t < ‖ghat N ε ξ‖}) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal t * (ENNReal.ofReal (16 / t ^ 2)) ^ (1 / 2 : ℝ) := by
        gcongr
        exact meas_ghat_upper_sq hN ε ht
    _ = ENNReal.ofReal 4 := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 16 / t ^ 2),
          ← ENNReal.ofReal_mul ht.le]
        congr 1
        rw [Real.div_rpow (by norm_num) (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq ht.le]
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h16]
        field_simp

/-! ### Step 6: Picking sufficiently large `N` for a power gap -/

private lemma exists_nat_rpow_log_gt {α M : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 64 ≤ N ∧ M < (Real.log (N : ℝ)) ^ α := by
  set B : ℝ := max (max M 1) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBM : M ≤ B := le_trans (le_max_left M 1) (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (64 : ℝ) (Real.exp ((B + 1) ^ α⁻¹)))
  refine ⟨N, ?_, ?_⟩
  · have h64 : (64 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h64.le
  · have hexp : Real.exp ((B + 1) ^ α⁻¹) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hlog : (B + 1) ^ α⁻¹ < Real.log (N : ℝ) := by
      rw [← Real.log_exp ((B + 1) ^ α⁻¹)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    have hpow : B + 1 < (Real.log (N : ℝ)) ^ α := by
      calc B + 1 = ((B + 1) ^ α⁻¹) ^ α := (Real.rpow_inv_rpow (by positivity) hα.ne').symm
        _ < (Real.log (N : ℝ)) ^ α := Real.rpow_lt_rpow (by positivity) hlog hα
    linarith

end MO28942Proof

open scoped FourierTransform ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_28942.main := by
  open MeasureTheory Real MO28942Proof OMA.S_mo_28942 in
  constructor
  · intro q hq hq2 C
    rcases lt_or_gt_of_ne hq2 with hq_lt | hq_gt
    · -- Case 1: 1 ≤ q < 2, take f = g N ε₀
      have hq_pos : 0 < q := by linarith
      set K₁ : ℝ := (2 * (4 : ℝ) ^ (q / 2) + (3 : ℝ) ^ (q / 2)) ^ (1 / q) * Real.sqrt 2
      have hK₁ : 0 < K₁ := by positivity
      set K₂ : ℝ := (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ (1 / q)
      have hK₂ : 0 < K₂ := by positivity
      have hexp_pos : 0 < 1 / q - 1 / 2 :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hq_pos hq_lt)
      obtain ⟨N, hN64, hN_big⟩ := exists_nat_rpow_log_gt (α := 1 / q - 1 / 2)
        (M := max C 0 * K₁ / K₂) hexp_pos
      have hN1 : 1 ≤ N := by omega
      obtain ⟨ε₀, hε₀⟩ := exists_good_signs N
      refine ⟨g N ε₀, integrable_g N ε₀, continuous_g N ε₀, ?_, ?_⟩
      · exact (lorentz2Norm_g_le hq hN1 hε₀).trans_lt ENNReal.ofReal_lt_top
      · have hN_real : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
        have hlog_ge2 : 2 ≤ Real.log (N : ℝ) := by
          have he2 : Real.exp 2 ≤ (N : ℝ) := by
            have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 2
              _ ≤ (N : ℝ) := by linarith
          rw [← Real.log_exp 2]
          exact Real.log_le_log (Real.exp_pos 2) he2
        have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
        have hH_le : H N ≤ 2 * Real.log (N : ℝ) := by
          have := H_le_one_add_log hN1
          linarith
        have hupper : lorentz2Norm q (g N ε₀) ≤
            ENNReal.ofReal (K₁ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
          refine (lorentz2Norm_g_le hq hN1 hε₀).trans (ENNReal.ofReal_le_ofReal ?_)
          have hsq : Real.sqrt (H N) ≤ Real.sqrt 2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt hH_le
          dsimp [K₁]
          rw [mul_assoc]
          gcongr
        have hlog_half : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Real.sqrt (N : ℝ) / 2) := by
          have hsqrt : Real.log (Real.sqrt (N : ℝ) / 2) = Real.log (N : ℝ) / 2 - Real.log 2 := by
            rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity)]
          have h4 : (2 : ℝ) ^ 4 ≤ (N : ℝ) := by linarith
          have hlog4 : 4 * Real.log 2 ≤ Real.log (N : ℝ) := by
            have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4) h4
            rwa [Real.log_pow] at this
          linarith
        have hlower : ENNReal.ofReal (K₂ * (Real.log (N : ℝ)) ^ (1 / q)) ≤
            lorentz2Norm q (𝓕 (g N ε₀)) := by
          rw [fourier_g]
          refine (ENNReal.ofReal_le_ofReal ?_).trans (lorentz2Norm_ghat_ge hq hN64 ε₀)
          dsimp [K₂]
          rw [mul_assoc, ← Real.mul_rpow (by norm_num) hlog_pos.le]
          gcongr
        have hstrict : max C 0 * (K₁ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) <
            K₂ * (Real.log (N : ℝ)) ^ (1 / q) := by
          have h1 : max C 0 * K₁ < K₂ * (Real.log (N : ℝ)) ^ (1 / q - 1 / 2) := by
            rwa [div_lt_iff₀ hK₂, mul_comm _ K₂] at hN_big
          have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hlog_pos (1 / 2 : ℝ))
          have hrpow : (Real.log (N : ℝ)) ^ (1 / q - 1 / 2) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) =
              (Real.log (N : ℝ)) ^ (1 / q) := by
            rw [← Real.rpow_add hlog_pos]
            congr 1; ring
          calc max C 0 * (K₁ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ))
              = (max C 0 * K₁) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by ring
            _ < (K₂ * (Real.log (N : ℝ)) ^ (1 / q - 1 / 2)) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
                hmul
            _ = K₂ * ((Real.log (N : ℝ)) ^ (1 / q - 1 / 2) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
                ring
            _ = K₂ * (Real.log (N : ℝ)) ^ (1 / q) := by rw [hrpow]
        calc ENNReal.ofReal C * lorentz2Norm q (g N ε₀)
            ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (K₁ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
              gcongr
              exact le_max_left C 0
          _ = ENNReal.ofReal (max C 0 * (K₁ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ))) :=
              (ENNReal.ofReal_mul (le_max_right C 0)).symm
          _ < ENNReal.ofReal (K₂ * (Real.log (N : ℝ)) ^ (1 / q)) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict
          _ ≤ lorentz2Norm q (𝓕 (g N ε₀)) := hlower
    · -- Case 2: 2 < q < ∞, take f = ghat N ε₀
      have hq_pos : 0 < q := by linarith
      set K₃ : ℝ := (2 * (2 : ℝ) ^ (q / 2) + 2 * q * (4 : ℝ) ^ q) ^ (1 / q)
      have hK₃ : 0 < K₃ := by positivity
      set K₄ : ℝ := (Real.sqrt 48000)⁻¹
      have hK₄ : 0 < K₄ := by positivity
      have hexp_pos : 0 < 1 / 2 - 1 / q :=
        sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hq_gt)
      obtain ⟨N, hN64, hN_big⟩ := exists_nat_rpow_log_gt (α := 1 / 2 - 1 / q)
        (M := max C 0 * K₃ / K₄) hexp_pos
      have hN1 : 1 ≤ N := by omega
      obtain ⟨ε₀, hε₀⟩ := exists_good_signs N
      refine ⟨ghat N ε₀, integrable_ghat N ε₀, continuous_ghat N ε₀, ?_, ?_⟩
      · exact (lorentz2Norm_ghat_le hq hN1 ε₀).trans_lt ENNReal.ofReal_lt_top
      · have hN_real : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
        have hlog_ge2 : 2 ≤ Real.log (N : ℝ) := by
          have he2 : Real.exp 2 ≤ (N : ℝ) := by
            have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 2
              _ ≤ (N : ℝ) := by linarith
          rw [← Real.log_exp 2]
          exact Real.log_le_log (Real.exp_pos 2) he2
        have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
        have hupper : lorentz2Norm q (ghat N ε₀) ≤
            ENNReal.ofReal (K₃ * (Real.log (N : ℝ)) ^ (1 / q)) := by
          refine (lorentz2Norm_ghat_le hq hN1 ε₀).trans (ENNReal.ofReal_le_ofReal ?_)
          dsimp [K₃]
          rw [← Real.mul_rpow (by positivity) hlog_pos.le]
          have hlog2N_nn : 0 ≤ Real.log (2 * Real.sqrt (N : ℝ)) := by
            apply Real.log_nonneg
            have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              exact_mod_cast hN1
            linarith
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          have hlog2N : Real.log (2 * Real.sqrt (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity)]
            have hlog2 : Real.log 2 ≤ 1 := by
              rw [← Real.log_exp 1]
              exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
            linarith
          have h1 : 2 * (2 : ℝ) ^ (q / 2) ≤ 2 * (2 : ℝ) ^ (q / 2) * Real.log (N : ℝ) := by
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (q / 2)]
          have h2 : q * (4 : ℝ) ^ q * Real.log (2 * Real.sqrt (N : ℝ)) ≤
              2 * q * (4 : ℝ) ^ q * Real.log (N : ℝ) := by
            have hnn : 0 ≤ q * (4 : ℝ) ^ q := by positivity
            nlinarith
          linarith
        have hlower : ENNReal.ofReal (K₄ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
            lorentz2Norm q (𝓕 (ghat N ε₀)) := by
          have hF : 𝓕 (ghat N ε₀) = fun x => g N ε₀ (-x) := funext (fourier_ghat N ε₀)
          rw [hF, lorentz2Norm_comp_neg]
          refine (ENNReal.ofReal_le_ofReal ?_).trans (lorentz2Norm_g_ge hq hN1 hε₀)
          dsimp [K₄]
          rw [← Real.sqrt_eq_rpow, div_eq_inv_mul]
          gcongr
          exact (Real.log_le_log (by positivity) (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)).trans
            (H_ge_log N)
        have hstrict : max C 0 * (K₃ * (Real.log (N : ℝ)) ^ (1 / q)) <
            K₄ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
          have h1 : max C 0 * K₃ < K₄ * (Real.log (N : ℝ)) ^ (1 / 2 - 1 / q) := by
            rwa [div_lt_iff₀ hK₄, mul_comm _ K₄] at hN_big
          have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hlog_pos (1 / q))
          have hrpow : (Real.log (N : ℝ)) ^ (1 / 2 - 1 / q) * (Real.log (N : ℝ)) ^ (1 / q) =
              (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hlog_pos]
            congr 1; ring
          calc max C 0 * (K₃ * (Real.log (N : ℝ)) ^ (1 / q))
              = (max C 0 * K₃) * (Real.log (N : ℝ)) ^ (1 / q) := by ring
            _ < (K₄ * (Real.log (N : ℝ)) ^ (1 / 2 - 1 / q)) * (Real.log (N : ℝ)) ^ (1 / q) := hmul
            _ = K₄ * ((Real.log (N : ℝ)) ^ (1 / 2 - 1 / q) * (Real.log (N : ℝ)) ^ (1 / q)) := by
                ring
            _ = K₄ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [hrpow]
        calc ENNReal.ofReal C * lorentz2Norm q (ghat N ε₀)
            ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (K₃ * (Real.log (N : ℝ)) ^ (1 / q)) := by
              gcongr
              exact le_max_left C 0
          _ = ENNReal.ofReal (max C 0 * (K₃ * (Real.log (N : ℝ)) ^ (1 / q))) :=
              (ENNReal.ofReal_mul (le_max_right C 0)).symm
          _ < ENNReal.ofReal (K₄ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict
          _ ≤ lorentz2Norm q (𝓕 (ghat N ε₀)) := hlower
  · -- Case 3: q = ∞, take f = ghat N ε₀
    intro C
    obtain ⟨N, hN64, hN_big⟩ := exists_nat_rpow_log_gt (α := 1 / 2)
      (M := 4 * max C 0 * Real.sqrt 48000) (by norm_num)
    have hN1 : 1 ≤ N := by omega
    obtain ⟨ε₀, hε₀⟩ := exists_good_signs N
    refine ⟨ghat N ε₀, integrable_ghat N ε₀, continuous_ghat N ε₀, ?_, ?_⟩
    · exact (lorentz2InfNorm_ghat_le hN1 ε₀).trans_lt ENNReal.ofReal_lt_top
    · have hF : 𝓕 (ghat N ε₀) = fun x => g N ε₀ (-x) := funext (fourier_ghat N ε₀)
      rw [hF, lorentz2InfNorm_comp_neg]
      have hstrict : max C 0 * 4 < Real.sqrt (H N) / Real.sqrt 48000 := by
        have hsqrt_ge : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt (H N) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.sqrt_le_sqrt
          exact (Real.log_le_log (by positivity) (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)).trans
            (H_ge_log N)
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 48000)]
        linarith
      calc ENNReal.ofReal C * lorentz2InfNorm (ghat N ε₀)
          ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal 4 := by
            gcongr
            · exact le_max_left C 0
            · exact lorentz2InfNorm_ghat_le hN1 ε₀
        _ = ENNReal.ofReal (max C 0 * 4) := (ENNReal.ofReal_mul (le_max_right C 0)).symm
        _ < ENNReal.ofReal (Real.sqrt (H N) / Real.sqrt 48000) := by
            have hpos : 0 < Real.sqrt (H N) / Real.sqrt 48000 := by
              have := H_pos hN1
              positivity
            exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hstrict
        _ ≤ lorentz2InfNorm (g N ε₀) := lorentz2InfNorm_g_ge hN1 hε₀
