import OMAStatements.S_mo_129917
import Mathlib

/-!
# A two-term approximation for a weighted sum of ratios of truncated binomial sums

Write `A N k = mass N k = ∑ j ≤ k, C(N, j)` and `B N k = ∑ i < k, A N i`.

* `original (m+1) k - original m k = (m - k + 1) * ratio m k` for `k ≤ m` (`orig_succ`), so the
  quantity inside the absolute value grows by
  `T m = (m - k + 1) * ratio m k - k + k^2 / m` when `m` grows by one, while the bound grows by
  `4 k^2 (1/m - 1/(m+1))`. It is enough to show `|T N| ≤ 4 k^2 (1/N - 1/(N+1))` for `N ≥ 3 k`.
* `k * A N k - N * ∑ j < k, C(N-1, j) = B N k` (`mass_weight`), from
  `(j+1) C(N, j+1) = N C(N-1, j)`. Hence `T N = (k A - (N - k + 1) B) / (N A)`.
* `(N - k) A N k ≤ (k+1) A N (k+1)` (`mass_ratio`), from `(j+1) C(N, j+1) = (N - j) C(N, j)`.
  It gives `(N - 2k + 1) B N k ≤ k A N k` (`B_upper`) by induction on `k`.
* `k A N k ≤ (N+1) A N (k-1) ≤ (N+1) B N k` (`B_lower`).
* The two bounds on `B` give `-k^2 A (N+1)/(N-2k+1) ≤ (k A - (N-k+1) B)(N+1) ≤ k^2 A`, and
  `N + 1 ≤ 4 (N - 2k + 1)` because `3 k ≤ N` (`core`).
-/

namespace OMA.B129917

open OMA.S_mo_129917 Finset

theorem mass_succ (N k : ℕ) : mass N (k + 1) = mass N k + (N.choose (k + 1) : ℚ) := by
  unfold mass
  rw [Finset.sum_range_succ]

theorem mass_zero (N : ℕ) : mass N 0 = 1 := by
  simp [mass]

theorem one_le_mass (N k : ℕ) : 1 ≤ mass N k := by
  induction k with
  | zero => rw [mass_zero]
  | succ k ih =>
    rw [mass_succ]
    have h : (0 : ℚ) ≤ (N.choose (k + 1) : ℚ) := Nat.cast_nonneg _
    linarith

theorem choose_le_mass (N j : ℕ) : (N.choose j : ℚ) ≤ mass N j := by
  cases j with
  | zero => simp [mass]
  | succ j =>
    rw [mass_succ]
    have h := one_le_mass N j
    linarith

theorem choose_ratio (N j : ℕ) :
    ((j : ℚ) + 1) * (N.choose (j + 1) : ℚ) = ((N : ℚ) - j) * (N.choose j : ℚ) := by
  rcases le_or_gt j N with h | h
  · have h1 := Nat.choose_succ_right_eq N j
    have h2 : ((N.choose (j + 1) * (j + 1) : ℕ) : ℚ) = ((N.choose j * (N - j) : ℕ) : ℚ) := by
      rw [h1]
    push_cast [Nat.cast_sub h] at h2
    linear_combination h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
    simp

theorem mass_ratio (N k : ℕ) : ((N : ℚ) - k) * mass N k ≤ ((k : ℚ) + 1) * mass N (k + 1) := by
  induction k with
  | zero =>
    rw [mass_succ, mass_zero]
    simp only [Nat.cast_zero, sub_zero, zero_add, mul_one, one_mul, Nat.choose_one_right]
    linarith
  | succ k ih =>
    have hq := choose_ratio N (k + 1)
    have h1 := mass_succ N (k + 1)
    have h2 := mass_succ N k
    have p0 : (0 : ℚ) ≤ mass N k := by linarith [one_le_mass N k]
    have hc1 : (0 : ℚ) ≤ (N.choose (k + 1) : ℚ) := Nat.cast_nonneg _
    rw [h1, h2]
    rw [h2] at ih
    push_cast at hq ⊢
    nlinarith [ih, hq, p0, hc1]

/-- `k * A N k - N * ∑ j < k, C(N-1, j) = ∑ i < k, A N i`, written with `N = M + 1`. -/
theorem mass_weight (M k : ℕ) :
    (k : ℚ) * mass (M + 1) k - ((M + 1 : ℕ) : ℚ) * ∑ j ∈ range k, (M.choose j : ℚ) =
      ∑ i ∈ range k, mass (M + 1) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : ((M + 1 : ℕ) : ℚ) * (M.choose k : ℚ) =
        ((M + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M k
    rw [mass_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast at hc ih ⊢
    linear_combination ih - hc

theorem B_nonneg (N k : ℕ) : (0 : ℚ) ≤ ∑ i ∈ range k, mass N i :=
  Finset.sum_nonneg fun i _ => by linarith [one_le_mass N i]

theorem B_upper (N k : ℕ) :
    ((N : ℚ) - 2 * k + 1) * ∑ i ∈ range k, mass N i ≤ (k : ℚ) * mass N k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h5 := mass_ratio N k
    have hB0 := B_nonneg N k
    have hA0 : (0 : ℚ) ≤ mass N k := by linarith [one_le_mass N k]
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih, h5, hB0, hA0]

theorem B_lower (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N + 1) :
    (k : ℚ) * mass N k ≤ ((N : ℚ) + 1) * ∑ i ∈ range k, mass N i := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hq := choose_ratio N j
  have hc := choose_le_mass N j
  have hB0 := B_nonneg N j
  have hj : (j : ℚ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
  have h3 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hj)
  have hN0 : (0 : ℚ) ≤ (N : ℚ) + 1 := by positivity
  have h4 : (0 : ℚ) ≤ ((N : ℚ) + 1) * ∑ i ∈ range j, mass N i := mul_nonneg hN0 hB0
  rw [Finset.sum_range_succ, mass_succ]
  push_cast
  nlinarith [h3, hq, h4]

/-- The arithmetic core, with `x = N`, `A = mass N k`, `B = ∑ i < k, mass N i`. -/
theorem core (x kq A B P : ℚ) (hk : 1 ≤ kq) (hx : 3 * kq ≤ x) (hA : 1 ≤ A) (hB0 : 0 ≤ B)
    (hD : kq * A - x * P = B) (hB3 : (x - 2 * kq + 1) * B ≤ kq * A)
    (hB4 : kq * A ≤ (x + 1) * B) :
    |(x - kq + 1) * (P / A) - kq + kq ^ 2 / x| ≤ 4 * kq ^ 2 * (1 / x - 1 / (x + 1)) := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have hkq0 : 0 ≤ kq := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have hAne : A ≠ 0 := hA0.ne'
  have hx1 : x + 1 ≠ 0 := (by linarith : (0 : ℚ) < x + 1).ne'
  have hP : P = (kq * A - B) / x := by
    rw [eq_div_iff hxne]
    linarith
  have key : (x - kq + 1) * (P / A) - kq + kq ^ 2 / x =
      (kq * A - (x - kq + 1) * B) / (x * A) := by
    rw [hP]
    field_simp
    ring
  have hc : 4 * kq ^ 2 * (1 / x - 1 / (x + 1)) = 4 * kq ^ 2 / (x * (x + 1)) := by
    field_simp
    ring
  have hxk : 0 ≤ x - kq + 1 := by linarith
  have h1 : (x - kq + 1) * (kq * A) ≤ (x - kq + 1) * ((x + 1) * B) :=
    mul_le_mul_of_nonneg_left hB4 hxk
  have hU : (kq * A - (x - kq + 1) * B) * (x + 1) ≤ kq ^ 2 * A := by nlinarith [h1]
  have s1 : (x - kq + 1) * B - kq * A ≤ kq * B := by nlinarith [hB3]
  have s2 : ((x - kq + 1) * B - kq * A) * (x + 1) ≤ kq * B * (x + 1) :=
    mul_le_mul_of_nonneg_right s1 (by linarith)
  have s3 : kq * B * (x + 1) ≤ kq * B * (4 * (x - 2 * kq + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hkq0 hB0)
  have s4 : 4 * kq * ((x - 2 * kq + 1) * B) ≤ 4 * kq * (kq * A) :=
    mul_le_mul_of_nonneg_left hB3 (by linarith)
  have hL : ((x - kq + 1) * B - kq * A) * (x + 1) ≤ 4 * kq ^ 2 * A := by
    nlinarith [s2, s3, s4]
  have hkA : 0 ≤ kq ^ 2 * A := mul_nonneg (sq_nonneg kq) hA0.le
  have hd1 : 0 < x * (x + 1) := mul_pos hx0 (by linarith)
  have hd2 : 0 < x * A := mul_pos hx0 hA0
  rw [key, hc, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff₀ hd1 hd2]
    nlinarith [mul_le_mul_of_nonneg_left hL hx0.le]
  · rw [div_le_div_iff₀ hd2 hd1]
    nlinarith [mul_le_mul_of_nonneg_left hU hx0.le, mul_nonneg hx0.le hkA]

theorem term_bound (k N : ℕ) (hk : 0 < k) (hN : 3 * k ≤ N) :
    |((N : ℚ) - k + 1) * ratio N k - k + (k : ℚ) ^ 2 / N| ≤
      4 * (k : ℚ) ^ 2 * (1 / (N : ℚ) - 1 / ((N : ℚ) + 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hr : ratio (M + 1) k = (∑ j ∈ range k, (M.choose j : ℚ)) / mass (M + 1) k := rfl
  rw [hr]
  refine core ((M + 1 : ℕ) : ℚ) (k : ℚ) (mass (M + 1) k) (∑ i ∈ range k, mass (M + 1) i)
    (∑ j ∈ range k, (M.choose j : ℚ)) ?_ ?_ (one_le_mass _ _) (B_nonneg _ _)
    (mass_weight M k) (B_upper (M + 1) k) (B_lower (M + 1) k hk (by omega))
  · exact_mod_cast hk
  · exact_mod_cast hN

theorem orig_succ (k m : ℕ) (hkm : k ≤ m) :
    original (m + 1) k = original m k + ((m : ℚ) - k + 1) * ratio m k := by
  unfold original
  rw [Finset.sum_Ico_succ_top hkm]
  have h1 : ∀ x ∈ Finset.Ico k m, ∑ N ∈ Finset.Ico x (m + 1), ratio N k =
      ∑ N ∈ Finset.Ico x m, ratio N k + ratio m k := by
    intro x hx
    rw [Finset.sum_Ico_succ_top (Finset.mem_Ico.mp hx).2.le]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, nsmul_eq_mul,
    Nat.cast_sub hkm]
  ring

end OMA.B129917

open OMA.S_mo_129917 OMA.B129917 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_129917.main := by
  intro k n m hk hn hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hkm : k ≤ m := by omega
    have hS := orig_succ k m hkm
    have hT := term_bound k m hk (by omega)
    have e0 : m + 1 - n = (m - n) + 1 := by omega
    have e2 : ∑ j ∈ Finset.Ico n (m + 1), (1 : ℚ) / j =
        ∑ j ∈ Finset.Ico n m, (1 : ℚ) / j + 1 / m := Finset.sum_Ico_succ_top hnm _
    have step : original (m + 1) k - original n k -
        ((k : ℚ) * ((m + 1 - n : ℕ) : ℚ) - (k : ℚ) ^ 2 * ∑ j ∈ Finset.Ico n (m + 1), (1 : ℚ) / j) =
        (original m k - original n k -
          ((k : ℚ) * ((m - n : ℕ) : ℚ) - (k : ℚ) ^ 2 * ∑ j ∈ Finset.Ico n m, (1 : ℚ) / j)) +
        (((m : ℚ) - k + 1) * ratio m k - k + (k : ℚ) ^ 2 / m) := by
      rw [hS, e0, e2]
      push_cast
      ring
    have hb : 4 * (k : ℚ) ^ 2 * ((1 : ℚ) / n - 1 / ((m + 1 : ℕ) : ℚ)) =
        4 * (k : ℚ) ^ 2 * ((1 : ℚ) / n - 1 / m) +
          4 * (k : ℚ) ^ 2 * (1 / (m : ℚ) - 1 / ((m : ℚ) + 1)) := by
      push_cast
      ring
    obtain ⟨i1, i2⟩ := abs_le.mp ih
    obtain ⟨t1, t2⟩ := abs_le.mp hT
    rw [step, hb]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
