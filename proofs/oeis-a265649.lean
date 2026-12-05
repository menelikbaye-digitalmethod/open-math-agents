import OMAStatements.S_oeis_a265649

/-! Proof of the closed form for A265649 (known-result formalization of an OEIS conjecture).
With S(n,k) = sum_j (-1/4)^j C(2j+k,j) C(n,j+k), the claim is 2^k k! T(n,k) = 2^n n! S(n,k) for all n, k.
By the recurrence this reduces to 2(n+1) S(n+1,k+1) = 2(k+1) S(n,k) + (2n+2+k) S(n,k+1) and
2(n+1) S(n+1,0) = (2n+1) S(n,0); both are telescoping sums (Gosper certificates -4 j b(j) and
-2 j^2 b(j)/(n+1)). -/

namespace OMA.S_oeis_a265649

open Finset

/-- The summand of the conjectured closed form. -/
noncomputable def b (n k j : ℕ) : ℚ :=
  (-1 / 4 : ℚ) ^ j * ((2 * j + k).choose j : ℚ) * (n.choose (j + k) : ℚ)

lemma T_big : ∀ n k, n < k → T n k = 0
  | 0, k, h => by simp [T]; omega
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [T]; rw [T_big n k (by omega), T_big n (k + 1) (by omega)]; simp

lemma Sext (n k M : ℕ) (hM : n - k + 1 ≤ M) :
    ∑ j ∈ range (n - k + 1), b n k j = ∑ j ∈ range M, b n k j := by
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    unfold b
    rw [Nat.choose_eq_zero_of_lt (by omega : n < x + k)]; simp

lemma Sext' (n k M : ℕ) (hM : n + 1 ≤ M) :
    ∑ j ∈ range (n + 1), b n k j = ∑ j ∈ range M, b n k j := by
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    unfold b
    rw [Nat.choose_eq_zero_of_lt (by omega : n < x + k)]; simp

lemma c1 (j k : ℕ) : ((2 * j + k + 1).choose j : ℚ) = (2 * j + k + 1) * ((2 * j + k).choose j : ℚ) / (j + k + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.choose_mul_succ_eq (2 * j + k) j
  rw [show 2 * j + k + 1 - j = j + k + 1 by omega] at this
  have h : ((2 * j + k).choose j * (2 * j + k + 1) : ℚ) = ((2 * j + k + 1).choose j * (j + k + 1) : ℕ) := by
    rw [← this]; push_cast; ring
  push_cast at h; linarith

lemma c2 (n m : ℕ) : ((n + 1).choose (m + 1) : ℚ) = (n + 1) * (n.choose m : ℚ) / (m + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.add_one_mul_choose_eq n m
  exact_mod_cast this.symm

lemma c3 (n m : ℕ) : (n.choose (m + 1) : ℚ) = (n - m) * (n.choose m : ℚ) / (m + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases le_or_gt m n with h | h
  · have := Nat.choose_succ_right_eq n m
    have h2 : ((n - m : ℕ) : ℚ) = (n : ℚ) - m := by push_cast [h]; ring
    rw [← h2, mul_comm _ ((n.choose m : ℕ) : ℚ)]; exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma c4 (j k : ℕ) : ((2 * (j + 1) + k).choose (j + 1) : ℚ) =
    (2 * j + k + 2) * (2 * j + k + 1) * ((2 * j + k).choose j : ℚ) / ((j + 1) * (j + k + 1)) := by
  have h := c2 (2 * j + k + 1) j
  rw [show 2 * (j + 1) + k = 2 * j + k + 1 + 1 by ring, h, c1]
  push_cast
  field_simp
  ring

lemma ptA (n k j : ℕ) :
    2 * (n + 1) * b (n + 1) (k + 1) j - 2 * (k + 1) * b n k j - (2 * n + 2 + k) * b n (k + 1) j
      = (-4 * ((j + 1 : ℕ) : ℚ) * b n k (j + 1)) - (-4 * (j : ℚ) * b n k j) := by
  have h1 := c1 j k
  have h2 : ((n + 1).choose (j + k + 1) : ℚ) = (n + 1) * (n.choose (j + k) : ℚ) / (j + k + 1) := by
    have := c2 n (j + k); push_cast at this; exact this
  have h3 : (n.choose (j + k + 1) : ℚ) = (n - (j + k)) * (n.choose (j + k) : ℚ) / (j + k + 1) := by
    have := c3 n (j + k); push_cast at this; exact this
  have h4 := c4 j k
  unfold b
  rw [show 2 * j + (k + 1) = 2 * j + k + 1 by ring, show j + (k + 1) = j + k + 1 by ring,
    show j + 1 + k = j + k + 1 by ring, h4, h1, h2, h3]
  push_cast
  field_simp
  ring

lemma ptB (n j : ℕ) :
    2 * (n + 1) * b (n + 1) 0 j - (2 * n + 1) * b n 0 j
      = (-2 * (((j + 1 : ℕ) : ℚ)) ^ 2 * b (n + 1) 0 (j + 1) / (n + 1)) - (-2 * (j : ℚ) ^ 2 * b (n + 1) 0 j / (n + 1)) := by
  have hC : (n.choose j : ℚ) = (n + 1 - j) * ((n + 1).choose j : ℚ) / (n + 1) := by
    rw [eq_div_iff (by positivity)]
    have e1 := c2 n j
    have e2 := c3 (n + 1) j
    rw [e1] at e2
    push_cast at e2
    field_simp at e2
    linarith
  have h4 : ((2 * (j + 1)).choose (j + 1) : ℚ) = (2 * j + 2) * (2 * j + 1) * ((2 * j).choose j : ℚ) / ((j + 1) * (j + 1)) := by
    have := c4 j 0; simp only [add_zero, Nat.cast_zero] at this; exact this
  have h5 : ((n + 1).choose (j + 1) : ℚ) = (n + 1 - j) * ((n + 1).choose j : ℚ) / (j + 1) := by
    have := c3 (n + 1) j; push_cast at this; exact this
  unfold b
  simp only [add_zero]
  rw [h4, h5, hC]
  push_cast
  field_simp
  ring

lemma SA (n k : ℕ) :
    2 * (n + 1) * ∑ j ∈ range (n + 2), b (n + 1) (k + 1) j
      = 2 * (k + 1) * ∑ j ∈ range (n + 2), b n k j + (2 * n + 2 + k) * ∑ j ∈ range (n + 2), b n (k + 1) j := by
  have key : ∑ j ∈ range (n + 2), (2 * (n + 1) * b (n + 1) (k + 1) j - 2 * (k + 1) * b n k j
      - (2 * n + 2 + k) * b n (k + 1) j) = 0 := by
    simp_rw [ptA]
    rw [Finset.sum_range_sub (fun j => -4 * ((j : ℕ) : ℚ) * b n k j)]
    unfold b
    rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 2 + k)]; simp
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  linarith

lemma SB (n : ℕ) :
    2 * (n + 1) * ∑ j ∈ range (n + 2), b (n + 1) 0 j = (2 * n + 1) * ∑ j ∈ range (n + 2), b n 0 j := by
  have key : ∑ j ∈ range (n + 2), (2 * (n + 1) * b (n + 1) 0 j - (2 * n + 1) * b n 0 j) = 0 := by
    simp_rw [ptB]
    rw [Finset.sum_range_sub (fun j => -2 * ((j : ℕ) : ℚ) ^ 2 * b (n + 1) 0 j / (n + 1))]
    unfold b
    rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2 + 0)]; simp
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  linarith

lemma W : ∀ n k : ℕ, (2 : ℚ) ^ k * (k.factorial : ℚ) * (T n k : ℚ)
    = 2 ^ n * (n.factorial : ℚ) * ∑ j ∈ range (n + 1), b n k j
  | 0, k => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [T, b]
      · simp [T, b, Nat.choose_eq_zero_of_lt hk, hk.ne']
  | n + 1, 0 => by
      have ih := W n 0
      have hB := SB n
      rw [← Sext' n 0 (n + 2) (by omega)] at hB
      simp only [T]
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at ih ⊢
      rw [pow_succ, Nat.factorial_succ]; push_cast
      linear_combination (2 * (n : ℚ) + 1) * ih - 2 ^ n * (n.factorial : ℚ) * hB
  | n + 1, k + 1 => by
      have ih1 := W n k
      have ih2 := W n (k + 1)
      have hA := SA n k
      rw [← Sext' n k (n + 2) (by omega), ← Sext' n (k + 1) (n + 2) (by omega)] at hA
      simp only [T]
      rw [show 2 * (n + 1) - 1 + (k + 1) = 2 * n + 2 + k by omega]
      rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.factorial_succ]
      rw [pow_succ, Nat.factorial_succ] at ih2
      push_cast at ih2 ⊢
      linear_combination 2 * ((k : ℚ) + 1) * ih1 + (2 * (n : ℚ) + 2 + k) * ih2
        - 2 ^ n * (n.factorial : ℚ) * hA

theorem solution_main : ∀ n k : ℕ, k ≤ n →
    (T n k : ℚ) = 2 ^ (n - k) * ((n - k).factorial : ℚ) * (n.choose k : ℚ) *
      ∑ j ∈ Finset.range (n - k + 1),
        (-1 / 4 : ℚ) ^ j * ((2 * j + k).choose j : ℚ) * (n.choose (j + k) : ℚ) := by
  intro n k hk
  have hw := W n k
  rw [← Sext n k (n + 1) (by omega)] at hw
  have hS : ∑ j ∈ Finset.range (n - k + 1), (-1 / 4 : ℚ) ^ j * ((2 * j + k).choose j : ℚ) * (n.choose (j + k) : ℚ)
      = ∑ j ∈ range (n - k + 1), b n k j := rfl
  rw [hS]
  have hf : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : (2 : ℚ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
  have hk0 : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk0
  rw [hw, hp, ← hf]; ring

end OMA.S_oeis_a265649

theorem OMA.solution : type_of% @OMA.S_oeis_a265649.main := OMA.S_oeis_a265649.solution_main

