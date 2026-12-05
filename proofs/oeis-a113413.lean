import OMAStatements.S_oeis_a113413

open Finset

-- Problem: A113413: a Riordan array of coordination sequences.
-- Upstream: formal-conjectures statements/oeis-a113413.lean:0 (declaration OMA.S_oeis_a113413.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Put j = n - k >= 1. The coefficient of t^0 in M(k+1, t) is 0, so
(Sum_{i=2..k+2} [t^(i-1)] M(k+1, t) * j^(i-2)) * j = M(k+1, j), and
M(k+1, j) = k! * Sum_{i=1..k+1} i*2^i*C(k+1,i)*C(j,i) since descPochhammer(t, i) at t = j is
j!/(j-i)! = i! C(j, i). It remains to show
j * (D(n,k) + D(n-1,k)) = Sum_i i*2^i*C(k+1,i)*C(j,i), which follows from Pascal's rule
C(m+1,i+1) = C(m,i) + C(m,i+1) and (j+1)*C(j,i) = C(j+1,i+1)*(i+1), after peeling off the
terms i = 0 of the sums and one index shift. -/

namespace A113413Aux

open OMA.S_oeis_a113413 Polynomial

theorem core (k j : ℕ) :
    (j + 1) * ((∑ i ∈ range (j + 1 + 1), (j + 1).choose i * k.choose i * 2 ^ i) +
      ∑ i ∈ range (j + 1), j.choose i * k.choose i * 2 ^ i) =
    ∑ i ∈ Icc 1 (k + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i := by
  have e1 : ∑ i ∈ range (j + 1 + 1), (j + 1).choose i * k.choose i * 2 ^ i =
      ∑ i ∈ range (j + k + 1 + 1), (j + 1).choose i * k.choose i * 2 ^ i := by
    apply sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hni
    rw [mem_range] at hni
    rw [Nat.choose_eq_zero_of_lt (by omega : j + 1 < i)]
    simp
  have e2 : ∑ i ∈ range (j + 1), j.choose i * k.choose i * 2 ^ i =
      ∑ i ∈ range (j + k + 1 + 1), j.choose i * k.choose i * 2 ^ i := by
    apply sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hni
    rw [mem_range] at hni
    rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]
    simp
  have e3 : ∑ i ∈ Icc 1 (k + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i =
      ∑ i ∈ range (j + k + 1 + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i := by
    apply sum_subset
    · intro i hi
      rw [mem_Icc] at hi
      rw [mem_range]
      omega
    · intro i _ hni
      rw [mem_Icc] at hni
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : k + 1 < i)]
        simp
  rw [e1, e2, e3, sum_range_succ', sum_range_succ' _ (j + k + 1),
    sum_range_succ' _ (j + k + 1)]
  -- the summands after the shift
  have h1 : ∀ i, (j + 1).choose (i + 1) * k.choose (i + 1) * 2 ^ (i + 1) =
      j.choose i * k.choose (i + 1) * 2 ^ (i + 1) +
        j.choose (i + 1) * k.choose (i + 1) * 2 ^ (i + 1) := by
    intro i
    rw [Nat.choose_succ_succ]
    ring
  have h3 : ∀ i, (i + 1) * 2 ^ (i + 1) * (k + 1).choose (i + 1) * (j + 1).choose (i + 1) =
      (j + 1) * (2 ^ (i + 1) * k.choose i * j.choose i +
        j.choose i * k.choose (i + 1) * 2 ^ (i + 1)) := by
    intro i
    have h := Nat.add_one_mul_choose_eq j i
    rw [show (i + 1) * 2 ^ (i + 1) * (k + 1).choose (i + 1) * (j + 1).choose (i + 1) =
      2 ^ (i + 1) * (k + 1).choose (i + 1) * ((j + 1).choose (i + 1) * (i + 1)) by ring, ← h,
      Nat.choose_succ_succ k i]
    ring
  simp only [h1, h3, sum_add_distrib, ← mul_sum]
  -- the index shift for the sum of 2^(i+1) C(k,i) C(j,i)
  have hs : ∑ i ∈ range (j + k + 1), 2 ^ (i + 1) * k.choose i * j.choose i =
      2 * ∑ i ∈ range (j + k + 1), j.choose (i + 1) * k.choose (i + 1) * 2 ^ (i + 1) + 2 := by
    have hA := sum_range_succ (fun i => 2 ^ (i + 1) * k.choose i * j.choose i) (j + k + 1)
    have hB := sum_range_succ' (fun i => 2 ^ (i + 1) * k.choose i * j.choose i) (j + k + 1)
    have hz : 2 ^ (j + k + 1 + 1) * k.choose (j + k + 1) * j.choose (j + k + 1) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + k + 1)]
      simp
    simp only [hz, Nat.add_zero] at hA
    rw [← hA, hB, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      ring
    · simp
  rw [hs]
  simp
  ring

theorem M_natDegree (m : ℕ) : (M (m + 1)).natDegree ≤ m + 1 := by
  rw [M, if_neg (by omega)]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc (C (((m + 1 - 1).factorial * i * 2 ^ i * (m + 1).choose i : ℕ) / (i.factorial : ℚ)) *
        descPochhammer ℚ i).natDegree ≤ (descPochhammer ℚ i).natDegree := natDegree_C_mul_le _ _
    _ = i := descPochhammer_natDegree ℚ i
    _ ≤ m + 1 := (Finset.mem_Icc.mp hi).2

theorem M_coeff_zero (m : ℕ) : (M (m + 1)).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, M, if_neg (by omega), eval_finsetSum]
  apply sum_eq_zero
  intro i hi
  have hi1 : i ≠ 0 := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  rw [eval_mul, descPochhammer_eval_zero, if_neg hi1, mul_zero]

theorem M_eval (m j : ℕ) : (M (m + 1)).eval (j : ℚ) =
    (m.factorial : ℚ) * ∑ i ∈ Icc 1 (m + 1),
      ((i * 2 ^ i * (m + 1).choose i * j.choose i : ℕ) : ℚ) := by
  rw [M, if_neg (by omega), eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    show m + 1 - 1 = m by omega]
  have hf : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  push_cast
  field_simp

end A113413Aux

open OMA.S_oeis_a113413 Polynomial A113413Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a113413.main := by
  intro n k hk
  obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
  have hnk : k + (j + 1) - k = j + 1 := by omega
  rw [hnk]
  set x : ℚ := ((j + 1 : ℕ) : ℚ) with hx
  have hx0 : x ≠ 0 := by rw [hx]; exact_mod_cast (Nat.succ_ne_zero j)
  have hk0 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  -- the sum as an evaluation of M(k+1)
  have hre : ∑ i ∈ Icc 2 (k + 2), A137513 (k + 2) i * x ^ (i - 2) =
      ∑ l ∈ range (k + 1), (M (k + 1)).coeff (l + 1) * x ^ l := by
    rw [show Icc 2 (k + 2) = Ico 2 (k + 3) by
      ext i; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range,
      show k + 3 - 2 = k + 1 by omega]
    apply sum_congr rfl
    intro l _
    rw [A137513, show k + 2 - 1 = k + 1 by omega, show 2 + l - 1 = l + 1 by omega,
      show 2 + l - 2 = l by omega]
  have hev : (∑ l ∈ range (k + 1), (M (k + 1)).coeff (l + 1) * x ^ l) * x =
      (M (k + 1)).eval x := by
    rw [eval_eq_sum_range' (by have := M_natDegree k; omega : (M (k + 1)).natDegree < k + 1 + 1),
      sum_range_succ' (fun i => (M (k + 1)).coeff i * x ^ i) (k + 1), M_coeff_zero,
      sum_mul]
    simp only [zero_mul, add_zero]
    apply sum_congr rfl
    intro l _
    ring
  have hval := M_eval k (j + 1)
  rw [← hx] at hval
  have hT : (j + 1) * T (k + (j + 1)) k =
      ∑ i ∈ Icc 1 (k + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i := by
    rw [← core k j]
    congr 1
    unfold T D
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hnk,
      show k + (j + 1) - 1 - k = j by omega]
  have hTq : (x * (T (k + (j + 1)) k : ℚ)) =
      ∑ i ∈ Icc 1 (k + 1), ((i * 2 ^ i * (k + 1).choose i * (j + 1).choose i : ℕ) : ℚ) := by
    rw [hx]
    exact_mod_cast hT
  rw [hre, eq_div_iff hk0]
  apply mul_right_cancel₀ hx0
  rw [hev, hval, ← hTq]
  ring
