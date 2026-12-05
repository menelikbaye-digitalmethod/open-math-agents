import OMAStatements.S_oeis_a269584

/-!
# OEIS A269584

This follows the counting argument formalized by @adanthar. A forbidden word has the form
`a a c c`, with the two letters at least two apart. Fixing these letters leaves a single
possible contribution in each of the other two sums.
-/

namespace A269584P
open OMA.S_oeis_a269584 Finset

theorem allowed_iff (a b c d : ℕ) : allowed (repeats a b c d) = true ↔
    ¬ (b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a)) := by
  unfold repeats
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
    simp only [List.nil_append, List.append_nil, List.cons_append, allowed,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, true_iff] <;> omega

theorem ind (a b c d : ℕ) : (if allowed (repeats a b c d) then (1 : ℚ) else 0) =
    1 - (if b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a) then 1 else 0) := by
  by_cases h : b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a) <;> simp [allowed_iff, h]

theorem viol (n : ℕ) : ∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1),
    (if a + 2 ≤ c ∨ c + 2 ≤ a then (1 : ℚ) else 0) = n^2 - n := by
  let f (a c : ℕ) : ℚ := if a+2 ≤ c ∨ c+2 ≤ a then 1 else 0
  change (∑ a ∈ range (n+1), ∑ c ∈ range (n+1), f a c) = _
  induction n with
  | zero => norm_num [sum_range_succ, f]
  | succ n ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ (f _) (n+1), sum_add_distrib]
    have near : ((range (n+1)).filter fun a => a+2 ≤ n+1 ∨ n+1+2 ≤ a) = range n := by
      ext a
      simp only [mem_filter, mem_range]
      omega
    have border : (∑ a ∈ range (n+1), f a (n+1)) = n := by
      simp only [f, sum_boole, near, card_range]
    have symm (a : ℕ) : f (n+1) a = f a (n+1) := by simp only [f, or_comm]
    have diag : f (n+1) (n+1) = 0 := by simp [f]
    simp_rw [ih, symm, border, diag, Nat.cast_succ]
    ring

theorem count_eq (n : ℕ) : count n = (n:ℚ)^4 + 4*n^3 + 5*n^2 + 5*n + 1 := by
  unfold count
  simp only [ind, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  have h : (∑ a ∈ range (n+1), ∑ c ∈ range (n+1), ∑ b ∈ range (n+1), ∑ d ∈ range (n+1),
      if b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a) then (1 : ℚ) else 0) = n^2 - n := by
    rw [← viol n]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro c hc
    rw [sum_eq_single_of_mem a ha (by intro b _ hb; simp [hb]),
      sum_eq_single_of_mem c hc (by intro d _ hd; simp [hd])]
    simp
  rw [h]
  push_cast
  ring

end A269584P

open A269584P OMA.S_oeis_a269584 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269584.main := by
  refine ⟨count_eq, ?_, ?_⟩
  · intro n
    simp [terms, count_eq]
    ring
  · have coeff_num (k a : ℕ) [Nat.AtLeastTwo a] (f : PowerSeries ℚ) :
        coeff k (f * ofNat(a)) = coeff k f * ofNat(a) := coeff_mul_C _ _ _
    ring_nf
    ext k
    simp only [map_neg, map_add, map_sub, coeff_num, coeff_X_pow_mul', coeff_mk,
      coeff_X_pow, coeff_X]
    rcases lt_or_ge k 6 with hk | hk
    · interval_cases k <;> norm_num [terms, count_eq]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp (disch := omega) [Nat.add_sub_assoc, terms, count_eq]
      ring
