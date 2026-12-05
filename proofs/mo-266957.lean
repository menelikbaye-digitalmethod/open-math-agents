import OMAStatements.S_mo_266957

-- Problem: Expected number of diagonal crossings of a lattice path: closed form
-- (MathOverflow 266957)
-- Upstream: statements/mo-266957.lean (declaration OMA.S_mo_266957.main)
-- Credit: @marcusbuffett
-- Proof: with k = n - r - 2 each summand is 2 (n-k)(n-k-1) C(2n,k) / (n C(2n,n)). The terms
-- (n-k)(n-k-1) C(2n,k) - n C(2n-1,k) telescope to n (n-2-m) C(2n-1,m), so the sum over
-- k < n-1 equals n times the half row sum of C(2n-1, .) below n-1, which is
-- 4^(n-1) - C(2n-1,n-1). Removing the k = 0 term n(n-1) gives the closed form.

namespace OMA.P266957

open Finset

/-- Telescoping: the running sums of `(n-k)(n-k-1) C(2n,k) - n C(2n-1,k)`. -/
theorem tele (n : ℕ) : ∀ m, m + 2 ≤ n →
    ∑ k ∈ range (m + 1), (((n : ℚ) - k) * ((n : ℚ) - k - 1) * ((2 * n).choose k : ℚ) -
      n * ((2 * n - 1).choose k : ℚ)) = n * ((n : ℚ) - 2 - m) * ((2 * n - 1).choose m : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro h
    simp
    ring
  | succ m ih =>
    intro h
    rw [sum_range_succ, ih (by omega)]
    have h2 : 2 * n = (2 * n - 1) + 1 := by omega
    have hp : ((2 * n).choose (m + 1) : ℚ) =
        ((2 * n - 1).choose m : ℚ) + ((2 * n - 1).choose (m + 1) : ℚ) := by
      have := Nat.choose_succ_succ' (2 * n - 1) m
      rw [← h2] at this
      exact_mod_cast this
    have hrel := Nat.choose_succ_right_eq (2 * n - 1) m
    have hrel' : ((2 * n - 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1) =
        ((2 * n - 1).choose m : ℚ) * (2 * (n : ℚ) - 1 - m) := by
      have : ((2 * n - 1 - m : ℕ) : ℚ) = 2 * (n : ℚ) - 1 - m := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← this]
      exact_mod_cast hrel
    rw [hp]
    push_cast
    linear_combination (-((n : ℚ) - m - 2)) * hrel'

/-- The full sum: `∑_{k<n-1} (n-k)(n-k-1) C(2n,k) = n (4^(n-1) - C(2n-1,n-1))`. -/
theorem full (N : ℕ) :
    ∑ k ∈ range (N + 2), (((N + 3 : ℕ) : ℚ) - k) * (((N + 3 : ℕ) : ℚ) - k - 1) *
      ((2 * (N + 3)).choose k : ℚ) =
      ((N + 3 : ℕ) : ℚ) * ((4 : ℚ) ^ (N + 2) - ((2 * (N + 3) - 1).choose (N + 2) : ℚ)) := by
  have ht := tele (N + 3) (N + 1) (by omega)
  rw [sum_sub_distrib] at ht
  have hhalf : ∑ k ∈ range (N + 2), ((2 * (N + 3) - 1).choose k : ℚ) =
      (4 : ℚ) ^ (N + 2) - ((2 * (N + 3) - 1).choose (N + 2) : ℚ) := by
    have h := Nat.sum_range_choose_halfway (N + 2)
    have he : 2 * (N + 2) + 1 = 2 * (N + 3) - 1 := by omega
    rw [he, sum_range_succ] at h
    have h' : ((∑ k ∈ range (N + 2), (2 * (N + 3) - 1).choose k : ℕ) : ℚ) +
        ((2 * (N + 3) - 1).choose (N + 2) : ℚ) = (4 : ℚ) ^ (N + 2) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  rw [← mul_sum] at ht
  rw [hhalf] at ht
  have : ((N + 3 : ℕ) : ℚ) - 2 - ((N + 1 : ℕ) : ℚ) = 0 := by push_cast; ring
  rw [this, mul_zero, zero_mul] at ht
  linarith

/-- Each summand of the question in terms of a binomial coefficient. -/
theorem term (N r : ℕ) (hr : r < N + 1) :
    ((r : ℚ) + 2) * ((r : ℚ) + 1) /
        (((N + 3 + r + 2).factorial : ℚ) * ((N + 3 - r - 2).factorial : ℚ)) =
      (((N + 3 : ℕ) : ℚ) - ((N + 1 - r : ℕ) : ℚ)) * (((N + 3 : ℕ) : ℚ) - ((N + 1 - r : ℕ) : ℚ) - 1) *
        ((2 * (N + 3)).choose (N + 1 - r) : ℚ) / ((2 * (N + 3)).factorial : ℚ) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * (N + 3)) (k := N + 1 - r) (by omega)
  have e1 : 2 * (N + 3) - (N + 1 - r) = N + 3 + r + 2 := by omega
  have e2 : N + 3 - r - 2 = N + 1 - r := by omega
  rw [e1] at hc
  rw [e2]
  have hc' : ((2 * (N + 3)).choose (N + 1 - r) : ℚ) * ((N + 1 - r).factorial : ℚ) *
      ((N + 3 + r + 2).factorial : ℚ) = ((2 * (N + 3)).factorial : ℚ) := by exact_mod_cast hc
  have hs : ((N + 1 - r : ℕ) : ℚ) = (N : ℚ) + 1 - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hs, ← hc']
  have f1 : ((N + 1 - r).factorial : ℚ) ≠ 0 := by positivity
  have f2 : ((N + 3 + r + 2).factorial : ℚ) ≠ 0 := by positivity
  have f3 : ((2 * (N + 3)).choose (N + 1 - r) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  field_simp
  push_cast
  ring

theorem main_big (N : ℕ) :
    2 * ((N + 3).factorial : ℚ) * ((N + 3 - 1).factorial : ℚ) *
        ∑ r ∈ range (N + 3 - 2),
          ((r : ℚ) + 2) * ((r : ℚ) + 1) /
            (((N + 3 + r + 2).factorial : ℚ) * ((N + 3 - r - 2).factorial : ℚ)) =
      2 * ((4 : ℚ) ^ (N + 3 - 1) + 1 - ((2 * (N + 3) - 1).choose (N + 3 - 1) : ℚ) - ((N + 3 : ℕ) : ℚ)) /
        ((2 * (N + 3)).choose (N + 3) : ℚ) := by
  have e3 : N + 3 - 2 = N + 1 := by omega
  have e4 : N + 3 - 1 = N + 2 := by omega
  rw [e3, e4]
  rw [sum_congr rfl (fun r hr => term N r (mem_range.mp hr))]
  rw [← sum_div]
  -- reflect the sum
  set g : ℕ → ℚ := fun k => (((N + 3 : ℕ) : ℚ) - k) * (((N + 3 : ℕ) : ℚ) - k - 1) *
      ((2 * (N + 3)).choose k : ℚ) with hg
  have hrefl : ∑ r ∈ range (N + 1), g (N + 1 - r) = ∑ j ∈ range (N + 1), g (j + 1) := by
    rw [← sum_range_reflect (fun j => g (j + 1)) (N + 1)]
    apply sum_congr rfl
    intro r hr
    have : N + 1 - 1 - r + 1 = N + 1 - r := by have := mem_range.mp hr; omega
    simp only [this]
  have hsum : ∑ r ∈ range (N + 1), g (N + 1 - r) =
      ((N + 3 : ℕ) : ℚ) * ((4 : ℚ) ^ (N + 2) - ((2 * (N + 3) - 1).choose (N + 2) : ℚ)) -
        ((N + 3 : ℕ) : ℚ) * (((N + 3 : ℕ) : ℚ) - 1) := by
    rw [hrefl, ← full N, sum_range_succ' g (N + 1)]
    simp [hg]
  have hgsum : ∑ r ∈ range (N + 1), ((((N + 3 : ℕ) : ℚ) - ((N + 1 - r : ℕ) : ℚ)) *
      (((N + 3 : ℕ) : ℚ) - ((N + 1 - r : ℕ) : ℚ) - 1) *
        ((2 * (N + 3)).choose (N + 1 - r) : ℚ)) = ∑ r ∈ range (N + 1), g (N + 1 - r) := rfl
  rw [hgsum, hsum]
  have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * (N + 3)) (k := N + 3) (by omega)
  have e5 : 2 * (N + 3) - (N + 3) = N + 3 := by omega
  rw [e5] at hc
  have hc' : ((2 * (N + 3)).choose (N + 3) : ℚ) * ((N + 3).factorial : ℚ) *
      ((N + 3).factorial : ℚ) = ((2 * (N + 3)).factorial : ℚ) := by exact_mod_cast hc
  have hf : ((N + 3).factorial : ℚ) = ((N + 3 : ℕ) : ℚ) * ((N + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [← hc']
  have f1 : ((N + 2).factorial : ℚ) ≠ 0 := by positivity
  have f3 : ((2 * (N + 3)).choose (N + 3) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [hf]
  field_simp
  push_cast
  ring

end OMA.P266957

theorem OMA.solution : type_of% @OMA.S_mo_266957.main := by
  intro n hn
  rcases n with _ | _ | _ | N
  · omega
  · norm_num
  · norm_num
  · exact OMA.P266957.main_big N
