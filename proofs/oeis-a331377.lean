import OMAStatements.S_oeis_a331377

namespace OMA.S_oeis_a331377

private theorem direction_odd (run : ℕ) :
    ((direction run).1 + (direction run).2) % 2 = 1 := by
  unfold direction
  split <;> decide

-- A unit step flips the parity of the coordinate sum.
private theorem walk_parity (steps : ℕ) :
    ((walk steps).1 + (walk steps).2 - (steps : ℤ)) % 2 = 0 := by
  induction steps with
  | zero => decide
  | succ steps ih =>
      have hstep := direction_odd (runState steps).1
      change ((walk steps + direction (runState steps).1).1 +
        (walk steps + direction (runState steps).1).2 - ((steps + 1 : ℕ) : ℤ)) % 2 = 0
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]
      omega

private theorem odd_spiral_even_sum {label : ℕ} (hodd : label % 2 = 1) :
    ((spiral label).1 + (spiral label).2) % 2 = 0 := by
  have h := walk_parity (label - 1)
  change ((spiral label).1 + (spiral label).2 - ((label - 1 : ℕ) : ℤ)) % 2 = 0 at h
  omega

private theorem later_prime_odd {n : ℕ} (hn : 1 < n) : prime n % 2 = 1 := by
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hlt : Nat.nth Nat.Prime 0 < prime n :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  exact hp.eq_two_or_odd.resolve_left (ne_of_gt hlt)

-- If each vector has an even coordinate sum, its second coordinate is twice an
-- integer minus its first coordinate. Substitution makes the determinant even.
private theorem area_integer_of_even_sums (v w : ℤ × ℤ)
    (hv : (v.1 + v.2) % 2 = 0) (hw : (w.1 + w.2) % 2 = 0) :
    ∃ z : ℤ, triangleArea v w = (z : ℚ) := by
  let r := (v.1 + v.2) / 2
  let s := (w.1 + w.2) / 2
  have hy : v.2 = 2 * r - v.1 := by dsimp [r]; omega
  have hz : w.2 = 2 * s - w.1 := by dsimp [s]; omega
  have det : v.1 * w.2 - v.2 * w.1 = 2 * (v.1 * s - r * w.1) := by
    rw [hy, hz]
    ring
  refine ⟨|v.1 * s - r * w.1|, ?_⟩
  unfold triangleArea
  rw [det, abs_mul]
  push_cast
  norm_num

private theorem first_area : a 1 = 1 := by
  have hp₁ : prime 1 = 2 := Nat.nth_prime_zero_eq_two
  have hp₂ : prime 2 = 3 := Nat.nth_prime_one_eq_three
  have hp₃ : prime 3 = 5 := Nat.nth_prime_two_eq_five
  change triangleArea (spiral (prime 1) - spiral (prime 2))
    (spiral (prime 3) - spiral (prime 2)) = 1
  rw [hp₁, hp₂, hp₃]
  have h₂ : spiral 2 = (1, 0) := rfl
  have h₃ : spiral 3 = (1, 1) := rfl
  have h₅ : spiral 5 = (-1, 1) := rfl
  rw [h₂, h₃, h₅]
  norm_num [triangleArea, Prod.fst_sub, Prod.snd_sub]

end OMA.S_oeis_a331377

open OMA.S_oeis_a331377 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331377.main := by
  intro _ n hn
  by_cases hfirst : n = 1
  · subst n
    exact ⟨1, by simpa only [Int.cast_one] using first_area⟩
  have h₁ := odd_spiral_even_sum (later_prime_odd (n := n) (by omega))
  have h₂ := odd_spiral_even_sum (later_prime_odd (n := n + 1) (by omega))
  have h₃ := odd_spiral_even_sum (later_prime_odd (n := n + 2) (by omega))
  unfold a
  apply area_integer_of_even_sums
  · simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  · simp only [Prod.fst_sub, Prod.snd_sub]
    omega
