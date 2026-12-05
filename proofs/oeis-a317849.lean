import OMAStatements.S_oeis_a317849

/-!
Convolving the even Fibonacci numbers with the weights 1, j and binomial(j,2)+1
gives three sums whose first differences are linked. A simultaneous induction
evaluates all three. After removing the odd Fibonacci recurrence, the remaining
term is quadratic, so three further differences give the generating function's
order-five recurrence.
-/

namespace OMAA317849Helpers

open PowerSeries OMA.S_oeis_a317849

/-- Convolution of a weight with the even-indexed Fibonacci numbers. -/
private def weighted (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, w (n-k) * Nat.fib (2*k+2)

private theorem weighted_step (w d : ℕ → ℕ) (hw : ∀ j, w (j+1) = w j + d j) (n : ℕ) :
    weighted w (n+1) = weighted w n + weighted d n + w 1 * Nat.fib (2*n+2) := by
  unfold weighted
  rw [Finset.sum_range_succ, ← Finset.sum_add_distrib, show n+1-n=1 by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  rw [show n+1-k=(n-k)+1 by omega, hw, add_mul]

private theorem weighted_sums (n : ℕ) :
    weighted (fun _ => 1) n + 1 = Nat.fib (2*n+1) ∧
    weighted id n + n + 1 = Nat.fib (2*n+2) ∧
    2 * weighted (fun j => j.choose 2 + 1) n + n*(n+1) + 4 = 4 * Nat.fib (2*n+1) := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    obtain ⟨hF,hW,hB⟩ := ih
    have stepF := weighted_step (fun _ => 1) (fun _ => 0) (fun _ => rfl) n
    have stepW := weighted_step id (fun _ => 1) (fun _ => rfl) n
    have stepB := weighted_step (fun j => j.choose 2 + 1) id
      (fun j => by simp [Nat.choose_succ_succ]; omega) n
    have zeroWeight : weighted (fun _ => 0) n = 0 := by simp [weighted]
    simp only [zeroWeight, Nat.add_zero, id_eq, one_mul, show (1:ℕ).choose 2=0 by rfl,
      Nat.zero_add] at stepF stepW stepB
    have next : Nat.fib (2*(n+1)+1) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := by
      rw [show 2*(n+1)+1=(2*n+1)+2 by omega, Nat.fib_add_two]
    have afterNext : Nat.fib (2*(n+1)+2) = Nat.fib (2*n+2) + Nat.fib (2*(n+1)+1) := by
      rw [show 2*(n+1)+2=(2*n+2)+2 by omega, Nat.fib_add_two]
      congr 2
    exact ⟨by omega, by omega, by nlinarith⟩

theorem closedA (n : ℕ) : 2 * (a n : ℤ) = 4 * Nat.fib (2*n+1) - n*(n+1) - 4 := by
  have eqn : a n = weighted (fun j => j.choose 2+1) n := by
    rw [a, weighted, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k _
    rw [show n+1-(1+k)=n-k by omega, show 2*(1+k)=2*k+2 by omega]
  have h := (weighted_sums n).2.2
  rw [← eqn] at h
  zify at h
  linarith

private theorem fib_step (k : ℕ) :
    (Nat.fib (k + 4) : ℤ) = 3 * Nat.fib (k + 2) - Nat.fib k := by
  have step (i : ℕ) : (Nat.fib (i + 2) : ℤ) = Nat.fib i + Nat.fib (i + 1) := by
    exact_mod_cast Nat.fib_add_two (n := i)
  linear_combination step (k + 2) + step (k + 1) - step k

theorem A001519_eq : ∀ n : ℕ, A001519 (n + 1) = (Nat.fib (2 * n + 1) : ℤ)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    change 3 * A001519 ((n + 1) + 1) - A001519 (n + 1) = _
    rw [A001519_eq (n + 1), A001519_eq n]
    exact (fib_step (2 * n + 1)).symm

private theorem rec5 (m : ℕ) :
    (a (m + 5) : ℤ) = 6 * a (m + 4) - 13 * a (m + 3) + 13 * a (m + 2) - 6 * a (m + 1) + a m := by
  have second (k : ℕ) : 2 * (a (k + 2) : ℤ) - 6 * a (k + 1) + 2 * a k =
      (k : ℤ) ^ 2 + 3 * k + 4 := by
    linear_combination (norm := (push_cast; ring_nf))
      closedA (k + 2) - 3 * closedA (k + 1) + closedA k + 4 * fib_step (2 * k + 1)
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination (norm := (push_cast; ring_nf))
    second (m + 3) - 3 * second (m + 2) + 3 * second (m + 1) - second m

theorem cX (f : ℕ → ℤ) (c : ℤ) (n k : ℕ) :
    coeff n (PowerSeries.mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

end OMAA317849Helpers

open PowerSeries OMA.S_oeis_a317849 OMAA317849Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a317849.main := by
  refine ⟨fun n _ => ?_, ?_⟩
  · have h1 := closedA n
    have h2 := A001519_eq n
    have h3 : (n : ℤ) * (n+1) / 2 * 2 = n*(n+1) :=
      Int.ediv_mul_cancel (Int.two_dvd_mul_add_one _)
    have h4 : A152948 (n + 2) = (n : ℤ) * (n + 1) / 2 + 2 := by
      rw [A152948, show ((n + 2 : ℕ) : ℤ) ^ 2 - 3 * ((n + 2 : ℕ) : ℤ) + 6 =
        (n : ℤ) * (n + 1) + 2 * 2 by push_cast; ring, Int.add_mul_ediv_right _ _ two_ne_zero]
    rw [h4, h2]
    constructor <;> linarith
  · have hD : ((X ^ 2 - 3 * X + 1) * (X - 1) ^ 3 : PowerSeries ℤ) = -(C 1 * X ^ 0)
        + C 6 * X ^ 1 - C 13 * X ^ 2 + C 13 * X ^ 3 - C 6 * X ^ 4 + C 1 * X ^ 5 := by
      simp only [map_one, map_ofNat]
      ring
    have hN : (-X * (1 - X + X ^ 2) : PowerSeries ℤ) =
        -(C 1 * X ^ 1) + C 1 * X ^ 2 - C 1 * X ^ 3 := by
      simp only [map_one]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, mul_sub, mul_neg, map_add, map_sub, map_neg, cX, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [a, Finset.sum_Icc_succ_top, Nat.fib_add_two, Nat.choose_two_right]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hq := rec5 m
      simp only [↓reduceIte,
        show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega,
        Nat.reduceLeDiff, Nat.reduceSubDiff]
      linarith
