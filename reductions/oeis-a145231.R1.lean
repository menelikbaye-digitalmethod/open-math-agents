import OMAStatements.S_oeis_a145231

/-!
The two Fibonacci doublings from index `4^n` to `4^(n+1)` introduce coprime
Lucas factors. At powers of two those factors form the recurrence `3, 7, 47, …`,
where each next term is the square of the previous term minus two.
-/

namespace OMA.R_oeis_a145231_R1

private theorem factor_sub_le (m : ℕ) : Nat.fib m ≤ 2 * Nat.fib (m + 1) := by
  have h : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  omega

private theorem cassini (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib m : ℤ) * Nat.fib (m + 1) - (Nat.fib m : ℤ) ^ 2 = (-1) ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (Nat.fib (m + 1 + 1) : ℤ) = Nat.fib m + Nat.fib (m + 1) :=
      by exact_mod_cast (Nat.fib_add_two (n := m))
    rw [h, pow_succ]
    linear_combination -ih

private theorem factor_double (m : ℕ) (hm : Even m) :
    2 * Nat.fib (2 * m + 1) - Nat.fib (2 * m) = (2 * Nat.fib (m + 1) - Nat.fib m) ^ 2 - 2 := by
  have hs := factor_sub_le m
  have ht := factor_sub_le (2 * m)
  let a : ℕ := 2 * Nat.fib (m + 1) - Nat.fib m
  let b : ℕ := 2 * Nat.fib (2 * m + 1) - Nat.fib (2 * m)
  change b = a ^ 2 - 2
  have h : (b : ℤ) = (a : ℤ) ^ 2 - 2 := by
    dsimp only [a, b]
    rw [Nat.cast_sub hs, Nat.cast_sub ht, Nat.fib_two_mul_add_one, Nat.fib_two_mul]
    push_cast [Nat.cast_sub hs]
    have hc := cassini m
    rw [hm.neg_one_pow] at hc
    linear_combination -2 * hc
  have hbound : 2 ≤ a ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ (b : ℤ) := by positivity
    rw [h] at hnonneg
    exact_mod_cast sub_nonneg.mp hnonneg
  exact Int.ofNat_inj.mp (by simpa [Nat.cast_sub hbound] using h)

private theorem factor_pow (r : ℕ) :
    2 * Nat.fib (2 ^ (r + 1) + 1) - Nat.fib (2 ^ (r + 1)) = ((fun x : ℕ => x ^ 2 - 2)^[r]) 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have he : Even ((2 : ℕ) ^ (r + 1)) := even_iff_two_dvd.mpr ⟨2 ^ r, by rw [pow_succ']⟩
    rw [pow_succ', factor_double _ he, ih, Function.iterate_succ_apply']

private theorem fib_pow_odd (r : ℕ) : Odd (Nat.fib (2 ^ r)) := by
  induction r with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    rw [pow_succ', Nat.fib_two_mul]
    refine ih.mul ?_
    rw [Nat.odd_iff] at ih ⊢
    have h := factor_sub_le (2 ^ r)
    omega

/-- Each doubling introduces a factor coprime to the Fibonacci number already present. -/
private theorem coprime_factor (r : ℕ) :
    (Nat.fib (2 ^ r)).Coprime (2 * Nat.fib (2 ^ r + 1) - Nat.fib (2 ^ r)) := by
  rw [Nat.coprime_sub_self_right (factor_sub_le (2 ^ r))]
  exact (fib_pow_odd r).coprime_two_right.mul_right (Nat.fib_coprime_fib_succ (2 ^ r))

/-- Squarefreeness of the first new factor at each quadrupling after index 1. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Squarefree (((fun x : ℕ => x ^ 2 - 2)^[2 * n - 1]) 3)

/-- Squarefreeness of the second new factor at each quadrupling after index 1. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Squarefree (((fun x : ℕ => x ^ 2 - 2)^[2 * n]) 3)

theorem factors_squarefree (h1 : H1) (h2 : H2) (r : ℕ) :
    Squarefree (((fun x : ℕ => x ^ 2 - 2)^[r]) 3) := by
  rcases Nat.even_or_odd' r with ⟨n, rfl | rfl⟩
  · by_cases hn : 1 ≤ n
    · exact h2 n hn
    · have : n = 0 := by omega
      subst n
      change Squarefree (3 : ℕ)
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hd
      have h := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hd
      nlinarith [hp.two_le]
  · have hn : 1 ≤ n + 1 := by omega
    simpa only [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] using h1 (n + 1) hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145231.main := by
  intro h1 h2 n
  have hf (r : ℕ) : Squarefree (Nat.fib (2 ^ r)) := by
    induction r with
    | zero => exact squarefree_one
    | succ r ih =>
      rw [pow_succ', Nat.fib_two_mul]
      refine (Nat.squarefree_mul (coprime_factor r)).2 ⟨ih, ?_⟩
      cases r with
      | zero => exact squarefree_one
      | succ r => rw [factor_pow]; exact factors_squarefree h1 h2 r
  unfold OMA.S_oeis_a145231.a
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact hf (2 * n)

/-- All factors in the reduced hypotheses occur in an original term. -/
theorem factors_of_squarefree (h : ∀ n, Squarefree (OMA.S_oeis_a145231.a n)) : H1 ∧ H2 := by
  have hfactor (r : ℕ) : Squarefree (((fun x : ℕ => x ^ 2 - 2)^[r]) 3) := by
    have hd : ((fun x : ℕ => x ^ 2 - 2)^[r]) 3 ∣ Nat.fib (2 ^ (r + 2)) := by
      rw [pow_succ', Nat.fib_two_mul, factor_pow]
      exact dvd_mul_left _ _
    have hi : (2 : ℕ) ^ (r + 2) ∣ 4 ^ (r + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm 2 (r + 2), pow_mul, pow_two]
      exact dvd_mul_right _ _
    exact Squarefree.squarefree_of_dvd (hd.trans (Nat.fib_dvd _ _ hi)) (h (r + 2))
  exact ⟨fun n _ => hfactor (2 * n - 1), fun n _ => hfactor (2 * n)⟩

end OMA.R_oeis_a145231_R1
