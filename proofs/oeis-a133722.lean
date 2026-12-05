import OMAStatements.S_oeis_a133722

/-!
Proof of Barker's recurrence and generating function for A133722.

For c = 0, 1, 2 the coefficient A133713(l, c) is read off the product: A133713(l, 0) = 1,
A133713(l, 1) = binomial(l, 2) and A133713(l, 2) = binomial(binomial(l, 2) + 1, 2) + binomial(l, 3).
Hence a(3q+3) = 1, a(3q+2) = binomial(q+1, 2) and a(3q+1) = binomial(binomial(q+1, 2) + 1, 2) +
binomial(q+1, 3): on each residue class mod 3 the sequence is a polynomial in q of degree at most 4,
so its fifth difference vanishes, which is the recurrence. The generating function follows by comparing
coefficients, the first 16 of them by computation.
-/

namespace OMA.A133722Aux

open Polynomial OMA.S_oeis_a133722

theorem c0 (l : ℕ) : A133713 l 0 = 1 := by
  unfold A133713
  simp

theorem c1 (l : ℕ) : A133713 l 1 = l.choose 2 := by
  unfold A133713
  rw [show Finset.Icc 1 (1 + 1) = {1, 2} by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega]
  simp [Finset.prod_insert, Finset.sum_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    coeff_X_pow, coeff_one, coeff_X]

theorem c2 (l : ℕ) : A133713 l 2 = (l.choose 2 + 1).choose 2 + l.choose 3 := by
  unfold A133713
  rw [show Finset.Icc 1 (2 + 1) = {1, 2, 3} by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega]
  simp [Finset.prod_insert, Finset.sum_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    coeff_X_pow, coeff_one, coeff_X, show ∀ x : ℕ, x + 2 - 1 = x + 1 from fun x => by omega]
  omega

theorem a3 (q : ℕ) : a (3 * q + 3) = 1 := by
  unfold a T
  rw [show (3 * q + 3 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + 3) = 0 by omega]
  exact c0 _

theorem a2 (q : ℕ) : a (3 * q + 2) = (q + 1).choose 2 := by
  unfold a T
  rw [show (3 * q + 2 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + 2) = 1 by omega]
  exact c1 _

theorem a1 (q : ℕ) : a (3 * q + 1) = ((q + 1).choose 2 + 1).choose 2 + (q + 1).choose 3 := by
  unfold a T
  rw [show (3 * q + 1 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + 1) = 2 by omega]
  exact c2 _

theorem ch3 (q : ℕ) : (((q + 1).choose 3 : ℕ) : ℚ) = ((q : ℚ) + 1) * q * (q - 1) / 6 := by
  induction q with
  | zero => simp [show Nat.choose 1 3 = 0 by decide]
  | succ q ih =>
    rw [show (q + 1 + 1).choose 3 = (q + 1).choose 2 + (q + 1).choose 3 from Nat.choose_succ_succ' (q + 1) 2]
    push_cast
    rw [ih, Nat.cast_choose_two]
    push_cast
    ring

theorem a1Q (q : ℕ) : (a (3 * q + 1) : ℚ) =
    (((q : ℚ) + 1) * q / 2 + 1) * (((q : ℚ) + 1) * q / 2) / 2 + ((q : ℚ) + 1) * q * (q - 1) / 6 := by
  rw [a1]
  push_cast
  rw [Nat.cast_choose_two, ch3]
  push_cast
  rw [Nat.cast_choose_two]
  push_cast
  ring

theorem a2Q (q : ℕ) : (a (3 * q + 2) : ℚ) = ((q : ℚ) + 1) * q / 2 := by
  rw [a2, Nat.cast_choose_two]
  push_cast
  ring

theorem a3Q (q : ℕ) : (a (3 * q + 3) : ℚ) = 1 := by
  rw [a3]
  simp

theorem rec1 (p : ℕ) : (a (3 * (p + 5) + 1) : ℚ) = 5 * a (3 * (p + 4) + 1) - 10 * a (3 * (p + 3) + 1) +
    10 * a (3 * (p + 2) + 1) - 5 * a (3 * (p + 1) + 1) + a (3 * p + 1) := by
  simp only [a1Q]
  push_cast
  ring

theorem rec2 (p : ℕ) : (a (3 * (p + 5) + 2) : ℚ) = 5 * a (3 * (p + 4) + 2) - 10 * a (3 * (p + 3) + 2) +
    10 * a (3 * (p + 2) + 2) - 5 * a (3 * (p + 1) + 2) + a (3 * p + 2) := by
  simp only [a2Q]
  push_cast
  ring

theorem rec3 (p : ℕ) : (a (3 * (p + 5) + 3) : ℚ) = 5 * a (3 * (p + 4) + 3) - 10 * a (3 * (p + 3) + 3) +
    10 * a (3 * (p + 2) + 3) - 5 * a (3 * (p + 1) + 3) + a (3 * p + 3) := by
  simp only [a3Q]
  norm_num

theorem hrec (n : ℕ) (hn : 16 ≤ n) :
    (a n : ℤ) = 5 * a (n - 3) - 10 * a (n - 6) + 10 * a (n - 9) - 5 * a (n - 12) + a (n - 15) := by
  obtain ⟨p, h | h | h⟩ : ∃ p, n = 3 * (p + 5) + 1 ∨ n = 3 * (p + 5) + 2 ∨ n = 3 * (p + 5) + 3 :=
    ⟨(n - 16) / 3, by omega⟩
  · subst h
    rw [show 3 * (p + 5) + 1 - 3 = 3 * (p + 4) + 1 by omega, show 3 * (p + 5) + 1 - 6 = 3 * (p + 3) + 1 by omega,
      show 3 * (p + 5) + 1 - 9 = 3 * (p + 2) + 1 by omega, show 3 * (p + 5) + 1 - 12 = 3 * (p + 1) + 1 by omega,
      show 3 * (p + 5) + 1 - 15 = 3 * p + 1 by omega]
    have h1 := rec1 p
    qify
    linarith
  · subst h
    rw [show 3 * (p + 5) + 2 - 3 = 3 * (p + 4) + 2 by omega, show 3 * (p + 5) + 2 - 6 = 3 * (p + 3) + 2 by omega,
      show 3 * (p + 5) + 2 - 9 = 3 * (p + 2) + 2 by omega, show 3 * (p + 5) + 2 - 12 = 3 * (p + 1) + 2 by omega,
      show 3 * (p + 5) + 2 - 15 = 3 * p + 2 by omega]
    have h1 := rec2 p
    qify
    linarith
  · subst h
    rw [show 3 * (p + 5) + 3 - 3 = 3 * (p + 4) + 3 by omega, show 3 * (p + 5) + 3 - 6 = 3 * (p + 3) + 3 by omega,
      show 3 * (p + 5) + 3 - 9 = 3 * (p + 2) + 3 by omega, show 3 * (p + 5) + 3 - 12 = 3 * (p + 1) + 3 by omega,
      show 3 * (p + 5) + 3 - 15 = 3 * p + 3 by omega]
    have h1 := rec3 p
    qify
    linarith

/-- The values of the sequence, by the closed forms (and 0 at index 0). -/
def b (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n % 3 = 0 then 1 else if n % 3 = 2 then (((n / 3 + 1).choose 2 : ℕ) : ℤ)
  else (((((n / 3 + 1).choose 2 + 1).choose 2 + (n / 3 + 1).choose 3 : ℕ)) : ℤ)

theorem hab (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = b n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r + 1 :=
    ⟨(n - 1) / 3, (n - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [show 3 * q + 0 + 1 = 3 * q + 1 by ring, a1]
    unfold b
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (3 * q + 1) / 3 = q by omega]
  · rw [show 3 * q + 1 + 1 = 3 * q + 2 by ring, a2]
    unfold b
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (3 * q + 2) / 3 = q by omega]
  · rw [show 3 * q + 2 + 1 = 3 * q + 3 by ring, a3]
    unfold b
    rw [if_neg (by omega), if_pos (by omega)]
    simp

theorem hrb (k : ℕ) :
    b (k + 16) = 5 * b (k + 13) - 10 * b (k + 10) + 10 * b (k + 7) - 5 * b (k + 4) + b (k + 1) := by
  have h := hrec (k + 16) (by omega)
  rw [show k + 16 - 3 = k + 13 by omega, show k + 16 - 6 = k + 10 by omega, show k + 16 - 9 = k + 7 by omega,
    show k + 16 - 12 = k + 4 by omega, show k + 16 - 15 = k + 1 by omega] at h
  rw [hab (k + 16) (by omega), hab (k + 13) (by omega), hab (k + 10) (by omega), hab (k + 7) (by omega),
    hab (k + 4) (by omega), hab (k + 1) (by omega)] at h
  exact h

end OMA.A133722Aux

open PowerSeries OMA.S_oeis_a133722 OMA.A133722Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a133722.main := by
  refine ⟨hrec, ?_⟩
  have hfun : (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) = b := by
    funext n
    by_cases h : n = 0
    · subst h
      simp [b]
    · rw [if_neg h, hab n (by omega)]
  rw [hfun]
  ext m
  rw [show ((1 - X) ^ 5 * (1 + X + X ^ 2) ^ 5 : ℤ⟦X⟧) =
      1 - X ^ 3 - X ^ 3 - X ^ 3 - X ^ 3 - X ^ 3 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 +
        X ^ 6 + X ^ 6 + X ^ 6 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 -
        X ^ 9 + X ^ 12 + X ^ 12 + X ^ 12 + X ^ 12 + X ^ 12 - X ^ 15 by ring,
    show (X ^ 3 * (1 + X + X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 6 * X ^ 6 + X ^ 8 - 4 * X ^ 9 +
        X ^ 12) : ℤ⟦X⟧) =
      X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 - X ^ 6 - X ^ 6 - X ^ 6 + X ^ 7 + X ^ 7 - X ^ 8 - X ^ 8 + X ^ 9 +
        X ^ 9 + X ^ 9 + X ^ 9 + X ^ 9 + X ^ 9 + X ^ 11 - X ^ 12 - X ^ 12 - X ^ 12 - X ^ 12 + X ^ 15 by ring]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : m < 16
  · interval_cases m <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 16 := ⟨m - 16, by omega⟩
    have := hrb k
    simp
    linarith
