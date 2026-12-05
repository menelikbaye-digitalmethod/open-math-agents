import OMAStatements.S_oeis_a295318
import Mathlib

open OMA.S_oeis_a295318

/-!
# A295318: Barker's recurrence

The selected i are the even i ≤ m = floor((n−1)/2), i.e. 2, 4, ..., 2K with K = floor(m/2), so a(n) = n·K(K+1) − 2K(K+1)(2K+1)/3 (induction on m, in ℚ).
Since K grows by 1 when n grows by 4, the third difference with step 4,
a(n) − 3a(n−4) + 3a(n−8) − a(n−12), is the same constant for every n; the recurrence is the
difference of this identity at n and at n − 1, checked by substituting the closed form.
-/

namespace PA295318

theorem partialSum (n m : ℕ) (hm : m ≤ n) :
    ((∑ i ∈ Finset.Icc 1 m, i * (n - i) * ((i + 1) % 2) : ℕ) : ℚ) = (n : ℚ) * ((m / 2 : ℕ) : ℚ) * (((m / 2 : ℕ) : ℚ) + 1) - 2 * ((m / 2 : ℕ) : ℚ) * (((m / 2 : ℕ) : ℚ) + 1) * (2 * ((m / 2 : ℕ) : ℚ) + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show m + 1 ≤ n by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [show (m + 1 + 1) % 2 = 0 by omega, show (m + 1) / 2 = m / 2 by omega]
      generalize m / 2 = K
      push_cast
      ring
    · have e : (m : ℚ) + 1 = 2 * (((m / 2 : ℕ)) : ℚ) + 2 := by
        have : m + 1 = 2 * (m / 2) + 2 := by omega
        exact_mod_cast this
      rw [show (m + 1 + 1) % 2 = 1 by omega, show (m + 1) / 2 = m / 2 + 1 by omega]
      generalize m / 2 = K at e ⊢
      push_cast
      rw [e]
      ring

theorem closed (x : ℕ) : (a x : ℚ) = ((x : ℕ) : ℚ) * (((((x) - 1) / 2) / 2 : ℕ) : ℚ) * ((((((x) - 1) / 2) / 2 : ℕ) : ℚ) + 1) - 2 * (((((x) - 1) / 2) / 2 : ℕ) : ℚ) * ((((((x) - 1) / 2) / 2 : ℕ) : ℚ) + 1) * (2 * (((((x) - 1) / 2) / 2 : ℕ) : ℚ) + 1) / 3 := by
  unfold a
  exact partialSum x ((x - 1) / 2) (by omega)

end PA295318

theorem OMA.solution : type_of% @OMA.S_oeis_a295318.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  simp only [Nat.reduceSubDiff]
  have key : ((a (m + 13) : ℤ) : ℚ) = (((a (m + 12) : ℤ) + 3 * a (m + 9) -
      3 * a (m + 8) - 3 * a (m + 5) + 3 * a (m + 4) + a (m + 1) -
      a m : ℤ) : ℚ) := by
    push_cast
    rw [PA295318.closed, PA295318.closed, PA295318.closed, PA295318.closed, PA295318.closed, PA295318.closed, PA295318.closed,
      PA295318.closed]
    rw [show (((m + 13) - 1) / 2) / 2 = (((m + 1) - 1) / 2) / 2 + 3 by omega,
      show (((m + 9) - 1) / 2) / 2 = (((m + 1) - 1) / 2) / 2 + 2 by omega,
      show (((m + 5) - 1) / 2) / 2 = (((m + 1) - 1) / 2) / 2 + 1 by omega,
      show (((m + 12) - 1) / 2) / 2 = (((m) - 1) / 2) / 2 + 3 by omega,
      show (((m + 8) - 1) / 2) / 2 = (((m) - 1) / 2) / 2 + 2 by omega,
      show (((m + 4) - 1) / 2) / 2 = (((m) - 1) / 2) / 2 + 1 by omega]
    generalize (((m + 1) - 1) / 2) / 2 = A
    generalize (((m) - 1) / 2) / 2 = B
    push_cast
    ring
  exact_mod_cast key
