import OMAStatements.S_oeis_a339991
import Mathlib

/-!
Reduction oeis-a339991.R1 of A339991 (halve even numbers, p -> p^2 - 1 on primes,
m -> m - 1 on odd composites; every positive integer reaches 1).

Strong induction on n.  An even n goes to n / 2, which lies in [1, n).  An odd composite n
(n is at least 9) goes to the even number n - 1 and then to (n - 1) / 2 in [1, n).  The start
1 is the target and 2 is even.  So the only growth comes from odd primes, and what is left is
that every odd prime reaches 1, split by the prime modulo 4.
-/

namespace OMA.R_oeis_a339991_R1

open OMA.S_oeis_a339991

/-- Primes p = 1 (mod 4) reach 1. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ k : ℕ, f^[k] p = 1

/-- Primes p = 3 (mod 4) reach 1. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ k : ℕ, f^[k] p = 1

lemma f_even (m : ℕ) (h : m % 2 = 0) : f m = m / 2 := by
  unfold f; rw [if_pos (Nat.even_iff.mpr h)]

lemma f_comp (m : ℕ) (h : m % 2 = 1) (hc : ¬ m.Prime) : f m = m - 1 := by
  unfold f
  rw [if_neg (by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr h), if_neg hc]

lemma shift (n m j : ℕ) (hj : f^[j] n = m) (hm : ∃ k : ℕ, f^[k] m = 1) :
    ∃ k : ℕ, f^[k] n = 1 := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + j, by rw [Function.iterate_add_apply, hj]; exact hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339991.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    have hn2 : 2 ≤ n := by omega
    by_cases he : n % 2 = 0
    · exact shift n (n / 2) 1 (by rw [Function.iterate_one, f_even n he])
        (ih _ (by omega) (by omega))
    have ho : n % 2 = 1 := by omega
    by_cases hp : n.Prime
    · have : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases this with h | h
      · exact h1 n hp h
      · exact h2 n hp h
    · have e : f^[2] n = (n - 1) / 2 := by
        show f (f n) = _
        rw [f_comp n ho hp, f_even _ (by omega)]
      have h3 : n ≠ 3 := by rintro rfl; exact hp Nat.prime_three
      exact shift n _ 2 e (ih _ (by omega) (by omega))

end OMA.R_oeis_a339991_R1
