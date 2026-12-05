import OMAReductions.R_oeis_a088249_R1
import Mathlib

-- Step oeis-a088249.R1.H1. Credit: OEIS A088249; proof by claude-code (agent S2c).

/-!
Let `q = prime(n)` with `n ≥ 2`, `n ≠ 3`, so `q ∉ {2, 5}`. A palindromic prime `p` whose reversed digits start with
the reversed digits of `q` has last digit `p % 10` equal to the leading digit `d` of `q`. For `d ∈ {2, 4, 5, 6, 8}`
this makes `p` even or a multiple of 5, so `p ∈ {2, 5}` has one digit; then `q < 10`, so `q = d` is a prime in
`{2, 4, 5, 6, 8}`, i.e. `2` or `5`, a contradiction.
-/

namespace OMA.A088249Step

open OMA.S_oeis_a088249

/-- The last digit of a palindrome starting with `q` is the leading digit of `q`. -/
theorem last_digit {q p : ℕ} (hq : q ≠ 0) (hp : p ≠ 0)
    (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p)
    (hpre : (Nat.digits 10 q).reverse <+: (Nat.digits 10 p).reverse) : p % 10 = msd10 q := by
  obtain ⟨t, ht⟩ := hpre
  rw [hpal] at ht
  have hq' : Nat.digits 10 q ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hq
  have h1 : (Nat.digits 10 p).head? = some (p % 10) := by
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hp)]
    rfl
  have h2 : ((Nat.digits 10 q).reverse ++ t).head? = (Nat.digits 10 q).reverse.head? :=
    List.head?_append_of_ne_nil _ (by simpa using hq')
  rw [ht, h1, List.head?_reverse] at h2
  unfold msd10
  rw [List.getLastD_eq_getLast?, ← h2]
  rfl

theorem solution : ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 3 →
    msd10 (nthPrime n) ∈ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ¬ ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p := by
  intro n hn1 hn1' hn3 hd ⟨p, hp, hpal, hpre⟩
  set q := nthPrime n with hqdef
  have hqp : q.Prime := Nat.prime_nth_prime (n - 1)
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hq2 : q ≠ 2 := by
    intro h
    rw [hqdef, nthPrime, ← Nat.nth_prime_zero_eq_two] at h
    have := hinj h
    omega
  have hq5 : q ≠ 5 := by
    intro h
    rw [hqdef, nthPrime, ← Nat.nth_prime_two_eq_five] at h
    have := hinj h
    omega
  have hlast := last_digit hqp.ne_zero hp.ne_zero hpal hpre
  have hp25 : p = 2 ∨ p = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have h25 : 2 ∣ p ∨ 5 ∣ p := by omega
    rcases h25 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  have hlen : (Nat.digits 10 q).length ≤ 1 := by
    have := hpre.length_le
    rw [List.length_reverse, List.length_reverse] at this
    rcases hp25 with rfl | rfl <;> simpa using this
  have hq10 : q < 10 := by
    have := Nat.lt_base_pow_length_digits (b := 10) (m := q) (by norm_num)
    calc q < 10 ^ (Nat.digits 10 q).length := this
      _ ≤ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlen
      _ = 10 := by norm_num
  have hmsd : msd10 q = q := by
    unfold msd10
    rw [Nat.digits_of_lt 10 q hqp.ne_zero hq10]
    rfl
  rw [hmsd] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with h | h | h | h | h
  · exact hq2 h
  · rw [h] at hqp; norm_num at hqp
  · exact hq5 h
  · rw [h] at hqp; norm_num at hqp
  · rw [h] at hqp; norm_num at hqp

end OMA.A088249Step

theorem OMA.solution : OMA.R_oeis_a088249_R1.H1 := OMA.A088249Step.solution

