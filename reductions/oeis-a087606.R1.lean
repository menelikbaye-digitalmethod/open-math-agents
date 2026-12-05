import OMAStatements.S_oeis_a087606
import Mathlib

/-!
Reduction oeis-a087606.R1 of A087606 (n copies of k followed by the digit 9).

Proved here: the first conjunct. If 3 ∣ n then the number has digit sum 9 + n·(digit sum of k),
which is divisible by 3, so the number (at least 9) is divisible by 3 and is not prime.

Left open (H1 for n ≡ 1, H2 for n ≡ 2 mod 3): the second conjunct, that for every n ≥ 1 not divisible by 3 some k ≥ 1 makes
the number prime.
-/

namespace OMA.R_oeis_a087606_R1

open OMA.S_oeis_a087606

/-- For every n ≡ 1 (mod 3), some k ≥ 1 gives a prime. -/
def H1 : Prop := ∀ n : ℕ, n % 3 = 1 → ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a087606.rep k n).Prime

/-- For every n ≡ 2 (mod 3), some k ≥ 1 gives a prime. -/
def H2 : Prop := ∀ n : ℕ, n % 3 = 2 → ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a087606.rep k n).Prime

lemma rep_dvd (k n : ℕ) (h3 : 3 ∣ n) : 3 ∣ rep k n := by
  have hm := Nat.ofDigits_modEq 10 3 (9 :: (List.replicate n (Nat.digits 10 k)).flatten)
  have e : Nat.ofDigits (10 % 3) (9 :: (List.replicate n (Nat.digits 10 k)).flatten) =
      9 + n * (Nat.digits 10 k).sum := by
    rw [show 10 % 3 = 1 by norm_num, Nat.ofDigits_one, List.sum_cons, List.sum_flatten,
      List.map_replicate, List.sum_replicate_nat]
  rw [e] at hm
  obtain ⟨j, rfl⟩ := h3
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.ModEq at hm
  unfold rep
  rw [hm, show 3 * j * (Nat.digits 10 k).sum = 3 * (j * (Nat.digits 10 k).sum) by ring]
  omega

lemma rep_ge (k n : ℕ) : 9 ≤ rep k n := by
  unfold rep
  rw [Nat.ofDigits_cons]
  omega

lemma part1 : ∀ n : ℕ, 1 ≤ n → 3 ∣ n → ∀ k : ℕ, 1 ≤ k → ¬ (rep k n).Prime := by
  intro n _ h3 k _ hp
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (rep_dvd k n h3))
  have := rep_ge k n
  omega


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087606.main := by
  intro h1 h2
  refine ⟨part1, fun n _ h3 => ?_⟩
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a087606_R1
