import OMAStatements.S_oeis_a113576
import Mathlib

/-!
# Reduction oeis-a113576.R2: finite table up to `n = 10`, open tail

A113576 conjectures that for every `n ≥ 1` there is a `(2n-1)`-digit palindromic prime
`p` with `2n-1 ∣ p - 1`. Split at `n = 10`:

* `H1` (`1 ≤ n ≤ 10`) is proved here by an explicit table of witnesses. Each witness
  is certified prime by a Lucas certificate: the complete factorization of `p - 1` is
  listed and a generator of `(ZMod p)ˣ` is checked by modular exponentiation.
* `H2` (`10 < n`) is the remaining open tail: a palindromic prime of every larger odd
  decimal length congruent to `1` modulo that length.

The finite part is fully checked by the Lean kernel (`decide` on the digit, palindrome
and congruence conditions, and `prime_of_cert` for primality).
-/

namespace OMA.R_oeis_a113576_R2

open OMA.S_oeis_a113576 (IsOddPalindromicPrime)


/-- Modular exponentiation by binary recursion on the exponent. -/
private def powMod (a m : ℕ) (n : ℕ) : ℕ :=
  Nat.binaryRec' (1 % m) (fun b _ _ r => if b then r*r % m * a % m else r*r % m) n

private theorem powMod_spec (a m : ℕ) (n : ℕ) : powMod a m n = a ^ n % m := by
  induction n using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    rw [powMod, Nat.binaryRec'_eq b n hb]
    change (if b then powMod a m n * powMod a m n % m * a % m
            else powMod a m n * powMod a m n % m) = a ^ Nat.bit b n % m
    rw [ih]
    cases b
    · show (a ^ n % m) * (a ^ n % m) % m = a ^ (2 * n) % m
      calc (a ^ n % m) * (a ^ n % m) % m = ((a ^ n % m)) ^ 2 % m := by rw [Nat.pow_two]
        _ = (a ^ n) ^ 2 % m := by rw [Nat.pow_mod (a^n) 2 m]
        _ = a ^ (n * 2) % m := by rw [← pow_mul]
        _ = a ^ (2 * n) % m := by rw [mul_comm n 2]
    · show (a ^ n % m) * (a ^ n % m) % m * a % m = a ^ (2 * n + 1) % m
      have h1 : (a ^ n % m) * (a ^ n % m) % m = (a ^ n) ^ 2 % m := by
        calc (a ^ n % m) * (a ^ n % m) % m = ((a ^ n % m)) ^ 2 % m := by rw [Nat.pow_two]
          _ = (a ^ n) ^ 2 % m := by rw [Nat.pow_mod (a^n) 2 m]
      calc (a ^ n % m) * (a ^ n % m) % m * a % m = (a ^ n) ^ 2 % m * a % m := by rw [h1]
        _ = (a ^ n) ^ 2 * a % m := by rw [Nat.mod_mul_mod]
        _ = a ^ (n * 2) * a % m := by rw [← pow_mul]
        _ = a ^ (n * 2 + 1) % m := by rw [← Nat.pow_succ]
        _ = a ^ (2 * n + 1) % m := by rw [show n * 2 + 1 = 2 * n + 1 by omega]

private lemma prime_mem_of_dvd_prod {l : List ℕ} (hl : ∀ x ∈ l, x.Prime) {q : ℕ} (hq : q.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact absurd (by simpa using h) (Nat.Prime.not_dvd_one hq)
  | cons a t ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h' | h'
    · have hp := hl a (by simp)
      have : q = a := (Nat.prime_dvd_prime_iff_eq hq hp).mp h'
      subst this; simp
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hl x (by simp [hx])) h')

/-- Lucas primality certificate with the factorization of `p - 1` supplied explicitly. -/
private lemma prime_of_cert (p a : ℕ) (hp : 2 ≤ p) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime)
    (hfac : p - 1 = l.prod)
    (ha : powMod a p (p - 1) = 1 % p)
    (hd : ∀ q ∈ l, powMod a p ((p - 1) / q) ≠ 1 % p) : p.Prime := by
  have hm : 0 < p := by omega
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have hspec := powMod_spec a p (p - 1)
    rw [ha] at hspec
    have h1 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hspec.symm
    rw [Nat.cast_pow, Nat.cast_one] at h1
    exact h1
  · intro q hq hdvd
    have hmem := prime_mem_of_dvd_prod hl hq (hfac ▸ hdvd)
    have hne := hd q hmem
    intro hcontra
    apply hne
    have hspec := powMod_spec a p ((p - 1) / q)
    rw [hspec]
    have h1 : ((a ^ ((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow]
      simpa using hcontra
    exact (ZMod.natCast_eq_natCast_iff (a ^ ((p-1)/q)) 1 p).mp h1


set_option maxRecDepth 20000 in
private lemma prime_2 : Nat.Prime 151 := by
  refine prime_of_cert _ 6 (by norm_num) [2,3,5,5] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_2 : IsOddPalindromicPrime 2 151 := by
  refine ⟨prime_2, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_3 : Nat.Prime 10301 := by
  refine prime_of_cert _ 2 (by norm_num) [2,2,5,5,103] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_3 : IsOddPalindromicPrime 3 10301 := by
  refine ⟨prime_3, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_4 : Nat.Prime 1008001 := by
  refine prime_of_cert _ 13 (by norm_num) [2,2,2,2,2,2,2,3,3,5,5,5,7] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_4 : IsOddPalindromicPrime 4 1008001 := by
  refine ⟨prime_4, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_5 : Nat.Prime 100161001 := by
  refine prime_of_cert _ 7 (by norm_num) [2,2,2,3,3,5,5,5,31,359] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_5 : IsOddPalindromicPrime 5 100161001 := by
  refine ⟨prime_5, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_6 : Nat.Prime 10002520001 := by
  refine prime_of_cert _ 3 (by norm_num) [2,2,2,2,2,2,5,5,5,5,11,127,179] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_6 : IsOddPalindromicPrime 6 10002520001 := by
  refine ⟨prime_6, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_7 : Nat.Prime 1000605060001 := by
  refine prime_of_cert _ 22 (by norm_num) [2,2,2,2,2,3,3,5,5,5,5,7,13,13,37,127] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_7 : IsOddPalindromicPrime 7 1000605060001 := by
  refine ⟨prime_7, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_8 : Nat.Prime 100000323000001 := by
  refine prime_of_cert _ 13 (by norm_num) [2,2,2,2,2,2,3,3,5,5,5,5,5,5,29,383143] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_8 : IsOddPalindromicPrime 8 100000323000001 := by
  refine ⟨prime_8, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_9 : Nat.Prime 10000007070000001 := by
  refine prime_of_cert _ 7 (by norm_num) [2,2,2,2,2,2,2,3,5,5,5,5,5,5,5,17,29,71,89,107] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_9 : IsOddPalindromicPrime 9 10000007070000001 := by
  refine ⟨prime_9, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma prime_10 : Nat.Prime 1000000310130000001 := by
  refine prime_of_cert _ 34 (by norm_num) [2,2,2,2,2,2,2,3,3,5,5,5,5,5,5,5,19,127,4604689] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · decide
  · decide


set_option maxRecDepth 20000 in
private lemma cert_10 : IsOddPalindromicPrime 10 1000000310130000001 := by
  refine ⟨prime_10, ?_, ?_, ?_⟩ <;> decide


set_option maxRecDepth 20000 in
private lemma cert_1 : IsOddPalindromicPrime 1 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> decide

/-- Finite part: every `n` from `1` to `10` has a witnessing palindromic prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ p : ℕ, IsOddPalindromicPrime n p

/-- Tail: the same statement for all `n > 10`. This is the remaining open case. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → ∃ p : ℕ, IsOddPalindromicPrime n p

theorem H1_proof : H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, cert_1⟩
  · exact ⟨151, cert_2⟩
  · exact ⟨10301, cert_3⟩
  · exact ⟨1008001, cert_4⟩
  · exact ⟨100161001, cert_5⟩
  · exact ⟨10002520001, cert_6⟩
  · exact ⟨1000605060001, cert_7⟩
  · exact ⟨100000323000001, cert_8⟩
  · exact ⟨10000007070000001, cert_9⟩
  · exact ⟨1000000310130000001, cert_10⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113576.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 11 with h | h
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a113576_R2
