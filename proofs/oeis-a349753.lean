import OMAStatements.S_oeis_a349753
import Mathlib

/-! Disproof of Conjecture (1) of OEIS A349753 (every term is coprime to its prime shift).

Take k = 339176010481 = 7 * 11 * 131 * 3623 * 9281, an odd number. The next primes after
7, 11, 131, 3623, 9281 are 11, 13, 137, 3631, 9283, so the prime shift is
A003961(k) = 11 * 13 * 137 * 3631 * 9283 = 660345471643, and
sigma(k) = 8 * 12 * 132 * 3624 * 9282 = 426260330496. Then
A003961(k) - 2 k = -18006549319 and A003961(k) - sigma(k) = 234085141147 = (-13) * (-18006549319),
so k is a term of A349753. But 11 divides both k and A003961(k), so gcd(k, A003961(k)) = 11.
Hence the first half of the stated conjunction fails, and so does the conjunction.

The prime shift is completely multiplicative on nonzero arguments (the factorization of a product
is the sum of the factorizations), and sigma is multiplicative on coprime arguments, which reduces
both computations to the five prime factors.

The counterexample was found by a computer search over cofactors m that already share a prime
with their own prime shift: the last prime P of gap g must satisfy a linear equation
P * E = sigma(m) + c * shift(m) * g for an integer c, here m = 36545201, P = 9281, g = 2, c = -14.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_oeis_a349753

lemma shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : shift (a * b) = shift a * shift b := by
  unfold shift
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index']
  · intro p
    simp
  · intro p e₁ e₂
    exact pow_add _ _ _

lemma shift_prime {p : ℕ} (hp : p.Prime) : shift p = nextPrime p := by
  unfold shift
  rw [hp.factorization, Finsupp.prod_single_index]
  · simp
  · simp

lemma nextPrime_eq {p q : ℕ} (hq : q.Prime) (hlt : p < q)
    (hbetween : ∀ n : ℕ, p < n → n < q → ¬ n.Prime) : nextPrime p = q := by
  unfold nextPrime
  rw [Nat.find_eq_iff]
  refine ⟨⟨hlt, hq⟩, ?_⟩
  intro n hn h
  exact hbetween n h.1 hn h.2

lemma nextPrime_7 : nextPrime 7 = 11 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_11 : nextPrime 11 = 13 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_131 : nextPrime 131 = 137 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_3623 : nextPrime 3623 = 3631 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_9281 : nextPrime 9281 = 9283 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) : sigma (a * b) = sigma a * sigma b := by
  unfold sigma
  exact Nat.Coprime.sum_divisors_mul h

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  unfold sigma
  rw [hp.sum_divisors]

lemma k_eq : (339176010481 : ℕ) = 7 * (11 * (131 * (3623 * 9281))) := by norm_num

lemma shift_k : shift 339176010481 = 660345471643 := by
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h131 : Nat.Prime 131 := by norm_num
  have h3623 : Nat.Prime 3623 := by norm_num
  have h9281 : Nat.Prime 9281 := by norm_num
  rw [k_eq, shift_mul (by norm_num) (by norm_num), shift_mul (by norm_num) (by norm_num),
    shift_mul (by norm_num) (by norm_num), shift_mul (by norm_num) (by norm_num),
    shift_prime h7, shift_prime h11, shift_prime h131, shift_prime h3623, shift_prime h9281,
    nextPrime_7, nextPrime_11, nextPrime_131, nextPrime_3623, nextPrime_9281]

lemma sigma_k : sigma 339176010481 = 426260330496 := by
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h131 : Nat.Prime 131 := by norm_num
  have h3623 : Nat.Prime 3623 := by norm_num
  have h9281 : Nat.Prime 9281 := by norm_num
  rw [k_eq, sigma_mul (by norm_num), sigma_mul (by norm_num), sigma_mul (by norm_num),
    sigma_mul (by norm_num), sigma_prime h7, sigma_prime h11, sigma_prime h131,
    sigma_prime h3623, sigma_prime h9281]

lemma isTerm_k : IsTerm 339176010481 := by
  refine ⟨by norm_num, ⟨169588005240, by norm_num⟩, ?_⟩
  rw [shift_k, sigma_k]
  exact ⟨-13, by norm_num⟩

end OMA.S_oeis_a349753

open OMA.S_oeis_a349753 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349753.main) := by
  rintro ⟨h, -⟩
  have hc : Nat.Coprime 339176010481 (shift 339176010481) := h 339176010481 isTerm_k
  rw [shift_k] at hc
  norm_num at hc
