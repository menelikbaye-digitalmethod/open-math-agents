import OMAStatements.S_oeis_a101215
import Mathlib

/-!
# A101215: both concatenation conjectures follow from two classical prime theorems

The entry states two conjectures about base 10 concatenation.

Conjecture 1: if `N` ends in 1, 3, 7 or 9, then `nN` is prime for infinitely many `n ≥ 1`.
Conjecture 2: if `N ≥ 1`, then `Nn` is prime for infinitely many `n ≥ 1`.

Conjecture 1.  Let `L` be the number of digits of `N`.  Then `nN = n * 10 ^ L + N`, so the
numbers `nN` with `n ≥ 1` are exactly the members of the residue class of `N` modulo `10 ^ L`
that exceed `N`.  The last digit of `N` makes `N` coprime to `10 ^ L`, so the theorem of
Dirichlet on primes in arithmetic progressions gives infinitely many primes in that class, and
each prime `p > N` in it is `nN` for `n = (p - N) / 10 ^ L`.

Conjecture 2.  If `n` has exactly `j + 1` digits, then `Nn = N * 10 ^ (j + 1) + n`.  So a prime
`p` with `(10 N + 1) * 10 ^ j < p < (10 N + 10) * 10 ^ j` is `Nn` for
`n = p - N * 10 ^ (j + 1)`, because then `10 ^ j < n < 10 ^ (j + 1)`.  Such a prime exists for
every large `j` as soon as one knows that for fixed integers `0 < a < b` there is a prime
strictly between `a x` and `b x` for all large `x`.  That is a standard consequence of the prime
number theorem (the number of primes up to `y` is asymptotic to `y / log y`), and different
values of `j` give different values of `n`.

The reduction names the two inputs.  `H1` is the statement on primes between `a x` and `b x`.
`H2` is the theorem of Dirichlet in elementary form.  The lemma `dirichlet` proves `H2` from
Mathlib, and `of_prime_intervals` derives the exact original statement from `H1` alone.
-/

namespace OMA.R_oeis_a101215_R1

open OMA.S_oeis_a101215

/-- For integers `0 < a < b` there is a prime strictly between `a * x` and `b * x` for all
large `x`.  This follows from the prime number theorem. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ p : ℕ, p.Prime ∧ a * x < p ∧ p < b * x

/-- Every residue class coprime to the modulus contains arbitrarily large primes. -/
def H2 : Prop :=
  ∀ q a : ℕ, 0 < q → Nat.Coprime a q → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ p % q = a % q

/-- The theorem of Dirichlet, as available in Mathlib, gives `H2`. -/
theorem dirichlet : H2 := by
  intro q a hq hcop B
  obtain ⟨p, hpB, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (Nat.pos_iff_ne_zero.mp hq) hcop
  exact ⟨p, hpB, hp, hmod⟩

/-- A number ending in 1, 3, 7 or 9 is coprime to 10. -/
theorem coprime_ten (N : ℕ)
    (h : N % 10 = 1 ∨ N % 10 = 3 ∨ N % 10 = 7 ∨ N % 10 = 9) : Nat.Coprime N 10 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- Conjecture 1 from the theorem of Dirichlet. -/
theorem part_one (h2 : H2) (N : ℕ)
    (hN : N % 10 = 1 ∨ N % 10 = 3 ∨ N % 10 = 7 ∨ N % 10 = 9) :
    {n : ℕ | 1 ≤ n ∧ Nat.Prime (concat10 n N)}.Infinite := by
  have hcop : Nat.Coprime N 10 := coprime_ten N hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = (Nat.digits 10 N).length := ⟨_, rfl⟩
  have hconcat : ∀ n : ℕ, concat10 n N = n * 10 ^ L + N := by
    intro n
    unfold concat10
    rw [if_neg hN0, hL]
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hp, hmod⟩ :=
    h2 (10 ^ L) N (by positivity) (hcop.pow_right L) (B * 10 ^ L + N)
  have hle : N ≤ p := by omega
  have hdvd : 10 ^ L ∣ p - N := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  obtain ⟨n, hn⟩ := hdvd
  have hpn : n * 10 ^ L + N = p := by
    rw [mul_comm]
    omega
  have hBn : B < n := by
    have h1 : B * 10 ^ L < n * 10 ^ L := by omega
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  refine ⟨n, ⟨by omega, ?_⟩, hBn⟩
  rw [hconcat n, hpn]
  exact hp

/-- Conjecture 2 from primes in dilated intervals. -/
theorem part_two (h1 : H1) (N : ℕ) (hN : 1 ≤ N) :
    {n : ℕ | 1 ≤ n ∧ Nat.Prime (concat10 N n)}.Infinite := by
  obtain ⟨X, hX⟩ := h1 (10 * N + 1) (10 * N + 10) (by omega) (by omega)
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = X + B + 1 := ⟨_, rfl⟩
  have hbig : j < 10 ^ j := Nat.lt_pow_self (by norm_num)
  obtain ⟨p, hp, hlo, hhi⟩ := hX (10 ^ j) (by omega)
  have e1 : (10 * N + 1) * 10 ^ j = N * 10 ^ (j + 1) + 10 ^ j := by
    rw [pow_succ]
    ring
  have e2 : (10 * N + 10) * 10 ^ j = N * 10 ^ (j + 1) + 10 ^ (j + 1) := by
    rw [pow_succ]
    ring
  rw [e1] at hlo
  rw [e2] at hhi
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = p - N * 10 ^ (j + 1) := ⟨_, rfl⟩
  have hnlo : 10 ^ j < n := by omega
  have hnhi : n < 10 ^ (j + 1) := by omega
  have hn0 : n ≠ 0 := by omega
  have hlen : (Nat.digits 10 n).length = j + 1 := by
    rw [Nat.length_digits 10 n (by norm_num) hn0,
      Nat.log_eq_of_pow_le_of_lt_pow hnlo.le hnhi]
  refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
  have hval : concat10 N n = p := by
    unfold concat10
    rw [if_neg hn0, hlen]
    omega
  rw [hval]
  exact hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101215.main := by
  intro h1 h2
  exact ⟨fun N hN => part_one h2 N hN, fun N hN => part_two h1 N hN⟩

/-- The original statement follows from primes in dilated intervals alone. -/
theorem of_prime_intervals (h1 : H1) : type_of% @OMA.S_oeis_a101215.main :=
  main h1 dirichlet

end OMA.R_oeis_a101215_R1
