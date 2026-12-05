import Mathlib

/-!
# OEIS A351458: k with k * gcd(sigma(k), A276086(k)) = sigma(k) * gcd(k, A276086(k))

Source: https://oeis.org/A351458
Credit: Sudharsan Rajendiran

A351458 lists the numbers `k ≥ 1` for which `k * gcd(sigma(k), A276086(k))` equals
`sigma(k) * gcd(k, A276086(k))`, where A276086 is the primorial base exp-function. The entry
(Antti Karttunen) records the conjecture that the intersection of this sequence with the
multiperfect numbers (A007691: `k ∣ sigma(k)`) gives A323653, the multiperfect numbers `m` such
that `sigma(m)` is also multiperfect. We state: for every multiperfect `m ≥ 1`, `m` is a term of
A351458 if and only if `sigma(m) ∣ sigma(sigma(m))`.

Conventions: `sigma k = ∑ d ∈ k.divisors, d`. `pexp k n` is defined by `pexp k 0 = 1` and
`pexp k n = p^(n % p) * pexp (k+1) (n / p)` with `p = Nat.nth Nat.Prime k` (the `(k+1)`-st prime);
then A276086(n) = `pexp 0 n`: writing `n = d_0 + 2 (d_1 + 3 (d_2 + 5 (...)))` in primorial base,
A276086(n) = `∏ prime(i+1)^(d_i)`.
-/

namespace OMA.S_oeis_a351458

/-- The sum of divisors of `k`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- Primorial-base exponentiation starting at the `(k+1)`-st prime. -/
noncomputable def pexp (k n : ℕ) : ℕ :=
  if h : n = 0 then 1
  else Nat.nth Nat.Prime k ^ (n % Nat.nth Nat.Prime k) * pexp (k + 1) (n / Nat.nth Nat.Prime k)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt

/-- A276086(n): the primorial base exp-function. -/
noncomputable def A276086 (n : ℕ) : ℕ := pexp 0 n

/-- `k` is a term of A351458. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ k * Nat.gcd (sigma k) (A276086 k) = sigma k * Nat.gcd k (A276086 k)

theorem main :
    ∀ m : ℕ, 1 ≤ m → m ∣ sigma m → (IsTerm m ↔ sigma m ∣ sigma (sigma m)) := by
  sorry

end OMA.S_oeis_a351458
