import Mathlib

/-!
# A058853: Primes p such that x^43 = 2 has a solution mod p

Source: https://oeis.org/A058853
Credit: @jsnider3

Formalizes the conjectures of Jianing Song recorded in A058853.

Mar 07 2021: It is conjectured that this sequence has density 42/43 ~ 0.976744 over all the
primes. In general, let p be a prime, a be an integer that is not a p-th power, then it seems
that the density of prime factors of x^p - a over all the primes is 1 - 1/p.

Mar 09 2021: The generalized conjecture above is equivalent to: let P(p,1) be the set of primes
congruent to 1 modulo p, P(p,1;a) be the set of primes q congruent to 1 modulo p such that
x^p == a (mod q) has a solution, where p is a prime, a is not a p-th power, then the density of
P(p,1;a) over P(p,1) is 1/p.

Conventions:
* A prime q divides a value of x^p - a exactly when x^p == a (mod q) has a solution, i.e. when
  some residue x in 0, ..., q-1 satisfies it (`hasRoot p a q`). The terms of A058853 are the primes
  q with `hasRoot 43 2 q`.
* The density of a set of primes over a set of primes is the limit, as N tends to infinity, of the
  real ratio of the numbers of such primes at most N (`density`).
* The parameter a ranges over all integers that are not p-th powers of integers.
* The entry also remarks that, if the first conjecture holds, then a(n) ~ 43/42 * n log n. That is
  a consequence of the density statement, not a separate conjecture, and is not included.
-/

namespace OMA.S_oeis_a058853

/-- `x ^ p ≡ a (mod q)` has a solution. -/
def hasRoot (p : ℕ) (a : ℤ) (q : ℕ) : Bool :=
  (List.range q).any fun x => decide ((x : ℤ) ^ p ≡ a [ZMOD (q : ℤ)])

/-- The primes satisfying `selected`, among the primes satisfying `base`, have density `value`. -/
def density (base selected : ℕ → Prop) (value : ℝ) : Prop := by
  classical
  exact Filter.Tendsto (fun N : ℕ =>
    let primes := (Finset.range (N + 1)).filter fun q => q.Prime ∧ base q
    ((primes.filter selected).card : ℝ) / primes.card) Filter.atTop (nhds value)

/-- The conjectures recorded in A058853: density 42/43 for the sequence, and the general form in
both of its stated formulations. -/
theorem main :
    density (fun _ => True) (fun q => hasRoot 43 2 q) (42 / 43) ∧
    (∀ (p : ℕ) (a : ℤ), p.Prime → (¬ ∃ z : ℤ, z ^ p = a) →
      density (fun _ => True) (fun q => hasRoot p a q) (1 - 1 / (p : ℝ)) ∧
      density (fun q => q ≡ 1 [MOD p]) (fun q => hasRoot p a q) (1 / (p : ℝ))) := by
  sorry

end OMA.S_oeis_a058853
