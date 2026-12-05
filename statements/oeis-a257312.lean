import Mathlib

/-!
# OEIS A257312: EKG-like sequence on numbers of the form prime + 4

Source: https://oeis.org/A257312
Credit: @max-otc

Claim: the sequence {a(n) - 4} (n ≥ 1) is a permutation of the primes, i.e. n ↦ a(n) - 4 is
injective on n ≥ 1 and its image is exactly the set of primes.
Conventions: offset 1; a(1) = 6, a(2) = 7; for n > 2, a(n) is the least m with m - 4 prime,
m not among earlier terms, and gcd(m, a(n-1)) > 1. The state is the reversed list of terms.
-/

namespace OMA.S_oeis_a257312

/-- Reversed list of the first k+2 terms: `f 0 = [7, 6]`, and each step prepends the
least unused m with m - 4 prime sharing a factor with the current head. -/
noncomputable def f : ℕ → List ℕ
  | 0 => [7, 6]
  | k + 1 => sInf {m : ℕ | Nat.Prime (m - 4) ∧ m ∉ f k ∧ 1 < Nat.gcd m (f k).headI} :: f k

/-- The sequence A257312 with offset 1 (value at 0 is a dummy 0). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 6 else (f (n - 2)).headI

theorem main :
    Set.InjOn (fun n => a n - 4) (Set.Ici 1) ∧
    (fun n => a n - 4) '' (Set.Ici 1) = {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a257312
