import Mathlib

/-!
# A277624 conjecture: A092487(a(n)) = A006530(a(n))

Source: https://oeis.org/A277624
Credit: @max-otc

Claim: for every composite n having a dominant prime factor p (p prime, p ∣ n, floor(sqrt p) > n/p),
A092487(n) equals the greatest prime factor of n (A006530).
Conventions: A092487 n is the least k such that some subset S (possibly empty) of {n+1,...,n+k}
has n * ∏ S a perfect square (so it is 0 exactly for squares). Such k always exists (take S = {4n}, k = 3n).
Greatest prime factor is taken as the sup of primeFactors (valid for n ≥ 2).
-/

namespace OMA.S_oeis_a277624

/-- A092487: least k such that a subset of {n+1,...,n+k} has product with n a square. -/
noncomputable def A092487 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc (n + 1) (n + k) ∧ IsSquare (n * ∏ i ∈ S, i)}

/-- A006530 for n ≥ 2: the greatest prime factor. -/
def A006530 (n : ℕ) : ℕ := n.primeFactors.sup id

/-- p is a dominant prime factor of n: p prime, p ∣ n, floor(sqrt p) > n / p. -/
def Dominant (n p : ℕ) : Prop := p.Prime ∧ p ∣ n ∧ n / p < Nat.sqrt p

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → (∃ p, Dominant n p) →
    A092487 n = A006530 n := by
  sorry

end OMA.S_oeis_a277624
