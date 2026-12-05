import Mathlib

/-!
# A061303: chains of primes, each the smallest prime ≡ 1 (mod the previous one)

Source: https://oeis.org/A061303
Credit: @jarrettbranch

Given a prime `p`, let `s(p,0) = p` and let `s(p,n+1)` be the smallest prime `≡ 1 (mod s(p,n))`.
Let `S(p)` be the sequence `{s(p,n) : n = 0, 1, ...}`. (A061303 itself is `a(0) = 2` and `a(n+1)` =
the smallest prime not in any of `S(a(0)), ..., S(a(n))`.) The entry records:
*It is conjectured for primes p and q the sequences S(p) and S(q) are disjoint, unless one is
contained in the other.*

Conventions:
* `nextPrime1 s` is the smallest prime `q` with `q ≡ 1 (mod s)`, i.e. `q % s = 1` (every `s(p,n)` is
  a prime, so `s ≥ 2`). Such primes exist by Dirichlet's theorem, so `sInf` is the actual minimum.
* `S p` is the set of values of the sequence `n ↦ s(p,n)`, and "contained in" is set inclusion.
-/

namespace OMA.S_oeis_a061303

/-- The smallest prime `q` with `q ≡ 1 (mod s)`. -/
noncomputable def nextPrime1 (s : ℕ) : ℕ := sInf {q | q.Prime ∧ q % s = 1}

/-- `chain p n = s(p,n)`: `s(p,0) = p` and `s(p,n+1)` is the smallest prime `≡ 1 (mod s(p,n))`. -/
noncomputable def chain (p : ℕ) : ℕ → ℕ
  | 0 => p
  | n + 1 => nextPrime1 (chain p n)

/-- The set `S(p) = {s(p,n) : n ≥ 0}`. -/
noncomputable def S (p : ℕ) : Set ℕ := Set.range (chain p)

/-- OEIS A061303 conjecture: for primes `p` and `q`, `S(p)` and `S(q)` are disjoint unless one is
contained in the other. -/
theorem main : ∀ p q : ℕ, p.Prime → q.Prime → Disjoint (S p) (S q) ∨ S p ⊆ S q ∨ S q ⊆ S p := by
  sorry

end OMA.S_oeis_a061303
