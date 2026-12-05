import Mathlib

/-! # Something Diophantine
Source: https://mathoverflow.net/questions/81903

An effective classification, for every fixed prime p and positive m, of all
(n,q,r), hence of the requested triples (n,m,r) for any prescribed q.
Enumerate n among the divisors of m and d among the divisors of p^(2*m)-1.
Keep d > p^n+p^m whose difference d-p^n has singleton prime-factor support
at a prime different from p; read off r from the factorization.
-/
namespace OMA.S_mo_81903

def enumeration (p m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  m.divisors.biUnion fun n =>
    (((p ^ (2*m) - 1).divisors).filter fun d => p^n + p^m < d).biUnion fun d =>
      (((d-p^n).factorization.support).filter fun q =>
        q ≠ p ∧ (d-p^n).factorization.support = {q}).image fun q =>
          (n,q,(d-p^n).factorization q)

theorem main : ∀ p m : ℕ, p.Prime → 0 < m → ∀ n q r : ℕ,
    (n,q,r) ∈ enumeration p m ↔
      q.Prime ∧ q ≠ p ∧ 0 < n ∧ 0 < r ∧ n ∣ m ∧
        p^n + q^r ∣ p^(2*m)-1 ∧ p^m < q^r := by sorry

end OMA.S_mo_81903
