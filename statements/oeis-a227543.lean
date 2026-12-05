import Mathlib

/-!
# A227543: Kurkov's table for the coefficients of a Stieltjes continued fraction

Source: https://oeis.org/A227543
Credit: @ivillar

Status: open conjecture (Mikhail Kurkov, Sep 26 2024).

A227543 (offset 0): triangle defined by g.f. A(x,q) such that A(x,q) = 1 + x*A(q*x,q)*A(x,q), as read by
terms k=0..n*(n-1)/2 in rows n>=0; its g.f. is the continued fraction
A(x,q) = 1/(1 - x/(1 - q*x/(1 - q^2*x/(1 - ...)))).

Conjecture (Mikhail Kurkov, Sep 26 2024): b(n) = P(n, n) where b(n) is an integer sequence with g.f.
B(x) = 1/(1 - f(0)*x/(1 - f(1)*x/(1 - f(2)*x/(1 - f(3)*x/(1 - f(4)*x/(1 -...)))))),
P(n, k) = P(n-1, k) + f(n-k)*P(n, k-1) for 0 < k <= n with P(n, k) = 0 for k > n, P(n, 0) = 1 for
n >= 0 and where f(n) is an arbitrary function. In fact for this sequence we have f(n) = q^n.

Formalization notes:
* f is an arbitrary function from ℕ to a commutative ring R (R = ℤ for integer sequences, R = ℤ[q] for
  f(n) = q^n as in this triangle).
* The continued fraction is given by its tails: B k is the formal power series over R with
  B k * (1 - f(k)*x*B (k+1)) = 1 for every k, i.e. B k = 1/(1 - f(k)*x*B (k+1)), and B(x) = B 0. This
  system determines every B k uniquely (coefficient by coefficient), so b(n) = [x^n] B 0.
* `P f n k` is the table defined by the stated recursion: P(n, 0) = 1, P(n, k) = 0 for k > n, and
  P(n, k) = P(n-1, k) + f(n-k)*P(n, k-1) for 0 < k <= n.
-/

namespace OMA.S_oeis_a227543

open PowerSeries

/-- Kurkov's table: `P f n 0 = 1`, `P f n k = 0` for `k > n`, and
`P f n k = P f (n-1) k + f (n-k) * P f n (k-1)` for `0 < k ≤ n`. -/
def P {R : Type} [CommRing R] (f : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => if n + 1 < k + 1 then 0 else P f n (k + 1) + f (n - k) * P f (n + 1) k

/-- Kurkov's conjecture: the `n`-th coefficient of the continued fraction is `P f n n`. -/
theorem main : ∀ (R : Type) [CommRing R] (f : ℕ → R) (B : ℕ → R⟦X⟧),
    (∀ k : ℕ, B k * (1 - C (f k) * X * B (k + 1)) = 1) →
    ∀ n : ℕ, coeff n (B 0) = P f n n := by
  sorry

end OMA.S_oeis_a227543
