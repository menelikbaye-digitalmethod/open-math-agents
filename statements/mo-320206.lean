import Mathlib

/-!
# On the determinant det[((i^2+dj^2)/p)]_{0<=i,j<=(p-1)/2} with (d/p)=-1

Source: https://mathoverflow.net/questions/320206
Credit: @JeremyDevs

Question (MathOverflow 320206, Zhi-Wei Sun, 2019). Let `p` be an odd prime. For `d ∈ ℤ` define
`T(d,p) := det[((i^2 + d j^2)/p)]_{0 ≤ i,j ≤ (p-1)/2}`, where `(·/p)` is the Legendre symbol.
Conjecture. Let `p ≡ 1 (mod 4)` be a prime and write `p = x^2 + 4y^2` with `x` and `y` positive
integers. Then, for any integer `d` with `(d/p) = -1`, there is a positive integer `t(p)` (not
depending on `d`) such that `|T(d,p)| = 2^{(p-1)/2} t(p)^2 y`.

`main` states the conjecture.

Conventions:
* The matrix is indexed by `Fin ((p-1)/2 + 1)` and has integer entries `legendreSym p _`.
* `t(p)` not depending on `d` is expressed by the order of quantifiers `∃ t, ∀ d`.
-/

namespace OMA.S_mo_320206

/-- `T(d,p) = det[((i^2 + d j^2)/p)]_{0 ≤ i,j ≤ (p-1)/2}`. -/
def T (d : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) =>
    legendreSym p (((i : ℕ) : ℤ) ^ 2 + d * ((j : ℕ) : ℤ) ^ 2)).det

/-- For a prime `p = x^2 + 4y^2 ≡ 1 (mod 4)` there is a positive integer `t` with
`|T(d,p)| = 2^{(p-1)/2} t^2 y` for all quadratic nonresidues `d` modulo `p`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (x y : ℕ), p % 4 = 1 → 0 < x → 0 < y →
    p = x ^ 2 + 4 * y ^ 2 →
    ∃ t : ℕ, 0 < t ∧ ∀ d : ℤ, legendreSym p d = -1 →
      |T d p| = 2 ^ ((p - 1) / 2) * (t : ℤ) ^ 2 * (y : ℤ) := by
  sorry

end OMA.S_mo_320206
