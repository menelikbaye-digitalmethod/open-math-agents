import Mathlib

/-!
# OEIS A337332: Sun's conjectures for Sum C(n,k) C(n+k,k) C(2k,k) C(2n-2k,n-k) (-8)^(n-k)

Source: https://oeis.org/A337332
Credit: Sudharsan Rajendiran

A337332(n) = Sum_{k=0..n} C(n,k) C(n+k,k) C(2k,k) C(2n-2k,n-k) (-8)^(n-k) (offset 0).
Zhi-Wei Sun (Aug 2020) conjectured:
1. `Sum_{k ≥ 0} (4k+1) a(k) / (-48)^k = sqrt(72 + 42 sqrt 3) / Pi`.
2. For each `n > 0`, `(Sum_{k=0..n-1} (-1)^k (4k+1) 48^(n-1-k) a(k)) / n` is a positive integer.
3. For any prime `p > 3`, the square of `(Sum_{k=0..p-1} (4k+1) a(k) / (-48)^k) / p` is congruent
   to `14 (3/p) - (p/3) - 12` modulo `p`, where `(a/p)` is the Legendre symbol.
4. For a prime `p > 3` let `S(p) = Sum_{k=0..p-1} a(k) / (-48)^k`. If `p ≡ 1 (mod 4)` and
   `p = x^2 + 4y^2` with integers `x, y`, then `S(p) ≡ 4x^2 - 2p (mod p^2)`; if `p ≡ 3 (mod 4)`,
   then `S(p) ≡ 0 (mod p^2)`.

Conventions: the series in (1) is stated as convergence of the partial sums in `ℝ`. Legendre
symbols are written as `jacobiSym`, which agrees with the Legendre symbol at the primes `p` and
`3`. The congruences between `p`-integral rationals in (3) and (4) are cleared of the unit
denominators `(-48)^k`: with `T = Sum_{k<p} (4k+1) a(k) (-48)^(p-1-k)` (so the sum in (3) is
`T / (-48)^(p-1)`), conjecture (3) says `p ∣ T` and `(T/p)^2 ≡ c * 48^(2(p-1)) (mod p)` with
`c = 14 (3/p) - (p/3) - 12`; with `U = Sum_{k<p} a(k) (-48)^(p-1-k)` (so `S(p) = U / (-48)^(p-1)`),
conjecture (4) says `U ≡ v * (-48)^(p-1) (mod p^2)` for the stated value `v`. Since `48` is a unit
modulo `p`, these are equivalent to the stated rational congruences.
-/

namespace OMA.S_oeis_a337332

/-- A337332(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n + k).choose k * (2 * k).choose k *
    (2 * n - 2 * k).choose (n - k) : ℕ) : ℤ) * (-8) ^ (n - k)

/-- `T = Sum_{k<p} (4k+1) a(k) (-48)^(p-1-k)`. -/
def T (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range p, (4 * (k : ℤ) + 1) * a k * (-48) ^ (p - 1 - k)

/-- `U = Sum_{k<p} a(k) (-48)^(p-1-k)`. -/
def U (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range p, a k * (-48) ^ (p - 1 - k)

theorem main :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (4 * (k : ℝ) + 1) * (a k : ℝ) / (-48 : ℝ) ^ k)
        Filter.atTop (nhds (Real.sqrt (72 + 42 * Real.sqrt 3) / Real.pi)) ∧
      (∀ n : ℕ, 0 < n →
        ∃ m : ℤ, 0 < m ∧
          ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * a k = n * m) ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p : ℤ) ∣ T p ∧
          (T p / p) ^ 2 ≡ (14 * jacobiSym 3 p - jacobiSym p 3 - 12) * 48 ^ (2 * (p - 1))
            [ZMOD p]) ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p % 4 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 4 * y ^ 2 →
          U p ≡ (4 * x ^ 2 - 2 * p) * (-48) ^ (p - 1) [ZMOD (p : ℤ) ^ 2]) ∧
        (p % 4 = 3 → U p ≡ 0 [ZMOD (p : ℤ) ^ 2])) := by
  sorry

end OMA.S_oeis_a337332
