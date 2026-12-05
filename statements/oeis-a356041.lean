import Mathlib

/-!
# OEIS A356041: permanents of the matrix [(j+k)/(j-k)] with 1's on the diagonal

Source: https://oeis.org/A356041
Credit: Sudharsan Rajendiran

A356041(n) (offset 0) is the numerator of the permanent of the matrix `[m(j,k)]_{j,k=0..2n}`,
where `m(j,k)` is `1` or `(j+k)/(j-k)` according as `j = k` or not. Zhi-Wei Sun (Jul 2022) stated:
1. If `n` is a positive odd integer, `x(0) = 0` and `x(1), ..., x(n)` are variables, then the
   permanent of `[x(j,k)]_{j,k=0..n}` vanishes, where `x(j,k)` is `1` or
   `(x(j)+x(k))/(x(j)-x(k))` according as `j = k` or not.
2. `(-1)^n a(n) > 0` for all `n ≥ 0`.
3. For any odd prime `p`, the permanent of `[m(j,k)]_{j,k=0..p-1}` is congruent to
   `1 - (-1)^((p-1)/2)` modulo `p`.
4. For any odd prime `p`, the permanent of `M = [m(j,k)]_{j,k=1..p-1}` is congruent to
   `((p-2)!!)^2` modulo `p^2`, and `det(M)` is congruent to
   `((p-2)!!)^2 (-1)^((p+1)/2)/(p-2)` modulo `p^2`.
We state all four as a conjunction.

Conventions: matrices are over `ℚ`, indexed by `Fin`, with index `i` standing for `i` (or `i + 1`
in conjecture 4). Conjecture 1 is an identity of rational functions; we state the equivalent
claim that the permanent vanishes for every choice of pairwise distinct rationals `x(1..n)`
distinct from `x(0) = 0` (a rational function in `n` variables vanishing on this Zariski-dense
set is zero, and conversely). Congruence of rationals `q ≡ r (mod N)` means
`q - r = N s` with `s` a rational whose denominator is coprime to `N` (`ModEqQ`); all entries here
have denominators `< p`, so this is the usual meaning. `(p-2)!!` is `Nat.doubleFactorial`.
-/

namespace OMA.S_oeis_a356041

/-- `m(j, k)`: `1` if `j = k`, else `(j + k)/(j - k)`. -/
def m (j k : ℕ) : ℚ := if j = k then 1 else ((j : ℚ) + k) / ((j : ℚ) - k)

/-- Congruence of rationals modulo `N`. -/
def ModEqQ (q r : ℚ) (N : ℕ) : Prop := ∃ s : ℚ, q - r = N * s ∧ Nat.Coprime s.den N

/-- A356041(n): the numerator of the permanent of `[m(j,k)]_{j,k=0..2n}`. -/
def a (n : ℕ) : ℤ := (Matrix.of fun j k : Fin (2 * n + 1) => m j.val k.val).permanent.num

theorem main :
    (∀ n : ℕ, Odd n → ∀ x : Fin (n + 1) → ℚ, x 0 = 0 → Function.Injective x →
        (Matrix.of fun j k : Fin (n + 1) =>
          if j = k then (1 : ℚ) else (x j + x k) / (x j - x k)).permanent = 0) ∧
      (∀ n : ℕ, 0 < (-1 : ℤ) ^ n * a n) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        ModEqQ (Matrix.of fun j k : Fin p => m j.val k.val).permanent
          (1 - (-1 : ℚ) ^ ((p - 1) / 2)) p) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        ModEqQ (Matrix.of fun j k : Fin (p - 1) => m (j.val + 1) (k.val + 1)).permanent
            (((p - 2).doubleFactorial : ℚ) ^ 2) (p ^ 2) ∧
          ModEqQ (Matrix.of fun j k : Fin (p - 1) => m (j.val + 1) (k.val + 1)).det
            (((p - 2).doubleFactorial : ℚ) ^ 2 * (-1) ^ ((p + 1) / 2) / ((p - 2 : ℕ) : ℚ)) (p ^ 2)) := by
  sorry

end OMA.S_oeis_a356041
