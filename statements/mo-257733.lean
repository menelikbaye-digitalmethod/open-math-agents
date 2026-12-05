import Mathlib

/-!
# Elements of finite fields with many powers of trace zero

Source: https://mathoverflow.net/questions/257733

Question (Binzhou Xia, MathOverflow 257733, 2016). Let `p` be an odd prime, `n > 1` an integer,
and `tr` the trace of `GF(p^{2n}) / GF(p)`. For which pairs `(p, n)` does there exist
`x ∈ GF(p^{2n})` with `x^{2(1+p^n)} = 1` and `tr(x^{1+p^j}) = 0` for `j = 0, 1, ..., n-1`?

The asker, from gcd computations for small `p, n`, believes the answer is: if and only if `p`
divides `n`. He proves two necessary conditions when `p ∤ n` (then `n` is odd, and `x` generates
a normal basis). The question is open (no answers). `main` states the conjectured
characterisation. The asker's further guess about the structure of the solution set (a subgroup
of index `2(1+p^{n/p})`) is not part of `main`. A direct search agrees with the
characterisation for `(p, n) = (3, 2), (3, 3), (3, 4), (5, 2)`; for `(3, 3)` it finds 8 such `x`.

Conventions: `GF(p^{2n})` is `GaloisField p (2 * n)`, a field with `p^{2n}` elements of degree
`2n` over `ZMod p = GF(p)`; `tr` is `Algebra.trace (ZMod p) (GaloisField p (2 * n))`, with values
in `ZMod p`. The quantifier `j = 0, ..., n-1` is `∀ j < n`.
-/

namespace OMA.S_mo_257733

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ n : ℕ, 1 < n →
      ((∃ x : GaloisField p (2 * n), x ^ (2 * (1 + p ^ n)) = 1 ∧
          ∀ j < n, Algebra.trace (ZMod p) (GaloisField p (2 * n)) (x ^ (1 + p ^ j)) = 0) ↔
        p ∣ n) := by
  sorry

end OMA.S_mo_257733
