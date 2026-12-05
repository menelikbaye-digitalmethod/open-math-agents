import Mathlib

/-!
# Ramanujan graph element in PSL(2, Z_q)

Source: https://mathoverflow.net/questions/478454

The question is about the generators in the construction of Ramanujan graphs by Lubotzky,
Phillips and Sarnak. Fix two different primes `p` and `q`, both congruent to `1` modulo `4`,
and an integer `i` with `i ^ 2 ≡ -1 (mod q)`. Here `Z_q` is the ring of integers modulo `q`,
which is `ZMod q`. To each integer solution of `a0^2 + a1^2 + a2^2 + a3^2 = p` (the paper
uses only the solutions with `a0 > 0` odd and `a1, a2, a3` even) the construction attaches
the matrix

  `[[a0 + i a1, a2 + i a3], [-a2 + i a3, a0 - i a1]]`

viewed as an element of `PGL(2, Z_q)`. The paper says that when the Legendre symbol `(p/q)`
is `1`, all of these elements lie in `PSL(2, Z_q)`, and this is the claim the asker could
not verify (the asker checks the example `p = 17`, `q = 13`, `i = 5`).

The class of an invertible matrix in `PGL(2, Z_q)` lies in the subgroup `PSL(2, Z_q)` exactly
when the class contains a matrix of determinant `1`, that is, when some nonzero scalar
multiple of the matrix has determinant `1`. This is the conclusion stated below, for every
solution with the parity and sign conditions of the paper. The instance `Fact q.Prime` says
that `q` is prime.
-/

namespace OMA.S_mo_478454

/-- When `(p/q) = 1`, every Lubotzky-Phillips-Sarnak matrix has a nonzero scalar multiple of
determinant `1` modulo `q`, so its class in `PGL(2, Z_q)` lies in `PSL(2, Z_q)`. -/
theorem main :
    ∀ (p q : ℕ) [Fact q.Prime], p.Prime → p ≠ q → p % 4 = 1 → q % 4 = 1 →
      legendreSym q (p : ℤ) = 1 → ∀ i : ZMod q, i ^ 2 = -1 →
      ∀ a0 a1 a2 a3 : ℤ, 0 < a0 → a0 % 2 = 1 → a1 % 2 = 0 → a2 % 2 = 0 → a3 % 2 = 0 →
      a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = p →
      ∃ c : ZMod q, c ≠ 0 ∧
        (c • !![(a0 : ZMod q) + i * (a1 : ZMod q), (a2 : ZMod q) + i * (a3 : ZMod q);
          -(a2 : ZMod q) + i * (a3 : ZMod q), (a0 : ZMod q) - i * (a1 : ZMod q)]).det = 1 := by
  sorry

end OMA.S_mo_478454
