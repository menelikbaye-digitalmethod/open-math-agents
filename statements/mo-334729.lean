import Mathlib

/-!
# Point count of pairs of m × m matrices with zero product (Libli's formula, n = 2)

Source: https://mathoverflow.net/questions/334729
-- Credit: @max-otc

Libli's answer claims that, for X = {(A, B) ∈ M_m(F_q)² | A B = 0},
  Card(X) = ∑_{k=0}^{m} q^{(m-k)k} · (binom(m,k)_q)² · ∏_{j} (q^k - q^j),
where binom(m,k)_q is the q-binomial coefficient and the product is the order of GL_k(F_q).

Reading: the answer's summation bound `n` is a typo for `m`. The product is written with
`j = 0..k`, which would vanish, so it is read as `|GL_k(F_q)| = ∏_{j<k} (q^k - q^j)`.
The exponent `(m-k)k` is kept exactly as written in the answer. The claim is stated for
every finite field `F` and every `m`, with `q = Nat.card F`.

The q-binomial coefficient is `∏_{i<k} (q^(m-i) - 1) / ∏_{i<k} (q^(i+1) - 1)`, an exact
division in `ℕ` for `k ≤ m`.
-/

namespace OMA.S_mo_334729

/-- The q-binomial (Gaussian binomial) coefficient `binom(m,k)_q` as a natural number. -/
def qbinom (q m k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range k, (q ^ (m - i) - 1)) / ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)

/-- The order of `GL_k(F_q)`, as written in the answer: `∏_{j<k} (q^k - q^j)`. -/
def glOrder (q k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (q ^ k - q ^ j)

theorem main :
    ∀ (F : Type) [Field F] [Finite F] (m : ℕ),
      Nat.card {p : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F // p.1 * p.2 = 0} =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.card F) ^ ((m - k) * k) * (qbinom (Nat.card F) m k) ^ 2 *
            glOrder (Nat.card F) k := by
  sorry

end OMA.S_mo_334729
