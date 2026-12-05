import Mathlib

/-!
# Alternating sum over compositions of reciprocal products of factorials

Source: https://arxiv.org/abs/2512.24346 (Svante Linusson, Alperen Özdemir, The k-Plancherel Measure
and a Finite Markov Chain, Lemma 3.3, used in the proof of Theorem 3.2)

> For a fixed $m\ge 1$ we have
> \[ \sum_{c_1+\dots+c_t=m} \frac{(-1)^{m-t}}{c_1!\dots c_t!}=\frac{1}{m!}, \]
> where the sum is over all $2^{m-1}$ compositions of $m$ into positive integers.

What is stated: the lemma exactly as in the paper: for every m ≥ 1, the sum over all compositions
(c_1, ..., c_t) of m of (−1)^(m − t) / (c_1! ⋯ c_t!) equals 1/m!, computed in ℚ.

Conventions: compositions of m are Mathlib's `Composition m` (ordered lists of positive integers
summing to m, a `Fintype`); for `c : Composition m`, `c.length` is the number t of parts and
`c.blocks` the list (c_1, ..., c_t); the exponent m − t is a natural number subtraction, which is
exact since t ≤ m.
-/

namespace OMA.S_arxiv_2512_24346

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      ∑ c : Composition m,
          (-1 : ℚ) ^ (m - c.length) / ((c.blocks.map Nat.factorial).prod : ℚ) =
        1 / (m.factorial : ℚ) := by
  sorry

end OMA.S_arxiv_2512_24346
