import Mathlib

/-!
# On a problem of sphere-packing for Reed-Solomon codes

Source: https://mathoverflow.net/questions/181577
Credit: @pankajarm

What is stated: (question Q3) for an [n, k+1] Reed-Solomon code C over a finite field F with q
elements and a word r drawn uniformly from F^n, the expected number of codewords in the Hamming
ball B(r,e) is q^(k+1) * (sum over i <= e of binom(n,i) (q-1)^i) / q^n, and the expected number of
codewords on the Hamming sphere S(r,e) is q^(k+1) * binom(n,e) (q-1)^e / q^n. The two conjuncts of
`main` are these two expected values, each written as (sum over all r of the count) / q^n.
Reading choices: the Reed-Solomon code `RS n k α` is the set of evaluation vectors
(p(α_0), ..., p(α_{n-1})) of the polynomials p of degree at most k (written `p.degree < k + 1`) at
n distinct points α_i of F, with k + 1 <= n, so it has dimension k + 1 and minimum distance n - k as
in the question. The expected value over a uniformly random r is the average over all q^n words.
The formula is stated for every radius e; the case the question singles out is e = t + 1 with
n - k = 2 t + 1. Counts are `Set.ncard`, the arithmetic is in the rationals.
Asks left out: Q1 and Q2 (the probability that the ball holds at least two codewords, and that the
sphere holds exactly one).
How it is settled: proved, by double counting pairs (r, c) and counting the words at a given
Hamming distance from a fixed word, together with the count q^(k+1) of codewords.
-/

namespace OMA.S_mo_181577

/-- The Reed-Solomon code of length `n` and dimension `k + 1` with evaluation points `α`. -/
def RS {F : Type} [Field F] (n k : ℕ) (α : Fin n → F) : Set (Fin n → F) :=
  {c | ∃ p : Polynomial F, p.degree < ((k + 1 : ℕ) : WithBot ℕ) ∧ ∀ i, c i = p.eval (α i)}

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k e : ℕ) (α : Fin n → F),
    Function.Injective α → k + 1 ≤ n →
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r ≤ e} : ℚ))
        / (Fintype.card F : ℚ) ^ n
      = (Fintype.card F : ℚ) ^ (k + 1)
          * (∑ i ∈ Finset.range (e + 1), (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i)
          / (Fintype.card F : ℚ) ^ n
    ∧
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = e} : ℚ))
        / (Fintype.card F : ℚ) ^ n
      = (Fintype.card F : ℚ) ^ (k + 1) * ((n.choose e : ℚ) * ((Fintype.card F : ℚ) - 1) ^ e)
          / (Fintype.card F : ℚ) ^ n := by sorry

end OMA.S_mo_181577
