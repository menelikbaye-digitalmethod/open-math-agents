import Mathlib

/-!
# The sign flipping sequence: injectivity and its digit recurrence

Source: https://arxiv.org/abs/2012.04625 (Dana G. Korssjoen, Biyao Li, Stefan Steinerberger, Raghavendra
Tripathi and Ruimin Zhang, Finding Structure in Sequences of Real Numbers via Graph Theory: a
Problem List),
Section 2.5, Lemma 1 and Lemma 2.

The paper is a list of sequences whose graph structure is posed as open problems; this file
formalizes only the two lemmas the paper proves about the sign flipping sequence of Section 2.5.
Fix a base `b ≥ 2`. If `n = ∑ d_k b^k` is the base-`b` expansion of `n`, then
`a_n = ∑ d_k (-b)^k` (OEIS A053985 for `b = 2`).

* Lemma 1: for every `b ≥ 2` the sequence `n ↦ a_n` is injective.
* Lemma 2: `a_{bk+m} = (-b) a_k + m`, where `m` is the last base-`b` digit, that is `0 ≤ m < b`
  (in the paper's proof, `n = b k + x_0` with `x_0` the units digit).

`main` is the conjunction of the two lemmas, for every `b ≥ 2`. The sequence is indexed by
`n ∈ ℕ` (starting at `a_0 = 0`, as in the listed values `0, 1, -2, -1, 4, …` for `b = 2`).
-/

namespace OMA.S_arxiv_2012_04625

/-- `a_n`: the base-`b` digits of `n` read in base `-b`. -/
def signFlip (b n : ℕ) : ℤ :=
  Nat.ofDigits (-(b : ℤ)) (Nat.digits b n)

/-- Lemmas 1 and 2 of Section 2.5. -/
theorem main :
    ∀ b : ℕ, 2 ≤ b →
      Function.Injective (signFlip b) ∧
        ∀ k m : ℕ, m < b → signFlip b (b * k + m) = -(b : ℤ) * signFlip b k + m := by
  sorry

end OMA.S_arxiv_2012_04625
