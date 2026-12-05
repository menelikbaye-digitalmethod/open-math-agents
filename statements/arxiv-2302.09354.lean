import Mathlib

/-!
# Products of Gaussian polynomials over partial sums are symmetric in the parts

Source: https://arxiv.org/abs/2302.09354 (Kie Seng Nge, From Homological Algebra to Topology via Type B
Zigzag Algebra and Heisenberg Algebra, PhD thesis; chapter A Graded Fock Vector for a Crossingless
Matching, section Crossingless Matching to Algebra, the lemma labelled perm)

> where [n] := (1 − t^n)/(1 − t) = 1 + t + t^2 + ⋯ + t^{n−1}, [n]! := ∏_{j=1}^{n} [j] [...]
> [y over z] := [y]!/([y]![y − z]!) = (1 − t^y)(1 − t^{y−1}) ⋯ (1 − t^{y−z+1}) / ((1 − t)(1 − t^2) ⋯ (1 − t^z)).
> Lemma. Suppose ω ∈ S_n. Then,
> [j_1 + j_2 + ⋯ + j_n over j_n] ⋯ [j_1 + j_2 over j_2] [j_1 over j_1]
> = [j_ω(1) + j_ω(2) + ⋯ + j_ω(n) over j_ω(n)] ⋯ [j_ω(1) + j_ω(2) over j_ω(2)] [j_ω(1) over j_ω(1)].

(The first denominator [y]! in the quoted definition is a typo for [z]!, as the second expression and the
proof of the lemma, which uses [r over s] = [r]!/([s]![r − s]!), show.)

What is stated: the lemma, for every n, every sequence (j_1, …, j_n) of natural numbers and every
permutation ω of {1, …, n}: the product over k = 1, …, n of the Gaussian polynomials
[j_1 + ⋯ + j_k over j_k] does not change when (j_1, …, j_n) is replaced by (j_ω(1), …, j_ω(n)).

Conventions: the Gaussian polynomials are computed in the field `RatFunc ℚ` of rational functions in
one variable t = `RatFunc.X` over ℚ (they are polynomials in ℤ[t], and ℤ[t] embeds in `RatFunc ℚ`, so
the identity there is the identity of the thesis). `qint n` = [n] = 1 + t + ⋯ + t^{n−1},
`qfact n` = [n]! = [1][2]⋯[n] (empty product 1 for n = 0), `gauss y z` = [y]!/([z]![y − z]!); it is only
used with z ≤ y, and all the q-factorials are nonzero in `RatFunc ℚ`, so `/` is the genuine division.
The indices 1, …, n are `Fin n` (0-based); the partial sum j_1 + ⋯ + j_k is the sum of `j i` over the
`i : Fin n` with `i ≤ k`, and the permuted sequence is `j ∘ ω`.
-/

namespace OMA.S_arxiv_2302_09354

/-- The quantum integer `[n] = 1 + t + ⋯ + t^(n-1)` in `ℚ(t)`. -/
noncomputable def qint (n : ℕ) : RatFunc ℚ := ∑ i ∈ Finset.range n, RatFunc.X ^ i

/-- The quantum factorial `[n]! = [1][2]⋯[n]`. -/
noncomputable def qfact (n : ℕ) : RatFunc ℚ := ∏ i ∈ Finset.range n, qint (i + 1)

/-- The Gaussian polynomial `[y over z] = [y]! / ([z]! [y - z]!)`. -/
noncomputable def gauss (y z : ℕ) : RatFunc ℚ := qfact y / (qfact z * qfact (y - z))

/-- `∏_{k=1}^{n} [j_1 + ⋯ + j_k over j_k]`. -/
noncomputable def gaussProd (n : ℕ) (j : Fin n → ℕ) : RatFunc ℚ :=
  ∏ k : Fin n, gauss (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j i) (j k)

theorem main : ∀ (n : ℕ) (j : Fin n → ℕ) (ω : Equiv.Perm (Fin n)),
    gaussProd n j = gaussProd n (j ∘ ω) := by
  sorry

end OMA.S_arxiv_2302_09354
