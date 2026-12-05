import Mathlib

/-!
# The q-analog of Kostant's partition function on a sum of consecutive simple roots

Source: https://arxiv.org/abs/1905.10319, Lemma 5.1 (Pamela E. Harris, Margaret Rahmoeller,
Lisa Schneider and Anthony Simpson, "When is the q-multiplicity of a weight a power of q?")

For a weight μ, the q-analog of Kostant's partition function is the polynomial
℘_q(μ) = c_0 + c_1 q + ... + c_k q^k, where c_j is the number of ways to write μ as a sum of
exactly j positive roots. Lemma 5.1 (Section 5.2, type B_r): if 1 ≤ i < j ≤ r, then

  ℘_q(α_i + α_{i+1} + ... + α_j) = q (1 + q)^(j - i).

Modelling notes.
* Elements of the root lattice with nonnegative coordinates are written in the basis of simple
  roots α_1, ..., α_r as functions `Fin r → ℕ` (the index `t : Fin r` stands for α_{t+1}).
* The positive roots of B_r, with ε_a - ε_{a+1} = α_a for a < r and ε_r = α_r, are
  ε_a - ε_b = α_a + ... + α_{b-1} and ε_a = α_a + ... + α_r (together: all sums of consecutive
  simple roots), and ε_a + ε_b = α_a + ... + α_{b-1} + 2 (α_b + ... + α_r) for a < b.
* A way of writing μ as a sum of exactly k positive roots is a multiset of k positive roots with
  sum μ. A positive root has at least one positive coordinate, so such a multiset has at most
  `∑ t, μ t` elements, and the sum defining `kostantQ` loses no terms.
* The roots of the second kind cannot occur in a decomposition of α_i + ... + α_j, so the same
  identity holds in type A_r; the statement below is the one of the paper, in type B_r.

This is a lemma proved in the paper; the conjecture of the paper (that the q-multiplicity of every
multiplicity one pair of weights is a power of q) is not what is stated here.
-/

namespace OMA.S_arxiv_1905_10319

/-- `x`, in simple root coordinates, is a positive root of the root system of type B_r: either
a sum of consecutive simple roots α_a + ... + α_b, or α_a + ... + α_{b-1} + 2 (α_b + ... + α_r)
with a < b. -/
def IsPositiveRoot (r : ℕ) (x : Fin r → ℕ) : Prop :=
  (∃ a b : Fin r, a ≤ b ∧ x = fun t => if a ≤ t ∧ t ≤ b then 1 else 0) ∨
  (∃ a b : Fin r, a < b ∧ x = fun t => if b ≤ t then 2 else if a ≤ t then 1 else 0)

/-- The number of ways to write `μ` as a sum of exactly `k` positive roots of B_r. -/
noncomputable def kostantCount (r : ℕ) (μ : Fin r → ℕ) (k : ℕ) : ℕ :=
  Nat.card {s : Multiset (Fin r → ℕ) //
    (∀ x ∈ s, IsPositiveRoot r x) ∧ s.sum = μ ∧ Multiset.card s = k}

/-- The q-analog of Kostant's partition function of B_r at `μ`, as a polynomial in q. -/
noncomputable def kostantQ (r : ℕ) (μ : Fin r → ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (∑ t, μ t + 1), Polynomial.monomial k (kostantCount r μ k)

theorem main : ∀ (r : ℕ) (i j : Fin r), i < j →
    kostantQ r (fun t => if i ≤ t ∧ t ≤ j then 1 else 0) =
      Polynomial.X * (1 + Polynomial.X) ^ ((j : ℕ) - (i : ℕ)) := by
  sorry

end OMA.S_arxiv_1905_10319
