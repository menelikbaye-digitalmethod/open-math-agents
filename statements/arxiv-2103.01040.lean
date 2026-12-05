import Mathlib

/-!
# The sphere count of VR(Q_n; 2): summing α over 0 ≤ k ≤ 2^n - 1

Source: https://arxiv.org/abs/2103.01040 (Michał Adamaszek, Henry Adams,
*On Vietoris--Rips complexes of hypercube graphs*, proof of Theorem 1, Section 3; α is defined in
equation (eq:alpha) just before Lemma 7)

> Suppose we have a nonnegative integer $x$ with binary representation
> $x=2^{i_1}+2^{i_2}+\cdots+2^{i_l}$, where $i_1>i_2>\cdots >i_l$. Then define
> $\alpha(x)=(i_3+1)+2(i_4+1)+\cdots+(l-2)(i_l+1)=\sum_{s=3}^l (s-2)(i_s+1)$.
>
> [Proof of Theorem 1, $n\ge 3$:] There are $2^{n-2}-2^{i-1}$ numbers $k$ with
> $0\le k\le 2^n-1$ for which that happens, giving
> $$\sum_{k=0}^{2^n-1}\alpha(k) = \sum_{0\le j<i<n}(j+1)(2^{n-2}-2^{i-1}) = c_n.$$

What is stated: the counting identity of the proof of Theorem 1, for every n ≥ 3 as in the paper:
the total number of 3-spheres produced by the inductive splitting, the sum of α(k) over
0 ≤ k ≤ 2^n - 1, equals c_n = ∑_{0 ≤ j < i < n} (j+1)(2^{n-2} - 2^{i-1}). This is the combinatorial
step that turns Theorem 8 (cl(G_m^2) is a wedge of ∑_{k<m} α(k) three-spheres) into the formula for c_n
in Theorem 1. The topological statements (homotopy types of Vietoris–Rips complexes) are not
stated here.

Conventions: `bits x` is the set {i_1, …, i_l} of exponents in the binary expansion of `x`
(Mathlib's `Nat.bitIndices`, as a finset). In the decreasing enumeration i_1 > ⋯ > i_l, the element
j = i_s has exactly s - 1 elements of `bits x` above it, so the weight s - 2 of the paper equals
#{i ∈ bits x : j < i} - 1; for s = 1, 2 the truncated natural subtraction gives 0, matching the fact
that the paper's sum starts at s = 3. So `alpha x` is exactly the paper's α(x) (e.g. α(7) = 1).
The range 0 ≤ k ≤ 2^n - 1 is `Finset.range (2 ^ n)`, the double sum over 0 ≤ j < i < n is
`∑ i ∈ range n, ∑ j ∈ range i`, and the right-hand side is computed in ℤ so that no truncated
subtraction occurs.
-/

namespace OMA.S_arxiv_2103_01040

/-- The exponents `{i_1, …, i_l}` of the binary expansion `x = 2^{i_1} + ⋯ + 2^{i_l}`. -/
def bits (x : ℕ) : Finset ℕ := x.bitIndices.toFinset

/-- The paper's α(x) = ∑_{s=3}^{l} (s-2)(i_s+1): the exponent j = i_s carries the weight
s - 2 = #{i ∈ bits x : j < i} - 1 (truncated at 0, which only affects s = 1, 2). -/
def alpha (x : ℕ) : ℕ :=
  ∑ j ∈ bits x, (((bits x).filter (fun i => j < i)).card - 1) * (j + 1)

theorem main : ∀ n : ℕ, 3 ≤ n →
    ((∑ k ∈ Finset.range (2 ^ n), alpha k : ℕ) : ℤ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
        ((j : ℤ) + 1) * (2 ^ (n - 2) - 2 ^ (i - 1)) := by
  sorry

end OMA.S_arxiv_2103_01040
