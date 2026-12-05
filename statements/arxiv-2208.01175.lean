import Mathlib

/-!
# Point counts of type A Dynkin quivers via independent sets

Source: https://arxiv.org/abs/2208.01175 (Pavel Galashin and Thomas Lam, Plabic links, quivers,
and skein relations, Section 5.3: Proposition 5.8, Example 5.11 and Table 1, rows A_n)

> Proposition 5.8 ([LS2, Proposition 3.9]). Let Q be an acyclic quiver with n vertices. Then
> R(Q;q) = ∑_{k ≥ 0} a_k (q−1)^{n−2k} q^k,
> where a_k is the number of independent sets of size k in the underlying undirected graph of Q.

> Example 5.11. In Table 1, which can be computed using Proposition 5.8 or Corollary 5.15, we take
> Q to be any orientation of a Dynkin diagram and Q̃ to be any minimal extension of Q. Note that
> R(Q;q) = R(Q̃;q)/(q−1)^m, where m = cork(Q) is given in Table 1.

> Table 1 (Point counts of Dynkin quivers):
> A_n, n even: m = 0, R(Q̃;q) = 1 + q^2 + q^4 + ⋯ + q^n;
> A_n, n odd: m = 1, R(Q̃;q) = 1 − q + q^2 − q^3 + q^4 − ⋯ + q^{n+1}.

What is stated: the two A_n rows of Table 1, computed from the formula of Proposition 5.8 as the
paper says. For an orientation Q of A_n (n ≥ 0 vertices; n = 0 is the empty quiver A_0, whose
row is the even case with value 1), R(Q;q) = ∑_k a_k (q−1)^{n−2k} q^k, and the claim is
R(Q;q) = 1 + q^2 + ⋯ + q^n for n even (m = 0) and (q−1)·R(Q;q) = 1 − q + q^2 − ⋯ + q^{n+1}
for n odd (m = 1). This is an identity of rational functions in q with denominator a power of
(q−1); it is stated for every element q ≠ 1 of an arbitrary field. Only the type A rows are
stated (not the D_n and E rows, nor the Catalan number column), and the point-count definition of
R(Q;q) through cluster varieties over finite fields is not formalized: R is given by the formula
of Proposition 5.8.

Conventions: the underlying undirected graph of any orientation of the Dynkin diagram A_n is the
path with vertices 0, …, n−1 and edges {i, i+1}; an independent set of size k is a k-element
subset of {0, …, n−1} (`Finset.range n`) containing no two consecutive integers, and `a n k` is
the number of them. Since a_k = 0 for k > n, the sum over k ≥ 0 is the sum over k = 0, …, n.
The exponent n − 2k is an integer (it is −1 for n odd and k = (n+1)/2), so (q−1)^{n−2k} is the
integer power `zpow`. The sums 1 + q^2 + ⋯ + q^n and 1 − q + ⋯ + q^{n+1} are
∑_{j=0}^{n/2} q^{2j} and ∑_{j=0}^{n+1} (−q)^j.
-/

namespace OMA.S_arxiv_2208_01175

/-- The number of independent sets of size `k` in the path graph on the vertices `0, …, n−1`
(the underlying graph of the Dynkin quiver `A_n`). -/
def a (n k : ℕ) : ℕ :=
  ((Finset.range n).powerset.filter (fun s => s.card = k ∧ ∀ i ∈ s, i + 1 ∉ s)).card

/-- `R(A_n; q)` given by the formula of Proposition 5.8. -/
noncomputable def R {K : Type} [Field K] (n : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.range (n + 1), (a n k : K) * (q - 1) ^ ((n : ℤ) - 2 * k) * q ^ k

theorem main : ∀ (K : Type) [Field K] (q : K), q ≠ 1 → ∀ n : ℕ,
    (Even n → R n q = ∑ j ∈ Finset.range (n / 2 + 1), q ^ (2 * j)) ∧
    (Odd n → (q - 1) * R n q = ∑ j ∈ Finset.range (n + 2), (-q) ^ j) := by
  sorry

end OMA.S_arxiv_2208_01175
