import Mathlib

/-!
# Gaussian binomial coefficients as weighted faces of a simplex

Source: https://mathoverflow.net/questions/242765

Question (MathOverflow 242765, "What is known about the q-analogue of the simplex?"). Give the
vertices of the simplex on `n` vertices weights `1, q, q^2, …, q^{n-1}`, and give weight `1/q` to
each edge. The weight of a face is the product of the weights of its vertices and its edges. The
asker claims that the Gaussian binomial coefficient `[n choose k]_q` is the total weight of the
faces with `k` vertices, and asks whether this interpretation is known.

`main` states the claimed identity.

Translation choices:
* Vertices are `0, 1, …, n-1` with vertex `i` of weight `q^i`; a face with `k` vertices is a
  `k`-subset `S` of `{0, …, n-1}`. All `k.choose 2` pairs of its vertices are edges, so its weight is
  `q^{∑_{i ∈ S} i} · q^{-(k choose 2)}`. The identity is stated after multiplying by
  `q^{(k choose 2)}`, as an identity of integer polynomials in `q`.
* The Gaussian binomial coefficient is defined by the `q`-Pascal rule
  `[n+1, k+1] = [n, k] + q^{k+1} [n, k+1]`, `[n, 0] = 1`, `[0, k+1] = 0`.
-/

namespace OMA.S_mo_242765

open Polynomial

/-- The Gaussian binomial coefficient `[n choose k]_q`, by the `q`-Pascal rule. -/
noncomputable def gauss : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gauss n k + X ^ (k + 1) * gauss n (k + 1)

/-- The total weight of the `k`-vertex faces is `[n choose k]_q`. -/
theorem main : ∀ n k : ℕ,
    ∑ S ∈ (Finset.range n).powersetCard k, (X : ℤ[X]) ^ (∑ i ∈ S, i) =
      X ^ (k.choose 2) * gauss n k := by
  sorry

end OMA.S_mo_242765
