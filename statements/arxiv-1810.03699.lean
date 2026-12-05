import Mathlib

/-!
# The Kronecker F-polynomials are the partition functions of the row pyramids

Source: https://arxiv.org/abs/1810.03699 (Grace Zhang, Stable Cluster Variables, Proposition 3.5,
with the recurrence of Lemma 3.1 and Definitions 3.2 and 3.3)

> Lemma 3.1. F-polynomials for the framed Kronecker quiver with mutation sequence (0,1,0,1,...)
> obey the following recurrence: F_0 = 1, F_1 = y_0 + 1,
> F_k F_{k−2} = y_0^k y_1^{k−1} + F_{k−1}^2 for k ≥ 2.
>
> Definition 3.2. Let the row pyramid of length k, R_k, be the two-layer arrangement of stones with
> k white stones on the top layer and k−1 black stones on the bottom layer.
>
> Definitions 3.3. A partition of R_k is a stable configuration achieved by removing stones from
> R_k. By stable, we mean that if a stone is removed, then any stone lying on top of it must also
> be removed. For any partition P of R_k, its weight is
> weight(P) = y_0^(# white stones removed) y_1^(# black stones removed).
>
> Proposition 3.5. F_k is the following generating function, or partition function, for R_k:
> F_k = ∑_{Partitions P of R_k} weight(P).

What is stated: Proposition 3.5, with the F-polynomials F_k characterized by the recurrence of
Lemma 3.1 (the cluster-algebra definition of F-polynomials through quiver mutation is not
formalized here). Since ℤ[y_0, y_1] is an integral domain and the polynomials involved are nonzero,
that recurrence determines the sequence uniquely. `main` states (1) the partition functions of the
row pyramids satisfy the recurrence F_k F_{k−2} = y_0^k y_1^{k−1} + F_{k−1}^2 for k ≥ 2 (this is
how the paper proves the proposition, and it shows that the hypotheses below can be met), and
(2) every sequence F_0, F_1, … of polynomials with F_0 = 1, F_1 = y_0 + 1 and this recurrence is
equal, term by term, to the sequence of partition functions of R_0, R_1, R_2, ….

Conventions:
* y_0, y_1 are the variables `X 0`, `X 1` of `MvPolynomial (Fin 2) ℤ`.
* In R_k the white stones are numbered 0, …, k−1 and the black stones 0, …, k−2; black stone i lies
  under the two neighbouring white stones i and i+1 (as in the pictures of Definition 3.2), and no
  stone lies on top of a white stone. A partition is a pair (W, B) of sets of removed white and
  black stones, W ⊆ {0, …, k−1}, B ⊆ {0, …, k−2}, such that every i ∈ B has i ∈ W and i+1 ∈ W.
  For k = 0 (with F_0 = 1) R_0 is empty and has only the empty partition.
-/

namespace OMA.S_arxiv_1810_03699

open MvPolynomial Finset

/-- The partitions of the row pyramid `R_k`: pairs (removed white stones, removed black stones),
where removing black stone `i` requires removing the white stones `i` and `i + 1` on top of it. -/
def partitions (k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((range k).powerset ×ˢ (range (k - 1)).powerset).filter
    (fun p => ∀ i ∈ p.2, i ∈ p.1 ∧ i + 1 ∈ p.1)

/-- `weight (W, B) = y_0 ^ #W * y_1 ^ #B`. -/
noncomputable def weight (p : Finset ℕ × Finset ℕ) : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ p.1.card * X 1 ^ p.2.card

/-- The partition function of `R_k`: the sum of the weights of its partitions. -/
noncomputable def partitionFunction (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ p ∈ partitions k, weight p

theorem main :
    (∀ k ≥ 2, partitionFunction k * partitionFunction (k - 2) =
        X 0 ^ k * X 1 ^ (k - 1) + partitionFunction (k - 1) ^ 2) ∧
    ∀ F : ℕ → MvPolynomial (Fin 2) ℤ, F 0 = 1 → F 1 = X 0 + 1 →
      (∀ k ≥ 2, F k * F (k - 2) = X 0 ^ k * X 1 ^ (k - 1) + F (k - 1) ^ 2) →
      ∀ k, F k = partitionFunction k := by
  sorry

end OMA.S_arxiv_1810_03699
