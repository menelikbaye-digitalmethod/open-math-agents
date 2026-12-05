import Mathlib

/-!
# Diagonal decomposition of the partial sums of a triangular array

Source: https://arxiv.org/abs/2006.08171 (Safari Mukeru, On the convergence of series of dependent
random variables, proof of Lemma 1 (label lemma11), Section 3.1)

> Then we decompose the sequence $(X_1, X_1+X_2, \ldots, X_1+ X_2+\ldots+X_N)$ into a sum
> $s_{1,N} + s_{2,N} + \ldots+ s_{N,N}$ where [...] In general
> $$s_{n,N} = \left(0, 0, \ldots, 0, a_{n,1}Z_1, a_{n,1}Z_1+ a_{n+1,2}Z_2, \ldots,
> a_{n,1}Z_1+ a_{n+1,2}Z_2+ \ldots + a_{N,N-n+1}Z_{N-n+1}\right)$$
> (there are $n-1$ zeros in front). [...] Then
> $\|(X_1, X_1+X_2, \ldots, X_1+X_2+\ldots+X_N)\|_\infty = \|s_{1,N} + s_{2,N} + \ldots+ s_{N,N}\|_\infty
> \leq \|s_{1,N}\|_\infty + \ldots + \|s_{N,N}\|_\infty$
> That is,
> $$\sup_{1\leq n \leq N}\|X_1 + X_2 + \ldots + X_n\| \leq \sum_{n=1}^N\|s_{n,N}\|_\infty$$

Here $X_n = a_{n,1} Z_1 + \ldots + a_{n,n} Z_n$ with complex coefficients $a_{n,k}$ and
$Z_1, Z_2, \ldots$ random vectors in a Hilbert space, and $\|\cdot\|_\infty$ is the maximum norm on
$N$-tuples of vectors.

What is stated: the deterministic (pathwise) part of the proof of Lemma 1, for every N ≥ 1:
(i) the decomposition: for every 1 ≤ i ≤ N, the i-th partial sum X_1 + ... + X_i equals the sum
over n = 1, ..., N of the i-th entry of s_{n,N}; and (ii) the displayed inequality
sup_{1 ≤ i ≤ N} ‖X_1 + ... + X_i‖ ≤ Σ_{n=1}^N ‖s_{n,N}‖_∞. Both hold for each sample point ω, so
the random vectors Z_k are replaced by arbitrary vectors z_k (the values Z_k(ω)), and the
Hilbert space by an arbitrary complex normed space (a Hilbert space is a special case).
Independence, symmetry and Lévy's inequality, used afterwards in the paper to bound the
expectations, are not part of this statement.

Conventions: indices start at 1 as in the paper (`Finset.Icc 1 n`); the i-th entry of s_{n,N}
is Σ_{k=1}^{i−n+1} a_{n+k−1,k} z_k, written with natural subtraction `i + 1 - n`, so that it is
the empty sum 0 for the n − 1 leading entries i < n; norms are taken in `NNReal` (`‖·‖₊`), so the
supremum over `Finset.Icc 1 N` is `Finset.sup` (the maximum, since N ≥ 1).
-/

namespace OMA.S_arxiv_2006_08171

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℕ → ℕ → ℂ) (z : ℕ → E) (N : ℕ),
      1 ≤ N →
      (∀ i ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
            ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k) ∧
      (Finset.Icc 1 N).sup (fun i => ‖∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k‖₊) ≤
        ∑ n ∈ Finset.Icc 1 N,
          (Finset.Icc 1 N).sup
            (fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) := by
  sorry

end OMA.S_arxiv_2006_08171
