import Mathlib

/-!
# Few large gaps in a sorted sequence in [0, 1]

Source: https://arxiv.org/abs/1803.03469 (Devavrat Shah, Dogyoon Song, Deconvolution with Unknown Error
Distribution Interpreted as Blind Isotonic Regression, appendix Supplement 1 to the proof of Theorem
thm:ensure_condition, proof of Lemma lem:T_large, the claim on the size of the set S_{i'})

> Now, we define a set
> $\cS_{i'} := \{ k \in [ | \cB_{i'} \cap J | -1 ] ~|~
> | \hat{q}_{\marg}( \sigma_{i'}^{-1}(k+1) ) - \hat{q}_{\marg}( \sigma_{i'}^{-1}(k) ) |
> > \frac{1}{\sqrt{|\cB_{i'} \cap J | }} \}.$
> It is easy to verify that $| \cS_{i'} | \leq \lfloor \sqrt{| \cB_{i'} \cap J |} \rfloor$ because
> $\hat{q}_{\marg}( \sigma_{i'}^{-1}(k) )$ is increasing with respect to $k$ and
> $\hat{q}_{\marg}( \sigma_{i'}^{-1}(k) ) \in [0,1]$ for all $k \in [ | \cB_{i'} \cap J | ]$.

What is stated: the claim |S_{i'}| ≤ ⌊√N⌋ (N = |B_{i'} ∩ J|), for an arbitrary sequence with exactly the two
properties the paper invokes: q(k) = q̂(σ^{-1}(k)), k = 1, …, N, is nondecreasing in k and lies in [0, 1].
The paper's sorted estimated quantiles are one instance; nothing else about them is used.

Conventions: [n] = {1, …, n}, so [N − 1] is `Finset.Icc 1 (N - 1)` (empty when N ≤ 1, matching natural
subtraction). The sequence is a function q : ℕ → ℝ of which only the values at 1, …, N matter;
"increasing" is taken in the weak sense (sorting allows ties). √ is `Real.sqrt`, ⌊·⌋ on a nonnegative
real is `Nat.floor`.
-/

namespace OMA.S_arxiv_1803_03469

theorem main : ∀ (N : ℕ) (q : ℕ → ℝ),
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ N → q i ≤ q j) →
    (∀ k, 1 ≤ k → k ≤ N → 0 ≤ q k ∧ q k ≤ 1) →
    ((Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)).card ≤ ⌊Real.sqrt N⌋₊ := by
  sorry

end OMA.S_arxiv_1803_03469
