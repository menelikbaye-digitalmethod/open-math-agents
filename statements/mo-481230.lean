import Mathlib

/-!
# Existence of a sequence of real numbers

Source: https://mathoverflow.net/questions/481230
Credit: @Aryan-Poonacha

The question defines
g_{c;k}(z) := 2 (c-z-1)^(k+2) / ((k+1)(k+2)) + (1/2) (-c+z+2)^2 z^k
  + (-2 c (k+2) + 4 k + 6) / ((k+1)(k+2)) + 2 z / (k+1).
The ask stated here, quoted: `Do there exist $c\in(1,3/2)$ and a sequence $(a_k)_{k=0}^\infty$ of
real numbers such that $$\sum_{k=0}^\infty a_k g_{c;k}(z)=1\quad\text{and}\quad
\sum_{k=0}^\infty a_k z^k\ge0$$ for all $z\in(0,1)$?`
Answer given by this submission: no. `main` is the existence claim as asked; the submitted proof is
a disproof of `main`.
Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choice, standard: each infinite series is the limit of its partial sums over k < n, in
increasing order of k. So the first condition says the partial sums tend to 1, and the second says
the partial sums tend to some s with s >= 0.
-/

namespace OMA.S_mo_481230

/-- The function `g_{c;k}` of the question. -/
noncomputable def g (c : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  2 * (c - z - 1) ^ (k + 2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
  (1 / 2 : ℝ) * (-c + z + 2) ^ 2 * z ^ k +
  (-2 * c * ((k : ℝ) + 2) + 4 * (k : ℝ) + 6) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
  2 * z / ((k : ℝ) + 1)

theorem main : ∃ (c : ℝ) (a : ℕ → ℝ), c ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k * g c k z)
        Filter.atTop (nhds (1 : ℝ)) ∧
      ∃ s : ℝ, 0 ≤ s ∧
        Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k * z ^ k)
          Filter.atTop (nhds s) := by
  sorry

end OMA.S_mo_481230
