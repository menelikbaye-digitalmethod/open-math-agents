import Mathlib
/-!
# maximum variance unfolding
Source: https://mathoverflow.net/questions/52635
Credit: @Aryan-Poonacha
Is there an analytical solution to the following problem:
find the configuration of $n$ vectors $X_1, \ldots, X_n \in \mathbb{R}^n$ that maximizes the weighted sum
$$ V(X_1, \ldots, X_n) = \pi_1 \|X_1\|^2 + \ldots + \pi_n \| X_n\|^2 $$
under the constraints $\|X_{i+1}-X_i\| \leq d_i$ for $i=1, 2, \ldots, n-1$ and $\sum_i \pi(i) X_i = 0$.
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
Left out: The motivating formulation in terms of reversible Markov chains and their jump intensities.
We index n + 1 vertices and n edge lengths from zero. The weights may have any positive total.
-/
namespace OMA.S_mo_52635

open scoped BigOperators

theorem main : ∀ {n : ℕ} (w : Fin (n + 1) → ℝ) (d : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hd : ∀ j, 0 ≤ d j),
    let s : Fin (n + 1) → ℝ := Fin.partialSum d
    let c : ℝ := (∑ i, w i * s i) / (∑ i, w i)
    let e : EuclideanSpace ℝ (Fin (n + 1)) :=
      EuclideanSpace.single 0 (1 : ℝ)
    let X : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun i => (s i - c) • e
    let feasible : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → Prop :=
      fun Y => (∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) ∧
        (∑ i, w i • Y i) = 0
    let V : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ :=
      fun Y => ∑ i, w i * ‖Y i‖ ^ 2
    feasible X ∧ V X = (∑ i, w i * (s i - c) ^ 2) ∧
      ∀ Y, feasible Y → V Y ≤ V X := by
  sorry

end OMA.S_mo_52635
