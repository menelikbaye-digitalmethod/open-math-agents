import Mathlib

/-!
# Rate of uniform approximation by piecewise constant functions

Source: https://mathoverflow.net/questions/431487

The first question reads:

At what rate can $\mathcal{H}^{(m,n,N)}$ approximate continuous functions? I am looking for a rate $r>0$ such that for every sufficiently large $N$, and for every uniformly continuous $f:[-M,M]^n\rightarrow \mathbb{R}^m$ with modulus of continuity $\omega$,
$$
\inf_{h\in \mathcal{H}^{(m,n,N)}}\, \sup_{x\in [-M,M]^n}\, \|h(x)-f(x)\|_2 < cN^{-r}
$$
where $c$ may depend on $M,m,n,\omega$ but is independent of $f$ and $N$.

I leave out the second question about smoother functions.

The boxes are closed and may overlap. A strict bound on the infimum of uniform
errors is equivalent to some box sum having a uniform error bound below the target.
The question had no accepted answer on 2026-11-29 UTC. The answer and proof are
this submission's own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_431487

def cube (M : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (-M) M}

noncomputable def boxSum {m n N : ℕ} (a b : Fin N → Fin n → ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  exact ∑ j, if ∀ i, x i ∈ Set.Icc (a j i) (b j i) then k j else 0

theorem main : ¬ (∀ M : ℝ, 0 < M → ∀ m n : ℕ, 0 < m → 0 < n →
    ∃ r : ℝ, 0 < r ∧ ∀ ω : ℝ → ℝ, ω 0 = 0 → MonotoneOn ω (Set.Ici 0) →
      ContinuousWithinAt ω (Set.Ici 0) 0 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → 0 < N → ∀ f : ↥(cube M n) → EuclideanSpace ℝ (Fin m),
      UniformContinuous f → (∀ x y, dist (f x) (f y) ≤ ω (dist x y)) →
      ∃ (a b : Fin N → Fin n → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ),
        δ < c * (N : ℝ) ^ (-r) ∧ ∀ x : ↥(cube M n), ‖boxSum a b k x.val - f x‖ ≤ δ) := by
  sorry

end OMA.S_mo_431487
