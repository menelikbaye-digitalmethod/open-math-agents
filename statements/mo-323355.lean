import Mathlib

/-!
# Shattering with sinusoids

Source: https://mathoverflow.net/questions/323355
Credit: @Aryan-Poonacha

The question: let d >= 2 and K some positive integer. The ask stated here, quoted:
`Consider distinct points $\theta_1, \ldots, \theta_K\in \mathbb{T}^d$ and
(not necessarily distinct) $z_1, \ldots, z_K \in \{-1,1\}$ such that
$\sum\limits_{i=1}^K z_i = 0$, does there exist an eigenfunction of the Laplacian
$f: \mathbb{T}^d \to \mathbb{R}$ such that $sgn(f(\theta_i)) = z_i$ for all $i$?`
Answer given by this submission: no. `main` is the claim as asked, for every d >= 2,
every positive K, all distinct points and all such signs; the submitted proof is a
disproof of `main`.
Asks left out: none.

The question had no posted answer when read on 2026-11-29 UTC. The comments were read
on 2026-11-29. No comment gives the negative answer or the parity-and-shift argument
formalized by the proof. The answer and the proof are this submission's own. One
comment links a cross-post on Mathematics Stack Exchange, question 3114795.

Reading choices:
* The torus T^d is `Fin d → Real.Angle`, with `Real.Angle` the circle R / 2 pi Z of
  Mathlib.
* Mathlib has no Laplacian on the torus. The real eigenfunctions of the Laplacian on
  the flat torus are exactly the nonzero finite sums of
  a_k cos(k.x) + b_k sin(k.x) over integer frequency vectors k with one common value
  n of |k|^2, where the eigenvalue is -n. This classical description is taken as the
  definition below; it matches the title of the question, which speaks of sinusoids.
* sgn is `Real.sign`, and the z_i are real numbers equal to 1 or -1.
-/

namespace OMA.S_mo_323355

/-- Real eigenfunctions of the Laplacian on the torus `(ℝ / 2πℤ)^d`: the nonzero finite real
combinations of `cos (k · x)` and `sin (k · x)` over integer vectors `k` with a common value `n`
of `|k|^2`. -/
def IsLaplaceEigenfunction (d : ℕ) (f : (Fin d → Real.Angle) → ℝ) : Prop :=
  (∃ x, f x ≠ 0) ∧
  ∃ (n : ℕ) (S : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → ℝ),
    (∀ k ∈ S, ∑ l, (k l) ^ 2 = (n : ℤ)) ∧
    ∀ x : Fin d → Real.Angle, f x = ∑ k ∈ S, (a k * Real.Angle.cos (∑ l, k l • x l) +
      b k * Real.Angle.sin (∑ l, k l • x l))

theorem main : ∀ d : ℕ, 2 ≤ d → ∀ K : ℕ, 0 < K →
    ∀ (θ : Fin K → Fin d → Real.Angle) (z : Fin K → ℝ),
    Function.Injective θ → (∀ i, z i = 1 ∨ z i = -1) → ∑ i, z i = 0 →
    ∃ f : (Fin d → Real.Angle) → ℝ, IsLaplaceEigenfunction d f ∧
      ∀ i, Real.sign (f (θ i)) = z i := by
  sorry

end OMA.S_mo_323355
