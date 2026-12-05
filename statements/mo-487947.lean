import Mathlib

/-!
# MathOverflow 487947: Is there a Fabry gap theorem for Dirichlet series?

Source: https://mathoverflow.net/questions/487947
Credit: @YevhenDiachenko0

The post asks for a gap theorem for Dirichlet series `f(s) = ∑ a_n / λ_n^s` (`a_n` complex,
`λ_n` positive integers): if the `λ_n` grow fast enough, `f` cannot be extended beyond its
half plane of convergence. The one precise claim it puts forward (and calls a conjecture) is
that `λ_n^{1/n} → ∞` is sufficient. The theorem below is that conjecture.

Conventions. The frequencies are strictly increasing positive integers (indexed from `0`; the
post writes `n ≥ 1`, which does not matter for the growth condition). Convergence of the
Dirichlet series means convergence of its partial sums in the given order. `σ` is the abscissa
of convergence: the series converges for `Re s > σ` and diverges for `Re s < σ`. An extension
beyond the half plane is a holomorphic function on a connected open set strictly containing
`{Re s > σ}` that agrees with the sum of the series on that half plane.
-/

namespace OMA.S_mo_487947

open Filter Topology

/-- Partial sums of the Dirichlet series `∑ a_n λ_n^{-s}`. -/
noncomputable def partialSum (a : ℕ → ℂ) (lam : ℕ → ℕ) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * ((lam n : ℂ) ^ (-s))

theorem main : ∀ (a : ℕ → ℂ) (lam : ℕ → ℕ) (σ : ℝ), (∀ n, 0 < lam n) → StrictMono lam →
    Tendsto (fun n : ℕ => ((lam n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop →
    (∀ s : ℂ, σ < s.re → ∃ l, Tendsto (partialSum a lam s) atTop (𝓝 l)) →
    (∀ s : ℂ, s.re < σ → ¬ ∃ l, Tendsto (partialSum a lam s) atTop (𝓝 l)) →
    ¬ ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ IsConnected U ∧ {s : ℂ | σ < s.re} ⊂ U ∧
      DifferentiableOn ℂ F U ∧
      ∀ s : ℂ, σ < s.re → Tendsto (partialSum a lam s) atTop (𝓝 (F s)) := by
  sorry

end OMA.S_mo_487947
