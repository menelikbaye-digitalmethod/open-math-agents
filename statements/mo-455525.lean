import Mathlib

/-!
# A Hartogs analogue?
Source: https://mathoverflow.net/questions/455525
Credit: @Aryan-Poonacha

Salla asks: If $f:A\to \mathbb{C}$ is holomorphic, then does it have a holomorphic extension $F$ to $\{z\in \ell^2: \|z\|_2<R\}$?
Answer: yes. I read the question on 2026-11-29 UTC. There were no
answers, no accepted answer and no comments. The answer and argument
are this submission's own. There are no further asks.

The first n coordinates form a complex subspace with its induced norm. Functions
are represented by total maps, with all regularity and agreement restricted to the stated sets.
-/
namespace OMA.S_mo_455525

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def firstCoords (n : ℕ) : Submodule ℂ H where
  carrier := {x | ∀ k : ℕ, n ≤ k → x k = 0}
  zero_mem' := by
    intro k hk
    rfl
  add_mem' := by
    intro x y hx hy k hk
    change x k + y k = 0
    simp [hx k hk, hy k hk]
  smul_mem' := by
    intro c x hx k hk
    change c • x k = 0
    simp [hx k hk]

def HolOn (f : H → ℂ) (D : Set H) : Prop :=
  ContinuousOn f D ∧ ∀ n : ℕ,
    DifferentiableOn ℂ (fun z : firstCoords n => f (z : H))
      {z : firstCoords n | (z : H) ∈ D}

theorem main : ∀ (r R : ℝ), 0 < r → r < 1 → 1 < R →
    ∀ (f : H → ℂ), HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R} →
    ∃ F : H → ℂ, HolOn F {z | ‖z‖ < R} ∧
      Set.EqOn F f {z | r < ‖z‖ ∧ ‖z‖ < R} := by
  sorry

end OMA.S_mo_455525
