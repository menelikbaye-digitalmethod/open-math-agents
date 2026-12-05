import Mathlib
/-!
# Time-dependent quantum dynamics as dynamical system and ergodic therorems
Source: https://mathoverflow.net/questions/442830
Credit: @Aryan-Poonacha
My question is: does this constitute an example of a dynamical system?
No in general for the stated one-parameter action. I read the question,
the answer and the displayed comments on 2026-11-29 UTC. There was no
accepted answer. The asker nervxxx identified the semigroup obstruction
(2023-03-16). Carlo Beenakker explained the two-time composition law in
his answer that day. Only the Lean formalization of the answer is this
submission's own; the explicit two-level counterexample is supplied here.
The subsequent ergodic-theorem question is omitted.

In an orthonormal basis U(t) acts on state vectors and solves the Schrödinger equation from time zero.
J records admissible real times, and the action law is tested whenever both times and their sum are admissible.
-/
namespace OMA.S_mo_442830

theorem main :
    ¬ (∀ (d : ℕ) (J : Set ℝ) (H U : ℝ → Matrix (Fin d) (Fin d) ℂ),
      0 ∈ J →
      (∀ r : ℝ, (H r).IsHermitian) →
      (∀ t ∈ J, (U t).conjTranspose * U t = 1 ∧
        U t * (U t).conjTranspose = 1) →
      U 0 = 1 →
      (∀ t ∈ J, ∀ r ∈ Set.uIcc (0 : ℝ) t, ∀ i j : Fin d,
        HasDerivWithinAt (fun s : ℝ => U s i j)
          (-Complex.I * (H r * U r) i j) (Set.uIcc (0 : ℝ) t) r) →
      U 0 = 1 ∧ ∀ t₁ ∈ J, ∀ t₂ ∈ J, t₁ + t₂ ∈ J →
        U (t₁ + t₂) = U t₂ * U t₁) := by
  sorry

end OMA.S_mo_442830
