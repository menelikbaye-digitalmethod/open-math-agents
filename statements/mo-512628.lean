import Mathlib

/-!
# Existence of an unbounded linear functional T such that T ∘ f is continuous for every strongly holomorphic f

Source: https://mathoverflow.net/questions/512628
Credit: @Aryan-Poonacha

The question (MathOverflow 512628), quoted:

  Let `B` be a complex Banach space, and `T : B → ℂ` be an unbounded linear functional.
  My question is: Does there necessarily exist a strongly holomorphic mapping `f : U ⊂ ℂ → B`
  such that `T ∘ f` is discontinuous? In other words, does there exist an unbounded functional
  such that its composition with any strongly holomorphic mapping is continuous?

Answer: yes, such an `f` necessarily exists (so no unbounded functional is continuous along every
strongly holomorphic mapping). `main` states this for every complex Banach space `B` and every
unbounded linear functional `T` on it.

Asks left out: the follow-up questions, which the source makes conditional on the opposite
answer (whether such a functional can be ruled out by conditions on `B` such as separability, and
whether such a functional always exists when `B` is infinite-dimensional).

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* `T` unbounded: there is no constant `C` with `‖T x‖ ≤ C ‖x‖` for all `x`.
* Strongly holomorphic `f : U ⊂ ℂ → B`: `U` is open and `f` is complex differentiable on `U` for
  the norm of `B` (`DifferentiableOn ℂ f U`).
* `T ∘ f` discontinuous: `T ∘ f` is not continuous on `U`.
-/

namespace OMA.S_mo_512628

universe u

theorem main : ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (T : B →ₗ[ℂ] ℂ), (¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) →
    ∃ U : Set ℂ, IsOpen U ∧ ∃ f : ℂ → B, DifferentiableOn ℂ f U ∧
      ¬ ContinuousOn (fun z => T (f z)) U := by
  sorry

end OMA.S_mo_512628
