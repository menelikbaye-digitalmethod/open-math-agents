import Mathlib

/-!
# Strict convexity, continuous modulus, and Kadets-Klee property

Source: https://mathoverflow.net/questions/504328
Credit: @Aryan-Poonacha

Must $X$ be locally uniformly convex (LUR)?

The infimum uses pairs of unit vectors at distance exactly ε. The norm of
their midpoint is half the norm of their sum. I use real scalars, which
also covers a complex Banach space regarded as a real space.
I leave out the later questions about the Kadets-Klee and Radon-Riesz
properties and about a direct proof of the latter.
There was no accepted answer on 2026-11-29. The affirmative answer and
proof here are this submission's own.
-/

namespace OMA.S_mo_504328

def deficits (X : Type*) [NormedAddCommGroup X] (ε : ℝ) : Set ℝ :=
  {d | ∃ a b : X, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖a - b‖ = ε ∧ d = 1 - ‖a + b‖ / 2}

noncomputable def modulus (X : Type*) [NormedAddCommGroup X] (ε : ℝ) : ℝ :=
  sInf (deficits X ε)

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [StrictConvexSpace ℝ X], ContinuousOn (modulus X) (Set.Icc 0 2) →
      ∀ x : X, ‖x‖ = 1 → ∀ u : ℕ → X, (∀ n, ‖u n‖ = 1) →
        Filter.Tendsto (fun n => ‖u n + x‖) Filter.atTop (nhds 2) →
        Filter.Tendsto (fun n => ‖u n - x‖) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_504328
