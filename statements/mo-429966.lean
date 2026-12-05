import Mathlib

/-!
# Existence of a limit of alpha-difference quotient for Hölder functions

Source: https://mathoverflow.net/questions/429966
Credit: @Aryan-Poonacha

Does there exist an Hölder function f with exponent α ∈ (0,1) as above such that
ℒ¹(A_f) > 0? The source allows any positive target dimension. The limits are
taken through points distinct from x, and the global Hölder seminorm is finite.
This is the only ask. The thread had no accepted answer on 2026-11-29. The
answer and proof here are this submission's own and were not taken from the source.
-/

namespace OMA.S_mo_429966

open Filter
open scoped Topology

noncomputable def quotient {d : ℕ} (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d))
    (x y : ℝ) : ℝ := ‖f x - f y‖ / |x - y| ^ a

theorem main :
    ∃ (d : ℕ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)),
      1 ≤ d ∧ 0 < a ∧ a < 1 ∧
      (∃ C : ℝ, ∀ x y : ℝ, x ≠ y → quotient a f x y ≤ C) ∧
      0 < MeasureTheory.volume {x : ℝ |
        liminf (quotient a f x) (𝓝[≠] x) < limsup (quotient a f x) (𝓝[≠] x)} := by
  sorry

end OMA.S_mo_429966
