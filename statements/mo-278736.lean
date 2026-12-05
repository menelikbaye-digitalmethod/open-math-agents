import Mathlib

/-!
# Squares on a chord sliding along a simple closed curve

Source: https://mathoverflow.net/questions/278736

Credit: Sudharsan Rajendiran

Let `C` be a simple closed curve in the plane. For points `a ≠ b` on `C`, let `c₁` (to the left
of the chord `ab`) and `c₂` (to the right) be the points such that `a c₁ b c₂` is a square.
Move the chord continuously, keeping `a(t) ≠ b(t)` on `C`, so that at the end `a` arrives at
the initial position of `b` and `b` at the initial position of `a`. The points `c₁, c₂` trace
curves `L₁, L₂` whose union `L` is closed. The asker conjectures that, for every such motion and
every `C` (not necessarily smooth), `L` intersects `C`. We state this conjecture.

Formalization conventions.
* The plane is `ℂ`. A simple closed curve is the range of a continuous `1`-periodic map
  `γ : ℝ → ℂ` that is injective on `[0, 1)`.
* The motion is given by maps `a, b : ℝ → ℂ` continuous on `[0, 1]` with `a t, b t ∈ C`,
  `a t ≠ b t` for `t ∈ [0, 1]`, `a 1 = b 0` and `b 1 = a 0`.
* `ab` is a diagonal of the square `a c₁ b c₂`; with centre `m = (a + b)/2`,
  `c₁ = m + i (b - a)/2` (left of the directed chord `a → b`) and `c₂ = m - i (b - a)/2`.
* `L` intersects `C` means: for some `t ∈ [0, 1]`, `c₁(t) ∈ C` or `c₂(t) ∈ C`.
-/

namespace OMA.S_mo_278736

open Complex

/-- The square vertex to the left of the directed chord `a → b`. -/
noncomputable def c₁ (a b : ℂ) : ℂ := (a + b) / 2 + I * (b - a) / 2

/-- The square vertex to the right of the directed chord `a → b`. -/
noncomputable def c₂ (a b : ℂ) : ℂ := (a + b) / 2 - I * (b - a) / 2

theorem main : ∀ (γ : ℝ → ℂ), Continuous γ → Function.Periodic γ 1 →
    Set.InjOn γ (Set.Ico 0 1) →
    ∀ (a b : ℝ → ℂ), ContinuousOn a (Set.Icc 0 1) → ContinuousOn b (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, a t ∈ Set.range γ ∧ b t ∈ Set.range γ ∧ a t ≠ b t) →
      a 1 = b 0 → b 1 = a 0 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        c₁ (a t) (b t) ∈ Set.range γ ∨ c₂ (a t) (b t) ∈ Set.range γ := by
  sorry

end OMA.S_mo_278736
