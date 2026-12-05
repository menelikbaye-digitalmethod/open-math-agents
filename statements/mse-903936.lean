import Mathlib

/-!
# Maximum start-time delay in a project schedule

Source: https://math.stackexchange.com/questions/903936/problem-solving-project-crashing-time
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We formalize the start-time slack rule for additive precedence
constraints with a fixed deadline and the calculation from the
reported earliest and latest start times. The table is taken as
input. The graph in the image is outside the scope of the result.
-/

namespace OMA.S_mse_903936

def feasible {V : Type*} (precedence : V → V → Prop)
    (duration : V → ℝ) (deadline : ℝ) (s : V → ℝ) : Prop :=
  (∀ v, 0 ≤ s v ∧ s v + duration v ≤ deadline) ∧
  (∀ u v, precedence u v → s u + duration u ≤ s v)

def earliest : Fin 11 → ℤ := ![0,0,3,10,10,18,25,58,25,45,118]
def latest : Fin 11 → ℤ := ![0,8,3,38,18,18,33,58,33,53,118]

theorem main :
    (∀ {V : Type} (precedence : V → V → Prop) (duration : V → ℝ)
      (deadline : ℝ) (v : V) (lo hi : V → ℝ),
      feasible precedence duration deadline lo →
      feasible precedence duration deadline hi →
      (∀ s, feasible precedence duration deadline s → lo v ≤ s v ∧ s v ≤ hi v) →
      ∀ delay : ℝ,
        (∃ s, feasible precedence duration deadline s ∧ s v = lo v + delay) ↔
          0 ≤ delay ∧ delay ≤ hi v - lo v) ∧
    latest 3 - earliest 3 = 28 ∧
    (∀ v : Fin 11, v ≠ 3 → latest v - earliest v < 28) := by
  sorry

end OMA.S_mse_903936