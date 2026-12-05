import Mathlib

/-!
# Weighted fractional edge colouring

Source: https://mathoverflow.net/questions/334567
Credit: @RGerhardt-Pressmind

The mathematical subquestion asks whether parallel edges can be replaced by a single
edge with their total weight. The historical comparison of two papers is discussed
separately. Rational demands are given by integer numerators in a common unit.
After an arbitrary common refinement, a schedule assigns each unit of demand to a time
slot. Slots are matchings. Rational fractional matching coefficients and this model
are interconvertible by clearing denominators and by counting matching slots.
-/

namespace OMA.S_mo_334567

/-- Distinct demand units incident at a common endpoint cannot occupy the same slot. -/
def feasible {V P : Type} (ends : P → V × V) (units : P → Type) (slots : ℕ) : Prop :=
  ∃ f : (Σ p, units p) → Fin slots, ∀ x y, f x = f y →
    ((ends x.1).1 = (ends y.1).1 ∨ (ends x.1).1 = (ends y.1).2 ∨
     (ends x.1).2 = (ends y.1).1 ∨ (ends x.1).2 = (ends y.1).2) → x = y

/-- Feasibility at every rational time resolution and budget agrees. P indexes
distinct endpoint pairs, and the finite type E p indexes the parallel edges there.
The equality also holds without requiring the endpoint pairs to be distinct. -/
theorem main : ∀ {V P : Type} [Fintype V] [Fintype P]
    (ends : P → V × V) (E : P → Type) [∀ p, Fintype (E p)]
    (w : ∀ p, E p → ℕ) (refinement slots : ℕ), 0 < refinement →
    (feasible ends (fun p => Σ e : E p, Fin (refinement * w p e)) slots ↔
      feasible ends (fun p => Fin (refinement * ∑ e, w p e)) slots) := by
  sorry

end OMA.S_mo_334567
