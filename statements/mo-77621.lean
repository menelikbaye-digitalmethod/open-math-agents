import Mathlib

/-!
# Categorifying idempotent relations

https://mathoverflow.net/questions/77621

Besides the relational characterization, consider travel times in a metric space:
from x to y allow any duration strictly exceeding their distance (strict slack at
unit speed). Concatenation adds times. These arrows compose associatively, all
split, and no loop can be an identity, since even a stationary trip takes time.
-/

universe u
namespace OMA.S_mo_77621

def relComp {α : Type u} (R S : α → α → Prop) : α → α → Prop :=
  fun x y => ∃ z, R x z ∧ S z y

def Trip {X : Type u} [MetricSpace X] (x y : X) := {t : ℝ // dist x y < t}

def joinTrip {X : Type u} [MetricSpace X] {x y z : X}
    (f : Trip x y) (g : Trip y z) : Trip x z :=
  ⟨f.val + g.val, lt_of_le_of_lt (dist_triangle x y z) (add_lt_add f.property g.property)⟩

theorem main :
    (∀ (α : Type u) (R : α → α → Prop),
      relComp R R = R ↔
        (∀ x y, relComp R R x y → R x y) ∧
        (∀ x y, R x y → relComp R R x y)) ∧
    (∀ (X : Type u) [MetricSpace X] [Nonempty X],
      (∀ {a b c d : X} (f : Trip a b) (g : Trip b c) (h : Trip c d),
        joinTrip (joinTrip f g) h = joinTrip f (joinTrip g h)) ∧
      (∀ {a b : X} (f : Trip a b), ∃ c : X, ∃ g : Trip a c, ∃ h : Trip c b,
        joinTrip g h = f) ∧
      (∀ a b : X, Nonempty (Trip a b)) ∧
      (∀ (a : X) (e : Trip a a), joinTrip e e ≠ e)) := by
  sorry

end OMA.S_mo_77621
