import Mathlib

/-!
# Regular order need not be recovered by the order dual

Source: https://mathoverflow.net/questions/447325

Order determination by positive linear functionals implies regularity (Archimedeanness
and separation by the order dual), but the converse is false. In the counterexample
positive coordinate evaluations separate points, and the cone is closed on every
finite-dimensional slice even though it is not recovered by the positive functionals.
-/
namespace OMA.S_mo_447325

structure Cone (V : Type) [AddCommGroup V] [Module ℝ V] where
  carrier : Set V
  zero_mem : (0 : V) ∈ carrier
  add_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  smul_mem : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ carrier → a • x ∈ carrier
  pointed : ∀ {x}, x ∈ carrier → -x ∈ carrier → x = 0

def Positive {V : Type} [AddCommGroup V] [Module ℝ V] (C : Cone V) (f : V →ₗ[ℝ] ℝ) :=
  ∀ x ∈ C.carrier, 0 ≤ f x

def Determines {V : Type} [AddCommGroup V] [Module ℝ V] (C : Cone V) :=
  ∀ x, (∀ f, Positive C f → 0 ≤ f x) → x ∈ C.carrier

def Regular {V : Type} [AddCommGroup V] [Module ℝ V] (C : Cone V) :=
  (∀ x y : V, (∀ n : ℕ, y + (n : ℝ) • x ∈ C.carrier) → x ∈ C.carrier) ∧
  (∀ x : V, (∀ f, Positive C f → f x = 0) → x = 0)

abbrev ExampleSpace := ℝ × (ℝ →₀ ℝ)

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (C : Cone V), Determines C → Regular C) ∧
    (∃ C : Cone ExampleSpace, Regular C ∧ ¬ Determines C) := by
  sorry

end OMA.S_mo_447325
