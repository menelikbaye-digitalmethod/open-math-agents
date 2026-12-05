import Mathlib
/-! # Well-behaved trajectories
https://mathoverflow.net/questions/411871

Cells may use strict as well as weak facets, so boundaries can be assigned disjointly.
The partition-free criterion tests only scalar projections at a level.
-/
namespace OMA.S_mo_411871
abbrev E (n : ℕ) := Fin n → ℝ
inductive Cell {n : ℕ} : Set (E n) → Prop where
 | whole : Cell Set.univ
 | lt (L : E n →ₗ[ℝ] ℝ) (c : ℝ) : Cell {x | L x < c}
 | ge (L : E n →ₗ[ℝ] ℝ) (c : ℝ) : Cell {x | c ≤ L x}
 | meet {A B} : Cell A → Cell B → Cell (A ∩ B)

/-- Away from finitely many cut times, membership is constant on each intervening interval.
The cuts themselves may have arbitrary membership. -/
def Stable (a b : NNReal) (p : NNReal → Prop) : Prop :=
 ∃ D : Finset NNReal, ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u ∈ D, u ∉ Set.Icc s t) → (p s ↔ p t)

def Partition {n} (P : Finset (Set (E n))) : Prop :=
 (∀ A ∈ P, Cell A) ∧ ∀ x, ∃! A, A ∈ P ∧ x ∈ A

theorem main : ∀ (n : ℕ) (_ : 0 < n) (f : NNReal → E n), Continuous f →
 ((∀ P, Partition P → ∀ a b, a ≤ b → ∀ A ∈ P, Stable a b (fun t => f t ∈ A)) ↔
 (∀ (L : E n →ₗ[ℝ] ℝ) (c : ℝ) a b, a ≤ b → Stable a b (fun t => L (f t) < c))) := by sorry
end OMA.S_mo_411871
