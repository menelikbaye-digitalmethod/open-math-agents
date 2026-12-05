import Mathlib

/-! # Rings with partially defined addition
The real unit interval is an example, with partial addition specified by its graph.
Source: https://mathoverflow.net/questions/290630 -/
namespace OMA.S_mo_290630
abbrev P := Set.Icc (0 : ℝ) 1

def M (a b : P) : P := ⟨a.val * b.val, mul_nonneg a.property.1 b.property.1, by
  simpa using mul_le_mul a.property.2 b.property.2 b.property.1 (by norm_num : (0:ℝ) ≤ 1)⟩

def A (a b c : P) : Prop := a.val + b.val = c.val

theorem main :
    (∀ a b c : P, M (M a b) c = M a (M b c)) ∧
    (∀ a b : P, (∃! c, A a b c) ↔ a.val + b.val ≤ 1) ∧
    (∃ a b : P, ¬ ∃ c, A a b c) ∧
    (∀ a b c : P, A a b c ↔ A b a c) ∧
    (∀ a b c d : P, (∃ t, A a b t ∧ A t c d) ↔ (∃ u, A b c u ∧ A a u d)) ∧
    (∀ x y z w : P, A y z w → A (M x y) (M x z) (M x w)) := by sorry
end OMA.S_mo_290630
