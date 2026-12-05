import Mathlib
/-! # Categories in which finite powers commute with filtered colimits
https://mathoverflow.net/questions/416239

Example: finite subsets of the naturals other than singletons, with arrows
in the reverse inclusion direction. We use the thin-category dictionary:
products are greatest lower bounds, filtered colimits are nonempty directed
suprema, and exponentials represent `z ⊓ a ≤ b`. Failure of an initial object
precludes local finite presentability (which implies cocompleteness).
-/
namespace OMA.S_mo_416239
abbrev C := {s : (Finset ℕ)ᵒᵈ // (OrderDual.ofDual s).card ≠ 1}
theorem main : (∃ t : C, ∀ x, x ≤ t) ∧
 (∀ a b : C, ∃ m, IsGLB {a,b} m) ∧
 (∀ s : Set C, s.Nonempty → DirectedOn (· ≤ ·) s → ∃ u, IsLUB s u) ∧
 (∀ (n : ℕ) (p : C → C), (∀ x, IsGLB (Set.range (fun _ : Fin n => x)) (p x)) →
 ∀ (s : Set C) (u : C), s.Nonempty → DirectedOn (· ≤ ·) s → IsLUB s u → IsLUB (p '' s) (p u)) ∧
 (∃ a b : C, ¬ ∃ e : C, ∀ z : C, z ≤ e ↔ ∀ w : C, w ≤ z → w ≤ a → w ≤ b) ∧
 (¬ ∃ i : C, ∀ x, i ≤ x) := by sorry
end OMA.S_mo_416239
