import Mathlib
/-! # Shortest path in Cayley graphs
https://mathoverflow.net/questions/90923

A family where the frontier-search space bound is small without requiring an explicit solution of the base group's geodesic problem: take the axis-generator product of an arbitrary finite Cayley graph with a long cycle. Every sphere has size at most twice the size of the base, independently of the cycle length. -/
namespace OMA.S_mo_90923
variable {G : Type*} [Group G]
/-- Length-indexed generator walks (right multiplication). -/
inductive Walk (S : Set G) : ℕ → G → G → Prop
| nil (x) : Walk S 0 x x
| step {n x y} (p : Walk S n x y) {s} (hs : s ∈ S) : Walk S (n+1) x (y*s)

def Sphere (S : Set G) (x : G) (r : ℕ) := {y : G // Walk S r x y ∧ ∀ k < r, ¬ Walk S k x y}

def axes (S : Set G) (m : ℕ) : Set (G × Multiplicative (ZMod m)) := {p | (p.1 ∈ S ∧ p.2 = 1) ∨ (p.1 = 1 ∧ (p.2 = Multiplicative.ofAdd 1 ∨ p.2 = Multiplicative.ofAdd (-1)))}

theorem main : ∀ {G : Type*} [Group G] [Fintype G] (S : Set G) (_symm : ∀ s ∈ S, s⁻¹ ∈ S) (_gen : ∀ x y, ∃ n, Walk S n x y) (m : ℕ) [NeZero m] (x : G × Multiplicative (ZMod m)) (r : ℕ), Nat.card (Sphere (axes S m) x r) ≤ 2 * Fintype.card G := by sorry
end OMA.S_mo_90923
