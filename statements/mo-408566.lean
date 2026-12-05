import Mathlib
/-! # Group cohomology of Z vs Z_p
https://mathoverflow.net/questions/408566

A sufficient condition: a product (with product topology) of finite-dimensional
discrete continuous representations. The finite-dimensional comparison, granted
in the question, is an explicit premise. Comparison is expressed on homogeneous
cocycles modulo coboundaries, in every degree including zero.
-/
namespace OMA.S_mo_408566
abbrev Co (G V : Type*) (n : ℕ) := (Fin n → G) → V
def d {G V : Type*} [AddCommGroup V] {n : ℕ} (f : Co G V n) : Co G V (n+1) := fun x => ∑ j : Fin (n+1), (-1 : ℤ) ^ (j : ℕ) • f (x ∘ j.succAbove)
def good {G V : Type*} [Add G] [TopologicalSpace G] [TopologicalSpace V] (a : G → V → V) {n : ℕ} (f : Co G V n) := Continuous f ∧ ∀ g x, f (fun j => g + x j) = a g (f x)
noncomputable def pull {p : ℕ} [Fact p.Prime] {V : Type*} {n : ℕ} (f : Co ℤ_[p] V n) : Co ℤ V n := fun x => f (fun j => (x j : ℤ_[p]))
def compOK {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [TopologicalSpace V] (a : ℤ_[p] → V → V) (n : ℕ) :=
 (∀ z : Co ℤ V (n+1), good (fun g : ℤ => a g) z → d z = 0 → ∃ y : Co ℤ_[p] V (n+1), good a y ∧ d y = 0 ∧ ∃ b : Co ℤ V n, good (fun g : ℤ => a g) b ∧ (n = 0 → b = 0) ∧ z - pull y = d b) ∧
 (∀ y : Co ℤ_[p] V (n+1), good a y → d y = 0 → (∃ b : Co ℤ V n, good (fun g : ℤ => a g) b ∧ (n = 0 → b = 0) ∧ pull y = d b) → ∃ c : Co ℤ_[p] V n, good a c ∧ (n = 0 → c = 0) ∧ y = d c)
theorem main : ∀ (p : ℕ) [Fact p.Prime] (I : Type*) (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)] [∀ i, FiniteDimensional (ZMod p) (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)] (a : ∀ i, Multiplicative ℤ_[p] →* V i ≃ₗ[ZMod p] V i) (ha : ∀ i v, Continuous (fun g : ℤ_[p] => a i (.ofAdd g) v)) (finite_case : ∀ i n, compOK (fun g v => a i (.ofAdd g) v) n), ∀ n, compOK (fun g (v : ∀ i, V i) i => a i (.ofAdd g) (v i)) n := by sorry
end OMA.S_mo_408566
