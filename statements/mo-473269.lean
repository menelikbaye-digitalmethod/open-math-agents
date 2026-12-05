import Mathlib
/-! # The curse of dimensionality of the Kolmogorov–Arnold neural network
https://mathoverflow.net/questions/473269

Uniform error on the unit cube, with unrestricted finite architecture. We describe networks by their finite computation trees (identity wires can carry shallower branches forward). Each node sums univariate spline transforms of its children. -/
namespace OMA.S_mo_473269
open scoped ContDiff
abbrev Cube (n : ℕ) := Fin n → Set.Icc (0:ℝ) 1
abbrev CM (n : ℕ) := C(Cube n, ℝ)
def Spline (G : ℕ) (p : C(ℝ,ℝ)) : Prop := ∃ knots : Finset ℝ, knots.card < G ∧ ∀ a b : ℝ, a ≤ b → Disjoint (Set.Ioo a b) (knots : Set ℝ) → ∃ q : Polynomial ℝ, q.natDegree ≤ 3 ∧ ∀ x ∈ Set.Icc a b, p x = q.eval x
inductive Net (n G : ℕ) : CM n → Prop
| input (i : Fin n) : Net n G ⟨fun x => (x i : ℝ), by fun_prop⟩
| node {k : ℕ} (u : Fin k → CM n) (p : Fin k → C(ℝ,ℝ)) (hu : ∀ j, Net n G (u j)) (hp : ∀ j, Spline G (p j)) : Net n G (∑ j, (p j).comp (u j))
def restrictMap {n : ℕ} (f : (Fin n → ℝ) → ℝ) (h : Continuous f) : CM n := ⟨fun x => f (fun i => x i), h.comp (by fun_prop)⟩
theorem main : ∃ (n : ℕ → ℕ) (_ : StrictMono n) (f : ∀ i, (Fin (n i) → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (ζ : ℕ → ℝ) (_ : StrictMono ζ) (c : ℝ) (_ : 0 < c), ∀ i G, 0 < G → ∀ u, Net (n i) G u → dist (restrictMap (f i) (hf i).continuous) u > c * (G:ℝ) ^ ζ (n i) := by sorry
end OMA.S_mo_473269
