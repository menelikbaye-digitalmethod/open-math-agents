import Mathlib
/-! # Speed on recurrent graphs
https://mathoverflow.net/questions/148448 -/
namespace OMA.S_mo_148448
noncomputable section
variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
def step (f : V → ℝ) (x : V) : ℝ := (∑ y ∈ G.neighborFinset x, f y) / G.degree x
def walk (n : ℕ) (f : V → ℝ) : V → ℝ := (step G)^[n] f
def atom (o : V) (x : V) : ℝ := by classical exact if x = o then 1 else 0
/-- Recurrence forces an unbounded additive saving over the unit-speed bound. -/
theorem main : ∀ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (o : V), G.Connected → (∀ x, 0 < G.degree x) → (∀ B : ℝ, ∃ n, B ≤ ∑ k ∈ Finset.range n, walk G k (atom o) o) → ∀ C : ℝ, ∃ N, ∀ n ≥ N, walk G n (fun x => (G.dist o x : ℝ)) o ≤ n - C := by sorry
end
end OMA.S_mo_148448
