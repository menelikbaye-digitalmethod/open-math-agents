import Mathlib
/-! # How can Siu prove the lower semi-continuity of plurigenera by extension theorem?
https://mathoverflow.net/questions/404007

For arbitrary fixed positive m, V is the varying space of fiber sections, G the global sections and r restriction. The probes are evaluations in local frames along local sections of the smooth projection: they separate sections at the center (a nonzero section is nonzero at some point), and their values on global sections vary continuously there. A local probe can be set to zero away from its neighborhood. We show the lower bound from extension and then combine it with Grauert's upper bound on a connected base. -/
namespace OMA.S_mo_404007
open Filter Topology
theorem main : ∀ {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]
 (V : B → Type*) [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)] [∀ t, FiniteDimensional ℂ (V t)]
 (G : Type*) [AddCommGroup G] [Module ℂ G] (r : ∀ t, G →ₗ[ℂ] V t),
 (∀ t, Function.Surjective (r t)) →
 (∀ t (v : V t), v ≠ 0 → ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t v ≠ 0 ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t) →
 (∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u)) ∧
 ((∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V u) ≤ Module.finrank ℂ (V t)) → ∀ t u, Module.finrank ℂ (V t) = Module.finrank ℂ (V u)) := by sorry
end OMA.S_mo_404007
