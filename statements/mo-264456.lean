import Mathlib
/-! # Minimum number of generators for a globally generated sheaf over a curve
https://mathoverflow.net/questions/264456

Fiberwise formulation, using the rank-locus characterization on an irreducible curve:
a tuple attaining rank d somewhere has rank at least d off a finite set (nonvanishing
of its d-th exterior power). P indexes closed points, V is the space of global
sections, and ev gives evaluation in arbitrary bases of the fibers. Fiberwise
spanning characterizes a quotient of bundles by Nakayama.
-/
namespace OMA.S_mo_264456
open Filter
abbrev Ev (k P V : Type) [Field k] [AddCommGroup V] [Module k V] (r : ℕ) := P → V →ₗ[k] (Fin r → k)
noncomputable def fiberSpan {k P V : Type} [Field k] [AddCommGroup V] [Module k V] {r n : ℕ} (ev : Ev k P V r) (s : Fin n → V) (p : P) := Submodule.span k (Set.range (fun i => ev p (s i)))
theorem main : ∀ (k P V : Type) [Field k] [IsAlgClosed k] [Infinite P] [AddCommGroup V] [Module k V] (r : ℕ) (ev : Ev k P V r),
    (∀ p, Function.Surjective (ev p)) →
    (∀ (n : ℕ) (s : Fin n → V) (p : P), ∀ᶠ q in cofinite, Module.finrank k (fiberSpan ev s p) ≤ Module.finrank k (fiberSpan ev s q)) →
    ∃ s : Fin (r+1) → V, ∀ p, fiberSpan ev s p = ⊤ := by sorry
end OMA.S_mo_264456
