import Mathlib
/-! # Two Hilbert G-bundles and representations of the little group
https://mathoverflow.net/questions/253402

Finite discrete transitive bases, counting measure, and finite dimensional Hilbert
fibers in orthonormal coordinates. `T g s` transports from s to g • s.
A section in these coordinates is a square-summable array on S × I.
-/
namespace OMA.S_mo_253402
abbrev E (I : Type) [Fintype I] := EuclideanSpace ℂ I
abbrev U (I : Type) [Fintype I] := E I ≃ₗᵢ[ℂ] E I
structure Transport (G S I : Type) [Group G] [MulAction G S] [Fintype I] where
  T : G → S → U I
  oneT : ∀ s, T 1 s = LinearIsometryEquiv.refl ℂ _
  mulT : ∀ g h s, T (g*h) s = (T h s).trans (T g (h • s))
variable {G S I : Type} [Group G] [MulAction G S] [Fintype S] [Fintype I]
noncomputable def act (A : Transport G S I) (g : G) (x : E (S × I)) : E (S × I) :=
  WithLp.toLp 2 fun p => (A.T g (g⁻¹ • p.1) (WithLp.toLp 2 fun i => x (g⁻¹ • p.1,i))) p.2

theorem main : ∀ (G S I : Type) [Group G] [MulAction G S] [Fintype S] [Fintype I] [Nonempty I]
    (s₀ : S), (∀ s : S, ∃ g : G, g • s₀ = s) → ∀ A B : Transport G S I,
    (∃ (e : S ≃ S) (u : S → U I), (∀ g : G, ∀ s, e (g • s) = g • e s) ∧
      ∀ g s v, u (g • s) (A.T g s v) = B.T g (e s) (u s v)) ↔
    ∃ w : U (S × I), ∀ g : G, g • s₀ = s₀ → ∀ x, w (act A g x) = act B g (w x) := by sorry
end OMA.S_mo_253402
