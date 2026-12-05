import Mathlib

/-! # Geometric fixed points of induction spectrum
Source: https://mathoverflow.net/questions/417145

A necessary degree-zero test of the displayed formula, using the sphere as the
H-spectrum and finite groups (which are compact Lie groups). The induction of
the sphere is the suspension spectrum of `(G/H)₊`. Its geometric K-fixed
points are the suspension spectrum of the based fixed coset set. The summands
on the displayed right-hand side are each spheres after forgetting the action.
Over ℚ, in degree zero a based finite set contributes the free vector space on
its non-basepoint elements. Functions on a finite set give this free vector
space with its delta-function basis.
-/
namespace OMA.S_mo_417145
/-- The G-conjugates of K that lie in H, as subgroups of G. -/
def conjugatesIn {G : Type*} [Group G] (H K : Subgroup G) :=
  {L : Subgroup G // L ≤ H ∧ ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L}
/-- Identify conjugates that differ by conjugation by an element of H. -/
def classes {G : Type*} [Group G] (H K : Subgroup G) :=
  Quot (fun L M : conjugatesIn H K =>
    ∃ h : H, L.val.map (MulAut.conj (h : G)).toMonoidHom = M.val)
/-- The fixed non-basepoint cosets of the based induced sphere. -/
def fixedCosets {G : Type*} [Group G] (H K : Subgroup G) :=
  {x : G ⧸ H // ∀ k : K, (k : G) • x = x}
/-- The degree-zero rational homology equality forced by the asserted wedge
formula, even without the residual normalizer action. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), K ≤ H →
    Nonempty ((fixedCosets H K → ℚ) ≃ₗ[ℚ] (classes H K → ℚ)) := by sorry
end OMA.S_mo_417145
