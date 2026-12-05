import Mathlib
/-!
# Fixed point set for a subcircle of torus actions
Source: https://mathoverflow.net/questions/235984
Credit: @Aryan-Poonacha
The author asks to prove: ‘If X has finitely many connected orbit type, then there is
a subcircle L = S¹ ⊆ T such that Xᴸ = Xᵀ’. I omit the further questions about dropping
the finiteness hypothesis or replacing T by a compact connected Lie group.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission’s own.
T = (S^1)^n with n at least 1 acts continuously on X. Finitely many connected orbit types means the identity
components of the isotropy groups T_x form a finite set. A subcircle is the image of an injective continuous
homomorphism S^1 to T, and X^L is the set of points fixed by every element of L.
-/
namespace OMA.S_mo_235984

/-- A subcircle of the torus: the image of an injective continuous group homomorphism from the circle. -/
def IsSubcircle {n : ℕ} (L : Subgroup (Fin n → Circle)) : Prop :=
  ∃ f : Circle →* (Fin n → Circle), Continuous f ∧ Function.Injective f ∧ f.range = L

theorem main : ∀ (n : ℕ), 0 < n → ∀ (X : Type*) [TopologicalSpace X]
    [MulAction (Fin n → Circle) X] [ContinuousSMul (Fin n → Circle) X]
    , (Set.range fun x : X =>
      connectedComponentIn (MulAction.stabilizer (Fin n → Circle) x : Set (Fin n → Circle)) 1).Finite →
    ∃ L : Subgroup (Fin n → Circle), IsSubcircle L ∧
      {x : X | ∀ g ∈ L, g • x = x} = MulAction.fixedPoints (Fin n → Circle) X := by
  sorry

end OMA.S_mo_235984
