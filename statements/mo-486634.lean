import Mathlib
/-! # Self-contragredient representation for quasi-split Lie group
https://mathoverflow.net/questions/486634

Counterexample instance of the proposed extension: PSL₂(ℂ) considered as a real
Lie group. Its real Lie algebra is the traceless complex matrices (scalars
restricted to ℝ). Use real/imaginary pairs for its complexification: the new
imaginary unit acts by (X,Y) ↦ (-Y,X). Invariance under PSL₂ is tested on all
SL₂ representatives, acting by simultaneous conjugation. The proposed absolute
irreducibility says there is no intermediate invariant complex subspace.
-/
namespace OMA.S_mo_486634
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℂ
noncomputable def conjM (g : G) (X : M) : M := (g : M) * X * (↑(g⁻¹) : M)
def traceless (p : M × M) : Prop := p.1.trace = 0 ∧ p.2.trace = 0
theorem main : ∀ W : Submodule ℝ (M × M), (∀ p ∈ W, traceless p) →
    (∀ p ∈ W, (-p.2,p.1) ∈ W) →
    (∀ (g : G) (p : M × M), p ∈ W → (conjM g p.1, conjM g p.2) ∈ W) →
    W = ⊥ ∨ ∀ p, traceless p → p ∈ W := by sorry
end OMA.S_mo_486634
