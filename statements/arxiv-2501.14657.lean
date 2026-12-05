import Mathlib

/-!
# Modulo-two criterion for the heptagonal Hecke orbit

Source: https://arxiv.org/html/2501.14657, Conjecture 3.6.

We use primitive homogeneous coordinates, including (1,0) for infinity.
The orbit is represented by first columns of matrices in the lift of the
Hecke group to SL₂. Scaling by a unit gives the same projective point.
The reduced Hecke group is the image of this matrix group modulo (2).
This is the paper's numbered orbit conjecture underlying its proposed
classification of connection points on the double heptagon.
-/

namespace OMA.S_arxiv_2501_14657

open scoped MatrixGroups

noncomputable def lam : ℝ := 2 * Real.cos (Real.pi / 7)

noncomputable def integers : Subring ℝ := Subring.closure {lam}
noncomputable abbrev O := ↥integers

noncomputable def lamInt : O :=
  ⟨lam, Subring.subset_closure (Set.mem_singleton lam)⟩

noncomputable def S : SL(2, O) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

noncomputable def T : SL(2, O) :=
  ⟨!![1, lamInt; 0, 1], by simp [Matrix.det_fin_two_of]⟩

noncomputable def hecke : Subgroup (SL(2, O)) := Subgroup.closure {S, T}

noncomputable def modTwo : Ideal O := Ideal.span {(2 : O)}
noncomputable abbrev Residue := O ⧸ modTwo

noncomputable def reduce : O →+* Residue := Ideal.Quotient.mk modTwo

def InOrbit (x y : O) : Prop :=
  ∃ M : SL(2, O), M ∈ hecke ∧ ∃ u : Oˣ,
    x = (u : O) * M.val 0 0 ∧ y = (u : O) * M.val 1 0

def InReducedOrbit (x y : O) : Prop :=
  ∃ M : SL(2, O), M ∈ hecke ∧ ∃ u : Residueˣ,
    reduce x = (u : Residue) * reduce (M.val 0 0) ∧
      reduce y = (u : Residue) * reduce (M.val 1 0)

theorem main : ∀ x y : O, IsCoprime x y → (InOrbit x y ↔ InReducedOrbit x y) := by
  sorry

end OMA.S_arxiv_2501_14657
