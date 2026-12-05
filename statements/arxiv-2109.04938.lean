import Mathlib

/-!
# Real-valued characters and defining residues

David A. Craven, *An Ennola duality for subgroups of groups of Lie type*,
Lemma 2.8.
https://arxiv.org/abs/2109.04938

The defining residues fix every character value in its cyclotomic field.
The character is real-valued exactly when minus one is a defining residue,
and this is equivalent to closure of the defining residues under negation.
-/

namespace OMA.S_arxiv_2109_04938

noncomputable def residueAut (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] : (ZMod n.succ)ˣ ≃* (K ≃ₐ[ℚ] K) :=
  (IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))).symm

def definingResidues (n : ℕ) {K G : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (χ : G → K) : Set (ZMod n.succ)ˣ :=
  {u | ∀ g, residueAut n K u (χ g) = χ g}

theorem main : ∀ (n : ℕ) (K G V : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (e : K →ₐ[ℚ] ℂ)
    (χ : G → K), (∀ g, e (χ g) = ρ.character g) →
    ((∀ g, (ρ.character g).im = 0) ↔ -1 ∈ definingResidues n χ) ∧
      (-1 ∈ definingResidues n χ ↔ ∀ u ∈ definingResidues n χ, -u ∈ definingResidues n χ) := by
  sorry

end OMA.S_arxiv_2109_04938
