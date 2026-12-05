import Mathlib
/-!
# Natural permutation representations of the orthogonal group of a lattice
Source: https://mathoverflow.net/questions/301111
Credit: @Aryan-Poonacha
Q1. For any V, does there exist (infinitely many?) d such that m_d(V)>0?
I use the usual positive matrix size n. Q2 (unbounded multiplicities) and
Q3 (indefinite forms) are left out. Q1 includes the E₈ example.
The question had no accepted answer when read on 2026-11-29 UTC.
The answer and proof here are this submission's own. Positive multiplicity on a finite norm shell
means that the irreducible representation embeds equivariantly into its complex functions.
-/
namespace OMA.S_mo_301111

open Matrix

def orthGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Subgroup ((Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) where
  carrier := {g | ∀ x : Fin n → ℤ,
    dotProduct (g x) (A.mulVec (g x)) = dotProduct x (A.mulVec x)}
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    change dotProduct (g.symm x) (A.mulVec (g.symm x)) = dotProduct x (A.mulVec x)
    simpa only [LinearEquiv.apply_symm_apply] using (hg (g.symm x)).symm

def shell {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :=
  {x : Fin n → ℤ // dotProduct x (A.mulVec x) = (d : ℤ)}

def shellAction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : ℕ}
    (g : orthGroup A) (x : shell A d) : shell A d :=
  ⟨g.1 x.1, (g.2 x.1).trans x.2⟩

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℤ),
    A.PosDef → ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (orthGroup A) V)
    [ρ.IsIrreducible],
    ∀ D : ℕ, ∃ d : ℕ, D < d ∧
      ∃ F : V →ₗ[ℂ] (shell A d → ℂ), Function.Injective F ∧
        ∀ (g : orthGroup A) (v : V) (x : shell A d),
          F (ρ g v) (shellAction g x) = F v x := by
  sorry

end OMA.S_mo_301111
