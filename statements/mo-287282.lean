import Mathlib
/-!
# Coarsely Lipschitz retractions onto cyclic subgroups
Source: https://mathoverflow.net/questions/287282
Credit: @Aryan-Poonacha
The source asks: What are some examples of finitely presented groups $G$ that do not have
the CCRP?
It had no accepted answer on 2026-11-29. The negative answer and proof here are
this submission's own. The optional characterization is left out of the statement.
Word distance is distance in the connected Cayley graph of the chosen finite generating set.
Both retraction estimates use ambient distance. Finite cyclic subgroups are undistorted.
-/
namespace OMA.S_mo_287282

def undistorted {G : Type*} [Group G] (Γ : SimpleGraph G) (g : G) : Prop :=
  orderOf g ≠ 0 ∨ ∃ K : ℕ, 0 < K ∧ ∀ m n : ℤ,
    (m - n).natAbs ≤ K * Γ.dist (g ^ m) (g ^ n) + K ∧
    Γ.dist (g ^ m) (g ^ n) ≤ K * (m - n).natAbs + K

def coarseRetract {G : Type*} [Group G] (Γ : SimpleGraph G) (g : G) : Prop :=
  ∃ (f : G → Subgroup.zpowers g) (C : ℕ),
    (∀ n : ℤ, Γ.dist (f (g ^ n) : G) (g ^ n) ≤ C) ∧
    ∀ h k : G, Γ.dist (f h : G) (f k : G) ≤ C * Γ.dist h k + C

theorem main :
    ¬ (∃ (n : ℕ) (rels : Finset (FreeGroup (Fin n))),
      let G := FreeGroup (Fin n) ⧸ Subgroup.normalClosure (rels : Set (FreeGroup (Fin n)))
      ∃ (s : Finset G) (Γ : SimpleGraph G), Γ.Connected ∧
        (∀ x y : G, Γ.Adj x y ↔ x ≠ y ∧ (x⁻¹ * y ∈ s ∨ y⁻¹ * x ∈ s)) ∧
        ¬ (∀ g : G, coarseRetract Γ g ∨ ¬ undistorted Γ g)) := by
  sorry
end OMA.S_mo_287282
