import Mathlib

/-! # Topologically symmetric models of ZFA
https://mathoverflow.net/questions/478926

In the group case the restricted domain is an ordinary permutation-model domain.
In the monoid case even Union can fail, already for a monoid acting by translations
of integer-indexed atoms. We describe the witness at the first two set levels.
-/
namespace OMA.S_mo_478926

universe u v

def NormalFamily (G : Type u) [Group G] (F : Set (Subgroup G)) : Prop :=
  ⊤ ∈ F ∧ (∀ H ∈ F, ∀ K : Subgroup G, H ≤ K → K ∈ F) ∧
  (∀ H ∈ F, ∀ K ∈ F, H ⊓ K ∈ F) ∧
  ∀ g : G, ∀ H ∈ F, H.comap (MulAut.conj g).toMonoidHom ∈ F

def tr (n : ℕ) (a : ℤ) := (n : ℤ) + a
def trS (n : ℕ) (s : Set ℤ) := tr n '' s
def trF (n : ℕ) (f : Set (Set ℤ)) := trS n '' f

theorem main :
    (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      ∃ F : Set (Subgroup G), NormalFamily G F ∧
        ∀ (V : Type v) [MulAction G V] (mem : V → V → Prop) (x : V),
          (∀ y, Relation.ReflTransGen mem y x → IsOpen (MulAction.stabilizer G y : Set G)) ↔
          (∀ y, Relation.ReflTransGen mem y x → MulAction.stabilizer G y ∈ F)) ∧
    (∃ t : TopologicalSpace ℕ, letI := t; ContinuousAdd ℕ ∧
      ∃ f : Set (Set ℤ), IsOpen {n | trF n f = f} ∧
        (∀ s ∈ f, IsOpen {n | trS n s = s}) ∧
        (∀ a : ℤ, IsOpen {n | tr n a = a}) ∧
        ¬ IsOpen {n | trS n (⋃₀ f) = ⋃₀ f}) := by sorry

end OMA.S_mo_478926
