import Mathlib

/-!
# A uniform global dimension bound for higher Auslander algebras

Source: https://mathoverflow.net/questions/254522/bound-for-the-global-dimension-of-higher-auslander-algebras
Credit: @romechenko

The question asks for some bound depending only on the number of
isomorphism classes of simple modules. A projective-injective initial
segment of an injective resolution witnesses a lower bound on dominant
dimension, since the minimal segment splits off from any such segment.
-/

namespace OMA.S_mo_254522

open CategoryTheory CategoryTheory.Limits

universe u

/-- Connectedness of a finite-dimensional algebra in terms of central idempotents. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

/-- A complete list, up to isomorphism, of the simple left modules. -/
def HasSimpleCount (A : Type u) [Ring A] (n : ℕ) : Prop :=
  ∃ S : Fin n → ModuleCat.{u} A,
    (∀ i, Simple (S i)) ∧
      ∀ M : ModuleCat.{u} A, Simple M → ∃! i : Fin n, Nonempty (S i ≅ M)

/-- A projective-injective initial segment of length d. -/
def DominantDimensionAtLeast {A : Type u} [Ring A] :
    ℕ → ModuleCat.{u} A → Prop
  | 0, _ => True
  | d + 1, M =>
      ∃ (I : ModuleCat.{u} A) (f : M ⟶ I),
        Mono f ∧ Injective I ∧ Projective I ∧
          DominantDimensionAtLeast d (cokernel f)

def IsHigherAuslanderOfDimension (A : Type u) [Ring A] (d : ℕ) : Prop :=
  2 ≤ d ∧
    (∀ M : ModuleCat.{u} A, HasProjectiveDimensionLE M d) ∧
    (∃ M : ModuleCat.{u} A, ¬ HasProjectiveDimensionLT M d) ∧
    DominantDimensionAtLeast d (ModuleCat.of A A) ∧
    ¬ DominantDimensionAtLeast (d + 1) (ModuleCat.of A A)

theorem main :
    ∀ n : ℕ, ∃ B : ℕ,
      ∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
        IsConnectedRing A → HasSimpleCount A n →
          ∀ d : ℕ, IsHigherAuslanderOfDimension A d → d ≤ B := by
  sorry

end OMA.S_mo_254522
