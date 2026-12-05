import Mathlib
/-! # Chains of modules and direct limits
https://mathoverflow.net/questions/402020

The sequential ind-category Hom formula: equivalence classes of reindexed maps correspond bijectively to the inverse limit of the direct limits of stage Hom sets.
-/
namespace OMA.S_mo_402020
open CategoryTheory
universe u
variable {R : Type u} [Ring R]
abbrev Ch (R : Type u) [Ring R] := ℕ ⥤ ModuleCat.{u} R
abbrev step (Y : Ch R) {i j : ℕ} (h : i ≤ j) := Y.map (homOfLE h)
structure Rep (X Y : Ch R) where
  s : ℕ →o ℕ
  f : (i : ℕ) → X.obj i ⟶ Y.obj (s i)
  comm : ∀ {i j} (h : i ≤ j), step X h ≫ f j = f i ≫ step Y (s.monotone h)
abbrev Stage (A : ModuleCat.{u} R) (Y : Ch R) := Σ i, A ⟶ Y.obj i
def Later {A : ModuleCat.{u} R} {Y : Ch R} (p q : Stage A Y) := ∃ k, ∃ (h : p.1 ≤ k) (g : q.1 ≤ k), p.2 ≫ step Y h = q.2 ≫ step Y g
abbrev Val (Y : Ch R) (A : ModuleCat.{u} R) := Quot (@Later R _ A Y)
def restrictVal {A B : ModuleCat.{u} R} {Y : Ch R} (f : A ⟶ B) : Val Y B → Val Y A := Quot.map (fun p => ⟨p.1, f ≫ p.2⟩) (by intro p q ⟨k,h,g,e⟩; exact ⟨k,h,g,by simpa only [Category.assoc] using congrArg (f ≫ ·) e⟩)
def value {X Y : Ch R} (a : Rep X Y) (i : ℕ) : Val Y (X.obj i) := Quot.mk _ ⟨a.s i,a.f i⟩
def Agree {X Y : Ch R} (a b : Rep X Y) := ∀ i, Later (Y := Y) ⟨a.s i,a.f i⟩ ⟨b.s i,b.f i⟩
theorem main : ∀ (R : Type u) [Ring R] (X Y : Ch R), (∀ a b : Rep X Y, Agree a b ↔ value a = value b) ∧ (∀ t : (i : ℕ) → Val Y (X.obj i), (∃ a : Rep X Y, value a = t) ↔ ∀ {i j} (h : i ≤ j), restrictVal (step X h) (t j) = t i) := by sorry
end OMA.S_mo_402020
