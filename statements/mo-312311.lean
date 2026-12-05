import Mathlib

/-!
# Periodic syzygies and cosyzygies of a finite-dimensional algebra

Source: https://mathoverflow.net/questions/312311/question-on-syzygies
Credit: @romechenko

All syzygies and cosyzygies are taken in the category of left modules.
The left action on the dual is induced by right multiplication on the
regular algebra. Projective covers use superfluous kernels, and
injective envelopes use essential images.
-/

namespace OMA.S_mo_312311

open CategoryTheory

universe u

/-- Left action on the dual of the right regular module. -/
def dualAction (K A : Type u) [Field K] [Ring A] [Algebra K A] :
    A →+* Module.End K (Module.Dual K A) where
  toFun a := (LinearMap.mulRight K a).dualMap
  map_one' := by
    ext f x
    change f (x * 1) = f x
    rw [mul_one]
  map_zero' := by
    ext f x
    change f (x * 0) = 0
    rw [mul_zero, map_zero]
  map_add' a b := by
    ext f x
    change f (x * (a + b)) = f (x * a) + f (x * b)
    rw [mul_add, map_add]
  map_mul' a b := by
    ext f x
    change f (x * (a * b)) = f ((x * a) * b)
    rw [mul_assoc]

def regularDual (K A : Type u) [Field K] [Ring A] [Algebra K A] :
    ModuleCat.{u} A :=
  letI : Module A (Module.Dual K A) := Module.compHom _ (dualAction K A)
  ModuleCat.of A (Module.Dual K A)

def IsProjectiveCover {A : Type u} [Ring A] {P M : ModuleCat.{u} A}
    (f : P ⟶ M) : Prop :=
  Projective P ∧ Function.Surjective f.hom ∧
    ∀ S : Submodule A P, S ⊔ LinearMap.ker f.hom = ⊤ → S = ⊤

def IsInjectiveEnvelope {A : Type u} [Ring A] {M I : ModuleCat.{u} A}
    (f : M ⟶ I) : Prop :=
  Injective I ∧ Function.Injective f.hom ∧
    ∀ S : Submodule A I, S ⊓ LinearMap.range f.hom = ⊥ → S = ⊥

def IsSyzygy {A : Type u} [Ring A] :
    ℕ → ModuleCat.{u} A → ModuleCat.{u} A → Prop
  | 0, M, N => Nonempty (M ≅ N)
  | i + 1, M, N => ∃ (P : ModuleCat.{u} A) (f : P ⟶ M),
      IsProjectiveCover f ∧
        IsSyzygy i (ModuleCat.of A (LinearMap.ker f.hom)) N

def IsCosyzygy {A : Type u} [Ring A] :
    ℕ → ModuleCat.{u} A → ModuleCat.{u} A → Prop
  | 0, M, N => Nonempty (M ≅ N)
  | i + 1, M, N => ∃ (I : ModuleCat.{u} A) (f : M ⟶ I),
      IsInjectiveEnvelope f ∧
        IsCosyzygy i (ModuleCat.of A (I ⧸ LinearMap.range f.hom)) N

noncomputable def vectorDimension (K A : Type u) [Field K] [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : ℕ :=
  letI : Module K M := Module.compHom M (algebraMap K A)
  Module.finrank K M

theorem main :
    ∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      ∀ (i k : ℕ), 1 ≤ i → 1 ≤ k →
        ∀ U V : ModuleCat.{u} A,
          IsSyzygy i (regularDual K A) U →
          IsSyzygy (i + k) (regularDual K A) V → Nonempty (U ≅ V) →
            ∃ P Q : ModuleCat.{u} A,
              IsCosyzygy i (ModuleCat.of A A) P ∧
              IsCosyzygy (i + k) (ModuleCat.of A A) Q ∧ Nonempty (P ≅ Q) ∧
              (k = 1 → vectorDimension K A P = vectorDimension K A U) := by
  sorry

end OMA.S_mo_312311
