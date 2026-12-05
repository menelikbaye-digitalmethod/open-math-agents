import Mathlib

/-!
# A spin extension of a Coxeter group

Source: https://mathoverflow.net/questions/285263
Credit: @saphitv

The indices of `M` name the simple reflections of the Coxeter group `M.Group`.
Mathlib uses the entry zero for an infinite off-diagonal Coxeter exponent.
The sign `true` denotes `−1`, and the signs at other pairs have no effect.
The question asks whether the extra involution remains nontrivial in the
presented group, equivalently whether the indicated map from `ℤ/2ℤ` is injective.
-/

namespace OMA.S_mo_285263

universe u

def FinitePair {S : Type u} (M : CoxeterMatrix S) (s t : S) : Prop :=
  s ≠ t ∧ M s t ≠ 0

/-- Relators for the spin extension, using `none` for the extra generator. -/
def spinRelations {S : Type u} (M : CoxeterMatrix S) (neg : S → S → Bool) :
    Set (FreeGroup (Option S)) :=
  let q : FreeGroup (Option S) := FreeGroup.of none
  let a : S → FreeGroup (Option S) := fun s => FreeGroup.of (some s)
  {r | (∃ s, r = a s ^ 2) ∨ r = q ^ 2 ∨
    (∃ s, r = q * a s * q⁻¹ * (a s)⁻¹) ∨
    ∃ s t, FinitePair M s t ∧
      r = (a s * a t) ^ M s t * (if neg s t then q else 1)⁻¹}

/-- The image of the extra generator in the spin extension. -/
def centralGenerator {S : Type u} (M : CoxeterMatrix S) (neg : S → S → Bool) :
    PresentedGroup (spinRelations M neg) :=
  PresentedGroup.of none

theorem main : ∀ (S : Type u) (M : CoxeterMatrix S) (neg : S → S → Bool),
    (∀ s t, FinitePair M s t → neg s t = neg t s) →
    (∀ s t s' t', FinitePair M s t → FinitePair M s' t' → ∀ g : M.Group,
      M.simple s' = g * M.simple s * g⁻¹ → M.simple t' = g * M.simple t * g⁻¹ →
        neg s t = neg s' t') →
    centralGenerator M neg ≠ 1 := by
  sorry

end OMA.S_mo_285263
