import Mathlib

/-!
# MathOverflow 464098

Source: https://mathoverflow.net/questions/464098

Is every free action of the additive group 𝔾_a on the affine space 𝔸³ conjugate
to a translation? In characteristic zero the answer is yes (Kaliman). The
question is what happens over an algebraically closed field of positive
characteristic. (The analogous question for 𝔸² is known in every
characteristic, by Rentschler and Miyanishi.)

𝔾_a is affine 1-space, with addition of the standard coordinate. An action on
𝔸³ is a morphism 𝔾_a × 𝔸³ → 𝔸³ over the base that is unital for the zero
section (and, as usual, associative). Freeness is the condition that the shear
map (g, x) ↦ (g · x, x) is a monomorphism. A translation means the standard
action (t, (x₀, x₁, x₂)) ↦ (x₀+t, x₁, x₂), and conjugacy is by an
automorphism of 𝔸³ over the base.
-/

open AlgebraicGeometry AlgebraicGeometry.AffineSpace CategoryTheory Limits

namespace OMA.S_mo_464098

universe u

variable (k : Type u) [Field k]

/-- The base scheme `Spec k`. -/
noncomputable abbrev Base : Scheme.{u} := Spec (.of k)

/-- The additive group `𝔾_a` over `k`, as affine 1-space. -/
noncomputable abbrev Ga : Scheme.{u} := 𝔸(PUnit.{u + 1}; Base k)

/-- Affine 3-space over `k`. -/
noncomputable abbrev A3 : Scheme.{u} := 𝔸(ULift.{u} (Fin 3); Base k)

/-- The domain of a `𝔾_a`-action on `𝔸^3`. -/
noncomputable abbrev GaTimesA3 : Scheme.{u} := pullback (Ga k ↘ Base k) (A3 k ↘ Base k)

/-- The addition map of `𝔾_a`. -/
noncomputable def gaAdd : pullback (Ga k ↘ Base k) (Ga k ↘ Base k) ⟶ Ga k :=
  homOfVector (pullback.fst _ _ ≫ Ga k ↘ Base k)
    (fun _ =>
      (pullback.fst (Ga k ↘ Base k) (Ga k ↘ Base k)).appTop (coord (Base k) ⟨⟩) +
        (pullback.snd (Ga k ↘ Base k) (Ga k ↘ Base k)).appTop (coord (Base k) ⟨⟩))

/-- The zero section of `𝔾_a`. -/
noncomputable def gaZero : Base k ⟶ Ga k :=
  homOfVector (𝟙 (Base k)) (fun _ => 0)

/-- Standard translation action: `(t, (x₀,x₁,x₂)) ↦ (x₀+t, x₁, x₂)`. -/
noncomputable def translationAction : GaTimesA3 k ⟶ A3 k :=
  homOfVector (pullback.snd _ _ ≫ A3 k ↘ Base k)
    (fun i =>
      let x := (pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) i)
      let t := (pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨⟩)
      if i.down = 0 then x + t else x)

/-- The zero section times the identity, `A³ → 𝔾_a × 𝔸³`. -/
noncomputable def zeroTimesId : A3 k ⟶ GaTimesA3 k :=
  pullback.lift (A3 k ↘ Base k ≫ gaZero k) (𝟙 (A3 k)) (by
    simp [gaZero, homOfVector_over])

/-- An action of `𝔾_a` on `𝔸^3` over `k`. -/
structure GaAction where
  act : GaTimesA3 k ⟶ A3 k
  is_over : act ≫ A3 k ↘ Base k = pullback.snd _ _ ≫ A3 k ↘ Base k
  unital : zeroTimesId k ≫ act = 𝟙 (A3 k)

variable {k}

/-- The shear map `(g, x) ↦ (g · x, x)`. -/
noncomputable def shear (μ : GaAction k) : GaTimesA3 k ⟶ pullback (A3 k ↘ Base k) (A3 k ↘ Base k) :=
  pullback.lift μ.act (pullback.snd _ _) (by rw [μ.is_over])

/-- The action is free if the shear map is a monomorphism. -/
def GaAction.IsFree (μ : GaAction k) : Prop :=
  Mono (shear μ)

/-- An automorphism of `𝔸^3` over `k`. -/
def IsAutoOver (φ : A3 k ⟶ A3 k) : Prop :=
  IsIso φ ∧ φ ≫ A3 k ↘ Base k = A3 k ↘ Base k

/-- `id_𝔾_a × φ`, used to conjugate an action. -/
noncomputable def idTimes (φ : A3 k ⟶ A3 k) (hφ : φ ≫ A3 k ↘ Base k = A3 k ↘ Base k) :
    GaTimesA3 k ⟶ GaTimesA3 k :=
  pullback.map _ _ _ _ (𝟙 (Ga k)) φ (𝟙 (Base k)) (by simp) (by simp [hφ])

/-- `μ` is conjugate to the translation action. -/
def GaAction.IsConjugateToTranslation (μ : GaAction k) : Prop :=
  ∃ (φ : A3 k ⟶ A3 k) (hφ : IsAutoOver φ),
    μ.act ≫ φ = idTimes φ hφ.2 ≫ translationAction k

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k],
      ringChar k ≠ 0 →
      ∀ μ : GaAction k, μ.IsFree → μ.IsConjugateToTranslation := by
  sorry

end OMA.S_mo_464098
