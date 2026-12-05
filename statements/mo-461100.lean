import Mathlib

/-!
# Continuity of the Leray projection on smooth periodic vector fields in 3D

Source: https://mathoverflow.net/questions/461100

On the 3-torus `T^3 = (R / Z)^3`, every smooth periodic vector field `f` in
`C^infty(T^3, R^3)` admits a unique Helmholtz decomposition `f = a + g + h`,
where `a` is constant, `g` and `h` are smooth with mean zero, `curl g = 0`,
and `div h = 0`. The Leray projection `P f = h` is continuous with respect to
the Frechet topology induced by the `C^m` supremum seminorms.
-/

namespace OMA.S_mo_461100

open MeasureTheory AddCircle
open scoped ContDiff

/-- The three-dimensional torus `(R / Z)^3`. -/
abbrev Torus3 : Type := Fin 3 → AddCircle (1 : ℝ)

/-- Three-dimensional Euclidean vectors `R^3`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- The normalized Haar product measure on `Torus3`. -/
noncomputable def torusMeasure : Measure Torus3 :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)

/-- Periodic lift of a vector field on `Torus3` to `R^3`. -/
def lift (f : Torus3 → Vec3) (x : Vec3) : Vec3 :=
  f (fun i => (x i : AddCircle (1 : ℝ)))

/-- Smoothness (`C^infty`) of a vector field on `Torus3` via its periodic lift. -/
def IsSmoothField (f : Torus3 → Vec3) : Prop :=
  ContDiff ℝ ∞ (lift f)

/-- The vector space `C^infty(T^3, R^3)` of smooth periodic vector fields. -/
structure SmoothField where
  toFun : Torus3 → Vec3
  smooth' : IsSmoothField toFun

instance : CoeFun SmoothField (fun _ => Torus3 → Vec3) :=
  ⟨SmoothField.toFun⟩

instance : Zero SmoothField :=
  ⟨⟨0, contDiff_const⟩⟩

instance : Add SmoothField :=
  ⟨fun f g => ⟨f.toFun + g.toFun, f.smooth'.add g.smooth'⟩⟩

instance : Neg SmoothField :=
  ⟨fun f => ⟨-f.toFun, f.smooth'.neg⟩⟩

instance : Sub SmoothField :=
  ⟨fun f g => ⟨f.toFun - g.toFun, f.smooth'.sub g.smooth'⟩⟩

instance : SMul ℕ SmoothField :=
  ⟨fun n f => ⟨n • f.toFun, by
    have h : lift (n • f.toFun) = (n : ℝ) • lift f.toFun := by
      ext x i
      simp [lift]
    rw [IsSmoothField, h]
    exact contDiff_const.smul f.smooth'⟩⟩

instance : SMul ℤ SmoothField :=
  ⟨fun n f => ⟨n • f.toFun, by
    have h : lift (n • f.toFun) = (n : ℝ) • lift f.toFun := by
      ext x i
      simp [lift]
    rw [IsSmoothField, h]
    exact contDiff_const.smul f.smooth'⟩⟩

instance : SMul ℝ SmoothField :=
  ⟨fun c f => ⟨c • f.toFun, contDiff_const.smul f.smooth'⟩⟩

instance : AddCommGroup SmoothField :=
  Function.Injective.addCommGroup SmoothField.toFun
    (fun a b h => by cases a; cases b; congr)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ SmoothField :=
  Function.Injective.module ℝ
    { toFun := SmoothField.toFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b h => by cases a; cases b; congr)
    (fun _ _ => rfl)

/-- The closed unit cube `[0, 1]^3` in `R^3`, a fundamental domain for `Torus3`. -/
def unitCube : Set Vec3 := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

/-- The `m`-th order `C^m` supremum seminorm on `SmoothField`. -/
noncomputable def frechetSeminorm (m : ℕ) : Seminorm ℝ SmoothField where
  toFun f := ⨆ x : unitCube, ‖iteratedFDeriv ℝ m (lift f.toFun) x.1‖
  map_zero' := by
    have : Nonempty unitCube := ⟨⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩⟩
    have hz : lift (0 : SmoothField).toFun = (0 : Vec3 → Vec3) := rfl
    simp [hz]
  add_le' f g := by
    have : Nonempty unitCube := ⟨⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩⟩
    have hc : CompactSpace unitCube :=
      isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)
    have hbdd : ∀ u : SmoothField,
        BddAbove (Set.range fun x : unitCube => ‖iteratedFDeriv ℝ m (lift u.toFun) x.1‖) := by
      intro u
      exact (isCompact_range
        ((u.smooth'.continuous_iteratedFDeriv
          (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).comp continuous_subtype_val).norm).bddAbove
    refine ciSup_le fun x => ?_
    have hadd : iteratedFDeriv ℝ m (lift (f + g).toFun) x.1 =
        iteratedFDeriv ℝ m (lift f.toFun) x.1 + iteratedFDeriv ℝ m (lift g.toFun) x.1 := by
      change iteratedFDeriv ℝ m (lift f.toFun + lift g.toFun) x.1 = _
      exact congrFun (iteratedFDeriv_add (f.smooth'.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤)))
        (g.smooth'.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤)))) x.1
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup (hbdd f) x) (le_ciSup (hbdd g) x))
  neg' f := by
    have hneg : ∀ x : Vec3, ‖iteratedFDeriv ℝ m (lift (-f).toFun) x‖ =
        ‖iteratedFDeriv ℝ m (lift f.toFun) x‖ := fun x => by
      change ‖iteratedFDeriv ℝ m (-lift f.toFun) x‖ = _
      rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
    simp_rw [hneg]
  smul' c f := by
    have : Nonempty unitCube := ⟨⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩⟩
    have hsm : ∀ x : Vec3, ‖iteratedFDeriv ℝ m (lift (c • f).toFun) x‖ =
        ‖c‖ * ‖iteratedFDeriv ℝ m (lift f.toFun) x‖ := fun x => by
      change ‖iteratedFDeriv ℝ m (c • lift f.toFun) x‖ = _
      rw [iteratedFDeriv_const_smul_apply
        (f.smooth'.contDiffAt.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))), norm_smul]
    simp_rw [hsm, Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- The countable family of `C^m` seminorms defining the Frechet topology on `SmoothField`. -/
noncomputable def frechetSeminorms : SeminormFamily ℝ SmoothField ℕ :=
  frechetSeminorm

/-- The Frechet topology on `SmoothField` induced by `frechetSeminorms`. -/
noncomputable instance : TopologicalSpace SmoothField :=
  frechetSeminorms.moduleFilterBasis.topology

/-- Partial derivative along the `j`-th standard coordinate vector. -/
noncomputable def partialDeriv (j : Fin 3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ F x (Pi.single j 1)

/-- Divergence `div v` of a periodic vector field via its lift at `x`. -/
noncomputable def divergence (v : Torus3 → Vec3) (x : Vec3) : ℝ :=
  ∑ j : Fin 3, partialDeriv j (fun y => lift v y j) x

/-- Curl `curl v` of a periodic vector field via its lift at `x`. -/
noncomputable def curl (v : Torus3 → Vec3) (x : Vec3) : Vec3 :=
  ![partialDeriv 1 (fun y => lift v y 2) x - partialDeriv 2 (fun y => lift v y 1) x,
    partialDeriv 2 (fun y => lift v y 0) x - partialDeriv 0 (fun y => lift v y 2) x,
    partialDeriv 0 (fun y => lift v y 1) x - partialDeriv 1 (fun y => lift v y 0) x]

/-- The Helmholtz decomposition `f = a + g + h` into constant, zero-mean curl-free,
and zero-mean divergence-free smooth periodic components. -/
structure IsHelmholtzDecomp (f : SmoothField) (a : Vec3) (g h : SmoothField) : Prop where
  eq_sum : ∀ t : Torus3, f t = a + g t + h t
  mean_g : (∫ t : Torus3, g t ∂torusMeasure) = 0
  mean_h : (∫ t : Torus3, h t ∂torusMeasure) = 0
  curl_g : ∀ x : Vec3, curl g x = 0
  div_h : ∀ x : Vec3, divergence h x = 0

/-- Every smooth periodic vector field on `T^3` has a unique Helmholtz decomposition,
and the resulting Leray projection is continuous with respect to the Frechet topology. -/
theorem main :
    (∀ f : SmoothField, ∃! p : Vec3 × SmoothField × SmoothField,
      IsHelmholtzDecomp f p.1 p.2.1 p.2.2) ∧
    (∀ P : SmoothField → SmoothField,
      (∀ f : SmoothField, ∃ a g, IsHelmholtzDecomp f a g (P f)) → Continuous P) := by
  sorry

end OMA.S_mo_461100
