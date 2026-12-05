import OMAStatements.S_mo_412142
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.FinCases

/-!
Multiplication by two gives a periodic free resolution of the residue field of
`ZMod 4`. Tensoring with the Matlis dual of the residue field and its injective
hull gives degree-one homology isomorphic to the residue field. After base
change, the differentials vanish and the degree-one homology has rank two.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace OMA.S_mo_412142

noncomputable section

universe u

private abbrev R₀ := ULift.{u} (ZMod 4)

private instance : Nontrivial R₀.{u} := ⟨0, 1, by decide⟩

private lemma zmod_four_cases (x : R₀.{u}) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have finCases (y : Fin 4) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
    fin_cases y <;> decide
  rcases finCases x.down with h | h | h | h
  · exact Or.inl (congrArg ULift.up h)
  · exact Or.inr (Or.inl (congrArg ULift.up h))
  · exact Or.inr (Or.inr (Or.inl (congrArg ULift.up h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg ULift.up h)))

private lemma unit_three : IsUnit (3 : R₀.{u}) :=
  IsUnit.of_mul_eq_one 3 (by decide : (3 : R₀.{u}) * 3 = 1)

private instance : IsLocalRing R₀.{u} :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases zmod_four_cases.{u} x with rfl | rfl | rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl isUnit_one
    · exact Or.inr (show IsUnit (3 : R₀.{u}) from unit_three.{u})
    · exact Or.inl unit_three.{u}

private abbrev K₀ := IsLocalRing.ResidueField R₀.{u}
private abbrev U := ModuleCat.of R₀.{u} R₀.{u}
private abbrev K := ModuleCat.of R₀.{u} K₀.{u}
private abbrev res := IsLocalRing.residue R₀.{u}

private lemma twice_twice (x : R₀.{u}) : 2 * (2 * x) = 0 := by
  rw [← mul_assoc, show (2 : R₀.{u}) * 2 = 0 by decide, zero_mul]

private lemma twice_eq_zero (x : R₀.{u}) : 2 * x = 0 ↔ x = 0 ∨ x = 2 := by
  rcases zmod_four_cases.{u} x with rfl | rfl | rfl | rfl <;> decide

private lemma exists_twice (x : R₀.{u}) (hx : 2 * x = 0) : ∃ y : R₀.{u}, 2 * y = x := by
  rcases (twice_eq_zero.{u} x).mp hx with rfl | rfl
  · exact ⟨0, mul_zero _⟩
  · exact ⟨1, mul_one _⟩

private lemma res_two : res.{u} (2 : R₀.{u}) = 0 := by
  have h : res.{u} (2 : R₀.{u}) * res.{u} 2 = 0 := by
    rw [← map_mul, show (2 : R₀.{u}) * 2 = 0 by decide, map_zero]
  exact (mul_eq_zero.mp h).elim id id

private lemma res_eq_zero (x : R₀.{u}) : res.{u} x = 0 ↔ 2 * x = 0 := by
  rcases zmod_four_cases.{u} x with rfl | rfl | rfl | rfl
  · simp
  · simp [show (2 : R₀.{u}) ≠ 0 by decide]
  · simp [res_two.{u}, show (2 : R₀.{u}) * 2 = 0 by decide]
  · exact iff_of_false ((unit_three.{u}.map res.{u}).ne_zero) (by decide)

private def residueLinear : R₀.{u} →ₗ[R₀.{u}] K₀.{u} := Algebra.linearMap R₀.{u} K₀.{u}

private instance : Module.Finite R₀.{u} K₀.{u} :=
  Module.Finite.of_surjective residueLinear.{u} IsLocalRing.residue_surjective

private def twiceLinear : R₀.{u} →ₗ[R₀.{u}] R₀.{u} :=
  (2 : R₀.{u}) • LinearMap.id

private def hullEmbedding : K₀.{u} →ₗ[R₀.{u}] R₀.{u} :=
  (IsLocalRing.maximalIdeal R₀.{u}).liftQ twiceLinear.{u} (by
    intro x hx
    exact (res_eq_zero.{u} x).mp ((IsLocalRing.residue_eq_zero_iff x).mpr hx))

private lemma hullEmbedding_res (x : R₀.{u}) : hullEmbedding.{u} (res.{u} x) = 2 * x := rfl

private lemma hullEmbedding_injective : Function.Injective hullEmbedding.{u} := by
  apply (LinearMap.ker_eq_bot).1
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  exact (res_eq_zero.{u} y).mpr (show 2 * y = 0 from hx)

private lemma hullEmbedding_range (x : R₀.{u}) : x ∈ LinearMap.range hullEmbedding.{u} ↔ 2 * x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    exact twice_twice.{u} z
  · intro hx
    obtain ⟨y, rfl⟩ := exists_twice.{u} x hx
    exact ⟨res.{u} y, hullEmbedding_res.{u} y⟩

private lemma ideals_of_zmod_four (I : Ideal R₀.{u}) :
    I = ⊥ ∨ I = ⊤ ∨ I = Ideal.span {2} := by
  by_cases ht : I = ⊤
  · exact Or.inr (Or.inl ht)
  have hI : ∀ x ∈ I, x = 0 ∨ x = 2 := by
    intro x hx
    rcases zmod_four_cases.{u} x with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (ht (Ideal.eq_top_of_isUnit_mem I hx isUnit_one))
    · exact Or.inr rfl
    · exact False.elim (ht (Ideal.eq_top_of_isUnit_mem I hx unit_three.{u}))
  by_cases h₂ : (2 : R₀.{u}) ∈ I
  · refine Or.inr (Or.inr (le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr h₂)))
    intro x hx
    rcases hI x hx with rfl | rfl
    · exact Submodule.zero_mem _
    · exact Ideal.subset_span (Set.mem_singleton _)
  · refine Or.inl (le_antisymm ?_ bot_le)
    intro x hx
    rcases hI x hx with rfl | rfl
    · exact Submodule.zero_mem _
    · exact False.elim (h₂ hx)

private lemma zmod_four_injective : Module.Injective R₀.{u} R₀.{u} := by
  apply Module.Baer.iff_injective.mp
  intro I g
  rcases ideals_of_zmod_four.{u} I with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    intro x hx
    have h : x = 0 := hx
    subst x
    exact (map_zero g).symm
  · exact ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ => trivial), fun _ _ => rfl⟩
  · let t : Ideal.span ({2} : Set R₀.{u}) := ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩
    have ht : (2 : R₀.{u}) • t = 0 := by
      apply Subtype.ext
      decide
    have hg : 2 * g t = 0 := by
      change (2 : R₀.{u}) • g t = 0
      rw [← map_smul, ht, map_zero]
    obtain ⟨a, ha⟩ := exists_twice.{u} (g t) hg
    refine ⟨a • LinearMap.id, ?_⟩
    intro x hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hx
    subst x
    have hb' : (⟨2 * b, hx⟩ : Ideal.span ({2} : Set R₀.{u})) = b • t := by
      apply Subtype.ext
      exact mul_comm _ _
    rw [hb', map_smul]
    change a * (2 * b) = b * g t
    rw [← ha]
    ac_rfl

private lemma hull : IsResidueFieldHull R₀.{u} U.{u} := by
  refine ⟨zmod_four_injective.{u}, hullEmbedding.{u}, hullEmbedding_injective.{u}, ?_⟩
  intro x hx
  by_cases h : 2 * x = 0
  · refine ⟨1, ?_, ?_⟩
    · rwa [one_smul]
    · change (1 : R₀.{u}) * x ∈ LinearMap.range hullEmbedding.{u}
      rw [one_mul]
      exact (hullEmbedding_range.{u} x).mpr h
  · exact ⟨2, h, (hullEmbedding_range.{u} (2 * x)).mpr (twice_twice.{u} x)⟩

private def dualize : K₀.{u} →ₗ[R₀.{u}] (K₀.{u} →ₗ[R₀.{u}] R₀.{u}) :=
  (LinearMap.compRight (M := K₀.{u}) R₀.{u} hullEmbedding.{u}).comp (LinearMap.mul R₀.{u} K₀.{u})

private lemma dualize_apply (x y : K₀.{u}) : dualize.{u} x y = hullEmbedding.{u} (x * y) := rfl

private def dualEquiv : K₀.{u} ≃ₗ[R₀.{u}] (K₀.{u} →ₗ[R₀.{u}] R₀.{u}) :=
  LinearEquiv.ofBijective dualize.{u} (by
    constructor
    · intro x y h
      apply hullEmbedding_injective.{u}
      simpa only [dualize_apply.{u}, mul_one] using congrArg (fun f : K₀.{u} →ₗ[R₀.{u}] R₀.{u} => f 1) h
    · intro f
      have h : (2 : R₀.{u}) * f 1 = 0 := by
        change (2 : R₀.{u}) • f 1 = 0
        rw [← map_smul]
        change f (res.{u} (2 : R₀.{u}) * 1) = 0
        simp [res_two.{u}]
      obtain ⟨x, hx⟩ := (hullEmbedding_range.{u} (f 1)).mpr h
      refine ⟨x, LinearMap.ext fun y => ?_⟩
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
      rw [dualize_apply.{u}, mul_comm]
      have hr : r • (1 : K₀.{u}) = res.{u} r := by change res.{u} r * 1 = res.{u} r; exact mul_one _
      rw [← hr] at ⊢
      change hullEmbedding.{u} ((r • 1 : K₀.{u}) * x) = f (r • (1 : K₀.{u}))
      rw [smul_mul_assoc, one_mul, map_smul, map_smul, hx])

private def twice : U.{u} ⟶ U.{u} := ModuleCat.ofHom twiceLinear.{u}

private lemma twice_add : twice.{u} = 𝟙 U.{u} + 𝟙 U.{u} := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change 2 * x = x + x
  rw [two_mul]

private lemma twice_sq : twice.{u} ≫ twice.{u} = 0 := by
  exact ModuleCat.hom_ext (LinearMap.ext twice_twice.{u})

private abbrev periodic : ChainComplex (ModuleCat.{u} R₀.{u}) ℕ :=
  ChainComplex.of (fun _ => U.{u}) (fun _ => twice.{u}) (fun _ => twice_sq.{u})

private lemma periodic_d (j : ℕ) : periodic.{u}.d (j + 1) j = twice.{u} :=
  ChainComplex.of_d (fun _ => U.{u}) (fun _ => twice.{u}) j

private def augmentation : U.{u} ⟶ K.{u} := ModuleCat.ofHom residueLinear.{u}

private lemma twice_augmentation : twice.{u} ≫ augmentation.{u} = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change res.{u} (2 * x) = 0
  simp [res_two.{u}]

private def augmented : periodic.{u} ⟶ (ChainComplex.single₀ (ModuleCat.{u} R₀.{u})).obj K.{u} :=
  (ChainComplex.toSingle₀Equiv periodic.{u} K.{u}).symm ⟨augmentation.{u}, by
    rw [periodic_d.{u}]
    exact twice_augmentation.{u}⟩

private lemma augmented_zero : augmented.{u}.f 0 = augmentation.{u} :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private lemma augmentation_exact : (ShortComplex.mk twice.{u} augmentation.{u} twice_augmentation.{u}).Exact :=
  (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => exists_twice.{u} x ((res_eq_zero.{u} x).mp hx)

private lemma periodic_exact (n : ℕ) : periodic.{u}.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change periodic.{u}.d (n + 1) n x = 0 at hx
  change ∃ y, periodic.{u}.d (n + 1 + 1) (n + 1) y = x
  rw [periodic_d.{u}] at hx ⊢
  exact exists_twice.{u} x hx

private def resolution : ProjectiveResolution K.{u} where
  complex := periodic.{u}
  projective _ := by change Projective U.{u}; infer_instance
  π := augmented.{u}
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).mpr ⟨augmentation_exact.{u}, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by change (𝟙 U.{u}) ≫ twice.{u} = periodic.{u}.d 1 0 ≫ (𝟙 U.{u})
                rw [Category.id_comp, Category.comp_id]
                exact (periodic_d.{u} 0).symm)
            (by
              change (𝟙 U.{u}) ≫ augmentation.{u} = augmented.{u}.f 0 ≫ (𝟙 K.{u})
              calc
                _ = augmentation.{u} := Category.id_comp _
                _ = augmentation.{u} ≫ 𝟙 K.{u} := (Category.comp_id _).symm
                _ = _ := congrArg (fun d : U.{u} ⟶ K.{u} => d ≫ 𝟙 K.{u}) augmented_zero.{u}.symm)
        · change Epi (augmented.{u}.f 0)
          rw [augmented_zero.{u}]
          exact (ModuleCat.epi_iff_surjective _).mpr IsLocalRing.residue_surjective
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact periodic_exact.{u} n
      · apply ChainComplex.exactAt_succ_single_obj⟩

private abbrev mappedComplex (D : Type*) [Category D] [Abelian D]
    (F : ModuleCat.{u} R₀.{u} ⥤ D) [F.Additive] : ChainComplex D ℕ :=
  (F.mapHomologicalComplex _).obj periodic.{u}

private lemma mapped_d {D : Type*} [Category D] [Abelian D]
    (F : ModuleCat.{u} R₀.{u} ⥤ D) [F.Additive] (j : ℕ) :
    (mappedComplex D F).d (j + 1) j = 𝟙 (F.obj U.{u}) + 𝟙 (F.obj U.{u}) := by
  change F.map (periodic.{u}.d (j + 1) j) = _
  rw [periodic_d.{u}]
  change F.map twice.{u} = _
  rw [twice_add.{u}, F.map_add, F.map_id]

private abbrev degreeOne {D : Type*} [Category D] [Abelian D]
    (F : ModuleCat.{u} R₀.{u} ⥤ D) [F.Additive] : ShortComplex D :=
  (mappedComplex D F).sc' 2 1 0

private def derivedOne {D : Type*} [Category D] [Abelian D]
    (F : ModuleCat.{u} R₀.{u} ⥤ D) [F.Additive] :
    (F.leftDerived 1).obj K.{u} ≅ (degreeOne F).homology :=
  resolution.{u}.isoLeftDerivedObj F 1 ≪≫
    (mappedComplex D F).homologyIsoSc' 2 1 0 (by simp) (by simp)

private abbrev N₀ := ModuleCat.of R₀.{u} (K₀.{u} × R₀.{u})

private def coeffIso : coefficients K.{u} U.{u} ≅ N₀.{u} :=
  (dualEquiv.{u}.symm.prodCongr (LinearEquiv.refl R₀.{u} R₀.{u})).toModuleIso

private def doubleN : N₀.{u} ⟶ N₀.{u} := 𝟙 N₀.{u} + 𝟙 N₀.{u}

private lemma doubleN_apply (x : N₀.{u}) : doubleN.{u} x = (0, 2 * x.2) := by
  have h : (2 : R₀.{u}) • x.1 = 0 := by
    change res.{u} 2 * x.1 = 0
    rw [res_two.{u}, zero_mul]
  rw [two_smul] at h
  change (x.1 + x.1, x.2 + x.2) = _
  rw [h, two_mul]

private abbrev doubleComplex : ShortComplex (ModuleCat.{u} R₀.{u}) :=
  ShortComplex.mk doubleN.{u} doubleN.{u} (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change doubleN.{u} (doubleN.{u} x) = (0, 0)
    calc
      _ = (0, 2 * (doubleN.{u} x).2) := doubleN_apply.{u} _
      _ = (0, 2 * (2 * x.2)) :=
        congrArg (fun y : N₀.{u} => ((0 : K₀.{u}), 2 * y.2)) (doubleN_apply.{u} x)
      _ = (0, 0) := congrArg (fun y : R₀.{u} => ((0 : K₀.{u}), y)) (twice_twice.{u} x.2))

private def projCycles : LinearMap.ker doubleN.{u}.hom →ₗ[R₀.{u}] K₀.{u} :=
  (LinearMap.fst R₀.{u} K₀.{u} R₀.{u}).comp (LinearMap.ker doubleN.{u}.hom).subtype

private lemma projCycles_surj : Function.Surjective projCycles.{u} := by
  intro x
  refine ⟨⟨(x, 0), ?_⟩, rfl⟩
  change doubleN.{u} (x, 0) = (0, 0)
  rw [doubleN_apply.{u}, mul_zero]

private lemma cycles_range :
    LinearMap.range doubleComplex.{u}.moduleCatToCycles = LinearMap.ker projCycles.{u} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (doubleN.{u} y).1 = 0
    rw [doubleN_apply.{u}]
  · intro hx
    have hx₁ : x.val.1 = 0 := hx
    have hx₂ : (2 : R₀.{u}) * x.val.2 = 0 := by
      have h : doubleN.{u} x.val = 0 := x.property
      rw [doubleN_apply.{u}] at h
      exact congrArg Prod.snd h
    obtain ⟨y, hy⟩ := exists_twice.{u} x.val.2 hx₂
    refine ⟨(0, y), Subtype.ext ?_⟩
    change doubleN.{u} (0, y) = x.val
    rw [doubleN_apply.{u}]
    exact Prod.ext hx₁.symm hy

private def doubleHomology : doubleComplex.{u}.homology ≅ K.{u} :=
  doubleComplex.{u}.moduleCatHomologyIso ≪≫
    ((Submodule.quotEquivOfEq _ _ cycles_range.{u}).trans
      (LinearMap.quotKerEquivOfSurjective projCycles.{u} projCycles_surj.{u})).toModuleIso

private def leftTor : (((Tor' (ModuleCat.{u} R₀.{u}) 1).obj K.{u}).obj (coefficients K.{u} U.{u})) ≅ K.{u} := by
  let F := tensorRight (coefficients K.{u} U.{u})
  let e : F.obj U.{u} ≅ N₀.{u} := (λ_ (coefficients K.{u} U.{u})) ≪≫ coeffIso.{u}
  have h₁ : (degreeOne F).f = 𝟙 (F.obj U.{u}) + 𝟙 (F.obj U.{u}) := mapped_d F 1
  have h₂ : (degreeOne F).g = 𝟙 (F.obj U.{u}) + 𝟙 (F.obj U.{u}) := mapped_d F 0
  have comm (d : F.obj U.{u} ⟶ F.obj U.{u}) (hd : d = 𝟙 (F.obj U.{u}) + 𝟙 (F.obj U.{u})) :
      e.hom ≫ doubleN.{u} = d ≫ e.hom := by
    change e.hom ≫ (𝟙 N₀.{u} + 𝟙 N₀.{u}) = d ≫ e.hom
    rw [hd, Preadditive.comp_add, Preadditive.add_comp]
    simp
  let i : degreeOne F ≅ doubleComplex.{u} := ShortComplex.isoMk e e e (comm _ h₁) (comm _ h₂)
  exact derivedOne F ≪≫ ShortComplex.homologyMapIso i ≪≫ doubleHomology.{u}

section BaseChange

variable {S : Type u} [CommRing S]

private def extendUnit (f : R₀.{u} →+* S) :
    (ModuleCat.extendScalars f).obj U.{u} ≅ ModuleCat.of S S := by
  letI : Algebra R₀.{u} S := f.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R₀.{u} S S).toModuleIso

private def extendResidue (g : K₀.{u} →+* S) :
    (ModuleCat.extendScalars (g.comp res.{u})).obj K.{u} ≅ ModuleCat.of S S := by
  letI : Algebra R₀.{u} S := (g.comp res.{u}).toAlgebra
  let I := IsLocalRing.maximalIdeal R₀.{u}
  have hI : I.map (algebraMap R₀.{u} S) = ⊥ := by
    apply (Ideal.map_eq_bot_iff_le_ker _).mpr
    intro x hx
    change g (res.{u} x) = 0
    rw [(IsLocalRing.residue_eq_zero_iff x).mpr hx, map_zero]
  exact (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv).trans
    (Submodule.quotEquivOfEqBot _ hI)).toModuleIso

private def extendProduct (f : R₀.{u} →+* S) :
    (ModuleCat.extendScalars f).obj N₀.{u} ≅
      ModuleCat.of S (((ModuleCat.extendScalars f).obj K.{u}) × ((ModuleCat.extendScalars f).obj U.{u})) := by
  letI : Algebra R₀.{u} S := f.toAlgebra
  exact (TensorProduct.prodRight R₀.{u} S S K₀.{u} R₀.{u}).toModuleIso

private def rightTor (f : R₀.{u} →+* S) (h : (2 : S) = 0) :
    ((baseChangedTensor f (coefficients K.{u} U.{u})).leftDerived 1).obj K.{u} ≅
      (ModuleCat.extendScalars f).obj (coefficients K.{u} U.{u}) := by
  let F := baseChangedTensor f (coefficients K.{u} U.{u})
  have hz : 𝟙 (F.obj U.{u}) + 𝟙 (F.obj U.{u}) = 0 := by
    ext x
    change x + x = 0
    rw [← two_smul S, h, zero_smul]
  have hf : (degreeOne F).f = 0 := (mapped_d F 1).trans hz
  have hg : (degreeOne F).g = 0 := (mapped_d F 0).trans hz
  exact derivedOne F ≪≫ (ShortComplex.LeftHomologyData.ofZeros (degreeOne F) hf hg).homologyIso ≪≫
    (tensorRight ((ModuleCat.extendScalars f).obj (coefficients K.{u} U.{u}))).mapIso (extendUnit.{u} f) ≪≫
    (λ_ ((ModuleCat.extendScalars f).obj (coefficients K.{u} U.{u})))

private lemma no_rank_change [Nontrivial S] (e : S ≃ₗ[S] S × S) : False := by
  let a := e 1
  have hrep (t : S) : e t = t • a := by
    simpa only [smul_eq_mul, mul_one] using e.map_smul t (1 : S)
  obtain ⟨x, hx⟩ := e.surjective (1, 0)
  obtain ⟨y, hy⟩ := e.surjective (0, 1)
  have hx₁ : x * a.1 = 1 := congrArg Prod.fst ((hrep x).symm.trans hx)
  have hy₁ : y * a.1 = 0 := congrArg Prod.fst ((hrep y).symm.trans hy)
  have hy₂ : y * a.2 = 1 := congrArg Prod.snd ((hrep y).symm.trans hy)
  have hy₀ : y = 0 := calc
    y = y * (x * a.1) := by rw [hx₁, mul_one]
    _ = x * (y * a.1) := by ac_rfl
    _ = 0 := by rw [hy₁, mul_zero]
  rw [hy₀, zero_mul] at hy₂
  exact zero_ne_one hy₂

end BaseChange

end

end OMA.S_mo_412142

open OMA.S_mo_412142 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412142.main) := by
  intro h
  obtain ⟨S, hS, g, hflat, hiso⟩ := h R₀ K U hull
  let : CommRing S := hS
  let f := g.comp res
  let : Nontrivial S := not_subsingleton_iff_nontrivial.mp (fun hs => hflat (by
    let : Subsingleton ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) := hs
    refine ⟨?_⟩
    intro P _ _ _ N _ x y _
    exact Subsingleton.elim x y))
  have h₂ : (2 : S) = 0 := by
    rw [← map_ofNat f 2]
    change g (res 2) = 0
    rw [res_two, map_zero]
  obtain ⟨iso⟩ := hiso 1
  let left := (ModuleCat.extendScalars f).mapIso leftTor ≪≫ extendResidue g
  let right := rightTor f h₂ ≪≫ (ModuleCat.extendScalars f).mapIso coeffIso ≪≫
    extendProduct f ≪≫ ((extendResidue g).toLinearEquiv.prodCongr
      (extendUnit f).toLinearEquiv).toModuleIso
  exact no_rank_change (left.symm ≪≫ iso ≪≫ right).toLinearEquiv
