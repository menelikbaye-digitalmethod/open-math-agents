import OMAStatements.S_mo_393014
import Mathlib

open CategoryTheory Abelian Limits

def P173 : ObjectProperty (ModuleCat.{0} ℤ) := fun X => (4 : ℤ) • 𝟙 X = 0

instance : P173.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have h1 : ((4 : ℤ) • 𝟙 X) ≫ f = 0 ≫ f := by
      rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id f, ← Preadditive.comp_zsmul,
        Category.comp_id]
      unfold P173 at hY
      rw [hY]; simp
    exact cancel_mono f |>.mp h1

instance : P173.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    have h1 : f ≫ ((4 : ℤ) • 𝟙 Y) = f ≫ 0 := by
      rw [Preadditive.comp_zsmul, Category.comp_id, ← Category.id_comp f, ← Preadditive.zsmul_comp,
        Category.id_comp]
      unfold P173 at hX
      rw [hX]; simp
    exact cancel_epi f |>.mp h1

instance : P173.ContainsZero where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_of_subsingleton _,
    (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _⟩

instance : P173.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨h⟩
    apply h.isLimit.hom_ext
    intro j
    have hj := h.prop_diag_obj j
    unfold P173 at hj
    rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id (h.π.app j),
      ← Preadditive.comp_zsmul, Category.comp_id, hj]
    simp⟩

instance : PreservesFiniteLimits P173.ι :=
  have := P173.preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits P173.ι :=
  have := P173.preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

instance : HasExt.{1} (ModuleCat.{0} ℤ) := HasExt.standard _
instance : HasExt.{1} P173.FullSubcategory := HasExt.standard _

theorem z2prop : P173 (ModuleCat.of ℤ (ZMod 2)) := by
  unfold P173; ext x; fin_cases x <;> decide

theorem z4prop : P173 (ModuleCat.of ℤ (ZMod 4)) := by
  unfold P173; ext x; fin_cases x <;> decide

def Z2 : P173.FullSubcategory := ⟨ModuleCat.of ℤ (ZMod 2), z2prop⟩
def Z4 : P173.FullSubcategory := ⟨ModuleCat.of ℤ (ZMod 4), z4prop⟩

def f24 : ZMod 2 →+ ZMod 4 := ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩
def g42 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem fg_zero : ∀ x, g42 (f24 x) = 0 := by decide

def SD : ShortComplex P173.FullSubcategory :=
  ShortComplex.mk (X₁ := Z2) (X₂ := Z4) (X₃ := Z2)
    (P173.homMk (ModuleCat.ofHom f24.toIntLinearMap))
    (P173.homMk (ModuleCat.ofHom g42.toIntLinearMap)) (by
      ext x; exact fg_zero x)

theorem f24_inj : Function.Injective f24 := by decide
theorem g42_surj : Function.Surjective g42 := by decide
theorem fg_exact : ∀ y, g42 y = 0 → ∃ x, f24 x = y := by decide

theorem hSD : SD.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful SD P173.ι]
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    exact fg_exact y hy
  mono_f := by
    apply P173.ι.mono_of_mono_map
    exact (ModuleCat.mono_iff_injective _).mpr f24_inj
  epi_g := by
    apply P173.ι.epi_of_epi_map
    exact (ModuleCat.epi_iff_surjective _).mpr g42_surj

instance : Projective Z4 where
  factors {E X} f e _ := by
    have he : Epi (P173.ι.map e) := inferInstance
    have hs := (ModuleCat.epi_iff_surjective _).mp he
    obtain ⟨x, hx⟩ := hs (f.hom (1 : ZMod 4))
    have h4 := E.property
    unfold P173 at h4
    have h4' := congrArg (fun φ => φ x) h4
    simp at h4'
    let φ : ZMod 4 →+ E.obj := ZMod.lift 4 ⟨zmultiplesHom E.obj x, by
      rw [zmultiplesHom_apply, natCast_zsmul]; exact h4'⟩
    let L : ZMod 4 →ₗ[ℤ] E.obj :=
      { toFun := φ, map_add' := φ.map_add, map_smul' := fun c z => by
          rw [RingHom.id_apply]
          exact (map_zsmul φ c z).trans (int_smul_eq_zsmul _ c (φ z)).symm }
    refine ⟨P173.homMk (ModuleCat.ofHom L), ?_⟩
    ext z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 4) z
    have hz : ((n : ℤ) : ZMod 4) = n • (1 : ZMod 4) := by simp
    change e.hom.hom (L ((n : ℤ) : ZMod 4)) = f.hom.hom ((n : ℤ) : ZMod 4)
    have hL : L ((n : ℤ) : ZMod 4) = n • x := by
      show φ ((n : ℤ) : ZMod 4) = _
      rw [ZMod.lift_coe]; simp
    rw [hL, hz, map_zsmul]
    erw [map_zsmul]
    congr 1

theorem no_section : ∀ a : ZMod 4, a + a = 0 → g42 a = 0 := by decide

theorem extD_ne : (hSD.extClass.comp hSD.extClass (by norm_num) : Ext.{1} Z2 Z2 2) ≠ 0 := by
  intro h0
  have hS := hSD
  have : Projective SD.X₂ := (inferInstance : Projective Z4)
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hSD (Y := SD.X₁)
    (hSD.extClass : Ext.{1} SD.X₁ SD.X₁ 1) (n₁ := 2) (by norm_num) h0
  rw [Ext.eq_zero_of_projective x₂, Ext.comp_zero] at hx₂
  -- now extClass = 0
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (X := SD.X₃) hSD
    (Ext.mk₀ (𝟙 SD.X₃)) (n₁ := 1) (by norm_num) (by rw [Ext.mk₀_id_comp]; exact hx₂.symm)
  rw [← Ext.mk₀_homEquiv₀_apply y, Ext.mk₀_comp_mk₀] at hy
  have hk := (Ext.mk₀_bijective _ _).1 hy
  set k := Ext.homEquiv₀ y
  let kk : ZMod 2 →ₗ[ℤ] ZMod 4 := k.hom.hom
  have h1 : g42 (kk 1) = 1 := congrArg (fun φ : SD.X₃ ⟶ SD.X₃ => φ.hom.hom (1 : ZMod 2)) hk
  have hadd : kk 1 + kk 1 = 0 := by
    rw [← map_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, map_zero]
  have := no_section _ hadd
  rw [this] at h1
  exact absurd h1 (by decide)

def fZ : ℤ →ₗ[ℤ] ℤ := (zmultiplesHom ℤ 2).toIntLinearMap
def gZ : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

def TC : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (X₃ := P173.ι.obj Z2) (ModuleCat.ofHom fZ) (ModuleCat.ofHom gZ) (by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change ((x • 2 : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨x, by simp [mul_comm]⟩)

theorem hTC : TC.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro (y : ℤ)
    change ((y : ℤ) : ZMod 2) = 0 ↔ ∃ x : ℤ, x • 2 = y
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, by simp [mul_comm]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, by simp [mul_comm]⟩
  · intro (a : ℤ) (b : ℤ) hab
    change a • (2 : ℤ) = b • 2 at hab
    simp at hab
    exact hab
  · intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 2) z
    exact ⟨n, rfl⟩

theorem extC_zero (y : Ext.{1} (P173.ι.obj Z2) (P173.ι.obj Z2) 2) : y = 0 := by
  have : Projective TC.X₂ := (inferInstance : Projective (ModuleCat.of ℤ ℤ))
  have : Projective TC.X₁ := (inferInstance : Projective (ModuleCat.of ℤ ℤ))
  obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hTC (P173.ι.obj Z2) (y : Ext.{1} TC.X₃ _ 2)
    (Ext.eq_zero_of_projective _) (n₀ := 1) (by norm_num)
  rw [Ext.eq_zero_of_projective x₁, Ext.comp_zero] at hx₁
  exact hx₁.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393014.main) := by
  intro h
  have hinj := h (ModuleCat.{0} ℤ) P173 Z2 Z2 2
  apply extD_ne
  apply hinj
  exact (extC_zero _).trans (extC_zero _).symm
