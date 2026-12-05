import OMAStatements.S_mo_233164

open CategoryTheory Limits

open OMA.S_mo_233164

namespace SerreCounterexample

abbrev K := ZMod 2

abbrev V := ℕ →₀ K

def R := TrivSqZeroExt K V

noncomputable instance : CommRing R := inferInstanceAs (CommRing (TrivSqZeroExt K V))

noncomputable def coeff : R →+* K := (TrivSqZeroExt.fstHom K K V).toRingHom

noncomputable instance : Module R K := Module.compHom K coeff

noncomputable def projection : R →ₗ[R] K where
  toFun := coeff
  map_add' := map_add coeff
  map_smul' a b := map_mul coeff a b

noncomputable abbrev I : Submodule R R := LinearMap.ker projection

def finiteModules : ObjectProperty (ModuleCat.{0} R) := fun M => Finite M

theorem finiteModules_serre : finiteModules.IsSerreClass where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _, (inferInstance : Finite PUnit.{1})⟩
  prop_of_mono f hf h := by
    let : Finite _ := h
    exact Finite.of_injective f ((ModuleCat.mono_iff_injective f).1 hf)
  prop_of_epi f hf h := by
    let : Finite _ := h
    exact Finite.of_surjective f ((ModuleCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    classical
    let : Finite S.X₁ := h₁
    let : Finite S.X₃ := h₃
    obtain ⟨lift, hlift⟩ := hS.moduleCat_surjective_g.hasRightInverse
    have hExact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
    apply Finite.of_surjective (fun p : S.X₁ × S.X₃ => S.f p.1 + lift p.2)
    intro x
    have hg : S.g (x - lift (S.g x)) = 0 := by
      rw [map_sub, hlift, sub_self]
    obtain ⟨y, hy⟩ := (hExact _).1 hg
    exact ⟨(y, S.g x), by dsimp; rw [hy, sub_add_cancel]⟩

theorem finite_in_closure {X : ModuleCat.{0} R} (h : finiteModules X) :
    directLimitClosure finiteModules X := by
  exact ⟨Discrete PUnit, inferInstance, inferInstance,
    ⟨{ diag := (Functor.const _).obj X
       ι := (constCocone (Discrete PUnit) X).ι
       isColimit := isColimitConstCocone _ _
       prop_diag_obj := fun _ => h }⟩⟩

noncomputable def sequence : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom projection) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.property)

theorem sequence_exact : sequence.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 (fun k => ⟨TrivSqZeroExt.inl k, rfl⟩)
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by
    intro x
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩)

noncomputable def stage (n : ℕ) : Submodule R I where
  carrier := {x | ∀ i, n ≤ i → x.val.snd i = 0}
  zero_mem' := by
    intro i _
    rfl
  add_mem' {x y} hx hy := by
    intro i hi
    change (x.val.snd + y.val.snd) i = 0
    rw [Finsupp.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' a x hx := by
    intro i hi
    have h : x.val.fst = 0 := x.property
    change (TrivSqZeroExt.fst a • x.val.snd + MulOpposite.op x.val.fst •
      TrivSqZeroExt.snd a) i = 0
    rw [h, MulOpposite.op_zero, zero_smul, add_zero, Finsupp.smul_apply, hx i hi, smul_zero]

theorem stage_mono {n m : ℕ} (h : n ≤ m) : stage n ≤ stage m :=
  fun _ hx i hi => hx i (h.trans hi)

theorem stage_finite (n : ℕ) : Finite (stage n) := by
  apply Finite.of_injective (fun x : stage n => fun i : Fin n => x.val.val.snd i)
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · exact x.val.property.trans y.val.property.symm
  · ext i
    by_cases hi : i < n
    · exact congrFun h ⟨i, hi⟩
    · exact (x.property i (Nat.le_of_not_gt hi)).trans
        (y.property i (Nat.le_of_not_gt hi)).symm

noncomputable def stageDiagram : ℕ ⥤ ModuleCat.{0} R where
  obj n := ModuleCat.of R (stage n)
  map f := ModuleCat.ofHom (Submodule.inclusion (stage_mono (leOfHom f)))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

noncomputable def stageCocone : Cocone stageDiagram where
  pt := ModuleCat.of R I
  ι :=
    { app := fun n => ModuleCat.ofHom (stage n).subtype
      naturality _ _ _ := by
        ext
        rfl }

noncomputable def stageIsColimit : IsColimit stageCocone := by
  apply isColimitOfReflects (forget (ModuleCat.{0} R))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨n, hn⟩ := x.val.snd.support.exists_nat_subset_range
    refine ⟨n, (⟨x, ?_⟩ : stage n), rfl⟩
    intro i hi
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact (Nat.not_lt_of_ge hi) (Finset.mem_range.mp (hn hs))
  · intro n x y h
    have hxy : x = y := Subtype.ext h
    exact ⟨n, 𝟙 n, congrArg _ hxy⟩

theorem kernel_in_closure : directLimitClosure finiteModules (ModuleCat.of R I) :=
  ⟨ℕ, inferInstance, inferInstance,
    ⟨{ diag := stageDiagram
       ι := stageCocone.ι
       isColimit := stageIsColimit
       prop_diag_obj := stage_finite }⟩⟩

theorem regular_not_in_closure :
    ¬ directLimitClosure finiteModules (ModuleCat.of R R) := by
  rintro ⟨J, hJ, hFiltered, ⟨p⟩⟩
  let c := (forget (ModuleCat.{0} R)).mapCocone p.cocone
  have hc : IsColimit c := isColimitOfPreserves (forget (ModuleCat.{0} R)) p.isColimit
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc (1 : R)
  change p.ι.app j y = (1 : R) at hy
  let : Finite (p.diag.obj j) := p.prop_diag_obj j
  have hf : Function.Injective (fun r : R => r • y) := by
    intro a b hab
    have h := congrArg (fun t : p.diag.obj j => p.ι.app j t) hab
    change p.ι.app j (a • y) = p.ι.app j (b • y) at h
    simpa only [map_smul, hy, smul_eq_mul, mul_one] using h
  let : Finite R := Finite.of_injective _ hf
  let : Infinite R := Infinite.of_injective (fun v : V => (TrivSqZeroExt.inr v : R))
    (fun _ _ h => congrArg TrivSqZeroExt.snd h)
  exact not_finite R

end SerreCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233164.main) := by
  open SerreCounterexample in
  intro h
  have : (directLimitClosure finiteModules).IsSerreClass := h (ModuleCat.{0} R) finiteModules finiteModules_serre
  exact regular_not_in_closure ((directLimitClosure finiteModules).prop_X₂_of_shortExact
    sequence_exact kernel_in_closure (finite_in_closure (X := ModuleCat.of R K) (inferInstance : Finite K)))
