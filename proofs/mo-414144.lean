import OMAStatements.S_mo_414144

namespace OMA.P_mo_414144

open CategoryTheory CategoryTheory.Limits OMA.S_mo_414144
open scoped TensorProduct

universe u
noncomputable section

variable {K : Type u} [Field K]

def inclusion (C : Noncounital K) : trivialPart C ⟶ C :=
  ⟨(LinearMap.ker C.delta).subtype, by
    ext x
    exact x.property⟩

def cutDown {C D : Noncounital K} (hC : C.delta = 0) (f : C ⟶ D) :
    C ⟶ trivialPart D := by
  let g : C.V →ₗ[K] (LinearMap.ker D.delta) :=
    f.linear.codRestrict (LinearMap.ker D.delta) fun x => by
      change (D.delta.comp f.linear) x = 0
      rw [f.comm, hC]
      simp
  refine ⟨g, ?_⟩
  change (0 : LinearMap.ker D.delta →ₗ[K]
    (LinearMap.ker D.delta) ⊗[K] (LinearMap.ker D.delta)).comp g =
    (TensorProduct.map g g).comp C.delta
  rw [hC, LinearMap.comp_zero, LinearMap.zero_comp]

theorem hom_ext {C D : Noncounital K} {f g : C ⟶ D}
    (h : ∀ x, f.linear x = g.linear x) : f = g := by
  have he : f.linear = g.linear := LinearMap.ext h
  change Hom C D at f g
  cases f
  cases g
  cases he
  rfl

theorem colimit_trivial {P : ObjectProperty (Noncounital K)}
    (hP : ∀ C, P C → P (trivialPart C))
    {J : Type u} [Category.{u} J] {F : J ⥤ P.FullSubcategory}
    {c : Cocone F} (hc : IsColimit c) (hz : ∀ j, (F.obj j).obj.delta = 0) :
    c.pt.obj.delta = 0 := by
  let core : P.FullSubcategory := ⟨trivialPart c.pt.obj, hP _ c.pt.property⟩
  let inc : core ⟶ c.pt := ObjectProperty.homMk (inclusion c.pt.obj)
  let d : Cocone F :=
    { pt := core
      ι :=
        { app := fun j => ObjectProperty.homMk (cutDown (hz j) (c.ι.app j).hom)
          naturality := by
            intro i j f
            apply ObjectProperty.hom_ext
            apply hom_ext
            intro x
            apply Subtype.ext
            change ((F.map f ≫ c.ι.app j).hom.linear x) =
              (c.ι.app i ≫ 𝟙 c.pt).hom.linear x
            rw [c.ι.naturality f]
            rfl } }
  have hinv : hc.desc d ≫ inc = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, hc.fac, Category.comp_id]
    apply ObjectProperty.hom_ext
    apply hom_ext
    intro x
    rfl
  apply LinearMap.ext
  intro x
  let y : LinearMap.ker c.pt.obj.delta := (hc.desc d).hom.linear x
  have h := congrArg (fun f : c.pt ⟶ c.pt => f.hom.linear x) hinv
  change y.val = x at h
  change c.pt.obj.delta x = 0
  rw [← h]
  exact y.property

abbrev W (K : Type u) [Field K] := ModuleCat.of K (K × K)

def xAxis (K : Type u) [Field K] : W K := (1, 0)

def exampleDelta (K : Type u) [Field K] : W K →ₗ[K] W K ⊗[K] W K :=
  (LinearMap.snd K K K).smulRight (xAxis K ⊗ₜ[K] xAxis K)

theorem exampleDelta_x (K : Type u) [Field K] : exampleDelta K (xAxis K) = 0 := by
  simp [exampleDelta, xAxis]

theorem example_left (K : Type u) [Field K] :
    (TensorProduct.map (exampleDelta K) LinearMap.id).comp (exampleDelta K) = 0 := by
  apply LinearMap.ext
  intro x
  change (TensorProduct.map (exampleDelta K) LinearMap.id)
    ((x : K × K).2 • (xAxis K ⊗ₜ[K] xAxis K)) = 0
  rw [map_smul, TensorProduct.map_tmul, exampleDelta_x]
  simp

theorem example_right (K : Type u) [Field K] :
    (TensorProduct.map LinearMap.id (exampleDelta K)).comp (exampleDelta K) = 0 := by
  apply LinearMap.ext
  intro x
  change (TensorProduct.map LinearMap.id (exampleDelta K))
    ((x : K × K).2 • (xAxis K ⊗ₜ[K] xAxis K)) = 0
  rw [map_smul, TensorProduct.map_tmul, exampleDelta_x]
  simp

theorem example_nonzero (K : Type u) [Field K] : exampleDelta K ≠ 0 := by
  intro h
  have hv := congrArg (fun f : W K →ₗ[K] W K ⊗[K] W K => f (0, 1)) h
  have ht : xAxis K ⊗ₜ[K] xAxis K = 0 := by
    simpa [exampleDelta] using hv
  have he := congrArg (fun t : W K ⊗[K] W K =>
    (TensorProduct.lid K K) (TensorProduct.map (LinearMap.fst K K K) (LinearMap.fst K K K) t)) ht
  simpa [xAxis, TensorProduct.map_tmul] using he

end

end OMA.P_mo_414144

open CategoryTheory CategoryTheory.Limits OMA.S_mo_414144 OMA.P_mo_414144

theorem OMA.solution : type_of% @OMA.S_mo_414144.main := by
  intro K _
  refine ⟨fun P hP J _ F c hc hz => colimit_trivial hP hc hz, ?_⟩
  let C : Noncounital K :=
    ⟨W K, exampleDelta K, by rw [example_left, example_right, LinearMap.comp_zero]⟩
  exact ⟨C, inferInstanceAs (FiniteDimensional K (K × K)), example_nonzero K, example_left K⟩
