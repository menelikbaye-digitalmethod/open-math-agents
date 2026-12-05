import OMAStatements.S_mo_438153
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_438153

theorem OMA.solution : type_of% @OMA.S_mo_438153.main := by
  intro C _ _ X Y f
  constructor
  · rintro ⟨I, objects, i, c, ⟨hc⟩, e, d, hf⟩
    classical
    let legs (j : I) : objects i ⟶ objects j :=
      if h : i = j then eqToHom (congrArg objects h) else 0
    let a : Fan objects := Fan.mk (objects i) legs
    let t : objects i ⟶ c.pt := hc.lift a
    have ht : t ≫ c.π.app (Discrete.mk i) = 𝟙 (objects i) := by
      have h := hc.fac a (Discrete.mk i)
      change t ≫ c.π.app (Discrete.mk i) = legs i at h
      simpa [legs] using h
    refine ⟨⟨⟨d.inv ≫ t ≫ e.inv, ?_⟩⟩⟩
    calc
      (d.inv ≫ t ≫ e.inv) ≫ f =
          d.inv ≫ (t ≫ c.π.app (Discrete.mk i)) ≫ d.hom := by
        rw [← hf]
        simp [Category.assoc]
      _ = 𝟙 Y := by simp [ht]
  · rintro ⟨⟨s⟩⟩
    let S : ShortComplex C := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel f)
    let splitting : S.Splitting :=
      ShortComplex.Splitting.ofExactOfSection S hS s.section_ s.id
        (by change Mono (kernel.ι f); infer_instance)
    let e : X ≅ kernel f ⊞ Y := splitting.isoBinaryBiproduct
    let c : Fan (pairFunction (kernel f) Y) := (BinaryBiproduct.bicone (kernel f) Y).toCone
    refine ⟨WalkingPair, pairFunction (kernel f) Y, WalkingPair.right, c,
      ⟨BinaryBiproduct.isLimit (kernel f) Y⟩, e, Iso.refl Y, ?_⟩
    change e.hom ≫ biprod.snd ≫ 𝟙 Y = f
    simp [e, ShortComplex.Splitting.isoBinaryBiproduct, S]
