import OMAStatements.S_mo_364666
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_364666.main := by
  intro C D _ _ _ L R T a _ F _ _ U _ i H _ Y
  obtain ⟨i⟩ := i
  letI : R.ReflectsIsomorphisms := ⟨fun {X Z} k hk => by
    haveI : IsIso ((R ⋙ T).map k) := T.map_isIso _
    have eqn : (F ⋙ U).map k = i.hom.app X ≫ (R ⋙ T).map k ≫ i.inv.app Z := by rw [← Category.assoc, ← i.hom.naturality k, Category.assoc]; simp
    haveI : IsIso ((F ⋙ U).map k) := by rw [eqn]; infer_instance
    exact isIso_of_reflects_iso k (F ⋙ U)⟩
  let e := a.counit.app Y
  let f := a.counit.app (L.obj (R.obj Y))
  let g := L.map (R.map e)
  have w : f ≫ e = g ≫ e := (a.counit.naturality e).symm
  let c := Cofork.ofπ e w
  have hr : IsColimit (Cofork.ofπ (R.map e) (show R.map f ≫ R.map e = R.map g ≫ R.map e by rw [← R.map_comp, ← R.map_comp, w])) := by
    apply Cofork.IsColimit.mk'
    intro s
    refine ⟨a.unit.app (R.obj Y) ≫ s.π, ?_, ?_⟩
    · have n : R.map e ≫ a.unit.app _ = a.unit.app _ ≫ R.map g := a.unit.naturality (R.map e)
      change R.map e ≫ a.unit.app _ ≫ s.π = s.π
      rw [← Category.assoc, n, Category.assoc, ← s.condition, ← Category.assoc]
      simp [f]
    · intro m hm
      change m = a.unit.app _ ≫ s.π
      rw [← hm, ← Category.assoc]; simp [e]
  letI : ReflectsColimit (parallelPair f g) R := reflectsColimit_of_reflectsIsomorphisms _ _
  have hc : IsColimit c := isColimitOfReflects R ((isColimitMapCoconeCoforkEquiv _ _).symm hr)
  exact ⟨(isColimitMapCoconeCoforkEquiv _ _) (isColimitOfPreserves H hc)⟩
