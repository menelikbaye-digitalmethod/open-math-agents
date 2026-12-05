import OMAStatements.S_mo_332874
import Mathlib

namespace OMA.P332874
open CategoryTheory CategoryTheory.Limits

lemma key {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    (f g : A →ₗ[ℂ] B) {Z : Type} (h : B → Z) (s : Z → B) (t : B → A)
    (cond : ∀ a, h (f a) = h (g a)) (_hs : ∀ z, h (s z) = z) (tg : ∀ b, g (t b) = b)
    (tf : ∀ b, f (t b) = s (h b)) (b b' : B) :
    h b = h b' ↔ b - b' ∈ LinearMap.range (f - g) := by
  have hA : ∀ x y : B, h (x + y) = h (s (h x) + s (h y)) := by
    intro x y
    calc h (x + y) = h (g (t x + t y)) := by rw [map_add, tg, tg]
      _ = h (f (t x + t y)) := (cond _).symm
      _ = h (s (h x) + s (h y)) := by rw [map_add, tf, tf]
  constructor
  · intro hb
    refine ⟨t b' - t b, ?_⟩
    simp only [LinearMap.sub_apply, map_sub, tf, tg, hb]
    abel
  · rintro ⟨a, ha⟩
    simp only [LinearMap.sub_apply] at ha
    have e1 : b = f a + (b' - g a) := by
      have e0 := sub_eq_iff_eq_add.mp ha.symm
      rw [e0]; abel
    have e2 : b' = g a + (b' - g a) := by abel
    calc h b = h (f a + (b' - g a)) := by rw [← e1]
      _ = h (s (h (f a)) + s (h (b' - g a))) := hA _ _
      _ = h (s (h (g a)) + s (h (b' - g a))) := by rw [cond]
      _ = h (g a + (b' - g a)) := (hA _ _).symm
      _ = h b' := by rw [← e2]

end OMA.P332874

open CategoryTheory CategoryTheory.Limits OMA.P332874 in
theorem OMA.solution : type_of% @OMA.S_mo_332874.main := by
  have : Monad.HasCoequalizerOfIsSplitPair (forget (ModuleCat.{0} ℂ)) :=
    ⟨fun f g _ => inferInstance⟩
  have : Monad.PreservesColimitOfIsSplitPair (forget (ModuleCat.{0} ℂ)) := ⟨by
    intro A B f g hsplit
    let sc := HasSplitCoequalizer.isSplitCoequalizer ((forget (ModuleCat.{0} ℂ)).map f)
      ((forget (ModuleCat.{0} ℂ)).map g)
    let c := ModuleCat.cokernelCocone (f - g)
    have w : f ≫ c.π = g ≫ c.π := (Preadditive.coforkOfCokernelCofork c).condition
    have ht : IsColimit (Cofork.ofπ c.π w) :=
      Preadditive.isColimitCoforkOfCokernelCofork (ModuleCat.cokernelIsColimit (f - g))
    apply preservesColimit_of_preserves_colimit_cocone ht
    refine (isColimitMapCoconeCoforkEquiv (forget (ModuleCat.{0} ℂ)) w).symm ?_
    have K := key f.hom g.hom
      (fun b : B => (HasSplitCoequalizer.coequalizerπ ((forget (ModuleCat.{0} ℂ)).map f)
        ((forget (ModuleCat.{0} ℂ)).map g)) b)
      (fun z => sc.rightSection z) (fun b => sc.leftSection b)
      (fun a => ConcreteCategory.congr_hom sc.condition a)
      (fun z => ConcreteCategory.congr_hom sc.rightSection_π z)
      (fun b => ConcreteCategory.congr_hom sc.leftSection_bottom b)
      (fun b => ConcreteCategory.congr_hom sc.leftSection_top b)
    have bij : Function.Bijective (fun z : HasSplitCoequalizer.coequalizerOfSplit
        ((forget (ModuleCat.{0} ℂ)).map f) ((forget (ModuleCat.{0} ℂ)).map g) =>
        ((LinearMap.range (f - g).hom).mkQ (sc.rightSection z) :
          B ⧸ LinearMap.range (f - g).hom)) := by
      constructor
      · intro z z' hz
        have h1 := (Submodule.Quotient.eq _).mp hz
        rw [ModuleCat.hom_sub] at h1
        have h2 := (K _ _).mpr h1
        have e1 := ConcreteCategory.congr_hom sc.rightSection_π z
        have e2 := ConcreteCategory.congr_hom sc.rightSection_π z'
        exact e1.symm.trans (h2.trans e2)
      · intro q
        obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
        refine ⟨(HasSplitCoequalizer.coequalizerπ ((forget (ModuleCat.{0} ℂ)).map f)
          ((forget (ModuleCat.{0} ℂ)).map g)) b, ?_⟩
        apply (Submodule.Quotient.eq _).mpr
        rw [ModuleCat.hom_sub]
        apply (K _ _).mp
        exact ConcreteCategory.congr_hom sc.rightSection_π _
    refine IsColimit.ofIsoColimit sc.isCoequalizer
      (Cofork.ext (Equiv.ofBijective _ bij).toIso ?_)
    apply ConcreteCategory.hom_ext
    intro b
    apply (Submodule.Quotient.eq _).mpr
    rw [ModuleCat.hom_sub]
    apply (K _ _).mp
    exact ConcreteCategory.congr_hom sc.rightSection_π _⟩
  exact ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms (ModuleCat.adj ℂ)⟩
