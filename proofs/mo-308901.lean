import OMAStatements.S_mo_308901
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

namespace OMA.S_mo_308901

open MulOpposite

universe u

noncomputable section

variable {K : Type u} [Field K] (σ : K →+* K)

/-- The additive group of `K` with its usual left action and a twisted right action. -/
private def Twisted (_ : K →+* K) := K

private instance : AddCommGroup (Twisted σ) := inferInstanceAs (AddCommGroup K)

private instance : Module K (Twisted σ) := inferInstanceAs (Module K K)

private instance : Module Kᵐᵒᵖ (Twisted σ) :=
  Module.compHom K (σ.comp (RingEquiv.toOpposite K).symm.toRingHom)

private instance : SMulCommClass K Kᵐᵒᵖ (Twisted σ) where
  smul_comm a b x := by
    let x' : K := x
    change a * (σ (unop b) * x') = σ (unop b) * (a * x')
    rw [mul_left_comm]

private abbrev Extension := TrivSqZeroExt K (Twisted σ)

private abbrev coeff (x : Extension σ) : K := x.snd

private def nilpotent (a : K) : Extension σ :=
  TrivSqZeroExt.inr (show Twisted σ from a)

@[simp] private theorem nilpotent_fst (a : K) : (nilpotent σ a).fst = 0 := rfl

@[simp] private theorem nilpotent_coeff (a : K) : coeff σ (nilpotent σ a) = a := rfl

@[simp] private theorem nilpotent_eq_zero (a : K) : nilpotent σ a = 0 ↔ a = 0 :=
  ⟨fun h ↦ congrArg (coeff σ) h, by rintro rfl; rfl⟩

private theorem nilpotent_add (a b : K) : nilpotent σ (a + b) =
    nilpotent σ a + nilpotent σ b := by
  exact TrivSqZeroExt.ext (zero_add 0).symm rfl

@[simp] private theorem mul_nilpotent (x : Extension σ) (a : K) :
    x * nilpotent σ a = nilpotent σ (x.fst * a) := by
  refine TrivSqZeroExt.ext (mul_zero _) ?_
  change x.fst * a + σ 0 * coeff σ x = x.fst * a
  simp

@[simp] private theorem nilpotent_mul (x : Extension σ) (a : K) :
    nilpotent σ a * x = nilpotent σ (σ x.fst * a) := by
  refine TrivSqZeroExt.ext (zero_mul _) ?_
  change 0 * coeff σ x + σ x.fst * a = σ x.fst * a
  simp

private theorem nilpotent_coeff_of_fst_eq_zero (x : Extension σ) (h : x.fst = 0) :
    nilpotent σ (coeff σ x) = x := TrivSqZeroExt.ext h.symm rfl

private def radical : Ideal (Extension σ) :=
  LinearMap.ker (LinearMap.toSpanSingleton (Extension σ) (Extension σ) (nilpotent σ 1))

@[simp] private theorem mem_radical (x : Extension σ) : x ∈ radical σ ↔ x.fst = 0 := by
  change x * nilpotent σ 1 = 0 ↔ _
  simp

private theorem radical_eq_span : radical σ = Submodule.span (Extension σ) {nilpotent σ 1} := by
  ext x
  rw [mem_radical, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨TrivSqZeroExt.inl (coeff σ x), ?_⟩
    change TrivSqZeroExt.inl (coeff σ x) * nilpotent σ 1 = x
    simpa only [mul_nilpotent, TrivSqZeroExt.fst_inl, mul_one] using
      nilpotent_coeff_of_fst_eq_zero σ x hx
  · rintro ⟨a, rfl⟩
    change (a * nilpotent σ 1).fst = 0
    simp

/-- The left regular module has exactly the three possible submodules in this list. -/
private theorem ideal_cases (I : Ideal (Extension σ)) : I = ⊥ ∨ I = radical σ ∨ I = ⊤ := by
  classical
  by_cases htop : I = ⊤
  · exact Or.inr (Or.inr htop)
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  have le_radical : I ≤ radical σ := by
    intro x hx
    rw [mem_radical]
    by_contra h
    exact htop (I.eq_top_of_isUnit_mem hx
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)))
  obtain ⟨x, hx, hx_ne⟩ := (Submodule.ne_bot_iff I).mp hbot
  have hx_fst := (mem_radical σ x).mp (le_radical hx)
  have hcoeff : coeff σ x ≠ 0 := by
    intro h
    apply hx_ne
    rw [← nilpotent_coeff_of_fst_eq_zero σ x hx_fst, h]
    rfl
  have he : nilpotent σ 1 ∈ I := by
    let a : Extension σ := TrivSqZeroExt.inl (coeff σ x)⁻¹
    have hmul : a * x = nilpotent σ 1 := calc
      a * x = a * nilpotent σ (coeff σ x) :=
        congrArg (a * ·) (nilpotent_coeff_of_fst_eq_zero σ x hx_fst).symm
      _ = nilpotent σ 1 := by
        rw [mul_nilpotent]
        change nilpotent σ ((coeff σ x)⁻¹ * coeff σ x) = nilpotent σ 1
        rw [inv_mul_cancel₀ hcoeff]
    exact hmul ▸ I.mul_mem_left a hx
  refine Or.inr (Or.inl (le_antisymm le_radical ?_))
  rw [radical_eq_span]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)

private theorem extension_noetherian : IsNoetherianRing (Extension σ) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  rcases ideal_cases σ I with rfl | rfl | rfl
  · exact Submodule.fg_bot
  · rw [radical_eq_span]
    exact Submodule.fg_span_singleton _
  · exact Ideal.fg_top _

private theorem ideal_is_kernel (I : Ideal (Extension σ)) :
    ∃ f : Extension σ →ₗ[Extension σ] Extension σ, LinearMap.ker f = I := by
  rcases ideal_cases σ I with rfl | rfl | rfl
  · exact ⟨LinearMap.id, LinearMap.ker_id⟩
  · exact ⟨_, rfl⟩
  · exact ⟨0, LinearMap.ker_zero⟩

private theorem cyclic_embeds (M : Type u) [AddCommGroup M] [Module (Extension σ) M]
    (m : M) (hm : ∀ x : M, ∃ a : Extension σ, a • m = x) :
    ∃ f : M →ₗ[Extension σ] Extension σ, Function.Injective f := by
  let q := LinearMap.toSpanSingleton (Extension σ) M m
  have hq : Function.Surjective q := hm
  obtain ⟨g, hg⟩ := ideal_is_kernel σ (LinearMap.ker q)
  let j := (LinearMap.ker q).liftQ g hg.ge
  have hj : Function.Injective j :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hg.symm)
  let e := q.quotKerEquivOfSurjective hq
  exact ⟨j.comp e.symm.toLinearMap, hj.comp e.symm.injective⟩

private def radicalHom (c : K) : radical σ →ₗ[Extension σ] Extension σ where
  toFun x := nilpotent σ (coeff σ x.1 * c)
  map_add' x y := by
    change nilpotent σ ((coeff σ x.1 + coeff σ y.1) * c) = _
    rw [add_mul, nilpotent_add]
  map_smul' a x := by
    have hx := (mem_radical σ x.1).mp x.2
    change nilpotent σ (coeff σ (a * x.1) * c) = a * nilpotent σ (coeff σ x.1 * c)
    conv_lhs => rw [← nilpotent_coeff_of_fst_eq_zero σ x.1 hx, mul_nilpotent, nilpotent_coeff]
    rw [mul_nilpotent, mul_assoc]

/-- Scaling the radical by an element outside the image of `σ` does not extend. -/
private theorem extension_not_injective (c : K) (hc : ∀ a, σ a ≠ c) :
    ¬ Module.Injective (Extension σ) (Extension σ) := by
  intro hinj
  have he : nilpotent σ 1 ∈ radical σ := (mem_radical σ _).mpr rfl
  obtain ⟨g, hg⟩ := hinj.out (radical σ).subtype Subtype.val_injective (radicalHom σ c)
  have hvalue : g (nilpotent σ 1) = nilpotent σ c := by
    simpa [radicalHom] using hg ⟨nilpotent σ 1, he⟩
  have hmul : g (nilpotent σ 1) = nilpotent σ 1 * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.map_smul (nilpotent σ 1) 1
  rw [hmul, nilpotent_mul, mul_one] at hvalue
  exact hc (g 1).fst (congrArg (coeff σ) hvalue)

private theorem variable_not_in_frobenius_range (a : RatFunc (ZMod 2)) :
    frobenius (RatFunc (ZMod 2)) 2 a ≠ RatFunc.X := by
  intro h
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at h
    exact RatFunc.X_ne_zero h.symm
  rw [frobenius_def, pow_two] at h
  have hdeg := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul ha ha, RatFunc.intDegree_X] at hdeg
  omega

private theorem counterexample :
    ∃ (R : Type u) (_ : Ring R), IsNoetherianRing Rᵐᵒᵖ ∧
      (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] (m : M),
        (∀ x : M, ∃ a : Rᵐᵒᵖ, a • m = x) →
        ∃ f : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ, Function.Injective f) ∧
      ¬ Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := by
  let σ : ULift.{u} (RatFunc (ZMod 2)) →+* ULift.{u} (RatFunc (ZMod 2)) :=
    (frobenius (RatFunc (ZMod 2)) 2).ulift
  have hσ (a : ULift.{u} (RatFunc (ZMod 2))) : σ a ≠ ULift.up RatFunc.X := by
    intro he
    exact variable_not_in_frobenius_range a.down (congrArg ULift.down he)
  let A := Extension σ
  let e : A ≃+* Aᵐᵒᵖᵐᵒᵖ := RingEquiv.opOp A
  let invPair := RingHomInvPair.of_ringEquiv e
  let invPairSymm := RingHomInvPair.of_ringEquiv_symm e
  let noeth : IsNoetherianRing A := extension_noetherian σ
  have hNoeth : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ :=
    isNoetherian_of_surjective e.toSemilinearEquiv.toLinearMap e.toSemilinearEquiv.range
  refine ⟨Aᵐᵒᵖ, inferInstance, hNoeth, ?_, ?_⟩
  · intro M _ _ m hm
    let restrictedModule : Module A M := Module.compHom M e.toRingHom
    have hm' (x : M) : ∃ a : A, a • m = x := by
      obtain ⟨a, ha⟩ := hm x
      refine ⟨e.symm a, ?_⟩
      change e (e.symm a) • m = x
      rwa [e.apply_symm_apply]
    obtain ⟨f, hf⟩ := cyclic_embeds σ M m hm'
    let j : M →ₗ[Aᵐᵒᵖᵐᵒᵖ] Aᵐᵒᵖᵐᵒᵖ :=
      { toFun := fun x ↦ e (f x)
        map_add' := fun x y ↦ by simp
        map_smul' := fun a x ↦ by
          have hax := f.map_smul (e.symm a) x
          change f (e (e.symm a) • x) = e.symm a * f x at hax
          rw [e.apply_symm_apply] at hax
          change e (f (a • x)) = a * e (f x)
          rw [hax, map_mul, e.apply_symm_apply] }
    exact ⟨j, e.injective.comp hf⟩
  · intro hinj
    exact extension_not_injective σ (ULift.up RatFunc.X) hσ
      (Module.Injective.of_ringEquiv e.symm e.symm.toSemilinearEquiv)

end
end OMA.S_mo_308901

open OMA.S_mo_308901 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308901.main) := by
  intro h
  obtain ⟨R, _, hNoeth, hEmbed, hNotInjective⟩ := counterexample
  apply hNotInjective (h R hNoeth ?_)
  intro M _ _ ⟨m, hm⟩
  obtain ⟨f, hf⟩ := hEmbed M m hm
  exact ⟨Rᵐᵒᵖ, inferInstance, inferInstance, inferInstance, f, hf⟩
