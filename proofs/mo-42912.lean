import OMAStatements.S_mo_42912
import Mathlib
open CategoryTheory MonoidalCategory OMA.S_mo_42912
private def action (f : ℝ → ℝ) (hf : Continuous f) (hm : MonotoneOn f (Set.Icc 0 1)) (hz : f 0 = 0) (ho : f 1 = 1) : delta ⟶ delta where
  app n := TopCat.ofHom ⟨fun x => ⟨fun c => f (x.val c), by
    have b (c : Cut n) : x.val c ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · exact x.property.2.1.ge.trans (x.property.1 (fun i => Fin.zero_le _))
      · exact le_trans (x.property.1 (show c ≤ OrderHom.const _ 1 from fun i => by change c i ≤ (1 : Fin 2); omega)) x.property.2.2.le
    exact ⟨fun a d h => hm (b a) (b d) (x.property.1 h), (congrArg f x.property.2.1).trans hz, (congrArg f x.property.2.2).trans ho⟩⟩, continuous_induced_rng.mpr (continuous_pi fun c => hf.comp ((continuous_apply _).comp continuous_subtype_val))⟩
  naturality _ _ _ := rfl
private theorem unitComm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  apply (cancel_epi (λ_ (𝟙_ C)).hom).mp
  have a : (𝟙_ C ◁ f) = (f ▷ 𝟙_ C) := by
    apply (cancel_mono (ρ_ (𝟙_ C)).hom).mp
    rw [rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality]

  have E : (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) = (𝟙_ C ◁ g) ≫ (f ▷ 𝟙_ C) := (whisker_exchange f g).symm
  rw [← a] at E
  simpa using congrArg (fun t => t ≫ (λ_ (𝟙_ C)).hom) E
theorem OMA.solution : type_of% @OMA.S_mo_42912.main := by
  rintro ⟨m, ⟨e⟩⟩
  letI := m
  let f := action (fun x => x*x) (by fun_prop) (fun x hx y hy h => mul_self_le_mul_self hx.1 h) (by norm_num) (by norm_num)
  let g := action (fun x => 1-(1-x)*(1-x)) (by fun_prop) (fun x hx y hy h => by have := mul_self_le_mul_self (sub_nonneg.mpr hy.2) (show 1-y ≤ 1-x by linarith); linarith) (by norm_num) (by norm_num)
  have H := unitComm (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv)
  have h : f ≫ g = g ≫ f := by simpa using congrArg (fun t => e.inv ≫ t ≫ e.hom) H
  let n := SimplexCategory.mk 1
  let x : simplex n := ⟨fun c => ((c 0).val + ((c 1).val : ℝ))/2, fun a b h => by have h₀ := h 0; have h₁ := h 1; change (a 0).val ≤ (b 0).val at h₀; change (a 1).val ≤ (b 1).val at h₁; dsimp only; exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast h₀) (by exact_mod_cast h₁)) (by norm_num), by norm_num, by norm_num⟩
  have bad := congrArg (fun (t : delta ⟶ delta) => ((t.app n) x).val (OrderHom.id : Cut n)) h
  let t := x.val (OrderHom.id : Cut n)
  change 1-(1-t*t)*(1-t*t) = (1-(1-t)*(1-t))*(1-(1-t)*(1-t)) at bad
  dsimp [t, x] at bad
  norm_num at bad
