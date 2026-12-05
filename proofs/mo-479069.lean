import OMAStatements.S_mo_479069
import Mathlib
open OMA.S_mo_479069 Filter
open scoped Topology
private def F (p : Plane) := p.2 ^ 2
private def axis : Submodule ℂ Plane := (⊤ : Submodule ℂ ℂ).prod ⊥
private def e : axis ≃ₗ[ℂ] ℂ where
  toFun p := p.val.1
  invFun z := ⟨(z,0), by simp [axis]⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    have : y = 0 := by simpa [axis] using h
    subst y; rfl
  right_inv := by intro; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
private def chart : support F ≃ₜ ℂ where
  toFun p := p.val.1
  invFun z := ⟨(z,0), by simp [support,F]⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    have : y = 0 := by simpa [support,F] using h
    subst y; rfl
  right_inv := by intro; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479069.main) := by
  intro H
  have hn : F ≠ 0 := by intro h; have := congrFun h (0,1); norm_num [F] at this
  have h := H F (fun p => ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).pow 2) hn ⟨chart⟩ (by
    rintro ⟨x,y⟩ hy
    have : y = 0 := by simpa [support,F] using hy
    subst y
    refine ⟨axis, by simpa using e.finrank_eq, ?_⟩
    ext ⟨a,b⟩
    constructor
    · rintro ⟨g,hg,_,hf,hv⟩
      have he : (fun t => (g t).2) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by filter_upwards [hf] with t ht; simpa [F] using ht
      have hd : HasDerivAt (fun t => (g t).2) b 0 := by simpa using hv.hasFDerivAt.snd.hasDerivAt
      have hz := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
      simpa [axis] using hz
    · intro hv
      have hz : b = 0 := by simpa [axis] using hv
      subst b
      refine ⟨fun t => (x + t * a, 0), by simp, AnalyticAt.prod (by fun_prop) analyticAt_const, by simp [F], ?_⟩
      have ha : HasDerivAt (fun t : ℂ => x + t*a) a 0 := by simpa using (((hasDerivAt_id (0 : ℂ)).mul_const a).const_add x)
      exact ha.prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))) (0,0) (by simp [support,F])
  apply h
  unfold F
  rw [fderiv_fun_pow 2 differentiableAt_snd]
  apply ContinuousLinearMap.ext
  intro v
  rcases v with ⟨a,b⟩
  simp
