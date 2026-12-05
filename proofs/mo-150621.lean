import OMAStatements.S_mo_150621
import Mathlib

open OMA.S_mo_150621

theorem OMA.solution : type_of% @OMA.S_mo_150621.main := by
  let c : H ≃ₜ H :=
    { toFun := fun x => (x.1 + |x.2.1|, x.2)
      invFun := fun x => (x.1 - |x.2.1|, x.2)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp
      continuous_toFun := (continuous_fst.add (continuous_fst.comp continuous_snd).abs).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub (continuous_fst.comp continuous_snd).abs).prodMk continuous_snd }
  refine ⟨Homeomorph.refl H, c, contDiff_id, ?_⟩
  intro h
  have ha : ContDiff ℝ (⊤ : WithTop ENat) (fun t : ℝ => (0, (t, (0 : lp (fun _ : ℕ => ℝ) 2))) : ℝ → H) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hb := contDiff_fst.comp (h.comp ha)
  have hc : ContDiff ℝ (⊤ : WithTop ENat) (fun t : ℝ => |t|) := by
    simpa [c, Function.comp_def] using hb
  exact not_differentiableAt_abs_zero ((hc.differentiable (by simp)) 0)
