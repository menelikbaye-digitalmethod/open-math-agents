import OMAStatements.S_mo_359874
import Mathlib
open OMA.S_mo_359874

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359874.main) := by
  intro h
  let b : ℝ → ℝ := fun x => 2 + Real.sin x
  have bp (x : ℝ) : 0 < b x := by dsimp [b]; linarith [Real.neg_one_le_sin x]
  have hb : Scale b := ⟨contDiff_const.add Real.contDiff_sin, fun x => by simp [b, Real.sin_add_two_pi], bp⟩
  have hc : Scale (fun x => (b x)⁻¹) := ⟨hb.1.inv (fun x => (bp x).ne'), fun x => congrArg Inv.inv (hb.2.1 x), fun x => inv_pos.mpr (bp x)⟩
  have ha : Scale (fun _ => 1) := ⟨contDiff_const, fun _ => rfl, fun _ => one_pos⟩
  have flux : (fun s : ℝ => 1 * b s * (b s)⁻¹ / 1 ^ 2) = fun _ => 1 := by funext s; simp [(bp s).ne']
  have hd := h _ _ _ ha hb hc (fun x => by rw [flux]; exact hasDerivAt_const x 1) 0
  simp only [div_one] at hd
  have hd' : HasDerivAt b 1 0 := by simpa [b] using (Real.hasDerivAt_sin 0).const_add (2 : ℝ)
  have := hd.unique hd'
  norm_num at this
