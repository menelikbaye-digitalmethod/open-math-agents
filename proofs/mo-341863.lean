import OMAStatements.S_mo_341863
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_341863.main := by
  intro M A E N L p hp hA hE hN hL u hu pos hn hmin euler
  dsimp only
  have hi : IsLeast ((fun f => E f / (N f)^2) '' A) (E u / (N u)^2) := ⟨⟨u, hu, rfl⟩, by rintro _ ⟨f,hf,rfl⟩; exact hmin f hf⟩
  rw [hi.csInf_eq]
  have hc := inv_pos.mpr hn
  have hn' := hN u hu _ hc
  rw [inv_mul_cancel₀ hn.ne'] at hn'
  refine ⟨rfl, ?_, hA u hu _ hc, hn', ?_, ?_⟩
  · rw [Real.rpow_sub hn, Real.rpow_two]; field_simp
  · rw [hn', hE u hu _ hc]; simp; ring
  · intro x
    rw [hL u hu _ hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, euler, Real.mul_rpow hc.le (pos x).le, Real.inv_rpow hn.le, Real.rpow_sub hn, Real.rpow_one]
    field_simp
    <;> ring
