import OMAStatements.S_mo_334881
import Mathlib
open OMA.S_mo_334881

theorem OMA.solution : type_of% @OMA.S_mo_334881.main := by
  intro G A _ _ H hn _ r s eqH
  unfold discrepancy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hh
    simp [map_mul, ← eqH h hh, mul_assoc]
  · intro g h hh
    have hm := hn.conj_mem h hh g⁻¹
    have he := eqH _ hm
    simp only [map_mul, map_inv, inv_inv, ← eqH h hh] at he
    change s g * (r g)⁻¹ * r h = r h * (s g * (r g)⁻¹)
    calc
      _ = s g * ((r g)⁻¹ * r h * r g) * (r g)⁻¹ := by group
      _ = _ := by rw [he]; group
  · intro g k
    simp only [map_mul]
    group
  · constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_, fun g => by rw [ha g]⟩
      intro h hh
      have he := (eqH h hh).trans (ha h)
      change a * r h = r h * a
      calc
        _ = (a * r h * a⁻¹) * a := by group
        _ = _ := by rw [← he]
    · rintro ⟨a, _, ha⟩
      exact ⟨a, fun g => mul_right_cancel (ha g)⟩
