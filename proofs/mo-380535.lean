import OMAStatements.S_mo_380535
import Mathlib

open OMA.S_mo_380535

theorem OMA.solution : type_of% @OMA.S_mo_380535.main := by
  rintro ⟨B, ha, hn⟩
  let e : PointSections := fun _ => LinearMap.id
  have span (s : PointSections) : s = (s () 1) • e := by
    funext u
    cases u
    apply LinearMap.ext_ring
    simp [e]
  have hz : ∀ s, B e s = 0 := by
    intro s
    rw [span s, map_smul, ha.self_eq_zero e, smul_zero]
  have he : e = 0 := hn.1 e hz
  have h := congrArg (fun s : PointSections => s () 1) he
  simp [e] at h
