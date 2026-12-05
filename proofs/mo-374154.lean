import OMAStatements.S_mo_374154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374154.main := by
  intro n d k hd hk p q h
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  let jx : Fin (k + i0.val * n + 1) := ⟨1, by omega⟩
  let jy : Fin (k + i1.val * n + 1) := ⟨0, by omega⟩
  have h0 := congrFun (congrFun h i0) jx
  have h1 := congrFun (congrFun h i1) jy
  have hx : p.1 = q.1 := by
    simpa [OMA.S_mo_374154.sectionCoordinates, i0, jx] using h0
  have hy : p.2 = q.2 := by
    simpa [OMA.S_mo_374154.sectionCoordinates, i1, jy] using h1
  cases p
  cases q
  simp_all
