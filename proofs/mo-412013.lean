import OMAStatements.S_mo_412013
import Mathlib

open OMA.S_mo_412013

theorem OMA.solution : type_of% @OMA.S_mo_412013.main := by
  intro G _ ρ trans S _ inv
  let e : V := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨S (fun _ => e), ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp
    exact S.map_zero
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let u : V := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  obtain ⟨g, hg⟩ := trans e u he hu
  have hs : S (fun _ => u) = S (fun _ => e) := by simpa only [hg] using inv g (fun _ => e)
  have hx' : ‖x‖ • u = x := by simp [u, smul_smul, hn]
  have h := S.map_smul_univ (fun _ => ‖x‖) (fun _ => u)
  simp only [hx', Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hs] at h
  rw [h]
  ring
