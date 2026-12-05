import OMAStatements.S_mo_221236
import Mathlib

open OMA.S_mo_221236 Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  by_contra h
  have h' : Order.cof (κ → ℕ) ≤ #κ := not_lt.mp h
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  have hsk : #s ≤ #κ := hcard ▸ h'
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.mp hsk
  obtain ⟨t0, ht0, -⟩ := hs (fun _ => 0)
  have : Nonempty s := ⟨⟨t0, ht0⟩⟩
  let e : κ → s := Function.invFun f
  have hsurj : Function.Surjective e := Function.invFun_surjective f.injective
  let g : κ → ℕ := fun a => (e a).1 a + 1
  obtain ⟨t, ht, hgt⟩ := hs g
  obtain ⟨β, hβ⟩ := hsurj ⟨t, ht⟩
  have h1 : g β ≤ t β := hgt β
  simp only [g, hβ] at h1
  omega
