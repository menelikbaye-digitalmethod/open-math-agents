import OMAStatements.S_mo_292842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292842.main := by
  intro G _ P₀ P M₀ N₀ N S IsLevi hP₀ hM₀ hN₀ hNP hSM hdis₀ hdec₀ hn hcomp hex hconj hcentral
  obtain ⟨L, hL, _, hML⟩ := hex
  refine ⟨L, ⟨hL, hML⟩, ?_⟩
  intro K hK
  obtain ⟨u, hu, hKL⟩ := hconj K L hK.1 hL
  have huc : u ∈ Subgroup.centralizer (S : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    have hsM := hSM hs
    have hsL := hML hsM
    have hsP := hP₀ (hM₀ hsM)
    have hconjL := (hKL s).mp (hK.2 hsM)
    have hcommL : (u * s * u⁻¹) * s⁻¹ ∈ L := L.mul_mem hconjL (L.inv_mem hsL)
    have hcommN : (u * s * u⁻¹) * s⁻¹ ∈ N := by
      simpa only [mul_assoc] using N.mul_mem hu (hn s hsP u⁻¹ (N.inv_mem hu))
    have he := Subgroup.disjoint_def.mp (hcomp L hL).2.1 hcommL hcommN
    calc
      s * u = (((u * s * u⁻¹) * s⁻¹)⁻¹ * u) * s := by group
      _ = u * s := by simp [he]
  have he : u = 1 := Subgroup.disjoint_def.mp hcentral hu huc
  ext x
  simpa [he] using hKL x
