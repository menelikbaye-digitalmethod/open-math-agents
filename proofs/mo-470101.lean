import OMAStatements.S_mo_470101
import Mathlib
open OMA.S_mo_470101 Set MeasureTheory
open scoped Pointwise
theorem OMA.solution : type_of% @OMA.S_mo_470101.main := by
  intro μ hμ B U hB h1 hBp hU hn _ hUp
  letI : MeasurableSpace G := borel G
  have hu : (1 : G) ∈ U := mem_of_mem_nhds hn
  have hb (t : ℝ) (ht : 0 < t) : (1 : G) ∈ box B t ht := ⟨1, h1, by simp⟩
  constructor
  · rintro ⟨c,hc,H⟩
    let t := μ.real U / (2 * (c * μ.real B))
    have ht : 0 < t := div_pos hUp (by positivity)
    have hi : U ⊆ U * box B t ht * U := by
      intro u hu'
      simpa using mul_mem_mul (mul_mem_mul hu' (hb t ht)) hu
    have hk : IsCompact (box B t ht) := hB.image (by fun_prop)
    have hl := (measureReal_mono (μ := μ) hi ((hU.mul hk).mul hU).measure_lt_top.ne).trans (H t ht)
    dsimp [t] at hl
    field_simp at hl
    nlinarith
  · rintro ⟨c,hc,H⟩
    let t := 1 / (2 * (c * μ.real B))
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨hf,hh⟩ := H t ht
    have hm : (1 : GL (Fin 2) ℚ) ∈ rat ⁻¹' box B t ht := by
      change rat 1 ∈ box B t ht
      have he : rat 1 = (1 : G) := Prod.ext (by simp [rat]) (by simp [rat])
      rw [he]
      exact hb t ht
    have hp := (Set.ncard_pos hf).mpr ⟨_, hm⟩
    have hh' : (1 : ℝ) ≤ ((rat ⁻¹' box B t ht).ncard : ℝ) := by exact_mod_cast hp
    have hl := hh'.trans hh
    dsimp [t] at hl
    field_simp at hl
    nlinarith
