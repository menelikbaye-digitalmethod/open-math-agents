import OMAStatements.S_mo_397300
import Mathlib

open scoped BigOperators
open OMA.S_mo_397300

theorem OMA.solution : type_of% @OMA.S_mo_397300.main := by
  intro h B D p q A w hs ha hd hA hw
  let g := induced h p
  have hsym := hs 1 0
  have he : h 0 0 * det g = det h * (h 0 0 + p 0 ^ 2) +
      (h 0 0 * p 1 - h 0 1 * p 0)^2 := by
    dsimp [g, det, induced]
    rw [hsym]
    ring
  have hpos : 0 < det g := by
    have hp : 0 < det h * (h 0 0 + p 0 ^ 2) := mul_pos hd (by positivity)
    have hz : 0 ≤ (h 0 0 * p 1 - h 0 1 * p 0)^2 := sq_nonneg _
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos ha.le hn
    linarith
  have hc (i j : I) : (∑ k, w k * lower D B p i j k) = ∑ k, p k * A i j k := by
    simp only [← hA i j, ← hw, Fin.sum_univ_two]
    rw [hsym]
    ring
  unfold GraphMinimal
  simp only [hc]
  constructor
  · rintro ⟨v, hv, ht⟩
    have h0 := hv 0
    have h1 := hv 1
    simp only [Fin.sum_univ_two] at h0 h1 ht ⊢
    rw [← h0, ← h1] at ht
    have hd0 : det (induced h p) ≠ 0 := hpos.ne'
    field_simp [hd0] at ht
    linear_combination ht / 2
  · intro heq
    refine ⟨fun k => ∑ i, ∑ j, adj (induced h p) i j / det (induced h p) * A i j k,
      fun _ => rfl, ?_⟩
    simp only [Fin.sum_univ_two] at heq ⊢
    have hd0 : det (induced h p) ≠ 0 := hpos.ne'
    field_simp [hd0]
    linear_combination 2 * heq
