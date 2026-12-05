import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H1`
-/

namespace Erdos101R2H1R3H2R1H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma horizontal_line_eq {p q : ℝ²} (h0 : p 0 ≠ q 0) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
  have hd : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0.symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 1 = p 1
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h1]
  · intro hu1
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ hd]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h1' : q 1 = p 1 := h1.symm
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [h1', sub_self, mul_zero, zero_add]; exact hu1.symm

end Erdos101R2H1R3H2R1H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1.H1 := by
  intro S T₁ hinj hnv
  let Th := T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  have h1inj : (Th : Set (S × S × S)).InjOn (fun e => (e.1 : ℝ²)) := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨he₁T, hh₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂T, hh₂⟩ := Finset.mem_filter.mp he₂
    have hL₁ := Erdos101R2H1R3H2R1H2R1H1.horizontal_line_eq (hnv e₁ he₁T) hh₁
    have hL₂ := Erdos101R2H1R3H2R1H2R1H1.horizontal_line_eq (hnv e₂ he₂T) hh₂
    have hLeq : line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] = line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] := by
      apply SetLike.coe_injective
      dsimp only at heq
      rw [hL₁, hL₂, heq]
    exact hinj he₁T he₂T hLeq
  have hsub : Th.image (fun e => (e.1 : ℝ²)) ⊆ S := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    exact e.1.2
  calc Th.card = (Th.image (fun e => (e.1 : ℝ²))).card := (Finset.card_image_of_injOn h1inj).symm
    _ ≤ S.card := Finset.card_le_card hsub
