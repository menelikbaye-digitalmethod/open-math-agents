import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2_H2_R1
import Mathlib
namespace OMAProof96704H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

theorem main : OMA.R_Erdos101_erdos_101_R22_H2_R2_H2_R1.H1 := by
  intro S
  constructor
  · intro hS G hG h5 hall
    apply hS (G : Set ℝ²) (by exact_mod_cast hG) G.finite_toSet (by rw [Set.ncard_coe_finset, h5])
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
    exact (line_collinear u v).subset (fun w hw => (mem_line_iff huv).mpr (hall u hu v hv w hw))
  · intro h A hA hfin hcard hcol
    have hGS : hfin.toFinset ⊆ S := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      exact_mod_cast hA hx
    have hG5 : hfin.toFinset.card = 5 := by rw [← Set.ncard_eq_toFinset_card A hfin]; exact hcard
    apply h hfin.toFinset hGS hG5
    intro a ha b hb c hc
    rw [Set.Finite.mem_toFinset] at ha hb hc
    by_cases hab : a = b
    · subst hab; ring
    · exact (mem_line_iff hab).mp (hcol.mem_affineSpan_of_mem_of_ne ha hb hc hab)

end OMAProof96704H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R2_H2_R1.H1 := OMAProof96704H1.main
