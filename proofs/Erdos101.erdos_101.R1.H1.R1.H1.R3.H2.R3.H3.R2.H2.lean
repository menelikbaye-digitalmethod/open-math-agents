import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R2

/-!
# Tiny extra geometry & subset lemmas for Wave-7 5-pt Erdos101 reductions (28 slots)
-/

namespace Scratch101W7

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma slope_det_of_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (r 1 - p 1) * (q 0 - p 0) = (q 1 - p 1) * (r 0 - p 0) := by
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hr
  have hx : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hy : r 1 = (1 - t) * p 1 + t * q 1 := by
    have := congrArg (fun v : ℝ² => v 1) hlin; simpa using this
  rw [hx, hy]; ring

theorem w7_anchor_B_ge12 :
    ∀ B : Finset ℝ², ∀ A' : Finset (AffineSubspace ℝ ℝ²), A'.Nonempty →
      (∀ L ∈ A', ∃ S12 : Finset ℝ², S12 ⊆ B ∧ S12.card = 12) →
      12 ≤ B.card := by
  intro B A' ⟨L, hL⟩ hA
  obtain ⟨S12, hsub, hcard⟩ := hA L hL
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem w7_three_pts_bary_x :
    ∀ W : Finset ℝ², ∀ L : AffineSubspace ℝ ℝ²,
      (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ p₁ ∈ W, ∀ p₂ ∈ W, ∀ p₃ ∈ W,
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → L = line[ℝ, p₁, p₂] → p₃ ∈ L →
        ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ p₃ = (1 - t) • p₁ + t • p₂ := by
  intro W L _ p₁ _ p₂ _ p₃ _ _ h13 h23 hLeq hp₃
  rw [hLeq] at hp₃
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hp₃
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hlin; exact h13 hlin.symm
  have ht1 : t ≠ 1 := by intro h1; subst h1; simp at hlin; exact h23 hlin.symm
  exact ⟨t, ht0, ht1, hlin⟩

theorem w7_curve3_distinct_pts :
    ∀ S : Finset ℝ², ∀ F G H : MvPolynomial (Fin 2) ℝ,
      ∀ T : Finset (S × S × S),
        (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
          eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0) →
        ∀ t ∈ T, (t.1 : ℝ²) ≠ t.2.1 ∧ (t.1 : ℝ²) ≠ t.2.2 ∧ (t.2.1 : ℝ²) ≠ t.2.2 ∧
          eval (fun i => (t.1 : ℝ²) i) F = 0 ∧
          eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
          eval (fun i => (t.2.2 : ℝ²) i) H = 0 := by
  intro S F G H T hT t ht
  obtain ⟨hF, hG, hH, h12, h13, h23⟩ := hT t ht
  exact ⟨fun h => h12 (congrArg (fun v : ℝ² => v 0) h),
    fun h => h13 (congrArg (fun v : ℝ² => v 0) h),
    fun h => h23 (congrArg (fun v : ℝ² => v 0) h), hF, hG, hH⟩

theorem w7_sub_card_le :
    ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S →
      X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card :=
  fun _ _ _ _ hX hY hZ => ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩

theorem w7_B_nonvertical_slope :
    ∀ S X Y : Finset ℝ², X ⊆ S → Y ⊆ S →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, (∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ line[ℝ, x, y] = L) ∧
          ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∀ L ∈ B, ∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b := by
  intro S X Y hXS hYS B hB L hL
  obtain ⟨⟨x, hxX, y, hyY, hxy, hLeq⟩, hnv⟩ := hB L hL
  subst hLeq
  have hxy0 : x 0 ≠ y 0 := hnv x (hXS hxX) y (hYS hyY)
    (left_mem_affineSpan_pair ℝ x y) (right_mem_affineSpan_pair ℝ x y) hxy
  let m := (y 1 - x 1) / (y 0 - x 0)
  let c := x 1 - m * x 0
  refine ⟨m, c, fun p _ hpL => ?_⟩
  have hdet := slope_det_of_line hpL
  have hden : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  dsimp only [m, c]
  field_simp [hden] at hdet ⊢
  linarith

end Scratch101W7

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R2.H2 := Scratch101W7.w7_sub_card_le
