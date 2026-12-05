import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1

-- Step Erdos210.erdos_210.variants.green_tao_odd.R1.H2.R1.H2: hypothesis H2 of reduction Erdos210.erdos_210.variants.green_tao_odd.R1.H2.R1
-- Credit: @palvimaki
-- H2 := ∀ (s : Finset ℝ²) (a b : ℝ²), 7 ≤ s.card → ¬ Collinear ℝ (s : Set ℝ²) →
--        s.card = 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1 →
--        (∀ p q : ℝ², p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s → q ∉ line[ℝ,a,b] → p ≠ q →
--          (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2) →
--        2 * (s.card / 4) ≤ ((ordinaryLines s).filter (fun l => ∃ p ∈ s, p ∈ line[ℝ,a,b] ∧ p ∈ l)).card
--
-- Idea. Let A be the points of `s` on the line `line[ℝ, a, b]` and let T be the other points of `s`.
-- Then `T.card = A.card + 1` and `3 ≤ A.card`.
-- 1. The ordinary lines of `s` that meet the line at a point of `s` are exactly the isolated mixed lines.
--    An isolated mixed line is a line through a point of `A` and exactly one point of `T` (`isolated_eq_filter`).
--    An ordinary line through two points of `A` would be the line itself, and the line has three or more points of `s`.
-- 2. The isolated mixed lines of two different points of `A` are different (`unique_core`).
-- 3. Each point of `A` has an odd number of isolated mixed lines (`isolated_parity_of_noThreeCollinear`).
--    * If `A.card = 2 * k`, each point has at least one isolated line. The count is at least `2 * k`.
--    * If `A.card = 2 * k + 1`, at most `k` points have no isolated line (`card_zero_isolated_le_half`).
--      So at least `k + 1` points have two or more. The count is at least `2 * k + 2`.
-- 4. In the two cases the count is at least `2 * (s.card / 4)`, because `s.card = 2 * A.card + 1`.
--
-- The lemmas between the two marks `R2 begin` and `R2 end` are the lemmas of reduction R2 of this target
-- (reductions/Erdos210.erdos_210.variants.green_tao_odd.R2.lean on main, credit @mucoucah). They are copied with no change.

open Finset Filter EuclideanGeometry
open scoped Classical

namespace OMA.GreenTaoOddBoundary

-- R2 begin
/-- A secant from a point outside an affine subspace meets that subspace in at most one point. -/
lemma unique_core (L : AffineSubspace ℝ ℝ²) {p a b : ℝ²}
    (hp : p ∉ L) (ha : a ∈ L) (hb : b ∈ L) (h : b ∈ line[ℝ, p, a]) : b = a := by
  by_contra hba
  have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne h
    (right_mem_affineSpan_pair ℝ p a) hba
  have hle : line[ℝ, b, a] ≤ L := affineSpan_pair_le_of_mem_of_mem hb ha
  rw [heq] at hle
  exact hp (hle (left_mem_affineSpan_pair ℝ p a))

lemma mem_linesThrough_iff {T : Finset ℝ²} {a : ℝ²} {l : AffineSubspace ℝ ℝ²} :
    l ∈ (T.image (fun pp_ => line[ℝ, a, pp_])) ↔ ∃ p ∈ T, line[ℝ, a, p] = l :=
  mem_image

lemma fiber_disjoint {T : Finset ℝ²} {a : ℝ²} (haT : a ∉ T) :
    (((T.image (fun pp_ => line[ℝ, a, pp_])) : Set (AffineSubspace ℝ ℝ²))).PairwiseDisjoint ((fun (zz0 : AffineSubspace ℝ ℝ²) => (T.filter (· ∈ zz0)))) := by
  intro l₁ hl₁ l₂ hl₂ hne
  apply Finset.disjoint_left.mpr
  intro p hp₁ hp₂
  obtain ⟨p₁, hp₁T, rfl⟩ := mem_linesThrough_iff.mp hl₁
  obtain ⟨p₂, hp₂T, rfl⟩ := mem_linesThrough_iff.mp hl₂
  obtain ⟨hpT, hpl₁⟩ := mem_filter.mp hp₁
  obtain ⟨_, hpl₂⟩ := mem_filter.mp hp₂
  have hap : a ≠ p := fun h => haT (h ▸ hpT)
  have e₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a p₁) hpl₁ hap
  have e₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a p₂) hpl₂ hap
  exact hne (e₁.symm.trans e₂)

lemma sum_card_fiber {T : Finset ℝ²} {a : ℝ²} (haT : a ∉ T) :
    ∑ l ∈ (T.image (fun pp_ => line[ℝ, a, pp_])), ((T.filter (· ∈ l))).card = T.card := by
  rw [← card_biUnion (fiber_disjoint haT)]
  congr 1
  ext p
  simp only [mem_biUnion, mem_linesThrough_iff, mem_filter]
  constructor
  · rintro ⟨_, _, hpT, _⟩
    exact hpT
  · intro hpT
    exact ⟨line[ℝ, a, p], ⟨p, hpT, rfl⟩, hpT, right_mem_affineSpan_pair ℝ a p⟩

lemma normSq_sub_pos {a₀ b₀ : ℝ²} (hne : a₀ ≠ b₀) :
    0 < (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 := by
  have h0 : ¬ (b₀ 0 - a₀ 0 = 0 ∧ b₀ 1 - a₀ 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hne
    ext i
    fin_cases i
    · change a₀ 0 = b₀ 0; linarith
    · change a₀ 1 = b₀ 1; linarith
  rcases not_and_or.mp h0 with h | h
  · positivity
  · positivity

lemma projCoords_eq_imp_eq {a₀ b₀ x y : ℝ²} (hne : a₀ ≠ b₀)
    (hα : (-(b₀ 1 - a₀ 1) * (x 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (x 1 - a₀ 1)) = (-(b₀ 1 - a₀ 1) * (y 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (y 1 - a₀ 1)))
    (hβ : ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1))) : x = y := by
  have hd : (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 ≠ 0 := (normSq_sub_pos hne).ne'
  have hx0 : ((b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2) * (x 0 - y 0) = 0 := by
    linear_combination (b₀ 0 - a₀ 0) * hβ - (b₀ 1 - a₀ 1) * hα
  have hx1 : ((b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2) * (x 1 - y 1) = 0 := by
    linear_combination (b₀ 1 - a₀ 1) * hβ + (b₀ 0 - a₀ 0) * hα
  have e0 : x 0 - y 0 = 0 := (mul_eq_zero.mp hx0).resolve_left hd
  have e1 : x 1 - y 1 = 0 := (mul_eq_zero.mp hx1).resolve_left hd
  ext i
  fin_cases i
  · change x 0 = y 0; linarith
  · change x 1 = y 1; linarith

lemma projAlpha_lineMap (a₀ b₀ p q : ℝ²) (t : ℝ) :
    (-(b₀ 1 - a₀ 1) * ((AffineMap.lineMap p q t) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((AffineMap.lineMap p q t) 1 - a₀ 1)) =
      (1 - t) * (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) + t * (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma projBeta_lineMap (a₀ b₀ p q : ℝ²) (t : ℝ) :
    ((b₀ 0 - a₀ 0) * ((AffineMap.lineMap p q t) 0 - a₀ 0) + (b₀ 1 - a₀ 1) * ((AffineMap.lineMap p q t) 1 - a₀ 1)) =
      (1 - t) * ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) + t * ((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma mem_line_iff_projAlpha_eq_zero {a₀ b₀ x : ℝ²} (hne : a₀ ≠ b₀) :
    x ∈ line[ℝ, a₀, b₀] ↔ (-(b₀ 1 - a₀ 1) * (x 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (x 1 - a₀ 1)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [projAlpha_lineMap]
    ring
  · intro hα
    have hd : (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 ≠ 0 := (normSq_sub_pos hne).ne'
    refine ⟨((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) / ((b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2), ?_⟩
    apply projCoords_eq_imp_eq hne
    · rw [projAlpha_lineMap, hα]
      ring
    · rw [projBeta_lineMap]
      have ha : ((b₀ 0 - a₀ 0) * (a₀ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₀ 1 - a₀ 1)) = 0 := by ring
      have hb : ((b₀ 0 - a₀ 0) * (b₀ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (b₀ 1 - a₀ 1)) = (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 := by
        ring
      rw [ha, hb]
      field_simp [hd]
      ring

lemma mem_line_from_core_iff {a₀ b₀ a p q : ℝ²} (hne : a₀ ≠ b₀)
    (ha : a ∈ line[ℝ, a₀, b₀]) (hp : p ∉ line[ℝ, a₀, b₀]) (hq : q ∉ line[ℝ, a₀, b₀]) :
    q ∈ line[ℝ, a, p] ↔
      (((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) =
        (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) := by
  have hαa : (-(b₀ 1 - a₀ 1) * (a 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a 1 - a₀ 1)) = 0 := (mem_line_iff_projAlpha_eq_zero hne).mp ha
  have hαp : (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hp
  have hαq : (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hq
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hαt : (-(b₀ 1 - a₀ 1) * ((AffineMap.lineMap a p t) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((AffineMap.lineMap a p t) 1 - a₀ 1)) = t * (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) := by
      rw [projAlpha_lineMap, hαa]; ring
    have hβt : ((b₀ 0 - a₀ 0) * ((AffineMap.lineMap a p t) 0 - a₀ 0) + (b₀ 1 - a₀ 1) * ((AffineMap.lineMap a p t) 1 - a₀ 1)) =
        (1 - t) * ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) + t * ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) := projBeta_lineMap a₀ b₀ a p t
    rw [hαt] at hαq ⊢
    rw [hβt]
    have ht : t ≠ 0 := left_ne_zero_of_mul hαq
    field_simp [hαp, ht]
    ring
  · intro heq
    refine ⟨(-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)), ?_⟩
    apply projCoords_eq_imp_eq hne
    · rw [projAlpha_lineMap]
      generalize (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) = Aq at *
      generalize (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) = Ap at *
      generalize (-(b₀ 1 - a₀ 1) * (a 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a 1 - a₀ 1)) = Aa at *
      subst hαa
      field_simp
      ring
    · rw [projBeta_lineMap]
      generalize (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) = Aq at *
      generalize (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) = Ap at *
      generalize ((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) = Bq at *
      generalize ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) = Bp at *
      generalize ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) = Ba at *
      have hclear : Bq * Ap - Ba * Ap = Bp * Aq - Ba * Aq := by
        have h1 : (Bq / Aq - Ba * Aq⁻¹) * (Ap * Aq) =
            (Bp / Ap - Ba * Ap⁻¹) * (Ap * Aq) := congrArg (· * _) heq
        field_simp [hαp, hαq] at h1
        linarith
      field_simp [hαp]
      linarith

lemma projU_ne_of_same_slope_ne {a₀ b₀ a p q : ℝ²} (hne : a₀ ≠ b₀)
    (hp : p ∉ line[ℝ, a₀, b₀]) (hq : q ∉ line[ℝ, a₀, b₀])
    (hpq : p ≠ q)
    (hs : (((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) =
          (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹)) :
    (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) ≠ (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) := by
  intro hu
  have hαp : (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hp
  have hαq : (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hq
  have hw : (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) = (((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1))) := by rw [hu] at hs; linarith
  have hα : (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) = (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) := by
    exact inv_injective hu
  have hβ : ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) := by
    rw [hα] at hw
    exact (div_left_inj' hαq).mp hw
  exact hpq (projCoords_eq_imp_eq hne hα hβ)

/-- General extreme-slope hull bound: for any line L and any finite noncollinear set T
disjoint from L, at most floor(|T|/2) points on L have no isolated lines into T. -/
lemma card_zero_isolated_le_half {a₀ b₀ : ℝ²} (hne : a₀ ≠ b₀)
    {A T : Finset ℝ²}
    (hA : ∀ a ∈ A, a ∈ line[ℝ, a₀, b₀])
    (hT : ∀ p ∈ T, p ∉ line[ℝ, a₀, b₀])
    (hcol : ¬ Collinear ℝ (T : Set ℝ²)) :
    2 * (A.filter (fun a => ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)).card ≤ T.card := by
  classical
  let L := line[ℝ, a₀, b₀]
  let S₀ := A.filter (fun a => ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hcol
    rw [hemp, Finset.coe_empty]
    exact collinear_empty ℝ ℝ²
  let f (a p : ℝ²) : ℝ := (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹)
  have hno_iso {a : ℝ²} (ha : a ∈ S₀) {p : ℝ²} (hp : p ∈ T) :
      ∃ q ∈ T, q ≠ p ∧ f a q = f a p := by
    have haA : a ∈ A := (mem_filter.mp ha).1
    have hzero : ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0 := (mem_filter.mp ha).2
    have hcard_ne : ((T.filter (· ∈ line[ℝ, a, p]))).card ≠ 1 := by
      intro h1
      have hmem : line[ℝ, a, p] ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)) :=
        mem_filter.mpr ⟨mem_linesThrough_iff.mpr ⟨p, hp, rfl⟩, h1⟩
      have hpos : 0 < ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := card_pos.mpr ⟨_, hmem⟩
      omega
    have hpmem : p ∈ (T.filter (· ∈ line[ℝ, a, p])) :=
      mem_filter.mpr ⟨hp, right_mem_affineSpan_pair ℝ a p⟩
    have hgt1 : 1 < ((T.filter (· ∈ line[ℝ, a, p]))).card := by
      have hge1 : 1 ≤ ((T.filter (· ∈ line[ℝ, a, p]))).card := card_pos.mpr ⟨p, hpmem⟩
      omega
    obtain ⟨q, hqfib, hqp⟩ := Finset.exists_mem_ne hgt1 p
    obtain ⟨hqT, hql⟩ := mem_filter.mp hqfib
    exact ⟨q, hqT, hqp, (mem_line_from_core_iff hne (hA a haA) (hT p hp) (hT q hqT)).mp hql⟩
  have hex_max (a : ℝ²) (ha : a ∈ S₀) :
      ∃ p q, p ∈ T ∧ q ∈ T ∧
        (∀ z ∈ T, f a z ≤ f a p) ∧ f a q = f a p ∧ (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) := by
    obtain ⟨p₀, hp₀T, hp₀max⟩ := Finset.exists_max_image T (f a) hTne
    obtain ⟨p₁, hp₁T, hp₁ne, hp₁eq⟩ := hno_iso ha hp₀T
    have hune : (((-(b₀ 1 - a₀ 1) * (p₀ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₀ 1 - a₀ 1)))⁻¹) ≠ (((-(b₀ 1 - a₀ 1) * (p₁ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₁ 1 - a₀ 1)))⁻¹) :=
      projU_ne_of_same_slope_ne hne (hT p₀ hp₀T) (hT p₁ hp₁T) hp₁ne.symm hp₁eq
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · exact ⟨p₀, p₁, hp₀T, hp₁T, hp₀max, hp₁eq, hlt⟩
    · refine ⟨p₁, p₀, hp₁T, hp₀T, ?_, hp₁eq.symm, hgt⟩
      intro z hz
      rw [hp₁eq]
      exact hp₀max z hz
  have hex_min (a : ℝ²) (ha : a ∈ S₀) :
      ∃ p q, p ∈ T ∧ q ∈ T ∧
        (∀ z ∈ T, f a p ≤ f a z) ∧ f a q = f a p ∧ (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) := by
    obtain ⟨p₀, hp₀T, hp₀min⟩ := Finset.exists_min_image T (f a) hTne
    obtain ⟨p₁, hp₁T, hp₁ne, hp₁eq⟩ := hno_iso ha hp₀T
    have hune : (((-(b₀ 1 - a₀ 1) * (p₀ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₀ 1 - a₀ 1)))⁻¹) ≠ (((-(b₀ 1 - a₀ 1) * (p₁ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₁ 1 - a₀ 1)))⁻¹) :=
      projU_ne_of_same_slope_ne hne (hT p₀ hp₀T) (hT p₁ hp₁T) hp₁ne.symm hp₁eq
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · exact ⟨p₀, p₁, hp₀T, hp₁T, hp₀min, hp₁eq, hlt⟩
    · refine ⟨p₁, p₀, hp₁T, hp₀T, ?_, hp₁eq.symm, hgt⟩
      intro z hz
      rw [hp₁eq]
      exact hp₀min z hz
  let Lplus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_max a h).choose else a₀
  let Rplus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_max a h).choose_spec.choose else a₀
  let Lminus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_min a h).choose else a₀
  let Rminus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_min a h).choose_spec.choose else a₀
  have hmax_spec {a : ℝ²} (ha : a ∈ S₀) :
      Lplus a ∈ T ∧ Rplus a ∈ T ∧
      (∀ z ∈ T, f a z ≤ f a (Lplus a)) ∧
      f a (Rplus a) = f a (Lplus a) ∧
      (((-(b₀ 1 - a₀ 1) * ((Lplus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lplus a) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Rplus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus a) 1 - a₀ 1)))⁻¹) := by
    simpa only [Lplus, Rplus, dif_pos ha] using (hex_max a ha).choose_spec.choose_spec
  have hmin_spec {a : ℝ²} (ha : a ∈ S₀) :
      Lminus a ∈ T ∧ Rminus a ∈ T ∧
      (∀ z ∈ T, f a (Lminus a) ≤ f a z) ∧
      f a (Rminus a) = f a (Lminus a) ∧
      (((-(b₀ 1 - a₀ 1) * ((Lminus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus a) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Rminus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rminus a) 1 - a₀ 1)))⁻¹) := by
    simpa only [Lminus, Rminus, dif_pos ha] using (hex_min a ha).choose_spec.choose_spec
  have hβ_inj : ∀ {a₁ a₂ : ℝ²}, a₁ ∈ S₀ → a₂ ∈ S₀ →
      ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) → a₁ = a₂ := by
    intro a₁ a₂ h1 h2 hβ
    have hα1 : (-(b₀ 1 - a₀ 1) * (a₁ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a₁ 1 - a₀ 1)) = 0 :=
      (mem_line_iff_projAlpha_eq_zero hne).mp (hA a₁ (mem_filter.mp h1).1)
    have hα2 : (-(b₀ 1 - a₀ 1) * (a₂ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a₂ 1 - a₀ 1)) = 0 :=
      (mem_line_iff_projAlpha_eq_zero hne).mp (hA a₂ (mem_filter.mp h2).1)
    exact projCoords_eq_imp_eq hne (hα1.trans hα2.symm) hβ
  have hRplus_inj : Set.InjOn Rplus (S₀ : Set ℝ²) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne_a
    have hβne : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) ≠ ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) :=
      fun h => hne_a (hβ_inj ha₁ ha₂ h)
    have hstep : ∀ {x y : ℝ²}, x ∈ S₀ → y ∈ S₀ →
        ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) < ((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1)) →
        (((-(b₀ 1 - a₀ 1) * ((Rplus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus y) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Rplus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus x) 1 - a₀ 1)))⁻¹) := by
      intro x y hx hy hlt
      obtain ⟨hLxT, _, hLxMax, _, hLltR⟩ := hmax_spec hx
      obtain ⟨_, hRyT, hLyMax, hRyEq, _⟩ := hmax_spec hy
      have h1 : f x (Rplus y) ≤ f x (Lplus x) := hLxMax (Rplus y) hRyT
      have h2 : f y (Lplus x) ≤ f y (Rplus y) := by
        rw [hRyEq]; exact hLyMax (Lplus x) hLxT
      dsimp only [f] at h1 h2
      have hmul : (((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1)) - ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1))) *
          ((((-(b₀ 1 - a₀ 1) * ((Lplus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lplus x) 1 - a₀ 1)))⁻¹) - (((-(b₀ 1 - a₀ 1) * ((Rplus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus y) 1 - a₀ 1)))⁻¹)) ≥ 0 := by linarith
      have hle : (((-(b₀ 1 - a₀ 1) * ((Rplus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus y) 1 - a₀ 1)))⁻¹) ≤ (((-(b₀ 1 - a₀ 1) * ((Lplus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lplus x) 1 - a₀ 1)))⁻¹) := by nlinarith
      linarith
    rcases lt_or_gt_of_ne hβne with hlt | hgt
    · have := hstep ha₁ ha₂ hlt
      rw [heq] at this
      exact lt_irrefl _ this
    · have := hstep ha₂ ha₁ hgt
      rw [heq] at this
      exact lt_irrefl _ this
  have hLminus_inj : Set.InjOn Lminus (S₀ : Set ℝ²) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne_a
    have hβne : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) ≠ ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) :=
      fun h => hne_a (hβ_inj ha₁ ha₂ h)
    have hstep : ∀ {x y : ℝ²}, x ∈ S₀ → y ∈ S₀ →
        ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) < ((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1)) →
        (((-(b₀ 1 - a₀ 1) * ((Lminus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus x) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Lminus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus y) 1 - a₀ 1)))⁻¹) := by
      intro x y hx hy hlt
      obtain ⟨_, hRxT, hLxMin, hRxEq, hLltR⟩ := hmin_spec hx
      obtain ⟨hLyT, _, hLyMin, _, _⟩ := hmin_spec hy
      have h1 : f x (Rminus x) ≤ f x (Lminus y) := by
        rw [hRxEq]; exact hLxMin (Lminus y) hLyT
      have h2 : f y (Lminus y) ≤ f y (Rminus x) := hLyMin (Rminus x) hRxT
      dsimp only [f] at h1 h2
      have hle : (((-(b₀ 1 - a₀ 1) * ((Rminus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rminus x) 1 - a₀ 1)))⁻¹) ≤ (((-(b₀ 1 - a₀ 1) * ((Lminus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus y) 1 - a₀ 1)))⁻¹) := by nlinarith
      linarith
    rcases lt_or_gt_of_ne hβne with hlt | hgt
    · have := hstep ha₁ ha₂ hlt
      rw [heq] at this
      exact lt_irrefl _ this
    · have := hstep ha₂ ha₁ hgt
      rw [heq] at this
      exact lt_irrefl _ this
  have hdisj : Disjoint (S₀.image Rplus) (S₀.image Lminus) := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    obtain ⟨a₁, ha₁, hwR⟩ := mem_image.mp hw₁
    obtain ⟨a₂, ha₂, hwL⟩ := mem_image.mp hw₂
    obtain ⟨hL1T, hR1T, hL1Max, hR1Eq, hU1⟩ := hmax_spec ha₁
    obtain ⟨hL2T, hR2T, hL2Min, hR2Eq, hU2⟩ := hmin_spec ha₂
    have h1 : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) ≤ ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) := by
      have ha : f a₂ (Lminus a₂) ≤ f a₂ (Lplus a₁) := hL2Min (Lplus a₁) hL1T
      have hb : f a₁ (Rplus a₁) = f a₁ (Lplus a₁) := hR1Eq
      rw [hwR] at hb hU1
      rw [hwL] at ha
      dsimp only [f] at ha hb
      nlinarith
    have h2 : ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) ≤ ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) := by
      have ha : f a₁ (Rminus a₂) ≤ f a₁ (Lplus a₁) := hL1Max (Rminus a₂) hR2T
      have hb : f a₂ (Rminus a₂) = f a₂ (Lminus a₂) := hR2Eq
      rw [← hR1Eq, hwR] at ha
      rw [hwL] at hb hU2
      dsimp only [f] at ha hb
      nlinarith
    have hβeq : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) := le_antisymm h1 h2
    have haeq : a₁ = a₂ := hβ_inj ha₁ ha₂ hβeq
    subst haeq
    have hwT : w ∈ T := hwR ▸ hR1T
    apply hcol
    rw [collinear_iff_of_mem (p₀ := w) (by exact_mod_cast hwT)]
    refine ⟨a₁ -ᵥ w, ?_⟩
    intro z hz
    have hzT : z ∈ T := by exact_mod_cast hz
    have hfz_le : f a₁ z ≤ f a₁ w := by
      rw [← hwR, hR1Eq]
      exact hL1Max z hzT
    have hfz_ge : f a₁ w ≤ f a₁ z := by
      rw [← hwL]
      exact hL2Min z hzT
    have hfz : f a₁ z = f a₁ w := le_antisymm hfz_le hfz_ge
    have hzline : z ∈ line[ℝ, a₁, w] :=
      (mem_line_from_core_iff hne (hA a₁ (mem_filter.mp ha₁).1) (hT w hwT) (hT z hzT)).mpr hfz
    have hzline' : z ∈ line[ℝ, w, a₁] := by
      rwa [AffineSubspace.affineSpan_pair_comm]
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzline'
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply]
  have hsub : S₀.image Rplus ∪ S₀.image Lminus ⊆ T := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
      exact (hmax_spec ha).2.1
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h2
      exact (hmin_spec ha).1
  have hcard_u : (S₀.image Rplus ∪ S₀.image Lminus).card ≤ T.card := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hRplus_inj,
    card_image_of_injOn hLminus_inj] at hcard_u
  change 2 * S₀.card ≤ T.card
  omega

lemma fiber_card_le_two_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    {a : ℝ²} {l : AffineSubspace ℝ ℝ²} (hl : l ∈ (T.image (fun pp_ => line[ℝ, a, pp_]))) :
    ((T.filter (· ∈ l))).card ≤ 2 := by
  obtain ⟨x, _, rfl⟩ := mem_linesThrough_iff.mp hl
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((T.filter (· ∈ line[ℝ, a, x]))).card)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp
    (by rw [card_erase_of_mem hp]; omega : 0 < (((T.filter (· ∈ line[ℝ, a, x]))).erase p).card)
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hq, card_erase_of_mem hp]
    omega : 0 < ((((T.filter (· ∈ line[ℝ, a, x]))).erase p).erase q).card)
  have hrq : r ≠ q := (mem_erase.mp hr).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr).2).1
  have hqp : q ≠ p := (mem_erase.mp hq).1
  obtain ⟨hpT, hpl⟩ := mem_filter.mp hp
  obtain ⟨hqT, hql⟩ := mem_filter.mp (mem_erase.mp hq).2
  obtain ⟨hrT, hrl⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hr).2).2
  have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hqp.symm
  rcases hno3 p hpT q hqT r hrT hqp.symm (heq.symm ▸ hrl) with rfl | rfl
  · exact hrp rfl
  · exact hrq rfl

lemma isolated_parity_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    {a : ℝ²} (haT : a ∉ T) :
    ∃ k : ℕ, T.card = ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card + 2 * k := by
  have hsum := sum_card_fiber haT
  let L2 := ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun l => ((T.filter (· ∈ l))).card = 2)
  refine ⟨L2.card, ?_⟩
  rw [← hsum]
  have hdisj : Disjoint ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))) L2 := by
    apply Finset.disjoint_left.mpr
    intro l h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  have hunion : (T.image (fun pp_ => line[ℝ, a, pp_])) = (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)) ∪ L2 := by
    ext l
    simp only [mem_union, L2, mem_filter]
    constructor
    · intro hl
      obtain ⟨p, hpT, rfl⟩ := mem_linesThrough_iff.mp hl
      have hge1 : 1 ≤ ((T.filter (· ∈ line[ℝ, a, p]))).card :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨hpT, right_mem_affineSpan_pair ℝ a p⟩⟩
      have hle2 := fiber_card_le_two_of_noThreeCollinear hno3 hl
      by_cases h1 : ((T.filter (· ∈ line[ℝ, a, p]))).card = 1
      · exact Or.inl ⟨hl, h1⟩
      · exact Or.inr ⟨hl, by omega⟩
    · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  conv_lhs => rw [hunion]
  rw [sum_union hdisj]
  have s1 : ∑ l ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)), ((T.filter (· ∈ l))).card = ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
    calc
      ∑ l ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)), ((T.filter (· ∈ l))).card
          = ∑ _l ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)), 1 := sum_congr rfl (fun l hl => (mem_filter.mp hl).2)
      _ = ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by simp
  have s2 : ∑ l ∈ L2, ((T.filter (· ∈ l))).card = 2 * L2.card := by
    calc
      ∑ l ∈ L2, ((T.filter (· ∈ l))).card
          = ∑ _l ∈ L2, 2 := sum_congr rfl (fun l hl => (mem_filter.mp hl).2)
      _ = 2 * L2.card := by simp [Nat.mul_comm]
  rw [s1, s2]

lemma not_collinear_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    (hcard : 3 ≤ T.card) : ¬ Collinear ℝ (T : Set ℝ²) := by
  intro hcol
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hp]; omega : 0 < (T.erase p).card)
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hq, card_erase_of_mem hp]; omega : 0 < ((T.erase p).erase q).card)
  have hqp : q ≠ p := (mem_erase.mp hq).1
  have hrq : r ≠ q := (mem_erase.mp hr).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr).2).1
  have hqT : q ∈ T := (mem_erase.mp hq).2
  have hrT : r ∈ T := (mem_erase.mp (mem_erase.mp hr).2).2
  have hrl : r ∈ line[ℝ, p, q] := hcol.mem_affineSpan_of_mem_of_ne hp hqT hrT hqp.symm
  rcases hno3 p hp q hqT r hrT hqp.symm hrl with rfl | rfl
  · exact hrp rfl
  · exact hrq rfl
/-- A set with two points on a line, when only two of its points are on the line. -/
lemma filter_eq_pair_of_card_two {s : Finset ℝ²} {x y : ℝ²} (hxs : x ∈ s) (hys : y ∈ s)
    (hxy : x ≠ y) {l : AffineSubspace ℝ ℝ²} (hxl : x ∈ l) (hyl : y ∈ l)
    (hcard : (s.filter (· ∈ l)).card = 2) : s.filter (· ∈ l) = {x, y} := by
  have hxz : ∀ z ∈ s, z ∈ l → z ≠ x → z ≠ y → False := by
    intro z hzs hzl hzx hzy
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ s.filter (· ∈ l) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h]; exact mem_filter.mpr ⟨hxs, hxl⟩
      · rw [h]; exact mem_filter.mpr ⟨hys, hyl⟩
      · rw [h]; exact mem_filter.mpr ⟨hzs, hzl⟩
    have hxz : x ≠ z := fun h => hzx h.symm
    have hyz : y ≠ z := fun h => hzy h.symm
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by simp [hxy, hxz, hyz]
    have hle := card_le_card hsub
    rw [h3] at hle
    omega
  ext z
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hzs, hzl⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · by_cases hzy : z = y
      · exact Or.inr hzy
      · exact absurd hzx (fun _ => hxz z hzs hzl hzx hzy)
  · rintro (rfl | rfl)
    · exact ⟨hxs, hxl⟩
    · exact ⟨hys, hyl⟩

/-- An ordinary line through one point of `L` and one point off `L` is an isolated mixed line. -/
lemma mem_isolated_of_ordinary (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) {x y : ℝ²}
    (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y) (hxL : x ∈ L) (hyL : y ∉ L)
    (hcard : (s.filter (· ∈ line[ℝ, x, y])).card = 2) :
    line[ℝ, x, y] ∈ ((s.filter (· ∈ L)).biUnion (fun a =>
      (((s.filter (· ∉ L)).image (fun pp_ => line[ℝ, a, pp_]))).filter
        (fun ll_ => ((s.filter (· ∉ L)).filter (· ∈ ll_)).card = 1))) := by
  have hpair : s.filter (· ∈ line[ℝ, x, y]) = {x, y} :=
    filter_eq_pair_of_card_two hxs hys hxy (left_mem_affineSpan_pair ℝ x y)
      (right_mem_affineSpan_pair ℝ x y) hcard
  apply mem_biUnion.mpr
  refine ⟨x, mem_filter.mpr ⟨hxs, hxL⟩,
    mem_filter.mpr ⟨mem_image.mpr ⟨y, mem_filter.mpr ⟨hys, hyL⟩, rfl⟩, ?_⟩⟩
  have hone : (s.filter (· ∉ L)).filter (· ∈ line[ℝ, x, y]) = {y} := by
    ext z
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hzs, hzL⟩, hzl⟩
      have hz : z ∈ s.filter (· ∈ line[ℝ, x, y]) := mem_filter.mpr ⟨hzs, hzl⟩
      rw [hpair] at hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact absurd hxL hzL
      · rfl
    · intro hy
      rw [hy]
      exact ⟨⟨hys, hyL⟩, right_mem_affineSpan_pair ℝ x y⟩
  rw [hone]
  simp

/-- Two points of the line do not make an ordinary line of `s` when the line has three points of `s`. -/
lemma false_of_two_on_line (s : Finset ℝ²) {a₀ b₀ x y : ℝ²}
    (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y)
    (hxL : x ∈ line[ℝ, a₀, b₀]) (hyL : y ∈ line[ℝ, a₀, b₀])
    (hcard : (s.filter (· ∈ line[ℝ, x, y])).card = 2)
    (hAcard : 3 ≤ (s.filter (· ∈ line[ℝ, a₀, b₀])).card) : False := by
  have hLeq : line[ℝ, x, y] = line[ℝ, a₀, b₀] := affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy
  have hpair : s.filter (· ∈ line[ℝ, a₀, b₀]) = {x, y} := by
    rw [← hLeq]
    exact filter_eq_pair_of_card_two hxs hys hxy (left_mem_affineSpan_pair ℝ x y)
      (right_mem_affineSpan_pair ℝ x y) hcard
  rw [hpair] at hAcard
  simp [hxy] at hAcard

/-- The isolated mixed lines from the points of the line are exactly the ordinary lines of `s`
that meet the line at a point of `s`. -/
lemma isolated_eq_filter (s : Finset ℝ²) (a₀ b₀ : ℝ²)
    (hAcard : 3 ≤ (s.filter (· ∈ line[ℝ, a₀, b₀])).card) :
    (ordinaryLines s).filter (fun l => ∃ p ∈ s, p ∈ line[ℝ, a₀, b₀] ∧ p ∈ l) =
      ((s.filter (· ∈ line[ℝ, a₀, b₀])).biUnion (fun a =>
        (((s.filter (· ∉ line[ℝ, a₀, b₀])).image (fun pp_ => line[ℝ, a, pp_]))).filter
          (fun ll_ => ((s.filter (· ∉ line[ℝ, a₀, b₀])).filter (· ∈ ll_)).card = 1))) := by
  classical
  ext l
  constructor
  · intro hl
    obtain ⟨hlord, p, hps, hpL, hpl⟩ := mem_filter.mp hl
    obtain ⟨⟨x, hxs, y, hys, hxy, hxyline⟩, hcard⟩ := mem_ordinaryLines.mp hlord
    have hpf : p ∈ s.filter (· ∈ line[ℝ, x, y]) := mem_filter.mpr ⟨hps, hxyline ▸ hpl⟩
    have hpair : s.filter (· ∈ line[ℝ, x, y]) = {x, y} :=
      filter_eq_pair_of_card_two hxs hys hxy (left_mem_affineSpan_pair ℝ x y)
        (right_mem_affineSpan_pair ℝ x y) (hxyline ▸ hcard)
    rw [hpair] at hpf
    simp only [mem_insert, mem_singleton] at hpf
    rcases hpf with hpx | hpy
    · have hxL : x ∈ line[ℝ, a₀, b₀] := by rw [← hpx]; exact hpL
      have hyL : y ∉ line[ℝ, a₀, b₀] := fun hyL =>
        false_of_two_on_line s hxs hys hxy hxL hyL (hxyline ▸ hcard) hAcard
      rw [← hxyline]
      exact mem_isolated_of_ordinary s line[ℝ, a₀, b₀] hxs hys hxy hxL hyL (hxyline ▸ hcard)
    · have hyL : y ∈ line[ℝ, a₀, b₀] := by rw [← hpy]; exact hpL
      have hxL : x ∉ line[ℝ, a₀, b₀] := fun hxL =>
        false_of_two_on_line s hxs hys hxy hxL hyL (hxyline ▸ hcard) hAcard
      have hcomm : line[ℝ, y, x] = l := by
        rw [AffineSubspace.affineSpan_pair_comm]
        exact hxyline
      rw [← hcomm]
      exact mem_isolated_of_ordinary s line[ℝ, a₀, b₀] hys hxs hxy.symm hyL hxL (hcomm ▸ hcard)
  · intro hl
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hl
    obtain ⟨hlT, hcard1⟩ := mem_filter.mp hla
    obtain ⟨p, hpT, rfl⟩ := mem_linesThrough_iff.mp hlT
    have hAs : a ∈ s := (mem_filter.mp haA).1
    have haL : a ∈ line[ℝ, a₀, b₀] := (mem_filter.mp haA).2
    have hps : p ∈ s := (mem_filter.mp hpT).1
    have hpL : p ∉ line[ℝ, a₀, b₀] := (mem_filter.mp hpT).2
    have hap : a ≠ p := fun h => hpL (h ▸ haL)
    apply mem_filter.mpr
    refine ⟨mem_ordinaryLines.mpr ⟨⟨a, hAs, p, hps, hap, rfl⟩, ?_⟩, a, hAs, haL,
      left_mem_affineSpan_pair ℝ a p⟩
    have hpair : s.filter (· ∈ line[ℝ, a, p]) = {a, p} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxs, hxl⟩ := mem_filter.mp hx
        by_cases hxL : x ∈ line[ℝ, a₀, b₀]
        · have hxl' : x ∈ line[ℝ, p, a] := by rwa [AffineSubspace.affineSpan_pair_comm]
          have eq := unique_core line[ℝ, a₀, b₀] hpL haL hxL hxl'
          simp [eq]
        · have hxfib : x ∈ ((s.filter (· ∉ line[ℝ, a₀, b₀])).filter (· ∈ line[ℝ, a, p])) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hxs, hxL⟩, hxl⟩
          have hpfib : p ∈ ((s.filter (· ∉ line[ℝ, a₀, b₀])).filter (· ∈ line[ℝ, a, p])) :=
            mem_filter.mpr ⟨hpT, right_mem_affineSpan_pair ℝ a p⟩
          have eq : x = p := Finset.card_le_one.mp (le_of_eq hcard1) x hxfib p hpfib
          simp [eq]
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hAs, left_mem_affineSpan_pair ℝ x p⟩
        · obtain rfl := Finset.mem_singleton.mp hx
          exact mem_filter.mpr ⟨hps, right_mem_affineSpan_pair ℝ a x⟩
    rw [hpair]
    simp [hap]

/-- In the boundary odd case, with no three points off the line collinear and `7 ≤ s.card`, the ordinary
lines of `s` that meet the line at a point of `s` are at least `2 * (s.card / 4)`. -/
theorem two_mul_div_four_le_isolated (s : Finset ℝ²) (a₀ b₀ : ℝ²) (h7 : 7 ≤ s.card)
    (hcard : s.card = 2 * (s.filter (· ∈ line[ℝ, a₀, b₀])).card + 1)
    (hno3 : (∀ p3_ ∈ (s.filter (· ∉ line[ℝ, a₀, b₀])), ∀ q3_ ∈ (s.filter (· ∉ line[ℝ, a₀, b₀])), ∀ r3_ ∈ (s.filter (· ∉ line[ℝ, a₀, b₀])), p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_)) :
    2 * (s.card / 4) ≤ ((ordinaryLines s).filter (fun l => ∃ p ∈ s, p ∈ line[ℝ, a₀, b₀] ∧ p ∈ l)).card := by
  classical
  let A := s.filter (· ∈ line[ℝ, a₀, b₀])
  let T := s.filter (· ∉ line[ℝ, a₀, b₀])
  change s.card = 2 * A.card + 1 at hcard
  change (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_) at hno3
  have hsplit : A.card + T.card = s.card := card_filter_add_card_filter_not _
  have hTcard : T.card = A.card + 1 := by omega
  have hAcard : 3 ≤ A.card := by omega
  have hA : ∀ a ∈ A, a ∈ line[ℝ, a₀, b₀] := fun a ha => (mem_filter.mp ha).2
  have hT : ∀ p ∈ T, p ∉ line[ℝ, a₀, b₀] := fun p hp => (mem_filter.mp hp).2
  have hdisj_iso : (A : Set ℝ²).PairwiseDisjoint ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)))) := by
    intro a₁ ha₁ a₂ ha₂ hne
    apply Finset.disjoint_left.mpr
    intro l hl₁ hl₂
    obtain ⟨p₁, hp₁T, rfl⟩ := mem_linesThrough_iff.mp (mem_filter.mp hl₁).1
    obtain ⟨p₂, hp₂T, heq⟩ := mem_linesThrough_iff.mp (mem_filter.mp hl₂).1
    have ha₂l : a₂ ∈ line[ℝ, a₁, p₁] := heq ▸ left_mem_affineSpan_pair ℝ a₂ p₂
    have ha₂l' : a₂ ∈ line[ℝ, p₁, a₁] := by
      rwa [AffineSubspace.affineSpan_pair_comm]
    exact hne (unique_core line[ℝ, a₀, b₀] (hT p₁ hp₁T) (hA a₁ ha₁) (hA a₂ ha₂) ha₂l').symm
  have hsum : ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = (A.biUnion ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))))).card := (card_biUnion hdisj_iso).symm
  have hEq := isolated_eq_filter s a₀ b₀ hAcard
  calc
    2 * (s.card / 4) ≤ (A.biUnion ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))))).card := by
      rw [← hsum]
      rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hge : A.card ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
          calc
            A.card = ∑ _a ∈ A, 1 := by simp
            _ ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
              refine sum_le_sum ?_
              intro a ha
              obtain ⟨r, hr⟩ := isolated_parity_of_noThreeCollinear hno3
                (fun haT => hT a haT (hA a ha))
              omega
        omega
      · have hab : a₀ ≠ b₀ := by
          intro h
          subst h
          have hsub : A ⊆ {a₀} := by
            intro x hx
            have hxL : x ∈ line[ℝ, a₀, a₀] := hA x hx
            obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
            simp only [AffineMap.lineMap_same_apply] at ht
            simp [ht.symm]
          have hle1 : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
          omega
        have hcolT : ¬ Collinear ℝ (T : Set ℝ²) :=
          not_collinear_of_noThreeCollinear hno3 (by omega)
        have hS0 := card_zero_isolated_le_half hab hA hT hcolT
        let S₀ := A.filter (fun a => ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)
        let Spos := A.filter (fun a => ¬ ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)
        have hSsplit : S₀.card + Spos.card = A.card := card_filter_add_card_filter_not _
        have hSpos_ge : k ≤ Spos.card := by
          change 2 * S₀.card ≤ T.card at hS0
          omega
        have hge : 2 * k ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
          calc
            2 * k ≤ 2 * Spos.card := Nat.mul_le_mul_left 2 hSpos_ge
            _ = ∑ _a ∈ Spos, 2 := by simp [Nat.mul_comm]
            _ ≤ ∑ a ∈ Spos, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
              refine sum_le_sum ?_
              intro a ha
              have haA : a ∈ A := (mem_filter.mp ha).1
              have hne0 : ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≠ 0 := (mem_filter.mp ha).2
              obtain ⟨r, hr⟩ := isolated_parity_of_noThreeCollinear hno3
                (fun haT => hT a haT (hA a haA))
              omega
            _ ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card :=
              sum_le_sum_of_subset (filter_subset _ _)
        omega
    _ = _ := congrArg Finset.card hEq.symm

theorem main (s : Finset ℝ²) (a b : ℝ²) (h7 : 7 ≤ s.card)
    (_hnc : ¬ Collinear ℝ (s : Set ℝ²))
    (hcard : s.card = 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1)
    (hno3 : (∀ p q : ℝ², p ∈ s → p ∉ line[ℝ, a, b] → q ∈ s →
      q ∉ line[ℝ, a, b] → p ≠ q →
      (s.filter (fun x => x ∉ line[ℝ, a, b] ∧ x ∈ line[ℝ, p, q])).card ≤ 2)) :
    2 * (s.card / 4) ≤ ((ordinaryLines s).filter
      (fun l => ∃ p ∈ s, p ∈ line[ℝ, a, b] ∧ p ∈ l)).card := by
  classical
  have hno3' : (∀ p3_ ∈ (s.filter (· ∉ line[ℝ, a, b])), ∀ q3_ ∈ (s.filter (· ∉ line[ℝ, a, b])), ∀ r3_ ∈ (s.filter (· ∉ line[ℝ, a, b])), p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_) := by
    intro p hpT q hqT r hrT hpq hrl
    have hps := (mem_filter.mp hpT).1
    have hpL := (mem_filter.mp hpT).2
    have hqs := (mem_filter.mp hqT).1
    have hqL := (mem_filter.mp hqT).2
    have hrs := (mem_filter.mp hrT).1
    have hrL := (mem_filter.mp hrT).2
    by_contra hne
    push Not at hne
    have hpr : p ≠ r := fun h => hne.1 h.symm
    have hqr : q ≠ r := fun h => hne.2 h.symm
    have hsub : ({p, q, r} : Finset ℝ²) ⊆ s.filter (fun x => x ∉ line[ℝ, a, b] ∧ x ∈ line[ℝ, p, q]) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]; exact mem_filter.mpr ⟨hps, hpL, left_mem_affineSpan_pair ℝ p q⟩
      · rw [h]; exact mem_filter.mpr ⟨hqs, hqL, right_mem_affineSpan_pair ℝ p q⟩
      · rw [h]; exact mem_filter.mpr ⟨hrs, hrL, hrl⟩
    have h3 : 3 ≤ (s.filter (fun x => x ∉ line[ℝ, a, b] ∧ x ∈ line[ℝ, p, q])).card := by
      calc
        3 = ({p, q, r} : Finset ℝ²).card := by simp [hpq, hpr, hqr]
        _ ≤ _ := card_le_card hsub
    have hle2 := hno3 p q hps hpL hqs hqL hpq
    omega
  exact two_mul_div_four_le_isolated s a b h7 hcard hno3'
-- R2 end

end OMA.GreenTaoOddBoundary

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1.H2 := by
  intro s a b h7 hnc hcard hno3
  exact OMA.GreenTaoOddBoundary.main s a b h7 hnc hcard hno3
