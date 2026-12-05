import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3

-- Reduction Erdos101.erdos_101.R8.H2.R3.H3.R2 of step Erdos101.erdos_101.R8.H2.R3.H3
-- Credit: @zazesty

/-!
# Polar Line Bijection and Four-Partite Extraction Reduction (`R8.H2.R3.H3.R2`)

Unconditionally converts every unit dot-product constraint `p 0 * u 0 + p 1 * u 1 = 1`
(for `u ∈ U`) into an explicit off-origin four-point affine line `L(u) ∈ linesWithPointsFor 4 P`
and proves by Cramer's rule that `u ↦ L(u)` is injective on `U` (two distinct points with
`⟨p, u⟩ = 1` are automatically linearly independent, so their determinant is nonzero and
uniquely determines `u`).

This splits `Erdos101.erdos_101.R8.H2.R3.H3` into:
- `H1`: Four-partite extraction (averaging over 4-colorings `P → Fin 4` retains at least
  `3/32` of the 4-regular unit dot-product incidences as rainbow quadruples across four
  pairwise disjoint subsets `P0, P1, P2, P3 ⊆ P`).
- `H2`: Subquadratic sparsity of 4-partite off-origin four-point affine line families where
  every off-origin line carries at most 4 points of `P`.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Four-partite extraction for 4-regular unit dot-product configurations `(P, U)`:
averaging over 4-colorings of `P` yields four pairwise disjoint subsets `P0, P1, P2, P3 ⊆ P`
and a subfamily `U' ⊆ U` of size at least `(3 / 32) * |U|` whose elements each meet every
part `Pi` in exactly one point. -/
def H1 : Prop :=
  ∀ P U : Finset ℝ²,
    (∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) →
    ∃ P0 P1 P2 P3 : Finset ℝ², ∃ U' : Finset ℝ²,
      P0 ⊆ P ∧ P1 ⊆ P ∧ P2 ⊆ P ∧ P3 ⊆ P ∧ U' ⊆ U ∧
      Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P0 P3 ∧
      Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P2 P3 ∧
      (3 : ℝ) / 32 * (U.card : ℝ) ≤ (U'.card : ℝ) ∧
      ∀ u ∈ U',
        (P0.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 1

/-- Sparsity of 4-partite off-origin four-point affine line families on a point set `P`
whose off-origin lines each contain at most four points of `P`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ P P0 P1 P2 P3 : Finset ℝ², N ≤ P.card →
      P0 ⊆ P → P1 ⊆ P → P2 ⊆ P → P3 ⊆ P →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ L : AffineSubspace ℝ ℝ², (0 : ℝ²) ∉ L →
        (P.filter (fun p => p ∈ L)).card ≤ 4) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, (0 : ℝ²) ∉ L ∧ L ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
          (P0.filter (fun p => p ∈ L)).card = 1 ∧
          (P1.filter (fun p => p ∈ L)).card = 1 ∧
          (P2.filter (fun p => p ∈ L)).card = 1 ∧
          (P3.filter (fun p => p ∈ L)).card = 1) →
        (A.card : ℝ) ≤ c * (P.card : ℝ) ^ 2

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma det_ne_zero_of_dot_one {p1 p2 u : ℝ²} (hne : p1 ≠ p2)
    (h1 : p1 0 * u 0 + p1 1 * u 1 = 1) (h2 : p2 0 * u 0 + p2 1 * u 1 = 1) :
    p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := by
  intro hdet
  apply hne
  apply coords_eq
  · have hmul : p2 0 * (p1 0 * u 0 + p1 1 * u 1) = p1 0 * (p2 0 * u 0 + p2 1 * u 1) := by
      calc p2 0 * (p1 0 * u 0 + p1 1 * u 1)
          = p1 0 * (p2 0 * u 0 + p2 1 * u 1) - (p1 0 * p2 1 - p1 1 * p2 0) * u 1 := by ring
        _ = p1 0 * (p2 0 * u 0 + p2 1 * u 1) := by rw [hdet]; ring
    rw [h1, h2, mul_one, mul_one] at hmul
    exact hmul.symm
  · have hmul : p2 1 * (p1 0 * u 0 + p1 1 * u 1) = p1 1 * (p2 0 * u 0 + p2 1 * u 1) := by
      calc p2 1 * (p1 0 * u 0 + p1 1 * u 1)
          = p1 1 * (p2 0 * u 0 + p2 1 * u 1) + (p1 0 * p2 1 - p1 1 * p2 0) * u 0 := by ring
        _ = p1 1 * (p2 0 * u 0 + p2 1 * u 1) := by rw [hdet]; ring
    rw [h1, h2, mul_one, mul_one] at hmul
    exact hmul.symm

lemma dot_one_unique_u {p1 p2 u v : ℝ²} (hne : p1 ≠ p2)
    (hu1 : p1 0 * u 0 + p1 1 * u 1 = 1) (hu2 : p2 0 * u 0 + p2 1 * u 1 = 1)
    (hv1 : p1 0 * v 0 + p1 1 * v 1 = 1) (hv2 : p2 0 * v 0 + p2 1 * v 1 = 1) :
    u = v := by
  have hdet := det_ne_zero_of_dot_one hne hu1 hu2
  have h0 : (p1 0 * p2 1 - p1 1 * p2 0) * (u 0 - v 0) = 0 := by
    have e1 : p1 0 * (u 0 - v 0) + p1 1 * (u 1 - v 1) = 0 := by linarith
    have e2 : p2 0 * (u 0 - v 0) + p2 1 * (u 1 - v 1) = 0 := by linarith
    calc (p1 0 * p2 1 - p1 1 * p2 0) * (u 0 - v 0)
        = p2 1 * (p1 0 * (u 0 - v 0) + p1 1 * (u 1 - v 1)) -
          p1 1 * (p2 0 * (u 0 - v 0) + p2 1 * (u 1 - v 1)) := by ring
      _ = 0 := by rw [e1, e2]; ring
  have h1 : (p1 0 * p2 1 - p1 1 * p2 0) * (u 1 - v 1) = 0 := by
    have e1 : p1 0 * (u 0 - v 0) + p1 1 * (u 1 - v 1) = 0 := by linarith
    have e2 : p2 0 * (u 0 - v 0) + p2 1 * (u 1 - v 1) = 0 := by linarith
    calc (p1 0 * p2 1 - p1 1 * p2 0) * (u 1 - v 1)
        = p1 0 * (p2 0 * (u 0 - v 0) + p2 1 * (u 1 - v 1)) -
          p2 0 * (p1 0 * (u 0 - v 0) + p1 1 * (u 1 - v 1)) := by ring
      _ = 0 := by rw [e1, e2]; ring
  have hu0 : u 0 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
  have hu1' : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)
  exact coords_eq hu0 hu1'

lemma mem_line_iff_dot_one {p1 p2 u : ℝ²} (hne : p1 ≠ p2)
    (h1 : p1 0 * u 0 + p1 1 * u 1 = 1) (h2 : p2 0 * u 0 + p2 1 * u 1 = 1) (p : ℝ²) :
    p ∈ line[ℝ, p1, p2] ↔ p 0 * u 0 + p 1 * u 1 = 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc (t * (p2 0 - p1 0) + p1 0) * u 0 + (t * (p2 1 - p1 1) + p1 1) * u 1
        = t * (p2 0 * u 0 + p2 1 * u 1) + (1 - t) * (p1 0 * u 0 + p1 1 * u 1) := by ring
      _ = 1 := by rw [h1, h2]; ring
  · intro hp
    have hdet := det_ne_zero_of_dot_one hne h1 h2
    have hsub : (p2 0 - p1 0) * u 0 + (p2 1 - p1 1) * u 1 = 0 := by linarith
    have hp1 : (p 0 - p1 0) * u 0 + (p 1 - p1 1) * u 1 = 0 := by linarith
    have hu_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at h1
      norm_num at h1
    have hdiff_ne : p2 0 - p1 0 ≠ 0 ∨ p2 1 - p1 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply coords_eq <;> linarith
    rcases hdiff_ne with hd0 | hd1
    · refine ⟨(p 0 - p1 0) / (p2 0 - p1 0), ?_⟩
      apply coords_eq
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hd0]
        ring
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hu1 : u 1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero, add_zero] at hsub
          have hu0 : u 0 = 0 := (mul_eq_zero.mp hsub).resolve_left hd0
          rw [hu0, h0] at h1
          norm_num at h1
        have hcross : (p 0 - p1 0) * (p2 1 - p1 1) = (p 1 - p1 1) * (p2 0 - p1 0) := by
          have hmul : ((p 0 - p1 0) * (p2 1 - p1 1) - (p 1 - p1 1) * (p2 0 - p1 0)) * u 1 = 0 := by
            calc ((p 0 - p1 0) * (p2 1 - p1 1) - (p 1 - p1 1) * (p2 0 - p1 0)) * u 1
                = (p 0 - p1 0) * ((p2 0 - p1 0) * u 0 + (p2 1 - p1 1) * u 1) -
                  (p2 0 - p1 0) * ((p 0 - p1 0) * u 0 + (p 1 - p1 1) * u 1) := by ring
              _ = 0 := by rw [hsub, hp1]; ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu1)
        field_simp [hd0]
        linarith
    · refine ⟨(p 1 - p1 1) / (p2 1 - p1 1), ?_⟩
      apply coords_eq
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hu0 : u 0 ≠ 0 := by
          intro h0
          rw [h0, mul_zero, zero_add] at hsub
          have hu1 : u 1 = 0 := (mul_eq_zero.mp hsub).resolve_left hd1
          rw [h0, hu1] at h1
          norm_num at h1
        have hcross : (p 1 - p1 1) * (p2 0 - p1 0) = (p 0 - p1 0) * (p2 1 - p1 1) := by
          have hmul : ((p 1 - p1 1) * (p2 0 - p1 0) - (p 0 - p1 0) * (p2 1 - p1 1)) * u 0 = 0 := by
            calc ((p 1 - p1 1) * (p2 0 - p1 0) - (p 0 - p1 0) * (p2 1 - p1 1)) * u 0
                = (p 1 - p1 1) * ((p2 0 - p1 0) * u 0 + (p2 1 - p1 1) * u 1) -
                  (p2 1 - p1 1) * ((p 0 - p1 0) * u 0 + (p 1 - p1 1) * u 1) := by ring
              _ = 0 := by rw [hsub, hp1]; ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu0)
        field_simp [hd1]
        linarith
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hd1]
        ring

lemma off_origin_line_card_le_four {P : Finset ℝ²}
    (hle4 : ∀ u : ℝ², (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ 4)
    (L : AffineSubspace ℝ ℝ²) (h0L : (0 : ℝ²) ∉ L) :
    (P.filter (fun p => p ∈ L)).card ≤ 4 := by
  by_cases hle1 : (P.filter (fun p => p ∈ L)).card ≤ 1
  · omega
  · push Not at hle1
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp hle1
    have hp1L : p1 ∈ L := (Finset.mem_filter.mp hp1).2
    have hp2L : p2 ∈ L := (Finset.mem_filter.mp hp2).2
    have hdet : p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := by
      intro hdet0
      apply h0L
      have hline_sub : line[ℝ, p1, p2] ≤ L := affineSpan_pair_le_of_mem_of_mem hp1L hp2L
      apply hline_sub
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      have hdiff_ne : p2 0 - p1 0 ≠ 0 ∨ p2 1 - p1 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        apply coords_eq <;> linarith
      rcases hdiff_ne with hd0 | hd1
      · refine ⟨-p1 0 / (p2 0 - p1 0), ?_⟩
        apply coords_eq
        · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          field_simp [hd0]; ring
        · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          field_simp [hd0]; linarith
      · refine ⟨-p1 1 / (p2 1 - p1 1), ?_⟩
        apply coords_eq
        · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          field_simp [hd1]; linarith
        · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          field_simp [hd1]; ring
    let D : ℝ := p1 0 * p2 1 - p1 1 * p2 0
    have hDne : D ≠ 0 := hdet
    let u : ℝ² :=
      EuclideanSpace.single (0 : Fin 2) ((p2 1 - p1 1) / D) +
      EuclideanSpace.single (1 : Fin 2) ((p1 0 - p2 0) / D)
    have hu0 : u 0 = (p2 1 - p1 1) / D := by simp [u]
    have hu1 : u 1 = (p1 0 - p2 0) / D := by simp [u]
    have hdot1 : p1 0 * u 0 + p1 1 * u 1 = 1 := by
      rw [hu0, hu1]; field_simp [hDne]; dsimp only [D]; ring
    have hdot2 : p2 0 * u 0 + p2 1 * u 1 = 1 := by
      rw [hu0, hu1]; field_simp [hDne]; dsimp only [D]; ring
    have hsub : P.filter (fun p => p ∈ L) ⊆ P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by
      intro p hp
      obtain ⟨hpP, hpL⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
      by_cases hmem : p ∈ line[ℝ, p1, p2]
      · exact (mem_line_iff_dot_one hne hdot1 hdot2 p).mp hmem
      · exfalso
        apply h0L
        have hnotcol : ¬ Collinear ℝ ({p1, p2, p} : Set ℝ²) := by
          intro hcol
          rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
          obtain ⟨q0, v, hv⟩ := hcol
          obtain ⟨t1, ht1⟩ := hv p1 (by simp)
          obtain ⟨t2, ht2⟩ := hv p2 (by simp)
          obtain ⟨tp, htp⟩ := hv p (by simp)
          have ht12 : t2 ≠ t1 := by
            intro heq; apply hne; rw [ht1, ht2, heq]
          apply hmem
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨(tp - t1) / (t2 - t1), ?_⟩
          rw [AffineMap.lineMap_apply, ht1, ht2, htp]
          have hsub_ne : t2 - t1 ≠ 0 := sub_ne_zero.mpr ht12
          simp only [vsub_eq_sub, vadd_eq_add]
          have hvec : (t2 • v + q0) - (t1 • v + q0) = (t2 - t1) • v := by
            rw [add_sub_add_right_eq_sub, sub_smul]
          rw [hvec, smul_smul, div_mul_cancel₀ _ hsub_ne, sub_smul]
          abel
        have hdetp : (p2 0 - p1 0) * (p 1 - p1 1) - (p2 1 - p1 1) * (p 0 - p1 0) ≠ 0 := by
          intro hd
          apply hnotcol
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨p1, p2 - p1, ?_⟩
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · have hdiff_ne : p2 0 - p1 0 ≠ 0 ∨ p2 1 - p1 1 ≠ 0 := by
              by_contra h; push Not at h; apply hne; apply coords_eq <;> linarith
            rcases hdiff_ne with h0 | h1
            · refine ⟨(q 0 - p1 0) / (p2 0 - p1 0), ?_⟩
              apply coords_eq
              · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                field_simp [h0]; ring
              · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                field_simp [h0]; linarith
            · refine ⟨(q 1 - p1 1) / (p2 1 - p1 1), ?_⟩
              apply coords_eq
              · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                field_simp [h1]; linarith
              · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                field_simp [h1]; ring
        let E : ℝ := (p2 0 - p1 0) * (p 1 - p1 1) - (p2 1 - p1 1) * (p 0 - p1 0)
        have hEne : E ≠ 0 := hdetp
        let α : ℝ := ((-p1 0) * (p 1 - p1 1) - (-p1 1) * (p 0 - p1 0)) / E
        let β : ℝ := ((p2 0 - p1 0) * (-p1 1) - (p2 1 - p1 1) * (-p1 0)) / E
        have hzero_eq : (0 : ℝ²) = α • (p2 -ᵥ p1) +ᵥ (β • (p -ᵥ p1) +ᵥ p1) := by
          apply coords_eq
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
              PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
            dsimp only [α, β]; field_simp [hEne]; dsimp only [E]; ring
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
              PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
            dsimp only [α, β]; field_simp [hEne]; dsimp only [E]; ring
        rw [hzero_eq]
        have hmem_v1 : p2 -ᵥ p1 ∈ L.direction := AffineSubspace.vsub_mem_direction hp2L hp1L
        have hmem_v2 : p -ᵥ p1 ∈ L.direction := AffineSubspace.vsub_mem_direction hpL hp1L
        exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ α hmem_v1)
          (AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ β hmem_v2) hp1L)
    exact (Finset.card_le_card hsub).trans (hle4 u)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8_H2_R3.H3 := by
  intro hpart hsparse η hη
  have hc : 0 < (3 : ℝ) / 32 * η := by positivity
  obtain ⟨N, hsp⟩ := hsparse ((3 : ℝ) / 32 * η) hc
  refine ⟨N, ?_⟩
  intro P U hPN hPle4 hPU4 _
  by_contra hgt
  push Not at hgt
  obtain ⟨P0, P1, P2, P3, U', hP0, hP1, hP2, hP3, hU'U, h01, h02, h03, h12, h13, h23, hU'card, hU'part⟩ :=
    hpart P U hPU4
  have hpair_of_u : ∀ u ∈ U', ∃ p1 p2 : ℝ², p1 ∈ P ∧ p2 ∈ P ∧ p1 ≠ p2 ∧
      p1 0 * u 0 + p1 1 * u 1 = 1 ∧ p2 0 * u 0 + p2 1 * u 1 = 1 := by
    intro u hu
    have h4 : (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4 := hPU4 u (hU'U hu)
    have hgt1 : 1 < (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card := by omega
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp hgt1
    exact ⟨p1, p2, (Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp2).1, hne,
      (Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
  let polarLine : ℝ² → AffineSubspace ℝ ℝ² := fun u =>
    if hu : u ∈ U' then
      line[ℝ, (hpair_of_u u hu).choose, (hpair_of_u u hu).choose_spec.choose]
    else ⊥
  have hpolar_iff : ∀ u ∈ U', ∀ p : ℝ², p ∈ polarLine u ↔ p 0 * u 0 + p 1 * u 1 = 1 := by
    intro u hu p
    dsimp only [polarLine]
    rw [dif_pos hu]
    have hs := (hpair_of_u u hu).choose_spec.choose_spec
    exact mem_line_iff_dot_one hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 p
  have hpolar_inj : Set.InjOn polarLine (U' : Set ℝ²) := by
    intro u hu v hv heq
    have hs := (hpair_of_u u hu).choose_spec.choose_spec
    let p1 := (hpair_of_u u hu).choose
    let p2 := (hpair_of_u u hu).choose_spec.choose
    have hp1u : p1 0 * u 0 + p1 1 * u 1 = 1 := hs.2.2.2.1
    have hp2u : p2 0 * u 0 + p2 1 * u 1 = 1 := hs.2.2.2.2
    have hp1v : p1 0 * v 0 + p1 1 * v 1 = 1 :=
      (hpolar_iff v hv p1).mp (heq ▸ (hpolar_iff u hu p1).mpr hp1u)
    have hp2v : p2 0 * v 0 + p2 1 * v 1 = 1 :=
      (hpolar_iff v hv p2).mp (heq ▸ (hpolar_iff u hu p2).mpr hp2u)
    exact dot_one_unique_u hs.2.2.1 hp1u hp2u hp1v hp2v
  let A : Finset (AffineSubspace ℝ ℝ²) := U'.image polarLine
  have hAcard : A.card = U'.card := Finset.card_image_of_injOn hpolar_inj
  have hAprop : ∀ L ∈ A, (0 : ℝ²) ∉ L ∧ L ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
      (P0.filter (fun p => p ∈ L)).card = 1 ∧
      (P1.filter (fun p => p ∈ L)).card = 1 ∧
      (P2.filter (fun p => p ∈ L)).card = 1 ∧
      (P3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL
    have hiff := hpolar_iff u hu
    have h0not : (0 : ℝ²) ∉ polarLine u := by
      rw [hiff 0]; simp
    have hhs := (hpair_of_u u hu).choose_spec.choose_spec
    have h4lines : polarLine u ∈ linesWithPointsFor 4 (P : Set ℝ²) := by
      refine ⟨⟨(hpair_of_u u hu).choose, hhs.1, (hpair_of_u u hu).choose_spec.choose,
        hhs.2.1, hhs.2.2.1, ?_⟩, ?_⟩
      · simp [polarLine, hu]
      · have hset : ((P.filter (fun p => p ∈ polarLine u) : Finset ℝ²) : Set ℝ²) =
            (polarLine u : Set ℝ²) ∩ (P : Set ℝ²) := by
          ext p; simp [and_comm]
        rw [← hset, Set.ncard_coe_finset]
        have hfeq : P.filter (fun p => p ∈ polarLine u) =
            P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by
          ext p; simp [hiff p]
        rw [hfeq]
        exact hPU4 u (hU'U hu)
    obtain ⟨c0, c1, c2, c3⟩ := hU'part u hu
    have hf0 : P0.filter (fun p => p ∈ polarLine u) =
        P0.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by ext p; simp [hiff p]
    have hf1 : P1.filter (fun p => p ∈ polarLine u) =
        P1.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by ext p; simp [hiff p]
    have hf2 : P2.filter (fun p => p ∈ polarLine u) =
        P2.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by ext p; simp [hiff p]
    have hf3 : P3.filter (fun p => p ∈ polarLine u) =
        P3.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by ext p; simp [hiff p]
    exact ⟨h0not, h4lines, hf0 ▸ c0, hf1 ▸ c1, hf2 ▸ c2, hf3 ▸ c3⟩
  have hle := hsp P P0 P1 P2 P3 hPN hP0 hP1 hP2 hP3 h01 h02 h03 h12 h13 h23
    (off_origin_line_card_le_four hPle4) A hAprop
  rw [hAcard] at hle
  have hstrict : (3 : ℝ) / 32 * η * (P.card : ℝ) ^ 2 < (3 : ℝ) / 32 * (U.card : ℝ) := by
    nlinarith
  linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2
