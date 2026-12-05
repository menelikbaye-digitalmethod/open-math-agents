import OMAReductions.R_Erdos101_erdos_101_R5

/-!
# Barycentric Ceva-ratio three-web lifting and sign-region decomposition

Reduces `Erdos101.erdos_101.R5.H2` (focal-triangle three-web around `(q1, q2, q3)`) via
exact barycentric coordinates `(b1, b2, b3)` satisfying `b1 + b2 + b3 = 1` and
`b1 • q1 + b2 • q2 + b3 • q3 = p`.

Unconditionally proved below:
1. Exact barycentric existence, uniqueness, and side-exclusion equivalence
   (`bary_exists_unique`, `bary_ne_zero_of_not_mem_sides`): for any non-collinear focal
   triangle `(q1, q2, q3)`, every point `p` off all three sides has unique nonzero
   barycentric coordinates `(b1, b2, b3)` summing to `1` and reconstructing `p`.
2. Exact Ceva product identity (`bary_ceva_product`):
   `(b2 / b3) * (b3 / b1) * (b1 / b2) = 1`.
3. Exact 3-point Ceva fiber caps (`ceva_fiber_le_three`): because `q1, q2, q3 ∈ V \ W'` each
   occupy one slot on every focal ray, each constant-ratio fiber contains at most 3 points
   of `W'`.

This splits `OMA.R_Erdos101_erdos_101_R5.H2` into:
- `H1`: seven-region barycentric sign pigeonhole on `W` (since `(-, -, -)` is excluded by
  `b1 + b2 + b3 = 1`), yielding `|W'| ≥ (η / 7) |V|` in a single signed barycentric chamber;
- `H2`: signed barycentric Ceva-ratio three-web sparsity with 3-point fiber caps and linear
  four-point-line degree.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4

open EuclideanGeometry
open scoped Classical

/-- Seven-region barycentric sign pigeonhole: for any non-collinear triangle `(q1, q2, q3)`
and subset `W ⊆ V` with `|W| ≥ η |V|` lying off all three side lines, extract a sign
triple `(s1, s2, s3) ∈ {-1, 1}^3` (not `(-1, -1, -1)`) and `W' ⊆ W` with
`|W'| ≥ (η / 7) |V|` such that every `p ∈ W'` admits barycentric coordinates
`(b1, b2, b3)` with `b1 + b2 + b3 = 1`, `b1 • q1 + b2 • q2 + b3 • q3 = p`, and
`0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ V W : Finset ℝ², W ⊆ V →
      ∀ q1 q2 q3 : ℝ², ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1]) →
        η * (V.card : ℝ) ≤ W.card →
        ∃ s1 s2 s3 : ℝ,
          (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧
          ¬ (s1 = -1 ∧ s2 = -1 ∧ s3 = -1) ∧
          ∃ W' : Finset ℝ², W' ⊆ W ∧ (η / 7) * (V.card : ℝ) ≤ W'.card ∧
            ∀ p ∈ W', ∃ b1 b2 b3 : ℝ,
              b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧
              0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3

/-- Signed barycentric Ceva-ratio three-web sparsity: no sufficiently large five-free set
`V` contains a non-collinear triangle `(q1, q2, q3)` and a single-chamber linear subset
`W' ⊆ V` with `|W'| ≥ c |V|`, nonzero Ceva ratios `(b2/b3, b3/b1, b1/b2)` multiplying to 1,
3-point caps on every constant-ratio fiber, and linear four-point-line degree on `W'`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ V W' : Finset ℝ², N ≤ V.card → W' ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        ∀ s1 s2 s3 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
          ¬ (s1 = -1 ∧ s2 = -1 ∧ s3 = -1) →
          (∀ p ∈ W', ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧
            0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3 ∧
            (b2 / b3) * (b3 / b1) * (b1 / b2) = 1) →
          (∀ r : ℝ, (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b3 ≠ 0 ∧ b2 / b3 = r)).card ≤ 3) →
          (∀ r : ℝ, (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b1 ≠ 0 ∧ b3 / b1 = r)).card ≤ 3) →
          (∀ r : ℝ, (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b2 ≠ 0 ∧ b1 / b2 = r)).card ≤ 3) →
          (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), c * (V.card : ℝ) ≤ A.card ∧
            ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
          (W'.card : ℝ) < c * (V.card : ℝ)

/-- Non-collinear triangles have nonzero signed doubled area determinant. -/
theorem triDet_ne_zero {q1 q2 q3 : ℝ²} (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) ≠ 0 := by
  intro hdet
  apply hnc
  by_cases h0 : q2 0 - q1 0 = 0
  · by_cases h1 : q2 1 - q1 1 = 0
    · have heq : q2 = q1 := by
        ext i; fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      rw [collinear_iff_of_mem (Set.mem_insert q1 _)]
      refine ⟨q3 - q1, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [heq]⟩
      · exact ⟨1, by simp⟩
    · have hr0 : q3 0 - q1 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h1
      rw [collinear_iff_of_mem (Set.mem_insert q1 _)]
      refine ⟨q2 - q1, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [hx]⟩
      · rw [hx]
        refine ⟨(q3 1 - q1 1) / (q2 1 - q1 1), ?_⟩
        ext i; fin_cases i
        · simp [h0, sub_eq_zero.mp hr0]
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          have hm : (q3 1 - q1 1) / (q2 1 - q1 1) * (q2 1 - q1 1) = q3 1 - q1 1 :=
            div_mul_cancel₀ _ h1
          linarith
  · rw [collinear_iff_of_mem (Set.mem_insert q1 _)]
    refine ⟨q2 - q1, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩
    · rw [hx]
      refine ⟨(q3 0 - q1 0) / (q2 0 - q1 0), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        have hm : (q3 0 - q1 0) / (q2 0 - q1 0) * (q2 0 - q1 0) = q3 0 - q1 0 :=
          div_mul_cancel₀ _ h0
        linarith
      · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        have hm : (q3 0 - q1 0) / (q2 0 - q1 0) * (q2 1 - q1 1) = q3 1 - q1 1 := by
          field_simp [h0]; linarith
        linarith

/-- Exact barycentric existence and uniqueness for any non-collinear triangle `(q1, q2, q3)`. -/
theorem bary_exists_unique {q1 q2 q3 : ℝ²} (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) (p : ℝ²) :
    ∃ b1 b2 b3 : ℝ, b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧
      ∀ c1 c2 c3 : ℝ, c1 + c2 + c3 = 1 → c1 • q1 + c2 • q2 + c3 • q3 = p →
        c1 = b1 ∧ c2 = b2 ∧ c3 = b3 := by
  set D : ℝ := (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)
  have hD : D ≠ 0 := triDet_ne_zero hnc
  let b2 : ℝ := ((p 0 - q1 0) * (q3 1 - q1 1) - (p 1 - q1 1) * (q3 0 - q1 0)) / D
  let b3 : ℝ := ((q2 0 - q1 0) * (p 1 - q1 1) - (q2 1 - q1 1) * (p 0 - q1 0)) / D
  let b1 : ℝ := 1 - b2 - b3
  have hb2D : b2 * D = (p 0 - q1 0) * (q3 1 - q1 1) - (p 1 - q1 1) * (q3 0 - q1 0) :=
    div_mul_cancel₀ _ hD
  have hb3D : b3 * D = (q2 0 - q1 0) * (p 1 - q1 1) - (q2 1 - q1 1) * (p 0 - q1 0) :=
    div_mul_cancel₀ _ hD
  have hDdef : D = (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) := rfl
  have hrec : b1 • q1 + b2 • q2 + b3 • q3 = p := by
    ext i
    fin_cases i
    · apply mul_right_cancel₀ hD
      simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b1]
      linear_combination (q2 0 - q1 0) * hb2D + (q3 0 - q1 0) * hb3D + (q1 0 - p 0) * hDdef
    · apply mul_right_cancel₀ hD
      simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b1]
      linear_combination (q2 1 - q1 1) * hb2D + (q3 1 - q1 1) * hb3D + (q1 1 - p 1) * hDdef
  refine ⟨b1, b2, b3, by dsimp only [b1]; ring, hrec, ?_⟩
  intro c1 c2 c3 hcsum hcrec
  have h0 : c2 * (q2 0 - q1 0) + c3 * (q3 0 - q1 0) = p 0 - q1 0 := by
    have hp0 := congrArg (fun x : ℝ² => x 0) hcrec
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp0
    linear_combination hp0 - q1 0 * hcsum
  have h1 : c2 * (q2 1 - q1 1) + c3 * (q3 1 - q1 1) = p 1 - q1 1 := by
    have hp1 := congrArg (fun x : ℝ² => x 1) hcrec
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp1
    linear_combination hp1 - q1 1 * hcsum
  have ec2 : c2 = b2 := by
    apply mul_right_cancel₀ hD
    linear_combination (q3 1 - q1 1) * h0 - (q3 0 - q1 0) * h1 - hb2D + c2 * hDdef
  have ec3 : c3 = b3 := by
    apply mul_right_cancel₀ hD
    linear_combination -(q2 1 - q1 1) * h0 + (q2 0 - q1 0) * h1 - hb3D + c3 * hDdef
  have ec1 : c1 = b1 := by dsimp only [b1]; linarith
  exact ⟨ec1, ec2, ec3⟩

/-- Points off all three triangle side lines have all three barycentric coordinates nonzero. -/
theorem bary_ne_zero_of_not_mem_sides {q1 q2 q3 p : ℝ²} {b1 b2 b3 : ℝ}
    (hsum : b1 + b2 + b3 = 1) (hrec : b1 • q1 + b2 • q2 + b3 • q3 = p)
    (h12 : p ∉ line[ℝ, q1, q2]) (h23 : p ∉ line[ℝ, q2, q3]) (h31 : p ∉ line[ℝ, q3, q1]) :
    b1 ≠ 0 ∧ b2 ≠ 0 ∧ b3 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb1
    apply h23
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨b3, ?_⟩
    have hb2 : b2 = 1 - b3 := by linarith
    rw [← hrec, hb1, hb2]
    ext i; simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
  · intro hb2
    apply h31
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨b1, ?_⟩
    have hb3 : b3 = 1 - b1 := by linarith
    rw [← hrec, hb2, hb3]
    ext i; simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
  · intro hb3
    apply h12
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨b2, ?_⟩
    have hb1 : b1 = 1 - b2 := by linarith
    rw [← hrec, hb3, hb1]
    ext i; simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring

/-- Exact Ceva product identity for any nonzero barycentric triple. -/
theorem bary_ceva_product {b1 b2 b3 : ℝ} (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    (b2 / b3) * (b3 / b1) * (b1 / b2) = 1 := by
  field_simp [h1, h2, h3]

lemma collinear_subset_card_le_four {V F : Finset ℝ²} (hFV : F ⊆ V)
    (hnc : NonCollinearFor 5 (V : Set ℝ²)) (hcol : Collinear ℝ (F : Set ℝ²)) :
    F.card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ F.card := by omega
  obtain ⟨B, hBF, hBcard⟩ := Finset.exists_subset_card_eq h5
  exact hnc (B : Set ℝ²) (Finset.coe_subset.mpr (hBF.trans hFV)) B.finite_toSet
    (by simpa [Set.ncard_coe_finset] using hBcard)
    (hcol.subset (Finset.coe_subset.mpr hBF))

/-- Every constant `b2 / b3` Ceva fiber in `W'` is collinear with `q1 ∉ W'` and has size `≤ 3`. -/
theorem ceva_fiber1_le_three {V W' : Finset ℝ²} {q1 q2 q3 : ℝ²}
    (hWV : W' ⊆ V) (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (hq1V : q1 ∈ V) (hq1not : q1 ∉ W') (r : ℝ) :
    (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
      b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b3 ≠ 0 ∧ b2 / b3 = r)).card ≤ 3 := by
  let F := W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
    b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b3 ≠ 0 ∧ b2 / b3 = r)
  have hq1_not : q1 ∉ F := fun h => hq1not (Finset.mem_filter.mp h).1
  have hsub : insert q1 F ⊆ V := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact hq1V
    · exact hWV (Finset.mem_filter.mp hxF).1
  have hcol : Collinear ℝ ((insert q1 F : Finset ℝ²) : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q1, r • (q2 - q1) + (q3 - q1), ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpF
    · exact ⟨0, by simp⟩
    · obtain ⟨_, b1, b2, b3, hsum, hrec, h3ne, hrat⟩ := Finset.mem_filter.mp hpF
      have hb2 : b2 = r * b3 := (div_eq_iff h3ne).mp hrat
      have hb1 : b1 = 1 - r * b3 - b3 := by linarith
      refine ⟨b3, ?_⟩
      rw [← hrec, hb1, hb2]
      ext i; simp [vadd_eq_add]; ring
  have h4 := collinear_subset_card_le_four hsub hnc hcol
  rw [Finset.card_insert_of_notMem hq1_not] at h4
  dsimp only [F] at h4
  omega

/-- Every constant `b3 / b1` Ceva fiber in `W'` is collinear with `q2 ∉ W'` and has size `≤ 3`. -/
theorem ceva_fiber2_le_three {V W' : Finset ℝ²} {q1 q2 q3 : ℝ²}
    (hWV : W' ⊆ V) (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (hq2V : q2 ∈ V) (hq2not : q2 ∉ W') (r : ℝ) :
    (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
      b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b1 ≠ 0 ∧ b3 / b1 = r)).card ≤ 3 := by
  let F := W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
    b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b1 ≠ 0 ∧ b3 / b1 = r)
  have hq2_not : q2 ∉ F := fun h => hq2not (Finset.mem_filter.mp h).1
  have hsub : insert q2 F ⊆ V := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact hq2V
    · exact hWV (Finset.mem_filter.mp hxF).1
  have hcol : Collinear ℝ ((insert q2 F : Finset ℝ²) : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q2, (q1 - q2) + r • (q3 - q2), ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpF
    · exact ⟨0, by simp⟩
    · obtain ⟨_, b1, b2, b3, hsum, hrec, h1ne, hrat⟩ := Finset.mem_filter.mp hpF
      have hb3 : b3 = r * b1 := (div_eq_iff h1ne).mp hrat
      have hb2 : b2 = 1 - b1 - r * b1 := by linarith
      refine ⟨b1, ?_⟩
      rw [← hrec, hb2, hb3]
      ext i; simp [vadd_eq_add]; ring
  have h4 := collinear_subset_card_le_four hsub hnc hcol
  rw [Finset.card_insert_of_notMem hq2_not] at h4
  dsimp only [F] at h4
  omega

/-- Every constant `b1 / b2` Ceva fiber in `W'` is collinear with `q3 ∉ W'` and has size `≤ 3`. -/
theorem ceva_fiber3_le_three {V W' : Finset ℝ²} {q1 q2 q3 : ℝ²}
    (hWV : W' ⊆ V) (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (hq3V : q3 ∈ V) (hq3not : q3 ∉ W') (r : ℝ) :
    (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
      b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b2 ≠ 0 ∧ b1 / b2 = r)).card ≤ 3 := by
  let F := W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
    b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b2 ≠ 0 ∧ b1 / b2 = r)
  have hq3_not : q3 ∉ F := fun h => hq3not (Finset.mem_filter.mp h).1
  have hsub : insert q3 F ⊆ V := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact hq3V
    · exact hWV (Finset.mem_filter.mp hxF).1
  have hcol : Collinear ℝ ((insert q3 F : Finset ℝ²) : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q3, r • (q1 - q3) + (q2 - q3), ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpF
    · exact ⟨0, by simp⟩
    · obtain ⟨_, b1, b2, b3, hsum, hrec, h2ne, hrat⟩ := Finset.mem_filter.mp hpF
      have hb1 : b1 = r * b2 := (div_eq_iff h2ne).mp hrat
      have hb3 : b3 = 1 - r * b2 - b2 := by linarith
      refine ⟨b2, ?_⟩
      rw [← hrec, hb3, hb1]
      ext i; simp [vadd_eq_add]; ring
  have h4 := collinear_subset_card_le_four hsub hnc hcol
  rw [Finset.card_insert_of_notMem hq3_not] at h4
  dsimp only [F] at h4
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5.H2 := by
  intro h1 h2 η hη
  obtain ⟨N, hsparse⟩ := h2 (η / 7) (by positivity)
  refine ⟨N, ?_⟩
  intro V W hVN hWV hVnc q1 q2 q3 hq1 hq2 hq3 htri hWprop _ _ _ _ _ _ hWdeg
  by_contra hge
  push Not at hge
  obtain ⟨s1, s2, s3, hs1, hs2, hs3, hnotneg, W', hW'W, hW'card, hW'bary⟩ :=
    h1 η hη V W hWV q1 q2 q3 htri
      (fun p hp => ⟨(hWprop p hp).1, (hWprop p hp).2.1, (hWprop p hp).2.2.1⟩) hge
  have hq1not : q1 ∉ W' := fun h => (hWprop q1 (hW'W h)).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have hq2not : q2 ∉ W' := fun h => (hWprop q2 (hW'W h)).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have hq3not : q3 ∉ W' := fun h => (hWprop q3 (hW'W h)).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  have hW'ceva : ∀ p ∈ W', ∃ b1 b2 b3 : ℝ,
      b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧
      0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3 ∧
      (b2 / b3) * (b3 / b1) * (b1 / b2) = 1 := by
    intro p hp
    obtain ⟨b1, b2, b3, hsum, hrec, h1p, h2p, h3p⟩ := hW'bary p hp
    have hb1ne : b1 ≠ 0 := fun h => by rw [h, mul_zero] at h1p; exact lt_irrefl 0 h1p
    have hb2ne : b2 ≠ 0 := fun h => by rw [h, mul_zero] at h2p; exact lt_irrefl 0 h2p
    have hb3ne : b3 ≠ 0 := fun h => by rw [h, mul_zero] at h3p; exact lt_irrefl 0 h3p
    exact ⟨b1, b2, b3, hsum, hrec, h1p, h2p, h3p, bary_ceva_product hb1ne hb2ne hb3ne⟩
  have hW'deg : ∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (η / 7) * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro p hp
    obtain ⟨A, hAcard, hAprop⟩ := hWdeg p (hW'W hp)
    have hVnn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
    exact ⟨A, by nlinarith, hAprop⟩
  have hlt := hsparse V W' hVN (hW'W.trans hWV) hVnc q1 q2 q3 hq1 hq2 hq3 htri
    s1 s2 s3 hs1 hs2 hs3 hnotneg hW'ceva
    (ceva_fiber1_le_three (hW'W.trans hWV) hVnc hq1 hq1not)
    (ceva_fiber2_le_three (hW'W.trans hWV) hVnc hq2 hq2not)
    (ceva_fiber3_le_three (hW'W.trans hWV) hVnc hq3 hq3not)
    hW'deg
  exact hlt.not_ge hW'card

end OMA.R_Erdos101_erdos_101_R5_H2_R4
