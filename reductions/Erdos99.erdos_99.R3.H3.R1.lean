import OMAReductions.R_Erdos99_erdos_99_R3

-- Reduction Erdos99.erdos_99.R3.H3.R1 of step Erdos99.erdos_99.R3.H3
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1` of Quadrangulated Step `Erdos99.erdos_99.R3.H3`

Credit: `@Stratkoss`

Unconditionally proves inside this file (zero `sorry`, standard axioms only):

1. **Strict Zero-Constant Blichfeldt Circular Triangular-Lattice Bound**
   (`blichfeldt_strict_hex_packing_exists`): via translational averaging over the fundamental
   parallelogram `[0, 1) x [0, sqrt(3)/2)` of the unit triangular lattice, for every `n >= 2` there
   exists an `n`-point `1`-separated set `B` in `ℝ²` with strict inequality
   `diam(B) < sqrt(2 * sqrt(3) / pi * n)`, completely eliminating the `+ 3` additive slack of `R3`.
2. **Exact Fejes Toth Truncated Voronoi Cap Inequality and Full Local Hexagon Lower Bound**
   (`fejes_toth_cap_voronoi_bound` and `fejes_toth_hexagon_voronoi_bound`):
   - each near-neighbor `q` in `[1, 2 / sqrt(3))` clips at most `pi / 18 - sqrt(3) / 12` from
     `ball(p, 1 / sqrt(3))`, yielding excess `>= pi / 18 - sqrt(3) / 12` over `sqrt(3) / 2`
     whenever `d_{<}(p) <= 5`;
   - via biconcave law-of-cosines bounds, 6th-order Taylor lower bounds for `cos`, cyclic angular
     gap bounds (`d_{<}(p) <= 7`, and `dist p q >= 11 / 10` when `d_{<}(p) = 7`), every vertex `p`
     of any `1`-separated planar set unconditionally satisfies `vol(V(p)) >= sqrt(3) / 2`.
3. **Unconditional Sub-Thue Window and `n - O(sqrt(n))` Near-Degree `>= 6` Theorem**
   (`sub_thue_window_and_near_degree_six`) plus **First-Order Farkas Peeling**
   (`farkas_peel_unit_isolated`): in the quadrangulated regime `3n <= |E_1^{ord}| <= 4n - 8`, any
   configuration beating Blichfeldt lies in the constant-width diameter window
   `[sqrt(2*sqrt(3)/pi * n) - 2/sqrt(3), sqrt(2*sqrt(3)/pi * n))` of width `2 / sqrt(3)` and has
   at least `n - O(sqrt(n))` vertices of near-degree `d_{<}(p) >= 6`.

Splits the remaining quadrangulated jamming step into two hypotheses:
- `H1`: Quantitative linear radial-slack Fejes Toth Voronoi bound
  `vol(V(p)) >= sqrt(3)/2 + (1/12) * sum_{q in N_{<}(p)} (dist p q - 1)`.
- `H2`: Sub-Thue quadrangulated jamming core in the `2 / sqrt(3)` diameter window with
  `n - O(sqrt(n))` vertices of near-degree `>= 6`, global `O(sqrt(n))` total near-neighbor stretch
  (forcing nearly all rhombic 4-cycles to have short diagonal `1 + o(1)`), and Farkas rigidity
  restricted to the non-isolated core `A_{>= 1}`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1

/- ### Part 1: Strict zero-constant Blichfeldt triangular-lattice bound -/

lemma blichfeldt_strict_hex_packing_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let D0 : ℝ := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
  let R : ℝ := D0 / 2
  have hD0_pos : 0 < D0 := Real.sqrt_pos.mpr (by positivity)
  have hR_pos : 0 < R := half_pos hD0_pos
  have hD0_sq : D0 ^ 2 = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hpi_R2 : Real.pi * R ^ 2 = (n : ℝ) * (Real.sqrt 3 / 2) := by
    have hR2 : R ^ 2 = D0 ^ 2 / 4 := by dsimp only [R]; ring
    rw [hR2, hD0_sq]
    field_simp [hpi_pos.ne']
    ring
  let φ : ℤ × ℤ → ℝ² := fun z =>
    WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2, Real.sqrt 3 / 2 * (z.2 : ℝ)]
  have hφ0 : ∀ z : ℤ × ℤ, (φ z) 0 = (z.1 : ℝ) + (z.2 : ℝ) / 2 := fun _ => rfl
  have hφ1 : ∀ z : ℤ × ℤ, (φ z) 1 = Real.sqrt 3 / 2 * (z.2 : ℝ) := fun _ => rfl
  have hdist_φ : ∀ z w : ℤ × ℤ,
      dist (φ z) (φ w) ^ 2 = ((z.1 - w.1 : ℤ) : ℝ) ^ 2 +
        ((z.1 - w.1 : ℤ) : ℝ) * ((z.2 - w.2 : ℤ) : ℝ) + ((z.2 - w.2 : ℤ) : ℝ) ^ 2 := by
    intro z w
    have hsub : φ z - φ w =
        WithLp.toLp 2 ![((z.1 - w.1 : ℤ) : ℝ) + ((z.2 - w.2 : ℤ) : ℝ) / 2,
          Real.sqrt 3 / 2 * ((z.2 - w.2 : ℤ) : ℝ)] := by
      ext i; fin_cases i <;> simp [φ] <;> ring
    rw [dist_eq_norm, hsub, OMA.R_Erdos99_erdos_99_R3.hex_norm_sq]
  have hφ_sep : ∀ z w : ℤ × ℤ, z ≠ w → 1 ≤ dist (φ z) (φ w) := by
    intro z w hne
    have hneq : z.1 - w.1 ≠ 0 ∨ z.2 - w.2 ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; ext <;> omega
    have hsq : 1 ≤ dist (φ z) (φ w) ^ 2 := by
      rw [hdist_φ]; exact OMA.R_Erdos99_erdos_99_R3.hex_int_quad_pos hneq
    nlinarith [dist_nonneg (x := φ z) (y := φ w)]
  have hφ_inj : Function.Injective φ := by
    intro z w hzw; by_contra hne
    have h1 := hφ_sep z w hne
    rw [hzw, dist_self] at h1; linarith
  let P : Set ℝ² :=
    WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 =>
      Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), Real.sqrt 3 / 2] i))
  have hP_meas : MeasurableSet P := by
    have hm : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
        Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), Real.sqrt 3 / 2] i)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    exact (PiLp.continuous_ofLp 2 _).measurable hm
  have hP_vol : volume P = ENNReal.ofReal (Real.sqrt 3 / 2) := by
    have hm : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
        Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), Real.sqrt 3 / 2] i)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    dsimp only [P]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
    rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Ico, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, ENNReal.ofReal_one, one_mul]
  let M : ℤ := Int.ceil (2 * R + 4) + 1
  let S : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let E : ℤ × ℤ → Set ℝ² := fun z => P ∩ {x : ℝ² | ‖φ z + x‖ < R}
  have hE_meas : ∀ z : ℤ × ℤ, MeasurableSet (E z) := fun z =>
    hP_meas.inter (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).measurableSet
  have hcover : Metric.ball (0 : ℝ²) R ⊆ ⋃ z ∈ S, (fun x : ℝ² => φ z + x) '' E z := by
    intro y hy
    have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    let v : ℤ := ⌊2 / Real.sqrt 3 * y 1⌋
    let u : ℤ := ⌊y 0 - (v : ℝ) / 2⌋
    have hv_lo : (v : ℝ) ≤ 2 / Real.sqrt 3 * y 1 := Int.floor_le _
    have hv_hi : 2 / Real.sqrt 3 * y 1 < (v : ℝ) + 1 := Int.lt_floor_add_one _
    have hu_lo : (u : ℝ) ≤ y 0 - (v : ℝ) / 2 := Int.floor_le _
    have hu_hi : y 0 - (v : ℝ) / 2 < (u : ℝ) + 1 := Int.lt_floor_add_one _
    let x : ℝ² := y - φ (u, v)
    have hx0_lo : 0 ≤ x 0 := by change 0 ≤ y 0 - ((u : ℝ) + (v : ℝ) / 2); linarith
    have hx0_hi : x 0 < 1 := by change y 0 - ((u : ℝ) + (v : ℝ) / 2) < 1; linarith
    have hx1_lo : 0 ≤ x 1 := by
      change 0 ≤ y 1 - Real.sqrt 3 / 2 * (v : ℝ)
      have hm := mul_le_mul_of_nonneg_left hv_lo (half_pos hs3_pos).le
      have hc : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * y 1) = y 1 := by field_simp [hs3_pos.ne']
      linarith
    have hx1_hi : x 1 < Real.sqrt 3 / 2 := by
      change y 1 - Real.sqrt 3 / 2 * (v : ℝ) < Real.sqrt 3 / 2
      have hm := mul_lt_mul_of_pos_left hv_hi (half_pos hs3_pos)
      have hc : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * y 1) = y 1 := by field_simp [hs3_pos.ne']
      linarith
    have hxP : x ∈ P := by
      simp only [P, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
      intro i; fin_cases i
      · exact ⟨hx0_lo, hx0_hi⟩
      · exact ⟨hx1_lo, hx1_hi⟩
    have hx_norm : ‖x‖ ≤ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : x 0 ^ 2 ≤ 1 := by nlinarith
        have h1 : x 1 ^ 2 ≤ 3 / 4 := by
          have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [hs3_sq]
          nlinarith
        linarith
      nlinarith [norm_nonneg x]
    have hφ_norm : ‖φ (u, v)‖ ≤ R + 2 := by
      have heq : φ (u, v) = y - x := by dsimp only [x]; abel
      rw [heq]
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ R + 2 := by linarith
    have hc0 : |(φ (u, v)) 0| ≤ ‖φ (u, v)‖ := by simpa using PiLp.norm_apply_le (φ (u, v)) 0
    have hc1 : |(φ (u, v)) 1| ≤ ‖φ (u, v)‖ := by simpa using PiLp.norm_apply_le (φ (u, v)) 1
    have hv_abs : |(v : ℝ)| ≤ 2 * R + 4 := by
      have habs1 : |(φ (u, v)) 1| = Real.sqrt 3 / 2 * |(v : ℝ)| := by
        rw [hφ1, abs_mul, abs_of_pos (half_pos hs3_pos)]
      have h1 : Real.sqrt 3 / 2 * |(v : ℝ)| ≤ R + 2 := by linarith
      have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by nlinarith
      nlinarith
    have hu_abs : |(u : ℝ)| ≤ 2 * R + 4 := by
      have h0 : |(u : ℝ) + (v : ℝ) / 2| ≤ R + 2 := by
        have h0eq : (φ (u, v)) 0 = (u : ℝ) + (v : ℝ) / 2 := rfl
        rw [← h0eq]; exact hc0.trans hφ_norm
      have htri : |(u : ℝ)| ≤ |(u : ℝ) + (v : ℝ) / 2| + |(v : ℝ)| / 2 := by
        have := abs_add_le ((u : ℝ) + (v : ℝ) / 2) (-(v : ℝ) / 2)
        have heq : (u : ℝ) + (v : ℝ) / 2 + -(v : ℝ) / 2 = (u : ℝ) := by ring
        have habs : |-(v : ℝ) / 2| = |(v : ℝ)| / 2 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq, habs] at this; exact this
      linarith
    have hM_ge : 2 * R + 4 ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Int.le_ceil (2 * R + 4)]
    have huM := abs_le.mp (hu_abs.trans hM_ge)
    have hvM := abs_le.mp (hv_abs.trans hM_ge)
    have huvS : (u, v) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast huM.1, by exact_mod_cast huM.2⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast hvM.1, by exact_mod_cast hvM.2⟩⟩
    refine Set.mem_biUnion huvS ⟨x, ⟨hxP, ?_⟩, ?_⟩
    · change ‖φ (u, v) + x‖ < R
      have : φ (u, v) + x = y := by dsimp only [x]; abel
      rwa [this]
    · dsimp only [x]; abel
  have hvol_shift : ∀ z : ℤ × ℤ, volume ((fun x : ℝ² => φ z + x) '' E z) = volume (E z) := by
    intro z
    have himg : (fun x : ℝ² => φ z + x) '' E z = (fun y : ℝ² => -φ z + y) ⁻¹' E z := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨-φ z + y, hy, by abel⟩
    rw [himg]
    exact (measurePreserving_add_left volume (-φ z)).measure_preimage (hE_meas z).nullMeasurableSet
  have hexists_shift : ∃ x0 ∈ P, n ≤ (S.filter (fun z => ‖φ z + x0‖ < R)).card := by
    by_contra! hsmall
    have hvol_ball : volume (Metric.ball (0 : ℝ²) R) = ENNReal.ofReal (Real.pi * R ^ 2) :=
      OMA.R_Erdos99_erdos_99_R3.planar_ball_volume hR_pos.le
    have hE_int : ∀ z ∈ S, volume (E z) =
        ∫⁻ x in P, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro z _
      rw [setLIntegral_indicator (hE_meas z), Set.inter_eq_left.mpr Set.inter_subset_left,
        setLIntegral_one]
    have hsum_int : ∑ z ∈ S, volume (E z) =
        ∫⁻ x in P, ∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [Finset.sum_congr rfl hE_int]
      exact (lintegral_finsetSum' S (fun z _ => (measurable_const.indicator (hE_meas z)).aemeasurable)).symm
    have hpointwise : ∀ x ∈ P,
        (∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
      intro x hxP
      have hrew : (∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x) =
          ((S.filter (fun z => ‖φ z + x‖ < R)).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases hz : ‖φ z + x‖ < R
        · have hxE : x ∈ E z := ⟨hxP, hz⟩
          simp [hxE, hz]
        · have hxE : x ∉ E z := fun h => hz h.2
          simp [hxE, hz]
      rw [hrew]
      have hlt : (S.filter (fun z => ‖φ z + x‖ < R)).card ≤ n - 1 := by
        have := hsmall x hxP; omega
      exact_mod_cast hlt
    have hle_tot : ENNReal.ofReal ((n : ℝ) * (Real.sqrt 3 / 2)) ≤
        ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) := by
      calc ENNReal.ofReal ((n : ℝ) * (Real.sqrt 3 / 2))
          = ENNReal.ofReal (Real.pi * R ^ 2) := by rw [hpi_R2]
        _ = volume (Metric.ball (0 : ℝ²) R) := hvol_ball.symm
        _ ≤ volume (⋃ z ∈ S, (fun x : ℝ² => φ z + x) '' E z) := measure_mono hcover
        _ ≤ ∑ z ∈ S, volume ((fun x : ℝ² => φ z + x) '' E z) :=
            MeasureTheory.measure_biUnion_finset_le S _
        _ = ∑ z ∈ S, volume (E z) := by simp only [hvol_shift]
        _ = ∫⁻ x in P, ∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x := hsum_int
        _ ≤ ∫⁻ _x in P, ((n - 1 : ℕ) : ℝ≥0∞) := setLIntegral_mono' hP_meas hpointwise
        _ = ((n - 1 : ℕ) : ℝ≥0∞) * volume P := by rw [setLIntegral_const, mul_comm]
        _ = ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) := by
            rw [hP_vol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_tot
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hn1] at hreal
    nlinarith
  obtain ⟨x0, _, hx0_card⟩ := hexists_shift
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hx0_card
  let B : Finset ℝ² := T.image φ
  have hBcard : B.card = n := (Finset.card_image_of_injective T hφ_inj).trans hTcard
  have hBsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    obtain ⟨z1, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z2, _, rfl⟩ := Finset.mem_image.mp hq
    exact hφ_sep z1 z2 (fun h => hpq (congrArg φ h))
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hd_eq⟩ := OMA.R_Erdos99_erdos_99_R3.exists_dist_eq_diam B hBne
  have hBlt : diam (B : Set ℝ²) < D0 := by
    rw [← hd_eq]
    obtain ⟨z1, hz1T, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z2, hz2T, rfl⟩ := Finset.mem_image.mp hq
    have hz1R : ‖φ z1 + x0‖ < R := (Finset.mem_filter.mp (hTsub hz1T)).2
    have hz2R : ‖φ z2 + x0‖ < R := (Finset.mem_filter.mp (hTsub hz2T)).2
    have hdiff : φ z1 - φ z2 = (φ z1 + x0) - (φ z2 + x0) := by abel
    calc dist (φ z1) (φ z2)
        = ‖(φ z1 + x0) - (φ z2 + x0)‖ := by rw [dist_eq_norm, hdiff]
      _ ≤ ‖φ z1 + x0‖ + ‖φ z2 + x0‖ := norm_sub_le _ _
      _ < R + R := add_lt_add hz1R hz2R
      _ = D0 := by dsimp only [R]; ring
  exact ⟨B, hBcard, hBsep, hBlt⟩

/- ### Part 2: Exact Fejes Toth circular cap integral and local Voronoi bound -/

lemma canonical_cap_volume_le :
    volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1} ≤
      ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let V0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1}
  have hV0_meas : MeasurableSet V0 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isClosed_le continuous_const continuous_fst).measurableSet
  let f : ℝ × ℝ → ℝ≥0∞ := V0.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hV0_meas
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * f (polarCoord.symm p)
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf_meas.comp continuous_polarCoord_symm.measurable)
  have hvol_polar : volume V0 = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), g (r, θ) := by
    rw [← lintegral_indicator_one hV0_meas]
    change ∫⁻ q, f q = _
    rw [← lintegral_comp_polarCoord_symm f, polarCoord_target]
    simp_rw [smul_eq_mul]
    exact setLIntegral_prod_symm g hg_meas.aemeasurable
  let I : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0 : ℝ), g (r, θ)
  have hI_zero_outside : ∀ θ ∈ Ioo (-Real.pi) Real.pi, θ ∉ Ioo (-Real.pi / 6) (Real.pi / 6) → I θ = 0 := by
    intro θ hθ hnot
    dsimp only [I]
    have hzero : ∀ r ∈ Ioi (0 : ℝ), g (r, θ) = 0 := by
      intro r hr
      dsimp only [g, f]
      by_cases hmem : polarCoord.symm (r, θ) ∈ V0
      · exfalso
        obtain ⟨hr_sq, hcos_ge⟩ := hmem
        simp only [polarCoord_symm_apply] at hr_sq hcos_ge
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs] at hr_sq
        have hr_lt : r < 1 / Real.sqrt 3 := by
          have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
          rw [← h13] at hr_sq
          exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hr_sq
        have hcos_gt : Real.sqrt 3 / 2 < Real.cos θ := by
          have hr_pos : 0 < r := hr
          have h1 : 1 / 2 < (1 / Real.sqrt 3) * Real.cos θ := by
            have hcos_pos : 0 < Real.cos θ := by nlinarith
            nlinarith
          have hm := mul_lt_mul_of_pos_left h1 hs3_pos
          have hc : Real.sqrt 3 * ((1 / Real.sqrt 3) * Real.cos θ) = Real.cos θ := by
            field_simp [hs3_pos.ne']
          linarith
        have habs : |θ| < Real.pi / 6 := by
          by_contra hge; push Not at hge
          have hpi : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩
          have hc_le : Real.cos |θ| ≤ Real.cos (Real.pi / 6) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi hge
          rw [Real.cos_abs, Real.cos_pi_div_six] at hc_le
          linarith
        have hbounds := abs_lt.mp habs
        exact hnot ⟨by linarith [hbounds.1], hbounds.2⟩
      · rw [Set.indicator_of_notMem hmem, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  have h_restrict : ∫⁻ θ in Ioo (-Real.pi) Real.pi, I θ =
      ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), I θ := by
    have hsub_set : Ioo (-Real.pi / 6) (Real.pi / 6) ⊆ Ioo (-Real.pi) Real.pi := by
      intro θ hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext θ
    by_cases h1 : θ ∈ Ioo (-Real.pi / 6) (Real.pi / 6)
    · simp [h1, hsub_set h1]
    · by_cases h2 : θ ∈ Ioo (-Real.pi) Real.pi
      · simp [h1, h2, hI_zero_outside θ h2 h1]
      · simp [h1, h2]
  have hI_le : ∀ θ ∈ Ioo (-Real.pi / 6) (Real.pi / 6),
      I θ ≤ ENNReal.ofReal (1 / 6 - 1 / (8 * Real.cos θ ^ 2)) := by
    intro θ hθ
    have habs : |θ| < Real.pi / 6 := abs_lt.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hcos_gt : Real.sqrt 3 / 2 < Real.cos θ := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_six]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
    have hcos_pos : 0 < Real.cos θ := by linarith
    let a : ℝ := 1 / (2 * Real.cos θ)
    let b : ℝ := 1 / Real.sqrt 3
    have ha_pos : 0 < a := by positivity
    have hab_le : a ≤ b := by
      dsimp only [a, b]
      rw [one_div_le_one_div (by positivity) hs3_pos]
      linarith
    have hmono : ∀ r ∈ Ioi (0 : ℝ),
        g (r, θ) ≤ (Icc a b).indicator (fun r => ENNReal.ofReal r) r := by
      intro r hr
      dsimp only [g, f]
      by_cases hm : polarCoord.symm (r, θ) ∈ V0
      · have ⟨hr_sq, hcos_ge⟩ := hm
        simp only [polarCoord_symm_apply] at hr_sq hcos_ge
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs] at hr_sq
        have hrb : r ≤ b := by
          have h13 : b ^ 2 = 1 / 3 := by dsimp only [b]; rw [div_pow, one_pow, hs3_sq]
          rw [← h13] at hr_sq
          exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hr_sq).le
        have hra : a ≤ r := by
          dsimp only [a]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hrab : r ∈ Icc a b := ⟨hra, hrb⟩
        rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one, Set.indicator_of_mem hrab]
      · rw [Set.indicator_of_notMem hm, mul_zero]
        exact bot_le
    have hsub_ab : Icc a b ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le ha_pos hr.1
    calc I θ
        ≤ ∫⁻ r in Ioi (0 : ℝ), (Icc a b).indicator (fun r => ENNReal.ofReal r) r :=
          setLIntegral_mono' measurableSet_Ioi hmono
      _ = ∫⁻ r in Icc a b, ENNReal.ofReal r := by
          rw [setLIntegral_indicator measurableSet_Icc, Set.inter_eq_left.mpr hsub_ab]
      _ = ∫⁻ r in Ioc a b, ENNReal.ofReal r := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ = ENNReal.ofReal (∫ r in Ioc a b, r) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · exact (continuous_id.intervalIntegrable a b).1
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact (lt_trans ha_pos hr.1).le
      _ = ENNReal.ofReal (1 / 6 - 1 / (8 * Real.cos θ ^ 2)) := by
          rw [← intervalIntegral.integral_of_le hab_le, integral_id]
          congr 1
          have hb2 : b ^ 2 = 1 / 3 := by dsimp only [b]; rw [div_pow, one_pow, hs3_sq]
          have ha2 : a ^ 2 = 1 / (4 * Real.cos θ ^ 2) := by dsimp only [a]; ring
          rw [hb2, ha2]; ring
  let hfun : ℝ → ℝ := fun θ => 1 / 6 - 1 / (8 * Real.cos θ ^ 2)
  let F : ℝ → ℝ := fun θ => θ / 6 - Real.tan θ / 8
  have hcos_nz : ∀ θ ∈ uIcc (-Real.pi / 6) (Real.pi / 6), Real.cos θ ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have habs : |θ| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hc_ge : Real.cos (Real.pi / 6) ≤ Real.cos |θ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
    rw [Real.cos_abs, Real.cos_pi_div_six] at hc_ge
    linarith
  have hderiv : ∀ θ ∈ uIcc (-Real.pi / 6) (Real.pi / 6), HasDerivAt F (hfun θ) θ := by
    intro θ hθ
    have hd1 : HasDerivAt (fun x : ℝ => x / 6) (1 / 6) θ := by
      simpa using (hasDerivAt_id θ).div_const (6 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => Real.tan x / 8) ((1 / Real.cos θ ^ 2) / 8) θ :=
      (Real.hasDerivAt_tan (hcos_nz θ hθ)).div_const (8 : ℝ)
    have h_eq : hfun θ = 1 / 6 - (1 / Real.cos θ ^ 2) / 8 := by
      dsimp only [hfun]; ring
    rw [h_eq]
    exact hd1.sub hd2
  have hint : IntervalIntegrable hfun volume (-Real.pi / 6) (Real.pi / 6) := by
    refine ContinuousOn.intervalIntegrable ?_
    dsimp only [hfun]
    exact continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2))
      (fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hcos_nz x hx))))
  have hnonneg_h : ∀ θ ∈ Ioc (-Real.pi / 6) (Real.pi / 6), 0 ≤ hfun θ := by
    intro θ hθ
    have habs : |θ| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith [hθ.1.le], hθ.2⟩
    have hc_ge : Real.cos (Real.pi / 6) ≤ Real.cos |θ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
    rw [Real.cos_abs, Real.cos_pi_div_six] at hc_ge
    have hc2 : 3 / 4 ≤ Real.cos θ ^ 2 := by
      have hsq := sq_le_sq' (by linarith) hc_ge
      have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [hs3_sq]
      linarith
    dsimp only [hfun]
    have hdiv : 1 / (8 * Real.cos θ ^ 2) ≤ 1 / (8 * (3 / 4 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    field_simp [hs3_pos.ne']
  have htan_neg6 : Real.tan (-Real.pi / 6) = -(1 / Real.sqrt 3) := by
    rw [show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.tan_neg, htan6]
  calc volume V0
      = ∫⁻ θ in Ioo (-Real.pi) Real.pi, I θ := hvol_polar
    _ = ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), I θ := h_restrict
    _ ≤ ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), ENNReal.ofReal (hfun θ) :=
        setLIntegral_mono' measurableSet_Ioo hI_le
    _ = ∫⁻ θ in Ioc (-Real.pi / 6) (Real.pi / 6), ENNReal.ofReal (hfun θ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    _ = ENNReal.ofReal (∫ θ in Ioc (-Real.pi / 6) (Real.pi / 6), hfun θ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint.1]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact hnonneg_h θ hθ
    _ = ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        congr 1
        dsimp only [F]
        rw [htan6, htan_neg6]
        field_simp [hs3_pos.ne']
        nlinarith [hs3_sq]

lemma single_neighbor_cap_volume_le {p q : ℝ²} (hd : 1 ≤ dist p q) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let d : ℝ := dist p q
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let u : ℝ² := d⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    { rotInvLin with
      invFun := rotLin
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination z 0 * hu_sq
        · linear_combination z 1 * hu_sq
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination y 0 * hu_sq
        · linear_combination y 1 * hu_sq
      norm_map' := fun z => by
        change ‖rotInvLin z‖ = ‖z‖
        have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
        nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let V0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1}
  have hV0_meas : MeasurableSet V0 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isClosed_le continuous_const continuous_fst).measurableSet
  have hsub : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' V0 := by
    intro x ⟨hxb, hxd⟩
    change fromEuc x ∈ V0
    have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
    have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
      have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [fromEuc, Real.norm_eq_abs, sq_abs]
      have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [h1, hrot_norm]
      nlinarith [norm_nonneg (x - p)]
    have hw1_ge : (1 : ℝ) / 2 ≤ (fromEuc x).1 := by
      have hdsq : dist x q ^ 2 ≤ dist x p ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]) hxd
      have hsplit : x - q = (x - p) - (q - p) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hdsq
      have hqp_sq : ‖q - p‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hinner_ge : d ^ 2 ≤ 2 * ⟪x - p, q - p⟫_ℝ := by linarith
      have hqp_eq : q - p = d • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqp_eq, inner_smul_right] at hinner_ge
      have hdot_ge : d / 2 ≤ ⟪x - p, u⟫_ℝ := by nlinarith
      have hhalf : (1 : ℝ) / 2 ≤ ⟪x - p, u⟫_ℝ := by linarith
      have h_w1 : (fromEuc x).1 = ⟪x - p, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fromEuc, rotInv, rotInvLin, dotProduct, Fin.sum_univ_two, mul_comm]
      linarith
    exact ⟨hw_sq, hw1_ge⟩
  calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
      ≤ volume (fromEuc ⁻¹' V0) := measure_mono hsub
    _ = volume V0 := hmp.measure_preimage hV0_meas.nullMeasurableSet
    _ ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := canonical_cap_volume_le

lemma fejes_toth_cap_voronoi_bound (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A) :
    Real.pi / 3 - (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) *
        (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal := by
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcap_nonneg : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
      nlinarith
    linarith
  let B0 : Set ℝ² := Metric.ball p (1 / Real.sqrt 3)
  let Vp : Set ℝ² := B0 ∩ ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q}
  let Nlt : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  let cap : ℝ² → Set ℝ² := fun q => B0 ∩ {x : ℝ² | dist x q ≤ dist x p}
  have hcover : B0 ⊆ Vp ∪ ⋃ q ∈ Nlt, cap q := by
    intro x hxB
    by_cases hxV : x ∈ Vp
    · exact Or.inl hxV
    · right
      have hxp : dist x p < 1 / Real.sqrt 3 := Metric.mem_ball.mp hxB
      have hnot_all : ¬ ∀ q ∈ A.erase p, dist x p < dist x q := fun hall =>
        hxV ⟨hxB, Set.mem_iInter₂.mpr (fun q hq => hall q hq)⟩
      push Not at hnot_all
      obtain ⟨q, hq_er, hq_le⟩ := hnot_all
      have hpq_lt : dist p q < 2 / Real.sqrt 3 := by
        have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
        rw [dist_comm p x] at htri
        have htwo : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
        linarith
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hq_er, hpq_lt⟩) ⟨hxB, hq_le⟩
  have hVp_fin : volume Vp ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hB0_vol : volume B0 = ENNReal.ofReal (Real.pi / 3) := by
    rw [OMA.R_Erdos99_erdos_99_R3.planar_ball_volume (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
    congr 1
    have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
    rw [this]; ring
  have hcap_le : ∀ q ∈ Nlt, volume (cap q) ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    exact single_neighbor_cap_volume_le (hsep p hp q hqA hq_ne.symm)
  have hvol_le : ENNReal.ofReal (Real.pi / 3) ≤
      volume Vp + ENNReal.ofReal ((Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) := by
    calc ENNReal.ofReal (Real.pi / 3)
        = volume B0 := hB0_vol.symm
      _ ≤ volume (Vp ∪ ⋃ q ∈ Nlt, cap q) := measure_mono hcover
      _ ≤ volume Vp + volume (⋃ q ∈ Nlt, cap q) := measure_union_le _ _
      _ ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
          gcongr; exact MeasureTheory.measure_biUnion_finset_le Nlt cap
      _ ≤ volume Vp + ∑ _q ∈ Nlt, ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
          gcongr with q hq; exact hcap_le q hq
      _ = volume Vp + ENNReal.ofReal ((Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hrhs_fin : volume Vp + ENNReal.ofReal ((Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hVp_fin, ENNReal.ofReal_ne_top⟩
  have htr := ENNReal.toReal_mono hrhs_fin hvol_le
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hVp_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hcap_nonneg)] at htr
  linarith

/- ### Part 3: Unconditional Fejes Toth local hexagon lower bound (`vol(V(p)) >= sqrt(3) / 2`) -/

lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (interior_subset hy))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {d d' x : ℝ} (h : HasDerivAt f d x) (heq : d = d') :
    HasDerivAt f d' x :=
  heq ▸ h

lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => z - Real.sin z) (fun z => 1 - Real.cos z) (by simp)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (fun y _ => sub_nonneg.mpr (Real.cos_le_one y)) ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2))
      (fun z => z - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)))
        (by norm_num; ring))
      (fun y hy => h1 y hy) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.sin z - (z - z ^ 3 / 6))
      (fun z => Real.cos z - (1 - z ^ 2 / 2)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h2 y hy) ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
      (fun z => Real.sin z - (z - z ^ 3 / 6)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
          ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos y))
        (by norm_num; ring))
      (fun y hy => h3 y hy) ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z)
      (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 y).div_const (120 : ℝ))).sub (Real.hasDerivAt_sin y))
        (by norm_num; ring))
      (fun y hy => h4 y hy) ht
  have h6 : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
      (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
            ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub
            ((hasDerivAt_pow 6 y).div_const (720 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h5 y hy) hx
  linarith

lemma cos_895_gt : (5 : ℝ) / 8 < Real.cos (895 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 895 / 1000)
  norm_num at h ⊢
  linarith

lemma cos_917_gt : (608 : ℝ) / 1000 < Real.cos (917 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 917 / 1000)
  norm_num at h ⊢
  linarith

lemma biconcave_box_nonneg {c d A B a b : ℝ} (hd : 0 ≤ d)
    (ha1 : 1 ≤ a) (haA : a ≤ A) (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (hc11 : 0 ≤ c * 1 * 1 - d * (1 ^ 2 + 1 ^ 2 - 1))
    (hcA1 : 0 ≤ c * A * 1 - d * (A ^ 2 + 1 ^ 2 - 1))
    (hc1B : 0 ≤ c * 1 * B - d * (1 ^ 2 + B ^ 2 - 1))
    (hcAB : 0 ≤ c * A * B - d * (A ^ 2 + B ^ 2 - 1)) :
    0 ≤ c * a * b - d * (a ^ 2 + b ^ 2 - 1) := by
  let f : ℝ → ℝ → ℝ := fun x y => c * x * y - d * (x ^ 2 + y ^ 2 - 1)
  have hlin_y : ∀ x : ℝ, 0 ≤ f x 1 → 0 ≤ f x B → 0 ≤ f x b := by
    intro x hx1 hxB
    by_cases hB1 : B = 1
    · have hb_eq : b = 1 := by linarith
      rwa [hb_eq]
    · have hB_gt : 0 < B - 1 := by
        have : 1 ≤ B := hb1.trans hbB
        exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hB1).symm
      let s : ℝ := (b - 1) / (B - 1)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hb1) hB_gt.le
      have hs1 : 0 ≤ 1 - s := by
        dsimp only [s]; rw [sub_nonneg, div_le_one hB_gt]; linarith
      have hb_comb : (1 - s) * 1 + s * B = b := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_quad : (1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2 = (b - 1) * (B - b) := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_lin : (1 - s) * 1 + s * B - b = 0 := by linarith [hb_comb]
      have hdiff : f x b = (1 - s) * f x 1 + s * f x B + d * ((1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2) -
          c * x * ((1 - s) * 1 + s * B - b) - d * (x ^ 2 - 1) * ((1 - s) + s - 1) := by
        dsimp only [f]; ring
      rw [hdiff, h_quad, h_lin]
      have h1s : (1 - s) + s - 1 = 0 := by ring
      rw [h1s, mul_zero, mul_zero, sub_zero, sub_zero]
      have hnonneg_quad : 0 ≤ d * ((b - 1) * (B - b)) :=
        mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hbB))
      nlinarith [mul_nonneg hs1 hx1, mul_nonneg hs0 hxB]
  have hf1b : 0 ≤ f 1 b := hlin_y 1 hc11 hc1B
  have hfAb : 0 ≤ f A b := hlin_y A hcA1 hcAB
  by_cases hA1 : A = 1
  · have ha_eq : a = 1 := by linarith
    change 0 ≤ f a b; rwa [ha_eq]
  · have hA_gt : 0 < A - 1 := by
      have : 1 ≤ A := ha1.trans haA
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hA1).symm
    let t : ℝ := (a - 1) / (A - 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha1) hA_gt.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one hA_gt]; linarith
    have h_quad : (1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2 = (a - 1) * (A - a) := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have h_lin : (1 - t) * 1 + t * A - a = 0 := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have hdiff : f a b = (1 - t) * f 1 b + t * f A b + d * ((1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2) -
        c * b * ((1 - t) * 1 + t * A - a) - d * (b ^ 2 - 1) * ((1 - t) + t - 1) := by
      dsimp only [f]; ring
    change 0 ≤ f a b
    rw [hdiff, h_quad, h_lin]
    have h1t : (1 - t) + t - 1 = 0 := by ring
    rw [h1t, mul_zero, mul_zero, sub_zero, sub_zero]
    have hnonneg_quad : 0 ≤ d * ((a - 1) * (A - a)) :=
      mul_nonneg hd (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr haA))
    nlinarith [mul_nonneg ht1 hf1b, mul_nonneg ht0 hfAb]

lemma dir_inner_le_five_eighths {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 2 / Real.sqrt 3)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 5 / 8 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 5 * a * b - 4 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    have h10 : 16 / 3 < 10 / Real.sqrt 3 := by
      have hm : (16 : ℝ) / 3 * Real.sqrt 3 < 10 := by
        have : ((16 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 10 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rwa [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
    refine biconcave_box_nonneg (c := 5) (d := 4) (A := 2 / Real.sqrt 3) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) ?_ ?_ ?_
    · rw [hB2]
      have heq : 5 * (2 / Real.sqrt 3) * 1 - 4 * (4 / 3 + 1 ^ 2 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · rw [hB2]
      have heq : 5 * 1 * (2 / Real.sqrt 3) - 4 * (1 ^ 2 + 4 / 3 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · have hp2 : 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 20 / 3 := by
        calc 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 5 * (2 / Real.sqrt 3) ^ 2 := by ring
          _ = 20 / 3 := by rw [hB2]; norm_num
      rw [hp2, hB2]; norm_num
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h8 : 8 * ⟪q - p, r - p⟫_ℝ ≤ 5 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 5 / 8 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 5 / 8 := hdiv

lemma dir_inner_le_608_of_short {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 11 / 10)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 608 / 1000 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 608 * a * b - 500 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    refine biconcave_box_nonneg (c := 608) (d := 500) (A := 11 / 10) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) (by norm_num) ?_ ?_
    · rw [hB2]
      have hm : (2000 : ℝ) / 3 * Real.sqrt 3 < 1216 := by
        have : ((2000 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 1216 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rw [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
      have heq : 608 * 1 * (2 / Real.sqrt 3) - 500 * (1 ^ 2 + 4 / 3 - 1) =
          1216 / Real.sqrt 3 - 2000 / 3 := by ring
      linarith
    · rw [hB2]
      have hm : (2315 : ℝ) / 3 * Real.sqrt 3 < 6688 / 5 := by
        have : ((2315 : ℝ) / 3 * Real.sqrt 3) ^ 2 < (6688 / 5) ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rw [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
      have heq : 608 * (11 / 10) * (2 / Real.sqrt 3) - 500 * ((11 / 10) ^ 2 + 4 / 3 - 1) =
          6688 / 5 / Real.sqrt 3 - 2315 / 3 := by ring
      linarith
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h1000 : 1000 * ⟪q - p, r - p⟫_ℝ ≤ 608 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 608 / 1000 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 608 / 1000 := hdiv

lemma arg_gap_gt_of_inner_le {u v : ℝ²} {c α : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinner : ⟪u, v⟫_ℝ ≤ c)
    (_hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hcos : c < Real.cos α) :
    let θu := (⟨u 0, u 1⟩ : ℂ).arg
    let θv := (⟨v 0, v 1⟩ : ℂ).arg
    (θu < θv → α < θv - θu) ∧ (θu < θv → α < (θu + 2 * Real.pi) - θv) := by
  dsimp only
  set θu := (⟨u 0, u 1⟩ : ℂ).arg
  set θv := (⟨v 0, v 1⟩ : ℂ).arg
  have hcos_uv : ⟪u, v⟫_ℝ = Real.cos (θu - θv) :=
    OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff hu hv rfl rfl
  constructor
  · intro hlt
    by_contra! hle
    have hdiff_nonneg : 0 ≤ θv - θu := sub_nonneg.mpr hlt.le
    have hc_ge : Real.cos α ≤ Real.cos (θv - θu) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hdiff_nonneg hαpi hle
    have hsymm : Real.cos (θv - θu) = Real.cos (θu - θv) := by
      rw [← Real.cos_neg]; congr 1; ring
    linarith [hcos_uv]
  · intro hlt
    by_contra! hle
    have hbd_u : -Real.pi < θu ∧ θu ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hbd_v : -Real.pi < θv ∧ θv ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hwrap_nonneg : 0 ≤ (θu + 2 * Real.pi) - θv := by linarith
    have hc_ge : Real.cos α ≤ Real.cos ((θu + 2 * Real.pi) - θv) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hwrap_nonneg hαpi hle
    have hper : Real.cos ((θu + 2 * Real.pi) - θv) = Real.cos (θu - θv) := by
      rw [show (θu + 2 * Real.pi) - θv = (θu - θv) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    linarith [hcos_uv]

lemma near_degree_le_seven (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A) :
    ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 7 := by
  classical
  let N : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_contra! hgt
  have h8 : 8 ≤ N.card := by dsimp only [N] at hgt ⊢; omega
  let dir : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(dir q) 0, (dir q) 1⟩ : ℂ).arg
  have hdir_norm : ∀ q ∈ N, ‖dir q‖ = 1 := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hd1 : 1 ≤ dist p q := hsep p hp q hqA hq_ne.symm
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_pair : ∀ q ∈ N, ∀ r ∈ N, q ≠ r → ⟪dir q, dir r⟫_ℝ ≤ 5 / 8 := by
    intro q hq r hr hqr
    obtain ⟨hq_er, hq_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_five_eighths (hsep p hp q hqA hq_ne.symm) hq_hi.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q hqA r hrA hqr)
  have hang_inj : Set.InjOn ang N := by
    intro q hq r hr heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hdir_norm q hq) (hdir_norm r hr) rfl rfl
    change ⟪dir q, dir r⟫_ℝ = Real.cos (ang q - ang r) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair q hq r hr hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : 8 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 8 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 8 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 8, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 8), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap : ∀ (i j : Fin 8), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).1
    change (ang q < ang r → 895 / 1000 < ang r - ang q) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hwrap : (895 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 7 := by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 7)
    have hlt : x 0 < x 7 := hLlt 0 7 (by decide)
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).2
    change (ang q < ang r → 895 / 1000 < (ang q + 2 * Real.pi) - ang r) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have g3 := hx_gap 3 4 (by decide)
  have g4 := hx_gap 4 5 (by decide)
  have g5 := hx_gap 5 6 (by decide)
  have g6 := hx_gap 6 7 (by decide)
  linarith

lemma seven_near_neighbors_ge_11_div_10 (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A)
    (hcard7 : ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card = 7) :
    ∀ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
      (11 : ℝ) / 10 ≤ dist p q := by
  classical
  let N : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  intro q_star hq_star
  by_contra! hshort
  let dir : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(dir q) 0, (dir q) 1⟩ : ℂ).arg
  have hdir_norm : ∀ q ∈ N, ‖dir q‖ = 1 := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hd1 : 1 ≤ dist p q := hsep p hp q hqA hq_ne.symm
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_pair : ∀ q ∈ N, ∀ r ∈ N, q ≠ r → ⟪dir q, dir r⟫_ℝ ≤ 5 / 8 := by
    intro q hq r hr hqr
    obtain ⟨hq_er, hq_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_five_eighths (hsep p hp q hqA hq_ne.symm) hq_hi.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q hqA r hrA hqr)
  have hinner_short : ∀ r ∈ N, q_star ≠ r → ⟪dir q_star, dir r⟫_ℝ ≤ 608 / 1000 := by
    intro r hr hqr
    obtain ⟨hq_er, _⟩ := Finset.mem_filter.mp hq_star
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_608_of_short (hsep p hp q_star hqA hq_ne.symm) hshort.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q_star hqA r hrA hqr)
  have hang_inj : Set.InjOn ang N := by
    intro q hq r hr heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hdir_norm q hq) (hdir_norm r hr) rfl rfl
    change ⟪dir q, dir r⟫_ℝ = Real.cos (ang q - ang r) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair q hq r hr hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : θs.card = 7 := (Finset.card_image_of_injOn hang_inj).trans hcard7
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : L.length = 7 := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 7 → ℝ := fun i => L[i.val]'(by omega)
  have hLmem : ∀ i : Fin 7, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 7), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := by omega
    have hj : j.val < L.length := by omega
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hq_star_θ : ang q_star ∈ θs := Finset.mem_image_of_mem ang hq_star
  have hq_star_L : ang q_star ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hq_star_θ
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hq_star_L
  obtain ⟨k0, hk0_ang⟩ : ∃ k0 : Fin 7, ang q_star = x k0 := ⟨⟨idx, by omega⟩, hidx_eq.symm⟩
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap_base : ∀ (i j : Fin 7), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).1
    change (ang q < ang r → 895 / 1000 < ang r - ang q) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hwrap_base : (895 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 6)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).2
    change (ang q < ang r → 895 / 1000 < (ang q + 2 * Real.pi) - ang r) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hx_gap_short_left : ∀ (j : Fin 7), k0 < j → (917 : ℝ) / 1000 < x j - x k0 := by
    intro j hj
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt : x k0 < x j := hLlt k0 j hj
    have hqr : q_star ≠ r := fun h => by rw [← hk0_ang, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q_star hq_star) (hdir_norm r hr)
      (hinner_short r hr hqr) (by norm_num) (by linarith) cos_917_gt).1
    change (ang q_star < ang r → 917 / 1000 < ang r - ang q_star) at hg
    rw [hk0_ang, hxr] at hg
    exact hg hlt
  have hx_gap_short_right : ∀ (i : Fin 7), i < k0 → (917 : ℝ) / 1000 < x k0 - x i := by
    intro i hi
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    have hlt : x i < x k0 := hLlt i k0 hi
    have hqr : q_star ≠ q := fun h => by rw [← hxq, ← hk0_ang, h] at hlt; exact lt_irrefl _ hlt
    have hcomm_in : ⟪dir q, dir q_star⟫_ℝ ≤ 608 / 1000 := by
      rw [real_inner_comm]; exact hinner_short q hq hqr
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm q_star hq_star)
      hcomm_in (by norm_num) (by linarith) cos_917_gt).1
    change (ang q < ang q_star → 917 / 1000 < ang q_star - ang q) at hg
    rw [hxq, hk0_ang] at hg
    exact hg hlt
  have hwrap_short_0 : k0 = 0 → (917 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    intro hk0
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 6)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hx0 : ang q_star = x 0 := by rwa [hk0] at hk0_ang
    have hqr : q_star ≠ r := fun h => by rw [← hx0, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q_star hq_star) (hdir_norm r hr)
      (hinner_short r hr hqr) (by norm_num) (by linarith) cos_917_gt).2
    change (ang q_star < ang r → 917 / 1000 < (ang q_star + 2 * Real.pi) - ang r) at hg
    rw [hx0, hxr] at hg
    exact hg hlt
  have hwrap_short_6 : k0 = 6 → (917 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    intro hk6
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hx6 : ang q_star = x 6 := by rwa [hk6] at hk0_ang
    have hqr : q_star ≠ q := fun h => by rw [← hxq, ← hx6, h] at hlt; exact lt_irrefl _ hlt
    have hcomm_in : ⟪dir q, dir q_star⟫_ℝ ≤ 608 / 1000 := by
      rw [real_inner_comm]; exact hinner_short q hq hqr
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm q_star hq_star)
      hcomm_in (by norm_num) (by linarith) cos_917_gt).2
    change (ang q < ang q_star → 917 / 1000 < (ang q + 2 * Real.pi) - ang q_star) at hg
    rw [hxq, hx6] at hg
    exact hg hlt
  have g0 := hx_gap_base 0 1 (by decide)
  have g1 := hx_gap_base 1 2 (by decide)
  have g2 := hx_gap_base 2 3 (by decide)
  have g3 := hx_gap_base 3 4 (by decide)
  have g4 := hx_gap_base 4 5 (by decide)
  have g5 := hx_gap_base 5 6 (by decide)
  fin_cases k0
  · have s1 := hx_gap_short_left 1 (by decide)
    have s2 := hwrap_short_0 rfl
    linarith
  · have s1 := hx_gap_short_right 0 (by decide)
    have s2 := hx_gap_short_left 2 (by decide)
    linarith
  · have s1 := hx_gap_short_right 1 (by decide)
    have s2 := hx_gap_short_left 3 (by decide)
    linarith
  · have s1 := hx_gap_short_right 2 (by decide)
    have s2 := hx_gap_short_left 4 (by decide)
    linarith
  · have s1 := hx_gap_short_right 3 (by decide)
    have s2 := hx_gap_short_left 5 (by decide)
    linarith
  · have s1 := hx_gap_short_right 4 (by decide)
    have s2 := hx_gap_short_left 6 (by decide)
    linarith
  · have s1 := hx_gap_short_right 5 (by decide)
    have s2 := hwrap_short_6 rfl
    linarith

lemma far_neighbor_cap_volume_le {p q : ℝ²} (hd : (11 : ℝ) / 10 ≤ dist p q) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      ENNReal.ofReal (108 / 10000) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let d : ℝ := dist p q
  have hd_pos : 0 < d := by linarith
  let u : ℝ² := d⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    { rotInvLin with
      invFun := rotLin
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination z 0 * hu_sq
        · linear_combination z 1 * hu_sq
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination y 0 * hu_sq
        · linear_combination y 1 * hu_sq
      norm_map' := fun z => by
        change ‖rotInvLin z‖ = ‖z‖
        have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
        nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let rect : Set (ℝ × ℝ) := Set.Icc (11 / 20 : ℝ) (58 / 100) ×ˢ Set.Icc (-18 / 100 : ℝ) (18 / 100)
  have hrect_meas : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hsub : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' rect := by
    intro x ⟨hxb, hxd⟩
    change fromEuc x ∈ rect
    have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
    have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
      have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [fromEuc, Real.norm_eq_abs, sq_abs]
      have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [h1, hrot_norm]
      nlinarith [norm_nonneg (x - p)]
    have hw1_lo : (11 : ℝ) / 20 ≤ (fromEuc x).1 := by
      have hdsq : dist x q ^ 2 ≤ dist x p ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]) hxd
      have hsplit : x - q = (x - p) - (q - p) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hdsq
      have hqp_sq : ‖q - p‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hinner_ge : d ^ 2 ≤ 2 * ⟪x - p, q - p⟫_ℝ := by linarith
      have hqp_eq : q - p = d • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqp_eq, inner_smul_right] at hinner_ge
      have hdot_ge : d / 2 ≤ ⟪x - p, u⟫_ℝ := by nlinarith
      have h_w1 : (fromEuc x).1 = ⟪x - p, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fromEuc, rotInv, rotInvLin, dotProduct, Fin.sum_univ_two, mul_comm]
      linarith
    have hw1_hi : (fromEuc x).1 ≤ 58 / 100 := by
      have h1 : (fromEuc x).1 ^ 2 < (58 / 100 : ℝ) ^ 2 := by
        have : (1 / 3 : ℝ) < (58 / 100) ^ 2 := by norm_num
        nlinarith [sq_nonneg (fromEuc x).2]
      nlinarith
    have hw2_sq : (fromEuc x).2 ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := by
      have h11 : (11 / 20 : ℝ) ^ 2 ≤ (fromEuc x).1 ^ 2 := by nlinarith
      nlinarith
    have hw2_abs : |(fromEuc x).2| ≤ 18 / 100 := by
      have h := Real.sqrt_le_sqrt hw2_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h
    have hw2_bds := abs_le.mp hw2_abs
    exact ⟨⟨hw1_lo, hw1_hi⟩, ⟨by linarith [hw2_bds.1], hw2_bds.2⟩⟩
  have hvol_rect : volume rect = ENNReal.ofReal (108 / 10000) := by
    dsimp only [rect]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
      ≤ volume (fromEuc ⁻¹' rect) := measure_mono hsub
    _ = volume rect := hmp.measure_preimage hrect_meas.nullMeasurableSet
    _ = ENNReal.ofReal (108 / 10000) := hvol_rect

lemma fejes_toth_hexagon_voronoi_bound (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A) :
    Real.sqrt 3 / 2 ≤
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal := by
  classical
  let Nlt : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_cases hle6 : Nlt.card ≤ 6
  · have hft := fejes_toth_cap_voronoi_bound A hsep p hp
    have hcap_nonneg : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hs3_lt : Real.sqrt 3 < 174 / 100 := by
        have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hc6 : (Nlt.card : ℝ) ≤ 6 := by exact_mod_cast hle6
    have hmul : (Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        6 * (Real.pi / 18 - Real.sqrt 3 / 12) :=
      mul_le_mul_of_nonneg_right hc6 hcap_nonneg
    change Real.pi / 3 - (Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤ _ at hft
    linarith
  · have hle7 : Nlt.card ≤ 7 := near_degree_le_seven A hsep p hp
    have hcard7 : Nlt.card = 7 := by omega
    have hall_far : ∀ q ∈ Nlt, (11 : ℝ) / 10 ≤ dist p q :=
      seven_near_neighbors_ge_11_div_10 A hsep p hp hcard7
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let B0 : Set ℝ² := Metric.ball p (1 / Real.sqrt 3)
    let Vp : Set ℝ² := B0 ∩ ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q}
    let cap : ℝ² → Set ℝ² := fun q => B0 ∩ {x : ℝ² | dist x q ≤ dist x p}
    have hcover : B0 ⊆ Vp ∪ ⋃ q ∈ Nlt, cap q := by
      intro x hxB
      by_cases hxV : x ∈ Vp
      · exact Or.inl hxV
      · right
        have hxp : dist x p < 1 / Real.sqrt 3 := Metric.mem_ball.mp hxB
        have hnot_all : ¬ ∀ q ∈ A.erase p, dist x p < dist x q := fun hall =>
          hxV ⟨hxB, Set.mem_iInter₂.mpr (fun q hq => hall q hq)⟩
        push Not at hnot_all
        obtain ⟨q, hq_er, hq_le⟩ := hnot_all
        have hpq_lt : dist p q < 2 / Real.sqrt 3 := by
          have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
          rw [dist_comm p x] at htri
          have htwo : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
          linarith
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hq_er, hpq_lt⟩) ⟨hxB, hq_le⟩
    have hVp_fin : volume Vp ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hB0_vol : volume B0 = ENNReal.ofReal (Real.pi / 3) := by
      rw [OMA.R_Erdos99_erdos_99_R3.planar_ball_volume (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
      congr 1
      have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [this]; ring
    have hcap_le : ∀ q ∈ Nlt, volume (cap q) ≤ ENNReal.ofReal (108 / 10000) := fun q hq =>
      far_neighbor_cap_volume_le (hall_far q hq)
    have hvol_le : ENNReal.ofReal (Real.pi / 3) ≤
        volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) := by
      calc ENNReal.ofReal (Real.pi / 3)
          = volume B0 := hB0_vol.symm
        _ ≤ volume (Vp ∪ ⋃ q ∈ Nlt, cap q) := measure_mono hcover
        _ ≤ volume Vp + volume (⋃ q ∈ Nlt, cap q) := measure_union_le _ _
        _ ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
            gcongr; exact MeasureTheory.measure_biUnion_finset_le Nlt cap
        _ ≤ volume Vp + ∑ _q ∈ Nlt, ENNReal.ofReal (108 / 10000) := by
            gcongr with q hq; exact hcap_le q hq
        _ = volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) := by
            rw [Finset.sum_const, hcard7, nsmul_eq_mul]
            congr 1
            rw [Nat.cast_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    have hrhs_fin : volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hVp_fin, ENNReal.ofReal_ne_top⟩
    have htr := ENNReal.toReal_mono hrhs_fin hvol_le
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add hVp_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
      nlinarith
    change Real.sqrt 3 / 2 ≤ (volume Vp).toReal
    linarith

/- ### Part 4: Unconditional `2 / sqrt(3)` diameter window and `n - O(sqrt(n))` near-degree `>= 6` -/

lemma sub_thue_window_and_near_degree_six {n : ℕ} (A : Finset ℝ²) (hcard : A.card = n)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hvor_sum : ∑ p ∈ A, (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal ≤
      Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2)
    (hd_lt : diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))) :
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) ∧
      ((A.filter (fun p =>
          ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 5)).card : ℝ) *
        (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3 ∧
      (n : ℝ) - (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
          Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        ((A.filter (fun p =>
          6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ) := by
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let D0 : ℝ := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
  have hD0_sq : D0 ^ 2 = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
  let vor : ℝ² → ℝ := fun p =>
    (volume (Metric.ball p (1 / Real.sqrt 3) ∩
      ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal
  have hvor_ge_hex : ∀ p ∈ A, Real.sqrt 3 / 2 ≤ vor p :=
    fun p hp => fejes_toth_hexagon_voronoi_bound A hsep p hp
  have hsum_ge_hex : (n : ℝ) * (Real.sqrt 3 / 2) ≤ ∑ p ∈ A, vor p := by
    calc (n : ℝ) * (Real.sqrt 3 / 2)
        = ∑ _p ∈ A, (Real.sqrt 3 / 2) := by simp [← hcard]
      _ ≤ ∑ p ∈ A, vor p := Finset.sum_le_sum hvor_ge_hex
  have hd_thue_lb : D0 - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) := by
    have hineq : (n : ℝ) * (Real.sqrt 3 / 2) ≤
        Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 :=
      hsum_ge_hex.trans hvor_sum
    have hsq_ge : D0 ^ 2 ≤ (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 := by
      rw [hD0_sq]
      have hm := mul_le_mul_of_nonneg_left hineq (show (0 : ℝ) ≤ 4 / Real.pi by positivity)
      have h1 : 4 / Real.pi * ((n : ℝ) * (Real.sqrt 3 / 2)) =
          2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
        field_simp [hpi_pos.ne']; ring
      have h2 : 4 / Real.pi * (Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2) =
          (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 := by
        field_simp [hpi_pos.ne']
      linarith
    have hnonneg_rhs : 0 ≤ diam (A : Set ℝ²) + 2 / Real.sqrt 3 := by
      have := diam_nonneg (s := (A : Set ℝ²))
      have : (0 : ℝ) < 2 / Real.sqrt 3 := div_pos (by norm_num) hs3_pos
      linarith
    have hsqrt_le : D0 ≤ diam (A : Set ℝ²) + 2 / Real.sqrt 3 := by
      have h1 := Real.sqrt_le_sqrt hsq_ge
      rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq hnonneg_rhs] at h1
    linarith
  let δcap : ℝ := Real.pi / 18 - Real.sqrt 3 / 12
  have hδcap_pos : 0 < δcap := by
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
      nlinarith
    dsimp only [δcap]; linarith
  let lowSet : Finset ℝ² :=
    A.filter (fun p => ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 5)
  let highSet : Finset ℝ² :=
    A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
  have hvor_point : ∀ p ∈ A,
      Real.sqrt 3 / 2 + (if p ∈ lowSet then δcap else 0) ≤ vor p := by
    intro p hp
    by_cases hlow : p ∈ lowSet
    · simp only [hlow, ↓reduceIte]
      have hd5 : (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) ≤ 5 := by
        exact_mod_cast (Finset.mem_filter.mp hlow).2
      have hft := fejes_toth_cap_voronoi_bound A hsep p hp
      have hmul : (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) * δcap ≤
          5 * δcap := mul_le_mul_of_nonneg_right hd5 hδcap_pos.le
      have h5 : Real.pi / 3 - 5 * δcap = Real.sqrt 3 / 2 + δcap := by dsimp only [δcap]; ring
      change Real.pi / 3 -
          (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) * δcap ≤ vor p at hft
      linarith
    · simp only [hlow, ↓reduceIte, add_zero]
      exact hvor_ge_hex p hp
  have hceil_lt : Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 ≤
      Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2 := by
    have hd_le : diam (A : Set ℝ²) ≤ D0 := hd_lt.le
    gcongr
  have hexp : Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2 =
      (n : ℝ) * (Real.sqrt 3 / 2) + Real.pi / Real.sqrt 3 * D0 + Real.pi / 3 := by
    have h43 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    calc Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2
        = Real.pi / 4 * D0 ^ 2 + Real.pi / Real.sqrt 3 * D0 +
            Real.pi / 4 * (2 / Real.sqrt 3) ^ 2 := by ring
      _ = Real.pi / 4 * (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
            Real.pi / Real.sqrt 3 * D0 + Real.pi / 4 * (4 / 3) := by rw [hD0_sq, h43]
      _ = (n : ℝ) * (Real.sqrt 3 / 2) + Real.pi / Real.sqrt 3 * D0 + Real.pi / 3 := by
            field_simp [hpi_pos.ne']; ring
  have hdeficit_bound : (lowSet.card : ℝ) * δcap ≤
      Real.pi / Real.sqrt 3 * D0 + Real.pi / 3 := by
    have hsum_low : (n : ℝ) * (Real.sqrt 3 / 2) + (lowSet.card : ℝ) * δcap ≤ ∑ p ∈ A, vor p := by
      have h1 : ∑ p ∈ A, (Real.sqrt 3 / 2 + (if p ∈ lowSet then δcap else 0)) ≤ ∑ p ∈ A, vor p :=
        Finset.sum_le_sum hvor_point
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at h1
      have h2 : (∑ p ∈ A, if p ∈ lowSet then δcap else 0) = (lowSet.card : ℝ) * δcap := by
        rw [← Finset.sum_filter, show A.filter (fun p => p ∈ lowSet) = lowSet from by
          ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hp => (Finset.mem_filter.mp hp).1]
        simp [nsmul_eq_mul]
      linarith
    linarith [hvor_sum]
  have hpart_nat : highSet.card + lowSet.card = n := by
    have hdisj : Disjoint highSet lowSet := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : highSet ∪ lowSet = A := by
      ext p
      simp only [highSet, lowSet, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases h6 : 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card
        · exact Or.inl ⟨hp, h6⟩
        · exact Or.inr ⟨hp, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  have hpart_real : (highSet.card : ℝ) + (lowSet.card : ℝ) = (n : ℝ) := by
    exact_mod_cast hpart_nat
  have hlow_div : (lowSet.card : ℝ) ≤ (Real.pi / Real.sqrt 3 * D0 + Real.pi / 3) / δcap :=
    (le_div_iff₀ hδcap_pos).mpr hdeficit_bound
  have hhigh_lb : (n : ℝ) - (Real.pi / Real.sqrt 3 * D0 + Real.pi / 3) / δcap ≤
      (highSet.card : ℝ) := by
    linarith
  exact ⟨hd_thue_lb, hdeficit_bound, hhigh_lb⟩

/- ### Part 5: First-order Farkas peeling of unit-degree-0 rattlers -/

lemma farkas_peel_unit_isolated (A : Finset ℝ²)
    (hex1 : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
    (hfarkas : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (v0 : ℝ² → ℝ²)
    (hv0 : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v0 p - v0 q⟫_ℝ) :
    ∃ p ∈ A, ∃ q ∈ A,
      (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
      dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v0 p - v0 q⟫_ℝ := by
  classical
  by_contra! hneg
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := hex1
  have hAne : A.Nonempty := ⟨p0, hp0⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  let D : ℝ := diam (A : Set ℝ²)
  have hDpos : 0 < D := by
    have := dist_le_diam_of_mem A.finite_toSet.isBounded hp0 hq0
    linarith
  let c : ℝ² := ((A.card : ℝ)⁻¹) • ∑ x ∈ A, x
  have hneg_cent : ∀ a ∈ A, ∀ b ∈ A, dist a b = D → ⟪a - b, c - a⟫_ℝ < 0 := by
    intro a ha b hb hab
    have hterm : ∀ x ∈ A, 2 * ⟪a - b, x - a⟫_ℝ ≤ -(dist x a ^ 2) := by
      intro x hx
      have hxb : dist x b ≤ dist a b := by
        rw [hab]; exact dist_le_diam_of_mem A.finite_toSet.isBounded hx hb
      have hsq : dist x b ^ 2 ≤ dist a b ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := b), dist_nonneg (x := a) (y := b)]) hxb
      have hident : x - b = (x - a) + (a - b) := by abel
      rw [dist_eq_norm, dist_eq_norm, hident, norm_add_sq_real] at hsq
      rw [dist_eq_norm, real_inner_comm]
      linarith
    have hsum_le : ∑ x ∈ A, 2 * ⟪a - b, x - a⟫_ℝ ≤ ∑ x ∈ A, -(dist x a ^ 2) :=
      Finset.sum_le_sum hterm
    have hsum_neg : ∑ x ∈ A, -(dist x a ^ 2) < 0 := by
      have hb_lt : -(dist b a ^ 2) < 0 := by rw [dist_comm, hab]; nlinarith
      have hnonpos : ∀ x ∈ A, -(dist x a ^ 2) ≤ 0 := fun x _ => by nlinarith
      have hsplit := Finset.add_sum_erase A (fun x => -(dist x a ^ 2)) hb
      have hrest : ∑ x ∈ A.erase b, -(dist x a ^ 2) ≤ 0 :=
        Finset.sum_nonpos fun x hx => hnonpos x (Finset.mem_of_mem_erase hx)
      linarith
    have hca : c - a = ((A.card : ℝ)⁻¹) • ∑ x ∈ A, (x - a) := by
      dsimp only [c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
        smul_smul, inv_mul_cancel₀ hApos.ne', one_smul]
    rw [hca, inner_smul_right, inner_sum]
    have h2sum : 2 * ∑ x ∈ A, ⟪a - b, x - a⟫_ℝ < 0 := by rw [Finset.mul_sum]; linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hApos) (by linarith)
  let hasUnit : ℝ² → Prop := fun p => ∃ u ∈ A, dist p u = 1
  let badPairs := (A ×ˢ A).filter (fun z => dist z.1 z.2 = D ∧ ¬ (hasUnit z.1 ∧ hasUnit z.2))
  let M_norm : ℝ := 1 + ∑ x ∈ A, ‖v0 x‖
  have hM_pos : 0 < M_norm := by
    have : 0 ≤ ∑ x ∈ A, ‖v0 x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp only [M_norm]; linarith
  have hnorm_le_M : ∀ x ∈ A, ‖v0 x‖ ≤ M_norm := by
    intro x hx
    have hle : ‖v0 x‖ ≤ ∑ y ∈ A, ‖v0 y‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) hx
    dsimp only [M_norm]; linarith
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ badPairs,
        δ * D * M_norm < -(⟪z.1 - z.2, (if hasUnit z.1 then 0 else c - z.1) -
          (if hasUnit z.2 then 0 else c - z.2)⟫_ℝ) := by
    by_cases hbad_ne : badPairs.Nonempty
    · let margin : ℝ² × ℝ² → ℝ := fun z =>
        -(⟪z.1 - z.2, (if hasUnit z.1 then 0 else c - z.1) -
          (if hasUnit z.2 then 0 else c - z.2)⟫_ℝ)
      have hmargin_pos : ∀ z ∈ badPairs, 0 < margin z := by
        intro z hz
        obtain ⟨hz_prod, hzd, hnot_both⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz_prod
        dsimp only [margin]
        by_cases h1 : hasUnit z.1
        · have h2 : ¬ hasUnit z.2 := fun h2 => hnot_both ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte, zero_sub, inner_neg_right, neg_neg]
          have hcomm : ⟪z.1 - z.2, c - z.2⟫_ℝ = -⟪z.2 - z.1, c - z.2⟫_ℝ := by
            rw [← inner_neg_left]; congr 1; abel
          rw [hcomm]
          linarith [hneg_cent z.2 hz2 z.1 hz1 (by rw [dist_comm]; exact hzd)]
        · by_cases h2 : hasUnit z.2
          · simp only [h1, h2, ↓reduceIte, sub_zero]
            linarith [hneg_cent z.1 hz1 z.2 hz2 hzd]
          · have hsub : (c - z.1) - (c - z.2) = -(z.1 - z.2) := by abel
            simp only [h1, h2, ↓reduceIte, hsub, inner_neg_right, neg_neg,
              real_inner_self_eq_norm_sq, ← dist_eq_norm, hzd]
            exact sq_pos_of_pos hDpos
      obtain ⟨z_min, hz_min, hmin_le⟩ := Finset.exists_min_image badPairs margin hbad_ne
      have hm0 : 0 < margin z_min := hmargin_pos z_min hz_min
      let δ : ℝ := margin z_min / (2 * (D * M_norm))
      refine ⟨δ, div_pos hm0 (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hDpos hM_pos)), fun z hz => ?_⟩
      have hle : margin z_min ≤ margin z := hmin_le z hz
      have hprod : δ * D * M_norm = margin z_min / 2 := by
        dsimp only [δ]
        field_simp [hDpos.ne', hM_pos.ne']
      linarith
    · refine ⟨1, zero_lt_one, fun z hz => (hbad_ne ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_bad⟩ := hex_delta
  let v : ℝ² → ℝ² := fun x => if hasUnit x then δ • v0 x else c - x
  have hv_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
    intro p hp q hq hpq
    have hp1 : hasUnit p := ⟨q, hq, hpq⟩
    have hq1 : hasUnit q := ⟨p, hp, by rw [dist_comm]; exact hpq⟩
    simp only [v, hp1, hq1, ↓reduceIte, ← smul_sub, inner_smul_right]
    exact mul_nonneg hδ_pos.le (hv0 p hp q hq hpq)
  obtain ⟨p, hp, q, hq, hd_pq, hge⟩ := hfarkas v hv_unit
  by_cases hboth : hasUnit p ∧ hasUnit q
  · simp only [v, hboth.1, hboth.2, ↓reduceIte, ← smul_sub, inner_smul_right] at hge
    have hlt : ⟪p - q, v0 p - v0 q⟫_ℝ < 0 := hneg p hp q hq hboth.1 hboth.2 hd_pq
    nlinarith
  · have hmem_bad : (p, q) ∈ badPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hd_pq, hboth⟩
    have hbound := hδ_bad (p, q) hmem_bad
    let base : ℝ² := (if hasUnit p then 0 else c - p) - (if hasUnit q then 0 else c - q)
    let pert : ℝ² := (if hasUnit p then δ • v0 p else 0) - (if hasUnit q then δ • v0 q else 0)
    have hv_split : v p - v q = base + pert := by
      dsimp only [v, base, pert]
      by_cases hp1 : hasUnit p <;> by_cases hq1 : hasUnit q <;> simp [hp1, hq1] <;> abel
    have hpert_le : ⟪p - q, pert⟫_ℝ ≤ δ * D * M_norm := by
      have hcs : ⟪p - q, pert⟫_ℝ ≤ ‖p - q‖ * ‖pert‖ := real_inner_le_norm _ _
      rw [← dist_eq_norm, hd_pq] at hcs
      have hp_le : ‖if hasUnit p then δ • v0 p else (0 : ℝ²)‖ ≤ if hasUnit p then δ * M_norm else 0 := by
        by_cases hp1 : hasUnit p
        · simp only [hp1, ↓reduceIte, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hnorm_le_M p hp) hδ_pos.le
        · simp [hp1]
      have hq_le : ‖if hasUnit q then δ • v0 q else (0 : ℝ²)‖ ≤ if hasUnit q then δ * M_norm else 0 := by
        by_cases hq1 : hasUnit q
        · simp only [hq1, ↓reduceIte, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hnorm_le_M q hq) hδ_pos.le
        · simp [hq1]
      have hsum_le : (if hasUnit p then δ * M_norm else 0) + (if hasUnit q then δ * M_norm else 0) ≤
          δ * M_norm := by
        by_cases hp1 : hasUnit p <;> by_cases hq1 : hasUnit q
        · exact (hboth ⟨hp1, hq1⟩).elim
        · simp [hp1, hq1]
        · simp [hp1, hq1]
        · simp [hp1, hq1]; exact mul_nonneg hδ_pos.le hM_pos.le
      have hpert_norm : ‖pert‖ ≤ δ * M_norm := by
        calc ‖pert‖ ≤ ‖if hasUnit p then δ • v0 p else 0‖ + ‖if hasUnit q then δ • v0 q else 0‖ :=
              norm_sub_le _ _
          _ ≤ (if hasUnit p then δ * M_norm else 0) + (if hasUnit q then δ * M_norm else 0) :=
              add_le_add hp_le hq_le
          _ ≤ δ * M_norm := hsum_le
      calc ⟪p - q, pert⟫_ℝ ≤ D * ‖pert‖ := hcs
        _ ≤ D * (δ * M_norm) := mul_le_mul_of_nonneg_left hpert_norm hDpos.le
        _ = δ * D * M_norm := by ring
    rw [hv_split, inner_add_right] at hge
    change δ * D * M_norm < -⟪p - q, base⟫_ℝ at hbound
    linarith

/- ### Part 6: Reduction hypotheses H1, H2 and main theorem -/

/-- Quantitative linear radial-slack Fejes Toth Voronoi bound: in any 1-separated planar point
set, every truncated Voronoi cell of radius `1 / sqrt(3)` exceeds the regular hexagon area
`sqrt(3) / 2` by at least `(1 / 12) * sum_{q in N_{<}(p)} (dist p q - 1)`. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    ∀ p ∈ A, Real.sqrt 3 / 2 +
      (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
        (dist p q - 1) ≤
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal

/-- Sub-Thue quadrangulated jamming core: inside the constant-width Thue diameter window
`[sqrt(2*sqrt(3)/pi * n) - 2/sqrt(3), sqrt(2*sqrt(3)/pi * n))` of width `2 / sqrt(3)`, with at
least `n - O(sqrt(n))` vertices of near-degree `d_{<}(p) >= 6`, `O(sqrt(n))` total near-neighbor
stretch, and first-order Farkas rigidity restricted to the non-isolated core, no triangle-free
configuration in the quadrangulated band `3n <= |E_1^{ord}| <= 4n - 8` is optimal. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) →
    diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) →
    ((n : ℝ) - (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      ((A.filter (fun p =>
        6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ)) →
    (∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
      12 * (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3)) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card ≤ 2 * n →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    3 * n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4 * n - 8 →
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3.H3 := by
  intro h1 h2
  filter_upwards [(eventually_ge_atTop 2).and h2] with n ⟨hn2, hn_h2⟩
  intro A hcard hsep hex1 _hd_lb _hd_ub hvor_sum _hvor_iso hdeg5 hplanar hhp hfarkas
    _hnoniso htri hquad_lo hquad_hi
  classical
  let D0 : ℝ := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
  by_cases hge_thue : D0 ≤ diam (A : Set ℝ²)
  · obtain ⟨B, hBc, hBsep, hBd⟩ := blichfeldt_strict_hex_packing_exists n hn2
    exact ⟨B, hBc, hBsep, hBd.trans_le hge_thue⟩
  · push Not at hge_thue
    obtain ⟨hd_thue_lb, _hlow_def, hhigh_lb⟩ :=
      sub_thue_window_and_near_degree_six A hcard hsep hvor_sum hge_thue
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hD0_sq : D0 ^ 2 = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
    let vor : ℝ² → ℝ := fun p =>
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal
    have hstretch_bound :
        ∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
          12 * (Real.pi / Real.sqrt 3 * D0 + Real.pi / 3) := by
      have hpoint : ∀ p ∈ A,
          Real.sqrt 3 / 2 +
            (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
              (dist p q - 1) ≤ vor p :=
        fun p hp => h1 A hsep p hp
      have hsum_le : (n : ℝ) * (Real.sqrt 3 / 2) +
          (1 / 12 : ℝ) * ∑ p ∈ A,
            ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
          ∑ p ∈ A, vor p := by
        have h1_sum := Finset.sum_le_sum hpoint
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum] at h1_sum
        exact h1_sum
      have hceil_lt : Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 ≤
          Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2 := by
        have hd_le : diam (A : Set ℝ²) ≤ D0 := hge_thue.le
        gcongr
      have hexp : Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2 =
          (n : ℝ) * (Real.sqrt 3 / 2) + Real.pi / Real.sqrt 3 * D0 + Real.pi / 3 := by
        have h43 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
        calc Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2
            = Real.pi / 4 * D0 ^ 2 + Real.pi / Real.sqrt 3 * D0 +
                Real.pi / 4 * (2 / Real.sqrt 3) ^ 2 := by ring
          _ = Real.pi / 4 * (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
                Real.pi / Real.sqrt 3 * D0 + Real.pi / 4 * (4 / 3) := by rw [hD0_sq, h43]
          _ = (n : ℝ) * (Real.sqrt 3 / 2) + Real.pi / Real.sqrt 3 * D0 + Real.pi / 3 := by
                field_simp [hpi_pos.ne']; ring
      linarith [hvor_sum]
    have hfarkas_core : ∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
        ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
          dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ :=
      farkas_peel_unit_isolated A hex1 hfarkas
    exact hn_h2 A hcard hsep hex1 hd_thue_lb hge_thue hhigh_lb hstretch_bound hdeg5 hplanar hhp
      hfarkas_core htri hquad_lo hquad_hi

end OMA.R_Erdos99_erdos_99_R3_H3_R1
