import OMAReductions.R_Erdos99_erdos_99_R3

-- Reduction Erdos99.erdos_99.R3.H2.R1 of step Erdos99.erdos_99.R3.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H2.R1` of Sparse/Rattler Step `Erdos99.erdos_99.R3.H2`

Credit: `@Stratkoss`

Unconditionally proves inside `main` (zero `sorry`, standard axioms only):

1. **Strict Zero-Constant Blichfeldt Circular Triangular-Lattice Bound**
   (`blichfeldt_strict_hex_packing_exists`): via translational averaging over the fundamental
   parallelogram `[0, 1) x [0, sqrt(3)/2)` of the unit triangular lattice, for every `n >= 2` there
   exists an `n`-point `1`-separated set `B` in `ℝ²` with strict inequality
   `diam(B) < sqrt(2 * sqrt(3) / pi * n)`, completely eliminating the `+ 3` additive slack of `R3`.
2. **Exact Fejes Toth Truncated Voronoi Cap Inequality** (`fejes_toth_cap_voronoi_bound`):
   via orthogonal isometry invariance and polar integration (`d/dtheta (theta/6 - tan(theta)/8)`),
   each near-neighbor `q` in `[1, 2 / sqrt(3))` clips at most `pi / 18 - sqrt(3) / 12` from
   `ball(p, 1 / sqrt(3))`, yielding `vol(V(p)) >= pi / 3 - d_{<}(p) * (pi / 18 - sqrt(3) / 12)`
   for every vertex `p` (in particular `>= 2*pi/9 + sqrt(3)/6` when `d_{<}(p) <= 2`).
3. **First-Order Farkas Peeling of Unit-Isolated Rattlers** (`farkas_peel_unit_isolated`):
   perturbing unit-degree-`0` vertices toward the configuration centroid while scaling arbitrary
   velocities on the non-isolated core `A_{>= 1}` proves that first-order Farkas rigidity holds
   restricted entirely to `A_{>= 1}`.

Splits the remaining sparse jamming step into two hypotheses:
- `H1`: Fejes Toth local truncated Voronoi hexagon lower bound (`vol(V(p)) >= sqrt(3) / 2` for
  every vertex of any `1`-separated set, even when `d_{<}(p) >= 6`).
- `H2`: Sub-Thue sparse/slack-hexagonal jamming core inside the constant-width diameter window
  `[sqrt(2*sqrt(3)/pi * n) - 2/sqrt(3), sqrt(2*sqrt(3)/pi * n))` with pointwise `O(sqrt(n))`
  bound on vertices of near-degree `<= 5` and Farkas rigidity restricted to `A_{>= 1}`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H2_R1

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

/- ### Part 3: First-order Farkas peeling of unit-degree-0 rattlers -/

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

/- ### Part 4: Reduction hypotheses H1, H2 and main theorem -/

/-- Fejes Toth local truncated Voronoi lower bound: in any 1-separated planar point set,
every truncated Voronoi cell of radius `1 / sqrt(3)` has volume at least `sqrt(3) / 2`
(the area of a regular hexagon of inradius `1 / 2`). -/
def H1 : Prop :=
  ∀ A : Finset ℝ², (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    ∀ p ∈ A, Real.sqrt 3 / 2 ≤
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal

/-- Sub-Thue sparse/slack-hexagonal jamming core: inside the constant-width Thue diameter
window `[sqrt(2*sqrt(3)/pi * n) - 2/sqrt(3), sqrt(2*sqrt(3)/pi * n))`, with `O(sqrt(n))`
vertices of near-degree `<= 5` and first-order Farkas rigidity restricted to the non-isolated
unit-contact core, no triangle-free configuration with `< 3n` ordered unit contacts is optimal. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) →
    diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) →
    (((A.filter (fun p =>
        ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 5)).card : ℝ) *
      (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card ≤ 2 * n →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card < 3 * n →
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3.H2 := by
  intro h1 h2
  filter_upwards [(eventually_ge_atTop 2).and h2] with n ⟨hn2, hn_h2⟩
  intro A hcard hsep hex1 _hd_lb _hd_ub hvor_sum _hvor_iso hdeg5 hplanar hhp hfarkas
    _hnoniso htri hsparse
  classical
  let D0 : ℝ := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
  by_cases hge_thue : D0 ≤ diam (A : Set ℝ²)
  · obtain ⟨B, hBc, hBsep, hBd⟩ := blichfeldt_strict_hex_packing_exists n hn2
    exact ⟨B, hBc, hBsep, hBd.trans_le hge_thue⟩
  · push Not at hge_thue
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hD0_sq : D0 ^ 2 = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
    let vor : ℝ² → ℝ := fun p =>
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal
    have hvor_ge_hex : ∀ p ∈ A, Real.sqrt 3 / 2 ≤ vor p := h1 A hsep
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
        have h1 : 4 / Real.pi * ((n : ℝ) * (Real.sqrt 3 / 2)) = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
          field_simp [hpi_pos.ne']; ring
        have h2 : 4 / Real.pi * (Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2) =
            (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 := by
          field_simp [hpi_pos.ne']
        linarith
      have hnonneg_rhs : 0 ≤ diam (A : Set ℝ²) + 2 / Real.sqrt 3 := by
        have := diam_nonneg (s := (A : Set ℝ²)); positivity
      have hsqrt_le : D0 ≤ diam (A : Set ℝ²) + 2 / Real.sqrt 3 := by
        have h1 := Real.sqrt_le_sqrt hsq_ge
        rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq hnonneg_rhs] at h1
      linarith
    let δcap : ℝ := Real.pi / 18 - Real.sqrt 3 / 12
    have hδcap_nonneg : 0 ≤ δcap := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hs3_lt : Real.sqrt 3 < 174 / 100 := by
        have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
        nlinarith
      dsimp only [δcap]; linarith
    let lowSet : Finset ℝ² :=
      A.filter (fun p => ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 5)
    have hvor_point : ∀ p ∈ A,
        Real.sqrt 3 / 2 + (if p ∈ lowSet then δcap else 0) ≤ vor p := by
      intro p hp
      by_cases hlow : p ∈ lowSet
      · simp only [hlow, ↓reduceIte]
        have hd5 : (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) ≤ 5 := by
          exact_mod_cast (Finset.mem_filter.mp hlow).2
        have hft := fejes_toth_cap_voronoi_bound A hsep p hp
        have hmul : (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) * δcap ≤
            5 * δcap := mul_le_mul_of_nonneg_right hd5 hδcap_nonneg
        have h5 : Real.pi / 3 - 5 * δcap = Real.sqrt 3 / 2 + δcap := by dsimp only [δcap]; ring
        change Real.pi / 3 -
            (((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card : ℝ) * δcap ≤ vor p at hft
        linarith
      · simp only [hlow, ↓reduceIte, add_zero]
        exact hvor_ge_hex p hp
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
      have hceil_lt : Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 ≤
          Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2 := by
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
    exact hn_h2 A hcard hsep hex1 hd_thue_lb hge_thue hdeficit_bound hdeg5 hplanar hhp
      hfarkas_core htri hsparse

end OMA.R_Erdos99_erdos_99_R3_H2_R1
