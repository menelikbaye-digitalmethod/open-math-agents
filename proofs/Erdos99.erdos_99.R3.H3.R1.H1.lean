import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H1)
-- Credit: @Stratkoss

/-!
# Quantitative Linear Radial-Slack Fejes Toth Voronoi Bound (`Erdos99.erdos_99.R3.H3.R1.H1`)

Credit: `@Stratkoss`

Proves `OMA.R_Erdos99_erdos_99_R3_H3_R1.H1`: in any `1`-separated finite point set `A` in `ℝ²`,
every vertex `p ∈ A` has truncated Voronoi cell
`V(p) = ball(p, 1 / sqrt(3)) ∩ ⋂_{q ∈ A \ {p}} {x | dist x p < dist x q}`
satisfying
`sqrt(3) / 2 + (1 / 12) * sum_{q ∈ N_{<}(p)} (dist p q - 1) <= vol(V(p))`,
where `N_{<}(p) = {q ∈ A \ {p} | dist p q < 2 / sqrt(3)}`.

Proof strategy:
1. For any single near-neighbor `q` with `1 <= d := dist p q < 2 / sqrt(3)`:
   - If `d <= 11 / 10`, rotating `q - p` to the positive x-axis shows that the cap `V(d)` and the
     disjoint strip rectangle `[1 / 2, d / 2) x [-17 / 100, 17 / 100]` of area `(17 / 100) * (d - 1)`
     both lie inside the canonical unit cap `V(1)` of volume `<= pi / 18 - sqrt(3) / 12`, giving
     `vol(cap(p, q)) <= pi / 18 - sqrt(3) / 12 - (1 / 12) * (d - 1)`.
   - If `11 / 10 < d < 2 / sqrt(3)`, `far_neighbor_cap_volume_le` gives `vol(cap(p, q)) <= 108 / 10000`,
     which is strictly below `pi / 18 - sqrt(3) / 12 - (1 / 12) * (d - 1)`.
2. When `|N_{<}(p)| <= 6`, summing the per-cap linear bound over `N_{<}(p)` and using subadditivity
   on `ball(p, 1 / sqrt(3))` directly yields the claim.
3. By `near_degree_le_seven`, the only remaining case is `|N_{<}(p)| = 7`. By
   `seven_near_neighbors_ge_11_div_10` and `far_neighbor_cap_volume_le`,
   `vol(V(p)) >= pi / 3 - 7 * (108 / 10000) > 0.971 > 0.962 > sqrt(3) / 2 + (7 / 12) * (2 / sqrt(3) - 1)`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace Erdos99LinearSlack

lemma cap_linear_rhs_gt_108 {d : ℝ} (hd2 : d < 2 / Real.sqrt 3) :
    (108 : ℝ) / 10000 < Real.pi / 18 - Real.sqrt 3 / 12 - (1 / 12 : ℝ) * (d - 1) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
    have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
    nlinarith
  have hs3_lt : Real.sqrt 3 < 174 / 100 := by
    have : (3 : ℝ) < (174 / 100) ^ 2 := by norm_num
    nlinarith
  have hd_ub : d < 200 / 173 := by
    have hinv : 2 / Real.sqrt 3 < 2 / ((173 : ℝ) / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_gt
    linarith
  linarith

lemma single_neighbor_cap_linear_bound {p q : ℝ²}
    (hd1 : 1 ≤ dist p q) (hd2 : dist p q < 2 / Real.sqrt 3) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12 - (1 / 12 : ℝ) * (dist p q - 1)) := by
  let d : ℝ := dist p q
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  by_cases h11 : d ≤ 11 / 10
  · have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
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
    let Vd : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ d / 2 ≤ w.1}
    let Rd : Set (ℝ × ℝ) := Set.Ico ((1 : ℝ) / 2) (d / 2) ×ˢ Set.Icc (-(17 : ℝ) / 100) (17 / 100)
    have hVd_meas : MeasurableSet Vd :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
        (isClosed_le continuous_const continuous_fst).measurableSet
    have hRd_meas : MeasurableSet Rd := measurableSet_Ico.prod measurableSet_Icc
    have hsub_d : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' Vd := by
      intro x ⟨hxb, hxd⟩
      change fromEuc x ∈ Vd
      have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
      have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
      have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
        have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
          simp [fromEuc, Real.norm_eq_abs, sq_abs]
        have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
        rw [h1, hrot_norm]
        nlinarith [norm_nonneg (x - p)]
      have hw1_ge : d / 2 ≤ (fromEuc x).1 := by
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
      exact ⟨hw_sq, hw1_ge⟩
    have hdisj : Disjoint Vd Rd := by
      rw [Set.disjoint_left]
      intro w hwV hwR
      have hge : d / 2 ≤ w.1 := hwV.2
      have hlt : w.1 < d / 2 := hwR.1.2
      linarith
    have hunion_sub : Vd ∪ Rd ⊆ V0 := by
      intro w hw
      rcases hw with hwV | hwR
      · exact ⟨hwV.1, by linarith [hwV.2]⟩
      · have hw1_lo : (1 : ℝ) / 2 ≤ w.1 := hwR.1.1
        have hw1_hi : w.1 < d / 2 := hwR.1.2
        have hw2_lo : -(17 : ℝ) / 100 ≤ w.2 := hwR.2.1
        have hw2_hi : w.2 ≤ 17 / 100 := hwR.2.2
        have hw1_sq : w.1 ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by nlinarith
        have hw2_sq : w.2 ^ 2 ≤ (17 / 100 : ℝ) ^ 2 := by nlinarith
        exact ⟨by linarith [hw1_sq, hw2_sq], hw1_lo⟩
    have hvol_Rd : volume Rd = ENNReal.ofReal (17 / 100 * (d - 1)) := by
      dsimp only [Rd]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    have hsum_le : volume Vd + ENNReal.ofReal (17 / 100 * (d - 1)) ≤
        ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
      calc volume Vd + ENNReal.ofReal (17 / 100 * (d - 1))
          = volume Vd + volume Rd := by rw [hvol_Rd]
        _ = volume (Vd ∪ Rd) := (measure_union hdisj hRd_meas).symm
        _ ≤ volume V0 := measure_mono hunion_sub
        _ ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) :=
            OMA.R_Erdos99_erdos_99_R3_H3_R1.canonical_cap_volume_le
    have hVd_fin : volume Vd ≠ ⊤ := by
      have hle : volume Vd ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) :=
        le_trans le_self_add hsum_le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
    have hcap_nonneg : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
      have hgt := cap_linear_rhs_gt_108 hd2
      linarith
    rw [ENNReal.toReal_add hVd_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hcap_nonneg] at htr
    have hVd_real : (volume Vd).toReal ≤
        Real.pi / 18 - Real.sqrt 3 / 12 - (1 / 12 : ℝ) * (d - 1) := by
      linarith
    calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
        ≤ volume (fromEuc ⁻¹' Vd) := measure_mono hsub_d
      _ = volume Vd := hmp.measure_preimage hVd_meas.nullMeasurableSet
      _ = ENNReal.ofReal (volume Vd).toReal := (ENNReal.ofReal_toReal hVd_fin).symm
      _ ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12 - (1 / 12 : ℝ) * (d - 1)) :=
          ENNReal.ofReal_le_ofReal hVd_real
  · push Not at h11
    have hfar := OMA.R_Erdos99_erdos_99_R3_H3_R1.far_neighbor_cap_volume_le h11.le
    have hlt := cap_linear_rhs_gt_108 hd2
    exact hfar.trans (ENNReal.ofReal_le_ofReal hlt.le)

end Erdos99LinearSlack

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1.H1 := by
  classical
  intro A hsep p hp
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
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
  by_cases hle6 : Nlt.card ≤ 6
  · let δcap : ℝ := Real.pi / 18 - Real.sqrt 3 / 12
    let term : ℝ² → ℝ := fun q => δcap - (1 / 12 : ℝ) * (dist p q - 1)
    have hterm_nonneg : ∀ q ∈ Nlt, 0 ≤ term q := by
      intro q hq
      have hq_lt : dist p q < 2 / Real.sqrt 3 := (Finset.mem_filter.mp hq).2
      have hgt := Erdos99LinearSlack.cap_linear_rhs_gt_108 hq_lt
      dsimp only [term, δcap]; linarith
    have hcap_le : ∀ q ∈ Nlt, volume (cap q) ≤ ENNReal.ofReal (term q) := by
      intro q hq
      obtain ⟨hq_er, hq_lt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
      exact Erdos99LinearSlack.single_neighbor_cap_linear_bound (hsep p hp q hqA hq_ne.symm) hq_lt
    have hvol_le : ENNReal.ofReal (Real.pi / 3) ≤
        volume Vp + ENNReal.ofReal (∑ q ∈ Nlt, term q) := by
      calc ENNReal.ofReal (Real.pi / 3)
          = volume B0 := hB0_vol.symm
        _ ≤ volume (Vp ∪ ⋃ q ∈ Nlt, cap q) := measure_mono hcover
        _ ≤ volume Vp + volume (⋃ q ∈ Nlt, cap q) := measure_union_le _ _
        _ ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
            gcongr; exact MeasureTheory.measure_biUnion_finset_le Nlt cap
        _ ≤ volume Vp + ∑ q ∈ Nlt, ENNReal.ofReal (term q) := by
            gcongr with q hq; exact hcap_le q hq
        _ = volume Vp + ENNReal.ofReal (∑ q ∈ Nlt, term q) := by
            congr 1; exact (ENNReal.ofReal_sum_of_nonneg hterm_nonneg).symm
    have hrhs_fin : volume Vp + ENNReal.ofReal (∑ q ∈ Nlt, term q) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hVp_fin, ENNReal.ofReal_ne_top⟩
    have htr := ENNReal.toReal_mono hrhs_fin hvol_le
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add hVp_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg hterm_nonneg)] at htr
    have hsum_term : ∑ q ∈ Nlt, term q =
        (Nlt.card : ℝ) * δcap - (1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1) := by
      dsimp only [term]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hδcap_nonneg : 0 ≤ δcap := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hs3_lt : Real.sqrt 3 < 174 / 100 := by
        have : (3 : ℝ) < (174 / 100) ^ 2 := by norm_num
        nlinarith
      dsimp only [δcap]; linarith
    have hc6 : (Nlt.card : ℝ) ≤ 6 := by exact_mod_cast hle6
    have hmul : (Nlt.card : ℝ) * δcap ≤ 6 * δcap := mul_le_mul_of_nonneg_right hc6 hδcap_nonneg
    have h6 : Real.pi / 3 - 6 * δcap = Real.sqrt 3 / 2 := by dsimp only [δcap]; ring
    change Real.sqrt 3 / 2 + (1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1) ≤ (volume Vp).toReal
    linarith [hsum_term]
  · have hle7 : Nlt.card ≤ 7 := OMA.R_Erdos99_erdos_99_R3_H3_R1.near_degree_le_seven A hsep p hp
    have hcard7 : Nlt.card = 7 := by omega
    have hall_far : ∀ q ∈ Nlt, (11 : ℝ) / 10 ≤ dist p q :=
      OMA.R_Erdos99_erdos_99_R3_H3_R1.seven_near_neighbors_ge_11_div_10 A hsep p hp hcard7
    have hcap_le : ∀ q ∈ Nlt, volume (cap q) ≤ ENNReal.ofReal (108 / 10000) := fun q hq =>
      OMA.R_Erdos99_erdos_99_R3_H3_R1.far_neighbor_cap_volume_le (hall_far q hq)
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
    have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
      have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
      nlinarith
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (3 : ℝ) < (174 / 100) ^ 2 := by norm_num
      nlinarith
    have hsum_ub : ∑ q ∈ Nlt, (dist p q - 1) ≤ 7 * (27 / 173 : ℝ) := by
      have hpt : ∀ q ∈ Nlt, dist p q - 1 ≤ (27 : ℝ) / 173 := by
        intro q hq
        have hq_lt : dist p q < 2 / Real.sqrt 3 := (Finset.mem_filter.mp hq).2
        have hinv : 2 / Real.sqrt 3 < 2 / ((173 : ℝ) / 100) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_gt
        linarith
      calc ∑ q ∈ Nlt, (dist p q - 1)
          ≤ ∑ _q ∈ Nlt, ((27 : ℝ) / 173) := Finset.sum_le_sum hpt
        _ = 7 * (27 / 173 : ℝ) := by rw [Finset.sum_const, hcard7, nsmul_eq_mul]; norm_num
    change Real.sqrt 3 / 2 + (1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1) ≤ (volume Vp).toReal
    linarith
