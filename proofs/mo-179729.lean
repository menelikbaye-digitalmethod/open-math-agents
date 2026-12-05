import OMAStatements.S_mo_179729

namespace OMA.P_mo_179729

open MeasureTheory Filter Topology Set Metric OMA.S_mo_179729
open scoped ENNReal

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma exists_two_pow_gt (x : ℝ) : ∃ k : ℕ, x < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  refine ⟨k, lt_trans hk ?_⟩
  have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  linarith

private lemma exists_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_two_pow_gt x
  exact ⟨k, hk.le⟩

private lemma volume_closedBall_eq (n : ℕ) (x : E n) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ n) * volume (ball (0 : E n) 1) := by
  simpa [finrank_euclideanSpace_fin] using
    Measure.addHaar_closedBall (volume : Measure (E n)) x hr

private lemma volume_singleton_zero (n : ℕ) (hn : 1 ≤ n) :
    volume ({(0 : E n)} : Set (E n)) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (E n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro h
    have h0 := congrArg (fun v : E n => v ⟨0, by omega⟩) h
    simp at h0
  exact measure_singleton 0

private lemma inner_dyadic_bound (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R : ℝ, 0 < R →
      ∫⁻ h in closedBall (0 : E n) R,
        ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
          C * ENNReal.ofReal (R ^ (2 - β)) := by
  let q : ℝ := (2 : ℝ) ^ (-(2 - β))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_enn : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq_lt
  have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal q) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_enn)
  let C : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + β)) * volume (ball (0 : E n) 1) *
      (∑' k : ℕ, (ENNReal.ofReal q) ^ k)
  have hC_lt : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) hsum_lt
  refine ⟨C, hC_lt, fun R hR => ?_⟩
  let A : ℕ → Set (E n) := fun k =>
    {h | R / (2 : ℝ) ^ (k + 1) < ‖h‖ ∧ ‖h‖ ≤ R / (2 : ℝ) ^ k}
  have hcov : closedBall (0 : E n) R \ {(0 : E n)} ⊆ ⋃ k : ℕ, A k := by
    intro h hh
    have hle : ‖h‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hh.1
    have hne : h ≠ 0 := by simpa using hh.2
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    classical
    let k := Nat.find (exists_two_pow_gt (R / ‖h‖))
    have hk_gt : R / ‖h‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec (exists_two_pow_gt (R / ‖h‖))
    have h1 : R / (2 : ℝ) ^ (k + 1) < ‖h‖ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk_gt
      linarith
    have h2 : ‖h‖ ≤ R / (2 : ℝ) ^ k := by
      cases hk : k with
      | zero => simpa using hle
      | succ j =>
        have hmin : ¬ (R / ‖h‖ < (2 : ℝ) ^ (j + 1)) :=
          Nat.find_min (exists_two_pow_gt (R / ‖h‖)) (by omega : j < k)
        have hge : (2 : ℝ) ^ (j + 1) ≤ R / ‖h‖ := not_lt.mp hmin
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hpos] at hge
        linarith
    exact mem_iUnion.mpr ⟨k, h1, h2⟩
  have hzero : ∫⁻ h in closedBall (0 : E n) R,
      ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume =
      ∫⁻ h in closedBall (0 : E n) R \ {(0 : E n)},
        ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := by
    have hae : (closedBall (0 : E n) R \ {(0 : E n)} : Set (E n)) =ᵐ[volume]
        closedBall (0 : E n) R := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, ?_⟩
      · have : (closedBall (0 : E n) R \ {(0 : E n)}) \ closedBall (0 : E n) R = ∅ := by
          ext x; simp
        rw [this, measure_empty]
      · refine measure_mono_null (fun x hx => ?_) (volume_singleton_zero n hn)
        simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hx ⊢
        exact hx.2 hx.1
    exact (setLIntegral_congr hae).symm
  rw [hzero]
  have hstep1 :
      ∫⁻ h in closedBall (0 : E n) R \ {(0 : E n)},
        ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
      ∑' k : ℕ, ∫⁻ h in A k,
        ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume :=
    le_trans (lintegral_mono_set hcov) (lintegral_iUnion_le _ _)
  have hshell : ∀ k : ℕ,
      ∫⁻ h in A k, ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + β)) * volume (ball (0 : E n) 1) *
          (ENNReal.ofReal q) ^ k * ENNReal.ofReal (R ^ (2 - β)) := by
    intro k
    let M : ℝ := (R / (2 : ℝ) ^ k) ^ 2 / (R / (2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) + β)
    have hM_nonneg : 0 ≤ M := by positivity
    have hmono : ∫⁻ h in A k, ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
        ∫⁻ _ in A k, ENNReal.ofReal M ∂volume := by
      refine setLIntegral_mono' (by
        exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)) fun h hh => ?_
      apply ENNReal.ofReal_le_ofReal
      have hnum : ‖h‖ ^ 2 ≤ (R / (2 : ℝ) ^ k) ^ 2 := by
        nlinarith [hh.2, norm_nonneg h]
      have hden_pos : 0 < (R / (2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) + β) := by positivity
      have hden : (R / (2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) + β) ≤ ‖h‖ ^ ((n : ℝ) + β) :=
        Real.rpow_le_rpow (by positivity) hh.1.le (by positivity)
      exact div_le_div₀ (by positivity) hnum hden_pos hden
    have hvol : volume (A k) ≤
        ENNReal.ofReal ((R / (2 : ℝ) ^ k) ^ n) * volume (ball (0 : E n) 1) := by
      have hsub : A k ⊆ closedBall (0 : E n) (R / (2 : ℝ) ^ k) := fun h hh => by
        simpa [mem_closedBall, dist_zero_right] using hh.2
      exact (measure_mono hsub).trans (le_of_eq (volume_closedBall_eq n 0 (by positivity)))
    have halg : M * (R / (2 : ℝ) ^ k) ^ n =
        (2 : ℝ) ^ ((n : ℝ) + β) * q ^ k * R ^ (2 - β) := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have h1 : (R / (2 : ℝ) ^ k) ^ 2 = R ^ (2 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast R 2, ← pow_mul,
          ← Real.rpow_natCast (2 : ℝ) (k * 2), ← Real.rpow_neg h2pos.le]
        congr 2; push_cast; ring
      have h2 : (R / (2 : ℝ) ^ k) ^ n = R ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ))) := by
        rw [div_pow, div_eq_mul_inv, ← pow_mul, Real.rpow_natCast, ← Real.rpow_natCast 2,
          ← Real.rpow_neg h2pos.le]
        congr 2; push_cast; ring
      have h3 : ((R / (2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) + β))⁻¹ =
          R ^ (-((n : ℝ) + β)) * (2 : ℝ) ^ (((k : ℝ) + 1) * ((n : ℝ) + β)) := by
        rw [Real.div_rpow hR.le (by positivity), inv_div, div_eq_mul_inv,
          ← Real.rpow_neg hR.le, ← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul h2pos.le]
        push_cast; ring
      have h4 : q ^ k = (2 : ℝ) ^ ((k : ℝ) * (-(2 - β))) := by
        unfold q
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
        ring_nf
      unfold M
      rw [div_eq_mul_inv, h1, h2, h3, h4]
      calc R ^ (2 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            (R ^ (-((n : ℝ) + β)) * (2 : ℝ) ^ (((k : ℝ) + 1) * ((n : ℝ) + β))) *
            (R ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ))))
          = ((2 : ℝ) ^ (-(2 * (k : ℝ))) * (2 : ℝ) ^ (((k : ℝ) + 1) * ((n : ℝ) + β)) *
              (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))) *
            (R ^ (2 : ℝ) * R ^ (-((n : ℝ) + β)) * R ^ (n : ℝ)) := by ring
        _ = (2 : ℝ) ^ (-(2 * (k : ℝ)) + ((k : ℝ) + 1) * ((n : ℝ) + β) + -((k : ℝ) * (n : ℝ))) *
            R ^ ((2 : ℝ) + (-((n : ℝ) + β)) + (n : ℝ)) := by
            rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos,
              ← Real.rpow_add hR, ← Real.rpow_add hR]
        _ = (2 : ℝ) ^ (((n : ℝ) + β) + (k : ℝ) * (-(2 - β))) * R ^ (2 - β) := by
            congr 2 <;> ring
        _ = (2 : ℝ) ^ ((n : ℝ) + β) * (2 : ℝ) ^ ((k : ℝ) * (-(2 - β))) * R ^ (2 - β) := by
            rw [Real.rpow_add h2pos]
    calc ∫⁻ h in A k, ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume
        ≤ ∫⁻ _ in A k, ENNReal.ofReal M ∂volume := hmono
      _ = ENNReal.ofReal M * volume (A k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal M *
            (ENNReal.ofReal ((R / (2 : ℝ) ^ k) ^ n) * volume (ball (0 : E n) 1)) :=
          mul_le_mul_right hvol _
      _ = ENNReal.ofReal (M * (R / (2 : ℝ) ^ k) ^ n) * volume (ball (0 : E n) 1) := by
          rw [← mul_assoc, ENNReal.ofReal_mul hM_nonneg]
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + β) * q ^ k * R ^ (2 - β)) *
            volume (ball (0 : E n) 1) := by rw [halg]
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + β)) * volume (ball (0 : E n) 1) *
            (ENNReal.ofReal q) ^ k * ENNReal.ofReal (R ^ (2 - β)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hq_pos.le]
          ring
  calc ∫⁻ h in closedBall (0 : E n) R \ {(0 : E n)},
          ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume
      ≤ ∑' k : ℕ, ∫⁻ h in A k, ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := hstep1
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + β)) * volume (ball (0 : E n) 1) *
          (ENNReal.ofReal q) ^ k * ENNReal.ofReal (R ^ (2 - β)) := ENNReal.tsum_le_tsum hshell
    _ = C * ENNReal.ofReal (R ^ (2 - β)) := by
        simp only [C]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

private lemma outer_dyadic_bound (n : ℕ) {β : ℝ} (hβ0 : 0 < β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R : ℝ, 0 < R →
      ∫⁻ h in (closedBall (0 : E n) R)ᶜ,
        ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
          C * ENNReal.ofReal (R ^ (-β)) := by
  let q : ℝ := (2 : ℝ) ^ (-β)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_enn : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq_lt
  have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal q) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_enn)
  let C : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E n) 1) *
      (∑' k : ℕ, (ENNReal.ofReal q) ^ k)
  have hC_lt : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) hsum_lt
  refine ⟨C, hC_lt, fun R hR => ?_⟩
  let B : ℕ → Set (E n) := fun k =>
    {h | R * (2 : ℝ) ^ k < ‖h‖ ∧ ‖h‖ ≤ R * (2 : ℝ) ^ (k + 1)}
  have hcov : (closedBall (0 : E n) R)ᶜ ⊆ ⋃ k : ℕ, B k := by
    intro h hh
    have hgt : R < ‖h‖ := by simpa [mem_closedBall, dist_zero_right] using hh
    classical
    let k := Nat.find (exists_two_pow_ge (‖h‖ / R))
    have hk_le : ‖h‖ / R ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec (exists_two_pow_ge (‖h‖ / R))
    have h2 : ‖h‖ ≤ R * (2 : ℝ) ^ (k + 1) := by
      rw [div_le_iff₀ hR] at hk_le; linarith
    have h1 : R * (2 : ℝ) ^ k < ‖h‖ := by
      cases hk : k with
      | zero => simpa using hgt
      | succ j =>
        have hmin : ¬ (‖h‖ / R ≤ (2 : ℝ) ^ (j + 1)) :=
          Nat.find_min (exists_two_pow_ge (‖h‖ / R)) (by omega : j < k)
        have hlt : (2 : ℝ) ^ (j + 1) < ‖h‖ / R := not_le.mp hmin
        rw [lt_div_iff₀ hR] at hlt
        linarith
    exact mem_iUnion.mpr ⟨k, h1, h2⟩
  have hstep1 :
      ∫⁻ h in (closedBall (0 : E n) R)ᶜ, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
      ∑' k : ℕ, ∫⁻ h in B k, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume :=
    le_trans (lintegral_mono_set hcov) (lintegral_iUnion_le _ _)
  have hshell : ∀ k : ℕ,
      ∫⁻ h in B k, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E n) 1) *
          (ENNReal.ofReal q) ^ k * ENNReal.ofReal (R ^ (-β)) := by
    intro k
    let M : ℝ := 1 / (R * (2 : ℝ) ^ k) ^ ((n : ℝ) + β)
    have hM_nonneg : 0 ≤ M := by positivity
    have hmono : ∫⁻ h in B k, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
        ∫⁻ _ in B k, ENNReal.ofReal M ∂volume := by
      refine setLIntegral_mono' (by
        exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)) fun h hh => ?_
      apply ENNReal.ofReal_le_ofReal
      have hden_pos : 0 < (R * (2 : ℝ) ^ k) ^ ((n : ℝ) + β) := by positivity
      have hden : (R * (2 : ℝ) ^ k) ^ ((n : ℝ) + β) ≤ ‖h‖ ^ ((n : ℝ) + β) :=
        Real.rpow_le_rpow (by positivity) hh.1.le (by positivity)
      exact div_le_div₀ zero_le_one le_rfl hden_pos hden
    have hvol : volume (B k) ≤
        ENNReal.ofReal ((R * (2 : ℝ) ^ (k + 1)) ^ n) * volume (ball (0 : E n) 1) := by
      have hsub : B k ⊆ closedBall (0 : E n) (R * (2 : ℝ) ^ (k + 1)) := fun h hh => by
        simpa [mem_closedBall, dist_zero_right] using hh.2
      exact (measure_mono hsub).trans (le_of_eq (volume_closedBall_eq n 0 (by positivity)))
    have halg : M * (R * (2 : ℝ) ^ (k + 1)) ^ n =
        (2 : ℝ) ^ n * q ^ k * R ^ (-β) := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have h1 : ((R * (2 : ℝ) ^ k) ^ ((n : ℝ) + β))⁻¹ =
          R ^ (-((n : ℝ) + β)) * (2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) + β))) := by
        rw [Real.mul_rpow hR.le (by positivity), mul_inv, ← Real.rpow_neg hR.le,
          ← Real.rpow_natCast 2 k, ← Real.rpow_mul h2pos.le, ← Real.rpow_neg h2pos.le]
      have h2 : (R * (2 : ℝ) ^ (k + 1)) ^ n =
          R ^ (n : ℝ) * (2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ)) := by
        rw [mul_pow, ← pow_mul, Real.rpow_natCast, ← Real.rpow_natCast 2]
        congr 2; push_cast; ring
      have h3 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      have h4 : q ^ k = (2 : ℝ) ^ ((k : ℝ) * (-β)) := by
        unfold q
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
        ring_nf
      unfold M
      rw [one_div, h1, h2, h3, h4]
      calc R ^ (-((n : ℝ) + β)) * (2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) + β))) *
            (R ^ (n : ℝ) * (2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ)))
          = ((2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) + β))) * (2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ))) *
            (R ^ (-((n : ℝ) + β)) * R ^ (n : ℝ)) := by ring
        _ = (2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) + β)) + ((k : ℝ) + 1) * (n : ℝ)) *
            R ^ (-((n : ℝ) + β) + (n : ℝ)) := by
            rw [← Real.rpow_add h2pos, ← Real.rpow_add hR]
        _ = (2 : ℝ) ^ ((n : ℝ) + (k : ℝ) * (-β)) * R ^ (-β) := by
            congr 2 <;> ring
        _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (-β)) * R ^ (-β) := by
            rw [Real.rpow_add h2pos]
    calc ∫⁻ h in B k, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume
        ≤ ∫⁻ _ in B k, ENNReal.ofReal M ∂volume := hmono
      _ = ENNReal.ofReal M * volume (B k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal M *
            (ENNReal.ofReal ((R * (2 : ℝ) ^ (k + 1)) ^ n) * volume (ball (0 : E n) 1)) :=
          mul_le_mul_right hvol _
      _ = ENNReal.ofReal (M * (R * (2 : ℝ) ^ (k + 1)) ^ n) * volume (ball (0 : E n) 1) := by
          rw [← mul_assoc, ENNReal.ofReal_mul hM_nonneg]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * q ^ k * R ^ (-β)) * volume (ball (0 : E n) 1) := by
          rw [halg]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E n) 1) *
            (ENNReal.ofReal q) ^ k * ENNReal.ofReal (R ^ (-β)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hq_pos.le]
          ring
  calc ∫⁻ h in (closedBall (0 : E n) R)ᶜ, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume
      ≤ ∑' k : ℕ, ∫⁻ h in B k, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := hstep1
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E n) 1) *
          (ENNReal.ofReal q) ^ k * ENNReal.ofReal (R ^ (-β)) := ENNReal.tsum_le_tsum hshell
    _ = C * ENNReal.ofReal (R ^ (-β)) := by
        simp only [C]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

private lemma E_form_congr_ae (n : ℕ) (β : ℝ) {u v : E n → ℝ} (huv : u =ᵐ[volume] v) :
    E_form n β u = E_form n β v := by
  unfold E_form
  refine lintegral_congr_ae ?_
  filter_upwards [huv] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [huv] with y hy
  rw [hx, hy]

private lemma E_form_eq_shift (n : ℕ) (β : ℝ) {w : E n → ℝ} (hw : Measurable w) :
    E_form n β w =
      ∫⁻ h : E n, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
        ∫⁻ x : E n, ENNReal.ofReal ((w (x + h) - w x) ^ 2) ∂volume ∂volume := by
  unfold E_form
  have h1 : ∀ x : E n,
      ∫⁻ y : E n, ENNReal.ofReal ((w x - w y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume =
      ∫⁻ h : E n, ENNReal.ofReal ((w (x + h) - w x) ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := by
    intro x
    rw [← lintegral_add_left_eq_self
      (fun y => ENNReal.ofReal ((w x - w y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) x]
    congr 1; funext h
    have hn : ‖x - (x + h)‖ = ‖h‖ := by
      rw [show x - (x + h) = -h by abel, norm_neg]
    have hsq : (w x - w (x + h)) ^ 2 = (w (x + h) - w x) ^ 2 := by ring
    rw [hn, hsq]
  simp_rw [h1]
  have hmeas : Measurable fun p : E n × E n =>
      ENNReal.ofReal ((w (p.1 + p.2) - w p.1) ^ 2 / ‖p.2‖ ^ ((n : ℝ) + β)) :=
    ENNReal.measurable_ofReal.comp
      ((((hw.comp measurable_add).sub (hw.comp measurable_fst)).pow_const 2).div
        ((continuous_norm.measurable.comp measurable_snd).pow_const _))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  congr 1; funext h
  have hm : Measurable fun x : E n => ENNReal.ofReal ((w (x + h) - w x) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((hw.comp (measurable_id.add measurable_const)).sub hw).pow_const 2)
  rw [← lintegral_const_mul _ hm]
  congr 1; funext x
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma two_mul_ofReal (r : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
  rw [ENNReal.ofReal_mul (by norm_num)]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h2]

private lemma E_form_add_le (n : ℕ) (β : ℝ) {a b : E n → ℝ} (ha : Measurable a) :
    E_form n β (a + b) ≤ 2 * E_form n β a + 2 * E_form n β b := by
  unfold E_form
  have hpt : ∀ x y : E n,
      ENNReal.ofReal (((a + b) x - (a + b) y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ≤
      2 * ENNReal.ofReal ((a x - a y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) +
      2 * ENNReal.ofReal ((b x - b y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) := by
    intro x y
    rw [two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ((a x + b x) - (a y + b y)) ^ 2 ≤ 2 * (a x - a y) ^ 2 + 2 * (b x - b y) ^ 2 := by
      nlinarith [sq_nonneg ((a x - a y) - (b x - b y))]
    have hden : 0 ≤ ‖x - y‖ ^ ((n : ℝ) + β) := by positivity
    simpa [Pi.add_apply, add_div, mul_div_assoc] using div_le_div_of_nonneg_right hsq hden
  have hma_y : ∀ x : E n, Measurable fun y : E n =>
      2 * ENNReal.ofReal ((a x - a y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) := fun x =>
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((measurable_const.sub ha).pow_const 2).div
        ((continuous_norm.measurable.comp
          (continuous_const.sub continuous_id).measurable).pow_const _)))
  have hma_x : Measurable fun x : E n =>
      2 * ∫⁻ y : E n, ENNReal.ofReal ((a x - a y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume := by
    have hm : Measurable fun p : E n × E n =>
        ENNReal.ofReal ((a p.1 - a p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((n : ℝ) + β)) :=
      ENNReal.measurable_ofReal.comp
        ((((ha.comp measurable_fst).sub (ha.comp measurable_snd)).pow_const 2).div
          ((continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _))
    exact measurable_const.mul hm.lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (((a + b) x - (a + b) y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume
      ≤ ∫⁻ x, ∫⁻ y, (2 * ENNReal.ofReal ((a x - a y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) +
          2 * ENNReal.ofReal ((b x - b y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) ∂volume ∂volume :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x, (2 * ∫⁻ y, ENNReal.ofReal ((a x - a y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume +
          2 * ∫⁻ y, ENNReal.ofReal ((b x - b y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume) ∂volume := by
        congr 1; funext x
        rw [lintegral_add_left (hma_y x), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ = 2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((a x - a y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume +
        2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((b x - b y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume := by
        rw [lintegral_add_left hma_x, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

private lemma l2_add_le (n : ℕ) {a b : E n → ℝ} (ha : Measurable a) :
    ∫⁻ x, ENNReal.ofReal ((a x + b x) ^ 2) ∂volume ≤
      2 * ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂volume +
      2 * ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂volume := by
  have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hma : Measurable fun x : E n => 2 * ENNReal.ofReal (a x ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (ha.pow_const 2))
  calc ∫⁻ x, ENNReal.ofReal ((a x + b x) ^ 2) ∂volume
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (a x ^ 2) + 2 * ENNReal.ofReal (b x ^ 2)) ∂volume := by
        refine lintegral_mono fun x => ?_
        rw [h2e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a x - b x)]
    _ = 2 * ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂volume +
        2 * ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂volume := by
        rw [lintegral_add_left hma, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

private lemma lipschitz_compact_mem_F_dom (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    {g : E n → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {L : ℝ} (hL : 0 ≤ L) (hg_lip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) :
    g ∈ F_dom n β := by
  obtain ⟨M, hM_bound⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hM : 0 ≤ M := le_trans (norm_nonneg (g 0)) (hM_bound 0)
  obtain ⟨R, hR_sub⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E n)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_sub : Function.support g ⊆ closedBall (0 : E n) R' :=
    (subset_tsupport g).trans (hR_sub.trans (closedBall_subset_closedBall (le_max_left R 1)))
  have hK_fin : volume (closedBall (0 : E n) R') < ⊤ := measure_closedBall_lt_top
  have hmemLp : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    have hint : Integrable
        ((closedBall (0 : E n) R').indicator fun _ => M ^ 2) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator isClosed_closedBall.measurableSet
    refine hint.mono' (hg_cont.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ closedBall (0 : E n) R'
    · rw [indicator_of_mem hx]
      have := hM_bound x
      nlinarith [norm_nonneg (g x)]
    · have hg0 : g x = 0 := by
        by_contra hne
        exact hx (hsupp_sub hne)
      simp [indicator_of_notMem hx, hg0]
  refine ⟨hmemLp, ?_⟩
  rw [E_form_eq_shift n β hg_cont.measurable]
  have hsplit : ∀ F : E n → ℝ≥0∞,
      ∫⁻ h, F h ∂volume =
        (∫⁻ h in closedBall (0 : E n) 1, F h ∂volume) +
        (∫⁻ h in (closedBall (0 : E n) 1)ᶜ, F h ∂volume) := fun F =>
    (lintegral_add_compl F isClosed_closedBall.measurableSet).symm
  rw [hsplit]
  have hinner_supp : ∀ h : E n,
      Function.support (fun x => ENNReal.ofReal ((g (x + h) - g x) ^ 2)) ⊆
        closedBall (0 : E n) R' ∪ closedBall (-h) R' := by
    intro h x hx
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have h1 : g x = 0 := by
      by_contra hne; exact hnot.1 (hsupp_sub hne)
    have h2 : g (x + h) = 0 := by
      by_contra hne
      have hmem := hsupp_sub hne
      rw [mem_closedBall, dist_zero_right] at hmem
      apply hnot.2
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hmem
    simp [Function.mem_support, h1, h2] at hx
  have hvol_union : ∀ h : E n,
      volume (closedBall (0 : E n) R' ∪ closedBall (-h) R') ≤
        2 * volume (closedBall (0 : E n) R') := by
    intro h
    calc volume (closedBall (0 : E n) R' ∪ closedBall (-h) R')
        ≤ volume (closedBall (0 : E n) R') + volume (closedBall (-h) R') := measure_union_le _ _
      _ = volume (closedBall (0 : E n) R') + volume (closedBall (0 : E n) R') := by
          rw [volume_closedBall_eq n (-h) hR'_pos.le, volume_closedBall_eq n 0 hR'_pos.le]
      _ = 2 * volume (closedBall (0 : E n) R') := by rw [two_mul]
  have hV_fin : 2 * volume (closedBall (0 : E n) R') < ⊤ :=
    ENNReal.mul_lt_top (by simp) hK_fin
  obtain ⟨C1, hC1_lt, hC1⟩ := inner_dyadic_bound n hn hβ0 hβ2
  obtain ⟨C2, hC2_lt, hC2⟩ := outer_dyadic_bound n hβ0
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hbound1 :
        ∫⁻ h in closedBall (0 : E n) 1,
          ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
            ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume ∂volume ≤
        (2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (L ^ 2)) *
          ∫⁻ h in closedBall (0 : E n) 1,
            ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := by
      rw [← lintegral_const_mul']
      · refine setLIntegral_mono' isClosed_closedBall.measurableSet fun h _ => ?_
        have hinner : ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume ≤
            2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (L ^ 2 * ‖h‖ ^ 2) := by
          calc ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume
              = ∫⁻ x in closedBall (0 : E n) R' ∪ closedBall (-h) R',
                  ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume := by
                rw [setLIntegral_eq_of_support_subset (hinner_supp h)]
            _ ≤ ∫⁻ _ in closedBall (0 : E n) R' ∪ closedBall (-h) R',
                  ENNReal.ofReal (L ^ 2 * ‖h‖ ^ 2) ∂volume := by
                refine setLIntegral_mono' (isClosed_closedBall.measurableSet.union
                  isClosed_closedBall.measurableSet) fun x _ => ?_
                apply ENNReal.ofReal_le_ofReal
                have hlip := hg_lip (x + h) x
                rw [add_sub_cancel_left] at hlip
                have hnn : 0 ≤ L * ‖h‖ := mul_nonneg hL (norm_nonneg h)
                have hsq : |g (x + h) - g x| ^ 2 ≤ (L * ‖h‖) ^ 2 := by
                  nlinarith [abs_nonneg (g (x + h) - g x)]
                simpa [sq_abs, mul_pow] using hsq
            _ = ENNReal.ofReal (L ^ 2 * ‖h‖ ^ 2) *
                  volume (closedBall (0 : E n) R' ∪ closedBall (-h) R') := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (L ^ 2 * ‖h‖ ^ 2) * (2 * volume (closedBall (0 : E n) R')) :=
                mul_le_mul_right (hvol_union h) _
            _ = 2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (L ^ 2 * ‖h‖ ^ 2) :=
                mul_comm _ _
        calc ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
                ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume
            ≤ ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
                (2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (L ^ 2 * ‖h‖ ^ 2)) :=
              mul_le_mul_right hinner _
          _ = 2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (L ^ 2) *
                ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) := by
              rw [ENNReal.ofReal_mul (sq_nonneg L),
                show (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) =
                  (1 / ‖h‖ ^ ((n : ℝ) + β)) * ‖h‖ ^ 2 by ring,
                ENNReal.ofReal_mul (by positivity)]
              ring
      · exact (ENNReal.mul_lt_top hV_fin ENNReal.ofReal_lt_top).ne
    exact lt_of_le_of_lt hbound1 (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hV_fin ENNReal.ofReal_lt_top)
      (lt_of_le_of_lt (hC1 1 zero_lt_one) (ENNReal.mul_lt_top hC1_lt ENNReal.ofReal_lt_top)))
  · have hbound2 :
        ∫⁻ h in (closedBall (0 : E n) 1)ᶜ,
          ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
            ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume ∂volume ≤
        (2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (4 * M ^ 2)) *
          ∫⁻ h in (closedBall (0 : E n) 1)ᶜ,
            ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := by
      rw [← lintegral_const_mul']
      · refine setLIntegral_mono' isClosed_closedBall.measurableSet.compl fun h _ => ?_
        have hinner : ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume ≤
            2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (4 * M ^ 2) := by
          calc ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume
              = ∫⁻ x in closedBall (0 : E n) R' ∪ closedBall (-h) R',
                  ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume := by
                rw [setLIntegral_eq_of_support_subset (hinner_supp h)]
            _ ≤ ∫⁻ _ in closedBall (0 : E n) R' ∪ closedBall (-h) R',
                  ENNReal.ofReal (4 * M ^ 2) ∂volume := by
                refine setLIntegral_mono' (isClosed_closedBall.measurableSet.union
                  isClosed_closedBall.measurableSet) fun x _ => ?_
                apply ENNReal.ofReal_le_ofReal
                have h1 : |g (x + h)| ≤ M := by simpa [Real.norm_eq_abs] using hM_bound (x + h)
                have h2 : |g x| ≤ M := by simpa [Real.norm_eq_abs] using hM_bound x
                have h3 : |g (x + h) - g x| ≤ 2 * M := by
                  calc |g (x + h) - g x| ≤ |g (x + h)| + |g x| := abs_sub _ _
                    _ ≤ M + M := add_le_add h1 h2
                    _ = 2 * M := by ring
                have hsq : |g (x + h) - g x| ^ 2 ≤ (2 * M) ^ 2 := by
                  nlinarith [abs_nonneg (g (x + h) - g x)]
                simpa [sq_abs] using (show |g (x + h) - g x| ^ 2 ≤ 4 * M ^ 2 by linarith)
            _ = ENNReal.ofReal (4 * M ^ 2) *
                  volume (closedBall (0 : E n) R' ∪ closedBall (-h) R') := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (4 * M ^ 2) * (2 * volume (closedBall (0 : E n) R')) :=
                mul_le_mul_right (hvol_union h) _
            _ = 2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (4 * M ^ 2) :=
                mul_comm _ _
        calc ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
                ∫⁻ x, ENNReal.ofReal ((g (x + h) - g x) ^ 2) ∂volume
            ≤ ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
                (2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (4 * M ^ 2)) :=
              mul_le_mul_right hinner _
          _ = 2 * volume (closedBall (0 : E n) R') * ENNReal.ofReal (4 * M ^ 2) *
                ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) := by ring
      · exact (ENNReal.mul_lt_top hV_fin ENNReal.ofReal_lt_top).ne
    exact lt_of_le_of_lt hbound2 (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hV_fin ENNReal.ofReal_lt_top)
      (lt_of_le_of_lt (hC2 1 zero_lt_one) (ENNReal.mul_lt_top hC2_lt ENNReal.ofReal_lt_top)))

private noncomputable def tentRaw (n : ℕ) (δ : ℝ) (x : E n) : ℝ :=
  max 0 (1 - ‖x‖ / δ)

private lemma tentRaw_nonneg (n : ℕ) (δ : ℝ) (x : E n) : 0 ≤ tentRaw n δ x :=
  le_max_left _ _

private lemma tentRaw_le_one (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : E n) : tentRaw n δ x ≤ 1 := by
  unfold tentRaw
  exact max_le zero_le_one (by linarith [div_nonneg (norm_nonneg x) hδ.le])

private lemma tentRaw_continuous (n : ℕ) (δ : ℝ) : Continuous (tentRaw n δ) := by
  unfold tentRaw; fun_prop

private lemma tentRaw_eq_zero_of_norm_ge (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {x : E n}
    (hx : δ ≤ ‖x‖) : tentRaw n δ x = 0 := by
  unfold tentRaw
  apply max_eq_left
  have : 1 ≤ ‖x‖ / δ := (one_le_div hδ).mpr hx
  linarith

private lemma tentRaw_hasCompactSupport (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (tentRaw n δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) δ) ?_
  intro x hx
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  exact hx (tentRaw_eq_zero_of_norm_ge n hδ hnot.le)

private lemma tentRaw_lip (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x y : E n) :
    |tentRaw n δ x - tentRaw n δ y| ≤ (1 / δ) * ‖x - y‖ := by
  unfold tentRaw
  have h1 : |max (0 : ℝ) (1 - ‖x‖ / δ) - max 0 (1 - ‖y‖ / δ)| ≤
      |(1 - ‖x‖ / δ) - (1 - ‖y‖ / δ)| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |(1 - ‖x‖ / δ) - (1 - ‖y‖ / δ)| = |‖y‖ - ‖x‖| / δ := by
    rw [show (1 - ‖x‖ / δ) - (1 - ‖y‖ / δ) = (‖y‖ - ‖x‖) / δ by ring, abs_div, abs_of_pos hδ]
  have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  calc |max (0 : ℝ) (1 - ‖x‖ / δ) - max 0 (1 - ‖y‖ / δ)|
      ≤ |‖y‖ - ‖x‖| / δ := h2 ▸ h1
    _ ≤ ‖x - y‖ / δ := div_le_div_of_nonneg_right h3 hδ.le
    _ = (1 / δ) * ‖x - y‖ := by ring

private lemma tentRaw_integral_pos (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ z : E n, tentRaw n δ z ∂volume := by
  have hint : Integrable (tentRaw n δ) volume :=
    (tentRaw_continuous n δ).integrable_of_hasCompactSupport (tentRaw_hasCompactSupport n hδ)
  have hball_pos : 0 < volume.real (ball (0 : E n) (δ / 2)) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 (by linarith)).ne' measure_ball_lt_top.ne
  have h1 : ∫ z in ball (0 : E n) (δ / 2), (1 / 2 : ℝ) ∂volume ≤
      ∫ z in ball (0 : E n) (δ / 2), tentRaw n δ z ∂volume := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
      measurableSet_ball fun z hz => ?_
    rw [mem_ball, dist_zero_right] at hz
    unfold tentRaw
    have : ‖z‖ / δ ≤ 1 / 2 := by rw [div_le_div_iff₀ hδ (by norm_num)]; linarith
    exact le_trans (by linarith) (le_max_right 0 _)
  have h2 : ∫ z in ball (0 : E n) (δ / 2), tentRaw n δ z ∂volume ≤
      ∫ z : E n, tentRaw n δ z ∂volume :=
    setIntegral_le_integral hint (ae_of_all _ (tentRaw_nonneg n δ))
  have h3 : ∫ z in ball (0 : E n) (δ / 2), (1 / 2 : ℝ) ∂volume =
      (1 / 2 : ℝ) * volume.real (ball (0 : E n) (δ / 2)) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hball_pos]

private noncomputable def moll (n : ℕ) (δ : ℝ) (x : E n) : ℝ :=
  (∫ z : E n, tentRaw n δ z ∂volume)⁻¹ * tentRaw n δ x

private lemma moll_nonneg (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : E n) : 0 ≤ moll n δ x :=
  mul_nonneg (inv_nonneg.mpr (tentRaw_integral_pos n hδ).le) (tentRaw_nonneg n δ x)

private lemma moll_continuous (n : ℕ) (δ : ℝ) : Continuous (moll n δ) :=
  continuous_const.mul (tentRaw_continuous n δ)

private lemma moll_eq_zero_of_norm_ge (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {x : E n}
    (hx : δ ≤ ‖x‖) : moll n δ x = 0 := by
  unfold moll; rw [tentRaw_eq_zero_of_norm_ge n hδ hx, mul_zero]

private lemma moll_hasCompactSupport (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (moll n δ) :=
  (tentRaw_hasCompactSupport n hδ).mul_left

private lemma moll_integrable (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (moll n δ) volume :=
  (moll_continuous n δ).integrable_of_hasCompactSupport (moll_hasCompactSupport n hδ)

private lemma moll_integral (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : E n, moll n δ z ∂volume = 1 := by
  unfold moll
  rw [integral_const_mul, inv_mul_cancel₀ (tentRaw_integral_pos n hδ).ne']

private lemma moll_lintegral (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z : E n, ENNReal.ofReal (moll n δ z) ∂volume = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (moll_integrable n hδ)
    (ae_of_all _ (moll_nonneg n hδ)), moll_integral n hδ, ENNReal.ofReal_one]

private lemma moll_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : E n) :
    moll n δ x ≤ (∫ z : E n, tentRaw n δ z ∂volume)⁻¹ := by
  unfold moll
  calc (∫ z : E n, tentRaw n δ z ∂volume)⁻¹ * tentRaw n δ x
      ≤ (∫ z : E n, tentRaw n δ z ∂volume)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (tentRaw_le_one n hδ x)
          (inv_nonneg.mpr (tentRaw_integral_pos n hδ).le)
    _ = (∫ z : E n, tentRaw n δ z ∂volume)⁻¹ := mul_one _

private lemma moll_lip (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, |moll n δ x - moll n δ y| ≤ L * ‖x - y‖ := by
  let c : ℝ := (∫ z : E n, tentRaw n δ z ∂volume)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (tentRaw_integral_pos n hδ).le
  refine ⟨c * (1 / δ), by positivity, fun x y => ?_⟩
  unfold moll
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  calc c * |tentRaw n δ x - tentRaw n δ y|
      ≤ c * ((1 / δ) * ‖x - y‖) := mul_le_mul_of_nonneg_left (tentRaw_lip n hδ x y) hc
    _ = c * (1 / δ) * ‖x - y‖ := by ring

private noncomputable def mollConv (n : ℕ) (δ : ℝ) (f : E n → ℝ) (x : E n) : ℝ :=
  ∫ z : E n, moll n δ z * f (x - z) ∂volume

private lemma mollConv_eq_swap (n : ℕ) (δ : ℝ) (f : E n → ℝ) (x : E n) :
    mollConv n δ f x = ∫ y : E n, moll n δ (x - y) * f y ∂volume := by
  unfold mollConv
  rw [← integral_sub_left_eq_self (fun z => moll n δ z * f (x - z)) volume x]
  congr 1; funext y
  rw [sub_sub_cancel]

private lemma mollConv_hasCompactSupport (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {f : E n → ℝ}
    {R : ℝ} (hf_supp : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport (mollConv n δ f) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (R + δ)) ?_
  intro x hx
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  apply hx
  unfold mollConv
  have hzero : (fun z : E n => moll n δ z * f (x - z)) = fun _ => 0 := by
    funext z
    by_cases hz : δ ≤ ‖z‖
    · rw [moll_eq_zero_of_norm_ge n hδ hz, zero_mul]
    · push Not at hz
      have hxz : R < ‖x - z‖ := by
        have := norm_sub_norm_le x z
        linarith
      rw [hf_supp (x - z) hxz, mul_zero]
  rw [hzero, integral_zero]

private lemma mollConv_lipschitz (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {f : E n → ℝ}
    (hf_int : Integrable f volume) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, |mollConv n δ f x - mollConv n δ f y| ≤ L * ‖x - y‖ := by
  obtain ⟨Lm, hLm, hlip⟩ := moll_lip n hδ
  let M : ℝ := (∫ z : E n, tentRaw n δ z ∂volume)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (tentRaw_integral_pos n hδ).le
  have hint : ∀ x : E n, Integrable (fun y : E n => moll n δ (x - y) * f y) volume := fun x => by
    refine (hf_int.norm.const_mul M).mono'
      (((moll_continuous n δ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (moll_nonneg n hδ _)]
    exact mul_le_mul_of_nonneg_right (moll_le n hδ _) (norm_nonneg _)
  refine ⟨Lm * ∫ y : E n, |f y| ∂volume,
    mul_nonneg hLm (integral_nonneg fun _ => abs_nonneg _), fun x y => ?_⟩
  rw [mollConv_eq_swap, mollConv_eq_swap, ← integral_sub (hint x) (hint y)]
  calc |∫ z : E n, (moll n δ (x - z) * f z - moll n δ (y - z) * f z) ∂volume|
      ≤ ∫ z : E n, |moll n δ (x - z) * f z - moll n δ (y - z) * f z| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : E n, (Lm * ‖x - y‖) * |f z| ∂volume := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hf_int.abs.const_mul _) (ae_of_all _ fun z => ?_)
        dsimp only
        rw [← sub_mul, abs_mul]
        have h1 := hlip (x - z) (y - z)
        rw [show (x - z) - (y - z) = x - y by abel] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (Lm * ‖x - y‖) * ∫ z : E n, |f z| ∂volume := integral_const_mul _ _
    _ = (Lm * ∫ z : E n, |f z| ∂volume) * ‖x - y‖ := by ring

private lemma moll_jensen_sq (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {g : E n → ℝ}
    (hg1 : Integrable (fun z => moll n δ z * g z) volume)
    (hg2 : Integrable (fun z => moll n δ z * (g z) ^ 2) volume) :
    (∫ z : E n, moll n δ z * g z ∂volume) ^ 2 ≤
      ∫ z : E n, moll n δ z * (g z) ^ 2 ∂volume := by
  let c : ℝ := ∫ z : E n, moll n δ z * g z ∂volume
  have h0 : 0 ≤ ∫ z : E n, moll n δ z * (g z - c) ^ 2 ∂volume :=
    integral_nonneg fun z => mul_nonneg (moll_nonneg n hδ z) (sq_nonneg _)
  have hsub : Integrable (fun z : E n => moll n δ z * (g z) ^ 2 - (2 * c) * (moll n δ z * g z))
      volume := hg2.sub (hg1.const_mul (2 * c))
  have hadd : Integrable (fun z : E n => c ^ 2 * moll n δ z) volume :=
    (moll_integrable n hδ).const_mul (c ^ 2)
  have hexp : (fun z : E n => moll n δ z * (g z - c) ^ 2) =
      fun z : E n => (moll n δ z * (g z) ^ 2 - (2 * c) * (moll n δ z * g z)) +
        c ^ 2 * moll n δ z := by
    funext z; ring
  rw [hexp, integral_add hsub hadd, integral_sub hg2 (hg1.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, moll_integral n hδ] at h0
  change 0 ≤ (∫ z : E n, moll n δ z * (g z) ^ 2 ∂volume) - 2 * c * c + c ^ 2 * 1 at h0
  linarith

private lemma l2_translation_tendsto (n : ℕ) {g : E n → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun z : E n => ∫⁻ x : E n, ENNReal.ofReal ((g (x - z) - g x) ^ 2) ∂volume)
      (nhds 0) (nhds 0) := by
  let g0 : E n → ℝ := hg.aestronglyMeasurable.mk g
  have hg0_meas : Measurable g0 := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg0_ae : g =ᵐ[volume] g0 := hg.aestronglyMeasurable.ae_eq_mk
  have hg0 : MemLp g0 2 volume := hg.ae_eq hg0_ae
  have hcongr : (fun z : E n => ∫⁻ x : E n, ENNReal.ofReal ((g (x - z) - g x) ^ 2) ∂volume) =
      fun z : E n => ∫⁻ x : E n, ENNReal.ofReal ((g0 (x - z) - g0 x) ^ 2) ∂volume := by
    funext z
    have hshift_ae : (fun x => g (x - z)) =ᵐ[volume] fun x => g0 (x - z) :=
      (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp hg0_ae
    refine lintegral_congr_ae (hshift_ae.mp (hg0_ae.mono fun x hx hxz => ?_))
    dsimp only at hxz ⊢
    rw [hx, hxz]
  rw [hcongr, ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ => le_top
  let η : ℝ := ε.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε.ne' hε_top
  have hg' : MemLp g0 (ENNReal.ofReal 2) volume := by simpa using hg0
  obtain ⟨h, hh_supp, hh_int, hh_cont, _⟩ :=
    hg'.exists_hasCompactSupport_integral_rpow_sub_le zero_lt_two (ε := η / 12) (by linarith)
  obtain ⟨R, hR_sub⟩ := hh_supp.isCompact.isBounded.subset_closedBall (0 : E n)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_sub : Function.support h ⊆ closedBall (0 : E n) R' :=
    (subset_tsupport h).trans (hR_sub.trans (closedBall_subset_closedBall (le_max_left R 1)))
  have huc : UniformContinuous h := hh_supp.uniformContinuous_of_continuous hh_cont
  let V : ℝ := volume.real (closedBall (0 : E n) (R' + 1))
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let ρ : ℝ := Real.sqrt (η / (6 * (V + 1)))
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ρ hρ
  filter_upwards [Metric.ball_mem_nhds (0 : E n) (lt_min hδ_pos zero_lt_one)] with z hz
  rw [mem_ball, dist_zero_right] at hz
  have hz_δ : ‖z‖ < δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hgh_int : Integrable (fun x : E n => (g0 x - h x) ^ 2) volume := by
    have hsub : MemLp (fun x => g0 x - h x) 2 volume :=
      hg0.sub (hh_cont.memLp_of_hasCompactSupport hh_supp)
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hgh_le : ∫⁻ x : E n, ENNReal.ofReal ((g0 x - h x) ^ 2) ∂volume ≤
      ENNReal.ofReal (η / 12) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgh_int (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa [Real.norm_eq_abs, sq_abs] using hh_int
  have hgh_shift : ∫⁻ x : E n, ENNReal.ofReal ((g0 (x - z) - h (x - z)) ^ 2) ∂volume ≤
      ENNReal.ofReal (η / 12) := by
    rwa [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal ((g0 x - h x) ^ 2)) z]
  have hhh_supp : Function.support (fun x : E n => ENNReal.ofReal ((h (x - z) - h x) ^ 2)) ⊆
      closedBall (0 : E n) (R' + 1) := by
    intro x hx
    by_contra hnot
    rw [mem_closedBall, dist_zero_right, not_le] at hnot
    have h1 : h x = 0 := by
      by_contra hne
      have := hsupp_sub hne
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    have h2 : h (x - z) = 0 := by
      by_contra hne
      have := hsupp_sub hne
      rw [mem_closedBall, dist_zero_right] at this
      have := norm_sub_norm_le x z
      linarith
    simp [Function.mem_support, h1, h2] at hx
  have hhh_le : ∫⁻ x : E n, ENNReal.ofReal ((h (x - z) - h x) ^ 2) ∂volume ≤
      ENNReal.ofReal (η / 6) := by
    calc ∫⁻ x, ENNReal.ofReal ((h (x - z) - h x) ^ 2) ∂volume
        = ∫⁻ x in closedBall (0 : E n) (R' + 1),
            ENNReal.ofReal ((h (x - z) - h x) ^ 2) ∂volume := by
          rw [setLIntegral_eq_of_support_subset hhh_supp]
      _ ≤ ∫⁻ _ in closedBall (0 : E n) (R' + 1), ENNReal.ofReal (η / (6 * (V + 1))) ∂volume := by
          refine setLIntegral_mono' isClosed_closedBall.measurableSet fun x _ => ?_
          apply ENNReal.ofReal_le_ofReal
          have hdist : dist (x - z) x < δ := by
            rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg]; exact hz_δ
          have hlt : |h (x - z) - h x| < ρ := by simpa [Real.dist_eq] using hδ hdist
          have hsq : |h (x - z) - h x| ^ 2 ≤ ρ ^ 2 := by
            nlinarith [abs_nonneg (h (x - z) - h x)]
          simpa [sq_abs, ρ, Real.sq_sqrt (by positivity : 0 ≤ η / (6 * (V + 1)))] using hsq
      _ = ENNReal.ofReal (η / (6 * (V + 1))) * volume (closedBall (0 : E n) (R' + 1)) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (η / (6 * (V + 1)) * V) := by
          rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top (x := (0 : E n)) (r := R' + 1)).ne,
            ← ENNReal.ofReal_mul (by positivity)]
          rfl
      _ ≤ ENNReal.ofReal (η / 6) := by
          apply ENNReal.ofReal_le_ofReal
          have : V / (V + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc η / (6 * (V + 1)) * V = (η / 6) * (V / (V + 1)) := by
                rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
            _ ≤ (η / 6) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = η / 6 := mul_one _
  have h3e : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  have htri : ∀ x : E n,
      ENNReal.ofReal ((g0 (x - z) - g0 x) ^ 2) ≤
        3 * ENNReal.ofReal ((g0 (x - z) - h (x - z)) ^ 2) +
        3 * ENNReal.ofReal ((h (x - z) - h x) ^ 2) +
        3 * ENNReal.ofReal ((g0 x - h x) ^ 2) := by
    intro x
    rw [h3e, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : g0 (x - z) - g0 x =
        (g0 (x - z) - h (x - z)) + (h (x - z) - h x) + (h x - g0 x) := by ring
    have h2 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have h3 := h2 (g0 (x - z) - h (x - z)) (h (x - z) - h x) (h x - g0 x)
    rw [← h1] at h3
    nlinarith [show (h x - g0 x) ^ 2 = (g0 x - h x) ^ 2 by ring]
  have hm1 : Measurable fun x : E n => 3 * ENNReal.ofReal ((g0 (x - z) - h (x - z)) ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((((hg0_meas.comp (measurable_id.sub measurable_const)).sub
        (hh_cont.measurable.comp (measurable_id.sub measurable_const)))).pow_const 2))
  have hm2 : Measurable fun x : E n => 3 * ENNReal.ofReal ((h (x - z) - h x) ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((hh_cont.measurable.comp (measurable_id.sub measurable_const)).sub
        hh_cont.measurable).pow_const 2))
  have hm12 : Measurable fun x : E n =>
      3 * ENNReal.ofReal ((g0 (x - z) - h (x - z)) ^ 2) +
      3 * ENNReal.ofReal ((h (x - z) - h x) ^ 2) := hm1.add hm2
  calc ∫⁻ x, ENNReal.ofReal ((g0 (x - z) - g0 x) ^ 2) ∂volume
      ≤ ∫⁻ x, (3 * ENNReal.ofReal ((g0 (x - z) - h (x - z)) ^ 2) +
          3 * ENNReal.ofReal ((h (x - z) - h x) ^ 2) +
          3 * ENNReal.ofReal ((g0 x - h x) ^ 2)) ∂volume := lintegral_mono htri
    _ = (3 * ∫⁻ x, ENNReal.ofReal ((g0 (x - z) - h (x - z)) ^ 2) ∂volume +
          3 * ∫⁻ x, ENNReal.ofReal ((h (x - z) - h x) ^ 2) ∂volume) +
          3 * ∫⁻ x, ENNReal.ofReal ((g0 x - h x) ^ 2) ∂volume := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1,
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ (3 * ENNReal.ofReal (η / 12) + 3 * ENNReal.ofReal (η / 6)) +
          3 * ENNReal.ofReal (η / 12) := by
        gcongr
    _ = ENNReal.ofReal η := by
        rw [h3e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = ε := ENNReal.ofReal_toReal hε_top

private lemma E_form_translation_tendsto (n : ℕ) (hn : 1 ≤ n) {β : ℝ}
    {u : E n → ℝ} (hu_meas : Measurable u) (hu_E : E_form n β u < ⊤) :
    Tendsto (fun z : E n => E_form n β (fun x => u (x - z) - u x)) (nhds 0) (nhds 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro z hz
  have hshift : ∀ k : ℕ,
      E_form n β (fun x => u (x - z k) - u x) =
        ∫⁻ h : E n, ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
          ∫⁻ x : E n, ENNReal.ofReal (((u (x - z k + h) - u (x - z k)) -
            (u (x + h) - u x)) ^ 2) ∂volume ∂volume := by
    intro k
    have hmk : Measurable (fun x : E n => u (x - z k) - u x) :=
      (hu_meas.comp (measurable_id.sub measurable_const)).sub hu_meas
    rw [E_form_eq_shift n β hmk]
    refine lintegral_congr fun h => congrArg _ (lintegral_congr fun x => congrArg ENNReal.ofReal ?_)
    rw [show x + h - z k = x - z k + h by abel]
    ring
  simp only [Function.comp_def, hshift]
  let bound : E n → ℝ≥0∞ := fun h =>
    4 * (ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) *
      ∫⁻ x : E n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ∂volume)
  have hbound_fin : ∫⁻ h : E n, bound h ∂volume ≠ ⊤ := by
    simp only [bound]
    rw [lintegral_const_mul' _ _ (by simp), ← E_form_eq_shift n β hu_meas]
    exact (ENNReal.mul_lt_top (by simp) hu_E).ne
  have hzero : (0 : ℝ≥0∞) = ∫⁻ _ : E n, (0 : ℝ≥0∞) ∂volume := by simp
  rw [hzero]
  refine tendsto_lintegral_of_dominated_convergence' bound ?_ ?_ hbound_fin ?_
  · intro k
    have hm1 : Measurable fun h : E n => ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.div (continuous_norm.measurable.pow_const _))
    have hm2 : Measurable fun p : E n × E n =>
        ENNReal.ofReal (((u (p.2 - z k + p.1) - u (p.2 - z k)) -
          (u (p.2 + p.1) - u p.2)) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((((hu_meas.comp ((measurable_snd.sub measurable_const).add measurable_fst)).sub
            (hu_meas.comp (measurable_snd.sub measurable_const))).sub
          ((hu_meas.comp (measurable_snd.add measurable_fst)).sub
            (hu_meas.comp measurable_snd))).pow_const 2))
    exact (hm1.mul hm2.lintegral_prod_right').aemeasurable
  · intro k
    refine ae_of_all _ fun h => ?_
    simp only [bound]
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have h4 : ∫⁻ x : E n, ENNReal.ofReal
        (((u (x - z k + h) - u (x - z k)) - (u (x + h) - u x)) ^ 2) ∂volume ≤
        2 * ∫⁻ x : E n, ENNReal.ofReal ((u (x - z k + h) - u (x - z k)) ^ 2) ∂volume +
        2 * ∫⁻ x : E n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ∂volume := by
      have hma : Measurable fun x : E n => u (x - z k + h) - u (x - z k) :=
        (hu_meas.comp ((measurable_id.sub measurable_const).add measurable_const)).sub
          (hu_meas.comp (measurable_id.sub measurable_const))
      have := l2_add_le n hma (b := fun x => -(u (x + h) - u x))
      simp_rw [neg_sq, ← sub_eq_add_neg] at this
      exact this
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal ((u (x + h) - u x) ^ 2)) (z k)] at h4
    calc ∫⁻ x : E n, ENNReal.ofReal
          (((u (x - z k + h) - u (x - z k)) - (u (x + h) - u x)) ^ 2) ∂volume
        ≤ 2 * ∫⁻ x : E n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ∂volume +
          2 * ∫⁻ x : E n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ∂volume := h4
      _ = 4 * ∫⁻ x : E n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ∂volume := by
          rw [← add_mul]; norm_num
  · have hae_fin : ∀ᵐ h : E n ∂volume, bound h < ⊤ := ae_lt_top'
      (by
        have hm1 : Measurable fun h : E n => ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.div (continuous_norm.measurable.pow_const _))
        have hm2 : Measurable fun p : E n × E n =>
            ENNReal.ofReal ((u (p.2 + p.1) - u p.2) ^ 2) :=
          ENNReal.measurable_ofReal.comp
            (((hu_meas.comp (measurable_snd.add measurable_fst)).sub
              (hu_meas.comp measurable_snd)).pow_const 2)
        exact (measurable_const.mul (hm1.mul hm2.lintegral_prod_right')).aemeasurable)
      hbound_fin
    have hae_ne : ∀ᵐ h : E n ∂volume, h ≠ 0 := by
      rw [ae_iff]
      simpa using volume_singleton_zero n hn
    filter_upwards [hae_fin, hae_ne] with h hfin hne
    have hpos : 0 < ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + β)) := by
      apply ENNReal.ofReal_pos.mpr
      have : 0 < ‖h‖ := norm_pos_iff.mpr hne
      positivity
    have hlt_inner : ∫⁻ x : E n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ∂volume < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have : bound h = ⊤ := by
        dsimp only [bound]
        rw [htop, ENNReal.mul_top hpos.ne', ENNReal.mul_top (by norm_num)]
      rw [this] at hfin
      exact lt_irrefl _ hfin
    have hmem : MemLp (fun x : E n => u (x + h) - u x) 2 volume := by
      have hm : Measurable fun x : E n => u (x + h) - u x :=
        (hu_meas.comp (measurable_id.add measurable_const)).sub hu_meas
      rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
      refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simpa [Real.norm_eq_abs, sq_abs, Real.enorm_eq_ofReal (sq_nonneg _)] using hlt_inner
    have ht : Tendsto (fun k => ∫⁻ x : E n,
        ENNReal.ofReal (((u (x - z k + h) - u (x - z k)) - (u (x + h) - u x)) ^ 2) ∂volume)
        atTop (nhds 0) :=
      (l2_translation_tendsto n hmem).comp hz
    have hmul := ENNReal.Tendsto.const_mul ht
      (Or.inr (ENNReal.ofReal_ne_top (r := 1 / ‖h‖ ^ ((n : ℝ) + β))))
    simpa using hmul

private noncomputable def cutoff (n : ℕ) (R : ℝ) (x : E n) : ℝ :=
  max 0 (min 1 (2 - ‖x‖ / R))

private lemma cutoff_nonneg (n : ℕ) (R : ℝ) (x : E n) : 0 ≤ cutoff n R x :=
  le_max_left _ _

private lemma cutoff_le_one (n : ℕ) (R : ℝ) (x : E n) : cutoff n R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cutoff_eq_one (n : ℕ) {R : ℝ} (hR : 0 < R) {x : E n} (hx : ‖x‖ ≤ R) :
    cutoff n R x = 1 := by
  unfold cutoff
  have : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr hx
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoff_eq_zero (n : ℕ) {R : ℝ} (hR : 0 < R) {x : E n} (hx : 2 * R ≤ ‖x‖) :
    cutoff n R x = 0 := by
  unfold cutoff
  have : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr hx
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma cutoff_continuous (n : ℕ) (R : ℝ) : Continuous (cutoff n R) := by
  unfold cutoff; fun_prop

private lemma cutoff_lip (n : ℕ) {R : ℝ} (hR : 0 < R) (x y : E n) :
    |cutoff n R x - cutoff n R y| ≤ ‖x - y‖ / R := by
  unfold cutoff
  have h1 : |max (0 : ℝ) (min 1 (2 - ‖x‖ / R)) - max 0 (min 1 (2 - ‖y‖ / R))| ≤
      |min (1 : ℝ) (2 - ‖x‖ / R) - min 1 (2 - ‖y‖ / R)| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min (1 : ℝ) (2 - ‖x‖ / R) - min 1 (2 - ‖y‖ / R)| ≤
      |(2 - ‖x‖ / R) - (2 - ‖y‖ / R)| := by
    rw [abs_le]
    constructor <;> cases le_total (1 : ℝ) (2 - ‖x‖ / R) <;>
      cases le_total (1 : ℝ) (2 - ‖y‖ / R) <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      linarith [le_abs_self ((2 - ‖x‖ / R) - (2 - ‖y‖ / R)),
        neg_le_abs ((2 - ‖x‖ / R) - (2 - ‖y‖ / R))]
  have h3 : |(2 - ‖x‖ / R) - (2 - ‖y‖ / R)| = |‖y‖ - ‖x‖| / R := by
    rw [show (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R by ring, abs_div, abs_of_pos hR]
  have h4 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  exact (h1.trans h2).trans (h3 ▸ div_le_div_of_nonneg_right h4 hR.le)

private lemma cutoff_approx (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    {u : E n → ℝ} (hu_meas : Measurable u) (hu_l2 : MemLp u 2 volume) (hu_E : E_form n β u < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      E_form n β (u - fun x => cutoff n R x * u x) +
        ∫⁻ x : E n, ENNReal.ofReal ((u x - cutoff n R x * u x) ^ 2) ∂volume <
          ENNReal.ofReal ε := by
  obtain ⟨C1, hC1_lt, hC1⟩ := inner_dyadic_bound n hn hβ0 hβ2
  obtain ⟨C2, hC2_lt, hC2⟩ := outer_dyadic_bound n hβ0
  let uL2 : ℝ≥0∞ := ∫⁻ x : E n, ENNReal.ofReal (u x ^ 2) ∂volume
  have huL2_fin : uL2 < ⊤ := by
    have hint : Integrable (fun x : E n => ‖u x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hu_l2.aestronglyMeasurable).mp hu_l2
    have := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at this
    simpa [uL2, Real.norm_eq_abs, sq_abs, Real.enorm_eq_ofReal (sq_nonneg _)] using this
  let G : E n → ℝ≥0∞ := fun x =>
    ∫⁻ y : E n, ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume
  have hG_meas : Measurable G := by
    have hm : Measurable fun p : E n × E n =>
        ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((n : ℝ) + β)) :=
      ENNReal.measurable_ofReal.comp
        ((((hu_meas.comp measurable_fst).sub (hu_meas.comp measurable_snd)).pow_const 2).div
          ((continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _))
    exact hm.lintegral_prod_right'
  have hG_fin : ∫⁻ x : E n, G x ∂volume ≠ ⊤ := hu_E.ne
  let η : ℕ → E n → ℝ := fun k x => 1 - cutoff n ((k : ℝ) + 1) x
  have hη_nonneg : ∀ k x, 0 ≤ η k x := fun k x => by
    unfold η; linarith [cutoff_le_one n ((k : ℝ) + 1) x]
  have hη_le_one : ∀ k x, η k x ≤ 1 := fun k x => by
    unfold η; linarith [cutoff_nonneg n ((k : ℝ) + 1) x]
  have hη_zero : ∀ x, ∀ᶠ k : ℕ in atTop, η k x = 0 := by
    intro x
    filter_upwards [eventually_ge_atTop (⌈‖x‖⌉₊)] with k hk
    have hx : ‖x‖ ≤ (k : ℝ) + 1 := by
      have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    unfold η
    rw [cutoff_eq_one n (by positivity) hx, sub_self]
  have ht1 : Tendsto (fun k : ℕ => ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2) * G x ∂volume)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : E n, (0 : ℝ≥0∞) ∂volume := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' G
      (fun k => ((ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (cutoff_continuous n ((k : ℝ) + 1)).measurable).pow_const 2)).mul
        hG_meas).aemeasurable)
      (fun k => ae_of_all _ fun x => by
        have hle1 : ENNReal.ofReal (η k x ^ 2) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hη_nonneg k x, hη_le_one k x])
        simpa using mul_le_mul_left hle1 (G x))
      hG_fin ?_
    filter_upwards [ae_lt_top hG_meas hG_fin] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη_zero x] with k hk
    simp [hk]
  have ht3 : Tendsto (fun k : ℕ => ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2 * u x ^ 2) ∂volume)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : E n, (0 : ℝ≥0∞) ∂volume := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ENNReal.ofReal (u x ^ 2))
      (fun k => (ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (cutoff_continuous n ((k : ℝ) + 1)).measurable).pow_const 2).mul
          (hu_meas.pow_const 2))).aemeasurable)
      (fun k => ae_of_all _ fun x => by
        apply ENNReal.ofReal_le_ofReal
        have hsq : η k x ^ 2 ≤ 1 := by nlinarith [hη_nonneg k x, hη_le_one k x]
        nlinarith [sq_nonneg (u x)])
      huL2_fin.ne ?_
    refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη_zero x] with k hk
    simp [hk]
  have ht2 : Tendsto (fun k : ℕ =>
      2 * ((C1 + C2) * ENNReal.ofReal (((k : ℝ) + 1) ^ (-β))) * uL2) atTop (nhds 0) := by
    have hr : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-β)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hβ0).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr_enn : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1) ^ (-β))) atTop (nhds 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hr
    have hC_ne : C1 + C2 ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hC1_lt, hC2_lt⟩).ne
    have h1 := ENNReal.Tendsto.const_mul hr_enn (Or.inr hC_ne)
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr huL2_fin.ne)
    simpa using h3
  have ht1' : Tendsto (fun k : ℕ =>
      2 * ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2) * G x ∂volume) atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul ht1 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
  have hsum_t : Tendsto (fun k : ℕ =>
      (2 * ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2) * G x ∂volume +
        2 * ((C1 + C2) * ENNReal.ofReal (((k : ℝ) + 1) ^ (-β))) * uL2) +
        ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2 * u x ^ 2) ∂volume) atTop (nhds 0) := by
    simpa using (ht1'.add ht2).add ht3
  have hev := (ENNReal.tendsto_nhds_zero.mp hsum_t) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨k, hk⟩ := eventually_atTop.mp hev
  let R : ℝ := (k : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hη_int : ∀ y : E n,
      ∫⁻ x : E n, ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ≤
        (C1 + C2) * ENNReal.ofReal (R ^ (-β)) := by
    intro y
    rw [← lintegral_add_left_eq_self
      (fun x => ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) y]
    have hrew : ∀ h : E n,
        (η k (y + h) - η k y) ^ 2 / ‖y + h - y‖ ^ ((n : ℝ) + β) =
          (cutoff n R (y + h) - cutoff n R y) ^ 2 / ‖h‖ ^ ((n : ℝ) + β) := by
      intro h
      rw [add_sub_cancel_left]
      congr 1; unfold η; ring
    simp_rw [hrew]
    rw [← lintegral_add_compl _ (isClosed_closedBall (x := (0 : E n)) (ε := R)).measurableSet]
    have ha : ∫⁻ h in closedBall (0 : E n) R,
        ENNReal.ofReal ((cutoff n R (y + h) - cutoff n R y) ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
        C1 * ENNReal.ofReal (R ^ (-β)) := by
      have hle : ∫⁻ h in closedBall (0 : E n) R,
          ENNReal.ofReal ((cutoff n R (y + h) - cutoff n R y) ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
          ENNReal.ofReal (R ^ (-2 : ℝ)) * ∫⁻ h in closedBall (0 : E n) R,
            ENNReal.ofReal (‖h‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' isClosed_closedBall.measurableSet fun h _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hlip := cutoff_lip n hR_pos (y + h) y
        rw [add_sub_cancel_left] at hlip
        have hsq : (cutoff n R (y + h) - cutoff n R y) ^ 2 ≤ R ^ (-2 : ℝ) * ‖h‖ ^ 2 := by
          have h1 : |cutoff n R (y + h) - cutoff n R y| ^ 2 ≤ (‖h‖ / R) ^ 2 := by
            nlinarith [abs_nonneg (cutoff n R (y + h) - cutoff n R y),
              div_nonneg (norm_nonneg h) hR_pos.le]
          rw [sq_abs, div_pow, div_eq_mul_inv, mul_comm] at h1
          have hR2 : (R ^ 2)⁻¹ = R ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast R 2, ← Real.rpow_neg hR_pos.le]; norm_num
          rwa [hR2] at h1
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      calc ∫⁻ h in closedBall (0 : E n) R,
            ENNReal.ofReal ((cutoff n R (y + h) - cutoff n R y) ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume
          ≤ ENNReal.ofReal (R ^ (-2 : ℝ)) * (C1 * ENNReal.ofReal (R ^ (2 - β))) :=
            hle.trans (mul_le_mul_right (hC1 R hR_pos) _)
        _ = C1 * ENNReal.ofReal (R ^ (-2 : ℝ) * R ^ (2 - β)) := by
            rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        _ = C1 * ENNReal.ofReal (R ^ (-β)) := by
            rw [← Real.rpow_add hR_pos, show (-2 : ℝ) + (2 - β) = -β by ring]
    have hb : ∫⁻ h in (closedBall (0 : E n) R)ᶜ,
        ENNReal.ofReal ((cutoff n R (y + h) - cutoff n R y) ^ 2 / ‖h‖ ^ ((n : ℝ) + β)) ∂volume ≤
        C2 * ENNReal.ofReal (R ^ (-β)) := by
      refine le_trans ?_ (hC2 R hR_pos)
      refine setLIntegral_mono' isClosed_closedBall.measurableSet.compl fun h _ => ?_
      apply ENNReal.ofReal_le_ofReal
      have hsq : (cutoff n R (y + h) - cutoff n R y) ^ 2 ≤ 1 := by
        have h1 := cutoff_nonneg n R (y + h)
        have h2 := cutoff_le_one n R (y + h)
        have h3 := cutoff_nonneg n R y
        have h4 := cutoff_le_one n R y
        nlinarith
      exact div_le_div_of_nonneg_right hsq (by positivity)
    calc _ ≤ C1 * ENNReal.ofReal (R ^ (-β)) + C2 * ENNReal.ofReal (R ^ (-β)) := add_le_add ha hb
      _ = (C1 + C2) * ENNReal.ofReal (R ^ (-β)) := by rw [add_mul]
  have hE_bound : E_form n β (u - fun x => cutoff n R x * u x) ≤
      2 * ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2) * G x ∂volume +
      2 * ((C1 + C2) * ENNReal.ofReal (R ^ (-β))) * uL2 := by
    unfold E_form
    have hpt : ∀ x y : E n,
        ENNReal.ofReal
          (((u - fun z => cutoff n R z * u z) x - (u - fun z => cutoff n R z * u z) y) ^ 2 /
            ‖x - y‖ ^ ((n : ℝ) + β)) ≤
        2 * (ENNReal.ofReal (η k x ^ 2) *
          ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) +
        2 * (ENNReal.ofReal (u y ^ 2) *
          ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) := by
      intro x y
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hdiff : (u x - cutoff n R x * u x) - (u y - cutoff n R y * u y) =
          η k x * (u x - u y) + (η k x - η k y) * u y := by
        unfold η; change (u x - cutoff n R x * u x) - (u y - cutoff n R y * u y) =
          (1 - cutoff n R x) * (u x - u y) + ((1 - cutoff n R x) - (1 - cutoff n R y)) * u y
        ring
      have hsq : ((u - fun z => cutoff n R z * u z) x - (u - fun z => cutoff n R z * u z) y) ^ 2 ≤
          2 * (η k x ^ 2 * (u x - u y) ^ 2) + 2 * (u y ^ 2 * (η k x - η k y) ^ 2) := by
        simp only [Pi.sub_apply]
        rw [hdiff]
        nlinarith [sq_nonneg (η k x * (u x - u y) - (η k x - η k y) * u y)]
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ ‖x - y‖ ^ ((n : ℝ) + β))
      simpa [add_div, mul_div_assoc] using hdiv
    have hterm2_meas : Measurable fun p : E n × E n =>
        ENNReal.ofReal (u p.2 ^ 2) *
          ENNReal.ofReal ((η k p.1 - η k p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((n : ℝ) + β)) :=
      (ENNReal.measurable_ofReal.comp ((hu_meas.comp measurable_snd).pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp
          ((((measurable_const.sub (cutoff_continuous n R).measurable).comp measurable_fst).sub
            ((measurable_const.sub (cutoff_continuous n R).measurable).comp measurable_snd)
            |>.pow_const 2).div
            ((continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)))
    have hterm2 :
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (u y ^ 2) *
          ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume ≤
        ((C1 + C2) * ENNReal.ofReal (R ^ (-β))) * uL2 := by
      rw [lintegral_lintegral_swap hterm2_meas.aemeasurable]
      calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (u y ^ 2) *
              ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume
          = ∫⁻ y, ENNReal.ofReal (u y ^ 2) *
              ∫⁻ x, ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume := by
            congr 1; funext y
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ y, ENNReal.ofReal (u y ^ 2) * ((C1 + C2) * ENNReal.ofReal (R ^ (-β))) ∂volume :=
            lintegral_mono fun y => mul_le_mul_right (hη_int y) _
        _ = ((C1 + C2) * ENNReal.ofReal (R ^ (-β))) * uL2 := by
            simp only [uL2]
            rw [lintegral_mul_const' _ _
              (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hC1_lt, hC2_lt⟩) ENNReal.ofReal_lt_top).ne,
              mul_comm]
    have hterm1_y : ∀ x : E n, Measurable fun y : E n =>
        2 * (ENNReal.ofReal (η k x ^ 2) *
          ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) := fun x =>
      measurable_const.mul (measurable_const.mul (ENNReal.measurable_ofReal.comp
        (((measurable_const.sub hu_meas).pow_const 2).div
          ((continuous_norm.measurable.comp
            (continuous_const.sub continuous_id).measurable).pow_const _))))
    have hterm1_x : Measurable fun x : E n => 2 * (ENNReal.ofReal (η k x ^ 2) * G x) :=
      measurable_const.mul ((ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (cutoff_continuous n R).measurable).pow_const 2)).mul hG_meas)
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            (((u - fun z => cutoff n R z * u z) x - (u - fun z => cutoff n R z * u z) y) ^ 2 /
              ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume
        ≤ ∫⁻ x, ∫⁻ y, (2 * (ENNReal.ofReal (η k x ^ 2) *
              ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))) +
            2 * (ENNReal.ofReal (u y ^ 2) *
              ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)))) ∂volume ∂volume :=
          lintegral_mono fun x => lintegral_mono fun y => hpt x y
      _ = ∫⁻ x, (2 * (ENNReal.ofReal (η k x ^ 2) * G x) +
            2 * ∫⁻ y, ENNReal.ofReal (u y ^ 2) *
              ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume) ∂volume := by
          congr 1; funext x
          rw [lintegral_add_left (hterm1_y x), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp)]
      _ = 2 * ∫⁻ x, ENNReal.ofReal (η k x ^ 2) * G x ∂volume +
          2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (u y ^ 2) *
            ENNReal.ofReal ((η k x - η k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume := by
          rw [lintegral_add_left hterm1_x, lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * ∫⁻ x, ENNReal.ofReal (η k x ^ 2) * G x ∂volume +
          2 * (((C1 + C2) * ENNReal.ofReal (R ^ (-β))) * uL2) := by gcongr
      _ = 2 * ∫⁻ x, ENNReal.ofReal (η k x ^ 2) * G x ∂volume +
          2 * ((C1 + C2) * ENNReal.ofReal (R ^ (-β))) * uL2 := by ring
  have hL2_eq : ∫⁻ x : E n, ENNReal.ofReal ((u x - cutoff n R x * u x) ^ 2) ∂volume =
      ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2 * u x ^ 2) ∂volume := by
    congr 1; funext x; congr 1
    unfold η
    change (u x - cutoff n R x * u x) ^ 2 = (1 - cutoff n R x) ^ 2 * u x ^ 2
    ring
  refine ⟨R, hR_pos, ?_⟩
  calc E_form n β (u - fun x => cutoff n R x * u x) +
          ∫⁻ x : E n, ENNReal.ofReal ((u x - cutoff n R x * u x) ^ 2) ∂volume
      ≤ (2 * ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2) * G x ∂volume +
          2 * ((C1 + C2) * ENNReal.ofReal (R ^ (-β))) * uL2) +
          ∫⁻ x : E n, ENNReal.ofReal (η k x ^ 2 * u x ^ 2) ∂volume := by
        rw [hL2_eq]; exact add_le_add_left hE_bound _
    _ ≤ ENNReal.ofReal (ε / 2) := hk k le_rfl
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

private lemma moll_approx_compact (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    {u0 : E n → ℝ} (hu0_meas : Measurable u0) (hu0_l2 : MemLp u0 2 volume)
    (hu0_E : E_form n β u0 < ⊤) {R : ℝ} (hu0_supp : ∀ x, R < ‖x‖ → u0 x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ F_dom n β, HasCompactSupport v ∧ Continuous v ∧
      E_form n β (u0 - v) + ∫⁻ x : E n, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume <
        ENNReal.ofReal ε := by
  have hu0_sq_int : Integrable (fun x : E n => u0 x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hu0_l2.aestronglyMeasurable).mp hu0_l2
  have hu0_int : Integrable u0 volume := by
    have hK_fin : volume (closedBall (0 : E n) R) < ⊤ := measure_closedBall_lt_top
    have hind : Integrable ((closedBall (0 : E n) R).indicator fun _ => (1 : ℝ)) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator isClosed_closedBall.measurableSet
    refine (hu0_sq_int.add hind).mono' hu0_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ closedBall (0 : E n) R
    · rw [indicator_of_mem hx]
      nlinarith [sq_nonneg (|u0 x| - 1), sq_abs (u0 x)]
    · rw [mem_closedBall, dist_zero_right, not_le] at hx
      rw [hu0_supp x hx, abs_zero]
      have : 0 ≤ (closedBall (0 : E n) R).indicator (fun _ => (1 : ℝ)) x :=
        indicator_nonneg (fun _ _ => zero_le_one) x
      nlinarith [sq_nonneg (u0 x)]
  have htE := E_form_translation_tendsto n hn hu0_meas hu0_E
  have htL2 := l2_translation_tendsto n hu0_l2
  have hε4 : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  have hevE := (ENNReal.tendsto_nhds_zero.mp htE) (ENNReal.ofReal (ε / 4)) hε4
  have hevL2 := (ENNReal.tendsto_nhds_zero.mp htL2) (ENNReal.ofReal (ε / 4)) hε4
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp hevE
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp hevL2
  let δ : ℝ := min δ1 δ2 / 2
  have hδ_pos : 0 < δ := by positivity
  let v : E n → ℝ := mollConv n δ u0
  have hv_supp : HasCompactSupport v := mollConv_hasCompactSupport n hδ_pos hu0_supp
  obtain ⟨Lv, hLv, hv_lip⟩ := mollConv_lipschitz n hδ_pos hu0_int
  have hv_cont : Continuous v := by
    rw [Metric.continuous_iff]
    intro x r hr
    refine ⟨r / (Lv + 1), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy
    rw [Real.dist_eq]
    calc |v y - v x| ≤ Lv * ‖y - x‖ := hv_lip y x
      _ ≤ (Lv + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (Lv + 1) * (r / (Lv + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = r := by field_simp
  have hv_F : v ∈ F_dom n β := lipschitz_compact_mem_F_dom n hn hβ0 hβ2 hv_cont hv_supp hLv hv_lip
  let M : ℝ := (∫ z : E n, tentRaw n δ z ∂volume)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (tentRaw_integral_pos n hδ_pos).le
  have hint_moll_u0_sq : ∀ x : E n,
      Integrable (fun z : E n => moll n δ z * u0 (x - z) ^ 2) volume := fun x => by
    have hshift : Integrable (fun z : E n => u0 (x - z) ^ 2) volume :=
      hu0_sq_int.comp_sub_left x
    refine (hshift.const_mul M).mono'
      (((moll_continuous n δ).measurable.mul
        ((hu0_meas.comp (measurable_const.sub measurable_id)).pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (moll_nonneg n hδ_pos z) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (moll_le n hδ_pos z) (sq_nonneg _)
  have hint_moll_u0 : ∀ x : E n,
      Integrable (fun z : E n => moll n δ z * u0 (x - z)) volume := fun x => by
    refine ((hint_moll_u0_sq x).add (moll_integrable n hδ_pos)).mono'
      (((moll_continuous n δ).measurable.mul
        (hu0_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moll_nonneg n hδ_pos z)]
    have h1 : |u0 (x - z)| ≤ u0 (x - z) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|u0 (x - z)| - 1), sq_abs (u0 (x - z))]
    nlinarith [moll_nonneg n hδ_pos z]
  have hv_sub_eq : ∀ x : E n, v x - u0 x = ∫ z : E n, moll n δ z * (u0 (x - z) - u0 x) ∂volume := by
    intro x
    have h1 : (fun z : E n => moll n δ z * (u0 (x - z) - u0 x)) =
        fun z => moll n δ z * u0 (x - z) - u0 x * moll n δ z := by funext z; ring
    rw [h1, integral_sub (hint_moll_u0 x) ((moll_integrable n hδ_pos).const_mul (u0 x)),
      integral_const_mul, moll_integral n hδ_pos, mul_one]
    rfl
  have hL2_pt : ∀ x : E n,
      ENNReal.ofReal ((u0 x - v x) ^ 2) ≤
        ∫⁻ z : E n, ENNReal.ofReal (moll n δ z) *
          ENNReal.ofReal ((u0 (x - z) - u0 x) ^ 2) ∂volume := by
    intro x
    have hg1 : Integrable (fun z : E n => moll n δ z * (u0 (x - z) - u0 x)) volume := by
      have h1 : (fun z : E n => moll n δ z * (u0 (x - z) - u0 x)) =
          fun z => moll n δ z * u0 (x - z) - u0 x * moll n δ z := by funext z; ring
      rw [h1]
      exact (hint_moll_u0 x).sub ((moll_integrable n hδ_pos).const_mul (u0 x))
    have hg2 : Integrable (fun z : E n => moll n δ z * (u0 (x - z) - u0 x) ^ 2) volume := by
      have hm_g2 : Measurable fun z : E n => moll n δ z * (u0 (x - z) - u0 x) ^ 2 :=
        (moll_continuous n δ).measurable.mul
          (((hu0_meas.comp (measurable_const.sub measurable_id)).sub measurable_const).pow_const 2)
      refine (((hint_moll_u0_sq x).const_mul 2).add
        ((moll_integrable n hδ_pos).const_mul (2 * u0 x ^ 2))).mono'
        hm_g2.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (moll_nonneg n hδ_pos z) (sq_nonneg _))]
      have hsq : (u0 (x - z) - u0 x) ^ 2 ≤ 2 * u0 (x - z) ^ 2 + 2 * u0 x ^ 2 := by
        nlinarith [sq_nonneg (u0 (x - z) + u0 x)]
      nlinarith [moll_nonneg n hδ_pos z]
    have hjen := moll_jensen_sq n hδ_pos hg1 hg2
    rw [← hv_sub_eq x, show (v x - u0 x) ^ 2 = (u0 x - v x) ^ 2 by ring] at hjen
    calc ENNReal.ofReal ((u0 x - v x) ^ 2)
        ≤ ENNReal.ofReal (∫ z : E n, moll n δ z * (u0 (x - z) - u0 x) ^ 2 ∂volume) :=
          ENNReal.ofReal_le_ofReal hjen
      _ = ∫⁻ z : E n, ENNReal.ofReal (moll n δ z * (u0 (x - z) - u0 x) ^ 2) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hg2
            (ae_of_all _ fun z => mul_nonneg (moll_nonneg n hδ_pos z) (sq_nonneg _))
      _ = ∫⁻ z : E n, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal ((u0 (x - z) - u0 x) ^ 2) ∂volume := by
          congr 1; funext z; rw [ENNReal.ofReal_mul (moll_nonneg n hδ_pos z)]
  have hL2_bound : ∫⁻ x : E n, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume ≤
      ENNReal.ofReal (ε / 4) := by
    have hm : Measurable fun p : E n × E n =>
        ENNReal.ofReal (moll n δ p.2) * ENNReal.ofReal ((u0 (p.1 - p.2) - u0 p.1) ^ 2) :=
      (ENNReal.measurable_ofReal.comp ((moll_continuous n δ).measurable.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (((hu0_meas.comp (measurable_fst.sub measurable_snd)).sub
            (hu0_meas.comp measurable_fst)).pow_const 2))
    calc ∫⁻ x, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume
        ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal ((u0 (x - z) - u0 x) ^ 2) ∂volume ∂volume := lintegral_mono hL2_pt
      _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal ((u0 (x - z) - u0 x) ^ 2) ∂volume ∂volume :=
          lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ z, ENNReal.ofReal (moll n δ z) *
            ∫⁻ x, ENNReal.ofReal ((u0 (x - z) - u0 x) ^ 2) ∂volume ∂volume := by
          congr 1; funext z; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z, ENNReal.ofReal (moll n δ z) * ENNReal.ofReal (ε / 4) ∂volume := by
          refine lintegral_mono fun z => ?_
          by_cases hz : δ ≤ ‖z‖
          · rw [moll_eq_zero_of_norm_ge n hδ_pos hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · push Not at hz
            have hz2 : dist z 0 < δ2 := by
              rw [dist_zero_right]
              have : δ < δ2 := by unfold δ; linarith [min_le_right δ1 δ2]
              linarith
            exact mul_le_mul_right (hδ2 hz2) _
      _ = ENNReal.ofReal (ε / 4) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, moll_lintegral n hδ_pos, one_mul]
  have hE_pt : ∀ x y : E n,
      ENNReal.ofReal (((u0 - v) x - (u0 - v) y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ≤
        ∫⁻ z : E n, ENNReal.ofReal (moll n δ z) *
          ENNReal.ofReal (((u0 (x - z) - u0 x) - (u0 (y - z) - u0 y)) ^ 2 /
            ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume := by
    intro x y
    let g : E n → ℝ := fun z => (u0 (x - z) - u0 x) - (u0 (y - z) - u0 y)
    have hg1 : Integrable (fun z : E n => moll n δ z * g z) volume := by
      have h1 : (fun z : E n => moll n δ z * g z) =
          fun z => (moll n δ z * u0 (x - z) - moll n δ z * u0 (y - z)) -
            (u0 x - u0 y) * moll n δ z := by funext z; simp only [g]; ring
      rw [h1]
      exact ((hint_moll_u0 x).sub (hint_moll_u0 y)).sub
        ((moll_integrable n hδ_pos).const_mul (u0 x - u0 y))
    have hg2 : Integrable (fun z : E n => moll n δ z * g z ^ 2) volume := by
      have hm_g : Measurable g :=
        ((hu0_meas.comp (measurable_const.sub measurable_id)).sub measurable_const).sub
          ((hu0_meas.comp (measurable_const.sub measurable_id)).sub measurable_const)
      refine ((((hint_moll_u0_sq x).const_mul 4).add ((hint_moll_u0_sq y).const_mul 4)).add
        ((moll_integrable n hδ_pos).const_mul (2 * (u0 x - u0 y) ^ 2))).mono'
        ((moll_continuous n δ).measurable.mul (hm_g.pow_const 2)).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (moll_nonneg n hδ_pos z) (sq_nonneg _))]
      have hsq : g z ^ 2 ≤ 4 * u0 (x - z) ^ 2 + 4 * u0 (y - z) ^ 2 + 2 * (u0 x - u0 y) ^ 2 := by
        simp only [g]
        have h1 : ((u0 (x - z) - u0 (y - z)) - (u0 x - u0 y)) ^ 2 ≤
            2 * (u0 (x - z) - u0 (y - z)) ^ 2 + 2 * (u0 x - u0 y) ^ 2 := by
          nlinarith [sq_nonneg ((u0 (x - z) - u0 (y - z)) + (u0 x - u0 y))]
        have h2 : (u0 (x - z) - u0 (y - z)) ^ 2 ≤ 2 * u0 (x - z) ^ 2 + 2 * u0 (y - z) ^ 2 := by
          nlinarith [sq_nonneg (u0 (x - z) + u0 (y - z))]
        have h3 : (u0 (x - z) - u0 x) - (u0 (y - z) - u0 y) =
            (u0 (x - z) - u0 (y - z)) - (u0 x - u0 y) := by ring
        rw [h3]; linarith
      nlinarith [moll_nonneg n hδ_pos z]
    have hint_eq : ∫ z : E n, moll n δ z * g z ∂volume = (v x - u0 x) - (v y - u0 y) := by
      have h1 : (fun z : E n => moll n δ z * g z) =
          fun z => moll n δ z * (u0 (x - z) - u0 x) - moll n δ z * (u0 (y - z) - u0 y) := by
        funext z; simp only [g]; ring
      have ha : Integrable (fun z : E n => moll n δ z * (u0 (x - z) - u0 x)) volume := by
        have h2 : (fun z : E n => moll n δ z * (u0 (x - z) - u0 x)) =
            fun z => moll n δ z * u0 (x - z) - u0 x * moll n δ z := by funext z; ring
        rw [h2]; exact (hint_moll_u0 x).sub ((moll_integrable n hδ_pos).const_mul (u0 x))
      have hb : Integrable (fun z : E n => moll n δ z * (u0 (y - z) - u0 y)) volume := by
        have h2 : (fun z : E n => moll n δ z * (u0 (y - z) - u0 y)) =
            fun z => moll n δ z * u0 (y - z) - u0 y * moll n δ z := by funext z; ring
        rw [h2]; exact (hint_moll_u0 y).sub ((moll_integrable n hδ_pos).const_mul (u0 y))
      rw [h1, integral_sub ha hb, ← hv_sub_eq x, ← hv_sub_eq y]
    have hjen := moll_jensen_sq n hδ_pos hg1 hg2
    rw [hint_eq, show ((v x - u0 x) - (v y - u0 y)) ^ 2 = ((u0 - v) x - (u0 - v) y) ^ 2 by
      simp only [Pi.sub_apply]; ring] at hjen
    have hdiv := div_le_div_of_nonneg_right hjen (by positivity : 0 ≤ ‖x - y‖ ^ ((n : ℝ) + β))
    rw [← integral_div] at hdiv
    calc ENNReal.ofReal (((u0 - v) x - (u0 - v) y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β))
        ≤ ENNReal.ofReal (∫ z : E n, moll n δ z * g z ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β) ∂volume) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ∫⁻ z : E n, ENNReal.ofReal (moll n δ z * g z ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal (hg2.div_const _)
            (ae_of_all _ fun z => div_nonneg (mul_nonneg (moll_nonneg n hδ_pos z) (sq_nonneg _))
              (by positivity))
      _ = ∫⁻ z : E n, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal (g z ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume := by
          congr 1; funext z
          rw [mul_div_assoc, ENNReal.ofReal_mul (moll_nonneg n hδ_pos z)]
  have hE_bound : E_form n β (u0 - v) ≤ ENNReal.ofReal (ε / 4) := by
    unfold E_form
    have hm1 : ∀ x : E n, Measurable fun p : E n × E n =>
        ENNReal.ofReal (moll n δ p.2) *
          ENNReal.ofReal (((u0 (x - p.2) - u0 x) - (u0 (p.1 - p.2) - u0 p.1)) ^ 2 /
            ‖x - p.1‖ ^ ((n : ℝ) + β)) := fun x =>
      (ENNReal.measurable_ofReal.comp ((moll_continuous n δ).measurable.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (((((hu0_meas.comp (measurable_const.sub measurable_snd)).sub measurable_const).sub
            ((hu0_meas.comp (measurable_fst.sub measurable_snd)).sub
              (hu0_meas.comp measurable_fst))).pow_const 2).div
            ((continuous_norm.measurable.comp (measurable_const.sub measurable_fst)).pow_const _)))
    have hm2 : Measurable fun p : E n × E n =>
        ∫⁻ y : E n, ENNReal.ofReal (moll n δ p.2) *
          ENNReal.ofReal (((u0 (p.1 - p.2) - u0 p.1) - (u0 (y - p.2) - u0 y)) ^ 2 /
            ‖p.1 - y‖ ^ ((n : ℝ) + β)) ∂volume := by
      have h3 : Measurable fun q : (E n × E n) × E n =>
          ENNReal.ofReal (moll n δ q.1.2) *
            ENNReal.ofReal (((u0 (q.1.1 - q.1.2) - u0 q.1.1) - (u0 (q.2 - q.1.2) - u0 q.2)) ^ 2 /
              ‖q.1.1 - q.2‖ ^ ((n : ℝ) + β)) :=
        (ENNReal.measurable_ofReal.comp
          ((moll_continuous n δ).measurable.comp (measurable_snd.comp measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp
            (((((hu0_meas.comp ((measurable_fst.comp measurable_fst).sub
                  (measurable_snd.comp measurable_fst))).sub
                (hu0_meas.comp (measurable_fst.comp measurable_fst))).sub
              ((hu0_meas.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))).sub
                (hu0_meas.comp measurable_snd))).pow_const 2).div
              ((continuous_norm.measurable.comp
                ((measurable_fst.comp measurable_fst).sub measurable_snd)).pow_const _)))
      exact h3.lintegral_prod_right'
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            (((u0 - v) x - (u0 - v) y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume
        ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal (((u0 (x - z) - u0 x) - (u0 (y - z) - u0 y)) ^ 2 /
              ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume ∂volume :=
          lintegral_mono fun x => lintegral_mono fun y => hE_pt x y
      _ = ∫⁻ x, ∫⁻ z, ∫⁻ y, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal (((u0 (x - z) - u0 x) - (u0 (y - z) - u0 y)) ^ 2 /
              ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume ∂volume := by
          congr 1; funext x; exact lintegral_lintegral_swap (hm1 x).aemeasurable
      _ = ∫⁻ z, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll n δ z) *
            ENNReal.ofReal (((u0 (x - z) - u0 x) - (u0 (y - z) - u0 y)) ^ 2 /
              ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume ∂volume :=
          lintegral_lintegral_swap hm2.aemeasurable
      _ = ∫⁻ z, ENNReal.ofReal (moll n δ z) *
            E_form n β (fun x => u0 (x - z) - u0 x) ∂volume := by
          congr 1; funext z
          unfold E_form
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; funext x
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z, ENNReal.ofReal (moll n δ z) * ENNReal.ofReal (ε / 4) ∂volume := by
          refine lintegral_mono fun z => ?_
          by_cases hz : δ ≤ ‖z‖
          · rw [moll_eq_zero_of_norm_ge n hδ_pos hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · push Not at hz
            have hz1 : dist z 0 < δ1 := by
              rw [dist_zero_right]
              have : δ < δ1 := by unfold δ; linarith [min_le_left δ1 δ2]
              linarith
            exact mul_le_mul_right (hδ1 hz1) _
      _ = ENNReal.ofReal (ε / 4) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, moll_lintegral n hδ_pos, one_mul]
  refine ⟨v, hv_F, hv_supp, hv_cont, ?_⟩
  calc E_form n β (u0 - v) + ∫⁻ x, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume
      ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := add_le_add hE_bound hL2_bound
    _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

end OMA.P_mo_179729

open MeasureTheory Filter Topology Set Metric OMA.S_mo_179729 OMA.P_mo_179729
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_179729.main := by
  intro n hn β hβ0 hβ2
  constructor
  · intro f hf_supp hf_cont ε hε
    have huc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by linarith)
    let δ' : ℝ := δ / 2
    have hδ'_pos : 0 < δ' := by positivity
    let v : EuclideanSpace ℝ (Fin n) → ℝ := mollConv n δ' f
    obtain ⟨R, hR_sub⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let R' : ℝ := max R 0
    have hf_zero : ∀ x : EuclideanSpace ℝ (Fin n), R' < ‖x‖ → f x = 0 := by
      intro x hx
      by_contra hne
      have hmem : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR_sub (subset_tsupport f hne)
      rw [mem_closedBall, dist_zero_right] at hmem
      linarith [le_max_left R 0]
    have hv_supp : HasCompactSupport v := mollConv_hasCompactSupport n hδ'_pos hf_zero
    have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
    obtain ⟨Lv, hLv, hv_lip⟩ := mollConv_lipschitz n hδ'_pos hf_int
    have hv_cont : Continuous v := by
      rw [Metric.continuous_iff]
      intro x r hr
      refine ⟨r / (Lv + 1), by positivity, fun y hy => ?_⟩
      rw [dist_eq_norm] at hy
      rw [Real.dist_eq]
      calc |v y - v x| ≤ Lv * ‖y - x‖ := hv_lip y x
        _ ≤ (Lv + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
        _ < (Lv + 1) * (r / (Lv + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
        _ = r := by field_simp
    have hv_F : v ∈ F_dom n β :=
      lipschitz_compact_mem_F_dom n hn hβ0 hβ2 hv_cont hv_supp hLv hv_lip
    refine ⟨v, hv_F, hv_supp, hv_cont, fun x => ?_⟩
    have hint1 : Integrable (fun z => moll n δ' z * f (x - z)) volume := by
      obtain ⟨Mf, hMf⟩ := hf_supp.exists_bound_of_continuous hf_cont
      have hcont : Continuous fun z : E n => moll n δ' z * f (x - z) :=
        (moll_continuous n δ').mul (hf_cont.comp (continuous_const.sub continuous_id))
      refine ((moll_integrable n hδ'_pos).const_mul Mf).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (moll_nonneg n hδ'_pos z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMf (x - z)) (moll_nonneg n hδ'_pos z)
    have hdiff : v x - f x = ∫ z, moll n δ' z * (f (x - z) - f x) ∂volume := by
      have h1 : (fun z => moll n δ' z * (f (x - z) - f x)) =
          fun z => moll n δ' z * f (x - z) - f x * moll n δ' z := by funext z; ring
      rw [h1, integral_sub hint1 ((moll_integrable n hδ'_pos).const_mul (f x)),
        integral_const_mul, moll_integral n hδ'_pos, mul_one]
      rfl
    rw [abs_sub_comm, hdiff]
    calc |∫ z, moll n δ' z * (f (x - z) - f x) ∂volume|
        ≤ ∫ z, |moll n δ' z * (f (x - z) - f x)| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ z, (ε / 2) * moll n δ' z ∂volume := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            ((moll_integrable n hδ'_pos).const_mul (ε / 2)) (ae_of_all _ fun z => ?_)
          dsimp only
          by_cases hz : δ' ≤ ‖z‖
          · rw [moll_eq_zero_of_norm_ge n hδ'_pos hz]; simp
          · push Not at hz
            rw [abs_mul, abs_of_nonneg (moll_nonneg n hδ'_pos z), mul_comm]
            have hdist : dist (x - z) x < δ := by
              rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg]
              unfold δ' at hz; linarith
            have hlt : |f (x - z) - f x| < ε / 2 := by simpa [Real.dist_eq] using hδ hdist
            exact mul_le_mul_of_nonneg_right hlt.le (moll_nonneg n hδ'_pos z)
      _ = ε / 2 := by rw [integral_const_mul, moll_integral n hδ'_pos, mul_one]
      _ < ε := by linarith
  · intro u hu ε hε
    obtain ⟨hu_l2, hu_E⟩ := hu
    let u' : EuclideanSpace ℝ (Fin n) → ℝ := hu_l2.aestronglyMeasurable.mk u
    have hu'_meas : Measurable u' := hu_l2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu'_ae : u =ᵐ[volume] u' := hu_l2.aestronglyMeasurable.ae_eq_mk
    have hu'_l2 : MemLp u' 2 volume := hu_l2.ae_eq hu'_ae
    have hu'_E : E_form n β u' < ⊤ := by rwa [← E_form_congr_ae n β hu'_ae]
    obtain ⟨R, hR_pos, hcut⟩ :=
      cutoff_approx n hn hβ0 hβ2 hu'_meas hu'_l2 hu'_E (ε := ε ^ 2 / 4) (by positivity)
    let u0 : EuclideanSpace ℝ (Fin n) → ℝ := fun x => cutoff n R x * u' x
    have hu0_meas : Measurable u0 := (cutoff_continuous n R).measurable.mul hu'_meas
    have hu0_l2 : MemLp u0 2 volume := by
      have hmeas : AEStronglyMeasurable u0 volume := hu0_meas.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have hsq : Integrable (fun x => ‖u' x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hu'_l2.aestronglyMeasurable).mp hu'_l2
      refine hsq.mono' (hmeas.norm.pow 2) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs,
        show u0 x = cutoff n R x * u' x by rfl, abs_mul, mul_pow,
        abs_of_nonneg (cutoff_nonneg n R x)]
      have hc : cutoff n R x ^ 2 ≤ 1 := by
        nlinarith [cutoff_nonneg n R x, cutoff_le_one n R x]
      nlinarith [sq_nonneg (|u' x|)]
    have hu0_E : E_form n β u0 < ⊤ := by
      have heq : u0 = u' + (-(u' - u0)) := by funext x; simp [u0]
      have hneg : E_form n β (-(u' - u0)) = E_form n β (u' - u0) := by
        unfold E_form; congr 1; funext x; congr 1; funext y; congr 1
        simp only [Pi.neg_apply, Pi.sub_apply]; ring
      have hcut_lt : E_form n β (u' - u0) < ⊤ :=
        lt_of_le_of_lt le_self_add (lt_trans hcut ENNReal.ofReal_lt_top)
      calc E_form n β u0 = E_form n β (u' + (-(u' - u0))) := by nth_rw 1 [heq]
        _ ≤ 2 * E_form n β u' + 2 * E_form n β (-(u' - u0)) := E_form_add_le n β hu'_meas
        _ = 2 * E_form n β u' + 2 * E_form n β (u' - u0) := by rw [hneg]
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by simp) hu'_E, ENNReal.mul_lt_top (by simp) hcut_lt⟩
    have hu0_supp : ∀ x : EuclideanSpace ℝ (Fin n), 2 * R < ‖x‖ → u0 x = 0 := fun x hx => by
      simp [u0, cutoff_eq_zero n hR_pos hx.le]
    obtain ⟨v, hv_F, hv_supp, hv_cont, hmoll⟩ :=
      moll_approx_compact n hn hβ0 hβ2 hu0_meas hu0_l2 hu0_E (R := 2 * R)
        hu0_supp (ε := ε ^ 2 / 4) (by positivity)
    refine ⟨v, hv_F, hv_supp, hv_cont, ?_⟩
    have hE_eq : E_form n β (u - v) = E_form n β (u' - v) :=
      E_form_congr_ae n β (hu'_ae.mono fun x hx => by simp [hx])
    have hL2_eq : ∫⁻ x, ENNReal.ofReal ((u x - v x) ^ 2) ∂volume =
        ∫⁻ x, ENNReal.ofReal ((u' x - v x) ^ 2) ∂volume :=
      lintegral_congr_ae (hu'_ae.mono fun x hx => by simp [hx])
    rw [hE_eq, hL2_eq]
    have hsplit_fn : u' - v = (u' - u0) + (u0 - v) := by funext x; simp
    have hE_tri : E_form n β (u' - v) ≤ 2 * E_form n β (u' - u0) + 2 * E_form n β (u0 - v) := by
      rw [hsplit_fn]; exact E_form_add_le n β (hu'_meas.sub hu0_meas)
    have hL2_tri : ∫⁻ x, ENNReal.ofReal ((u' x - v x) ^ 2) ∂volume ≤
        2 * ∫⁻ x, ENNReal.ofReal ((u' x - u0 x) ^ 2) ∂volume +
        2 * ∫⁻ x, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume := by
      simpa [sub_add_sub_cancel] using
        l2_add_le n (hu'_meas.sub hu0_meas) (b := fun x => u0 x - v x)
    calc E_form n β (u' - v) + ∫⁻ x, ENNReal.ofReal ((u' x - v x) ^ 2) ∂volume
        ≤ (2 * E_form n β (u' - u0) + 2 * E_form n β (u0 - v)) +
          (2 * ∫⁻ x, ENNReal.ofReal ((u' x - u0 x) ^ 2) ∂volume +
            2 * ∫⁻ x, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume) := add_le_add hE_tri hL2_tri
      _ = 2 * (E_form n β (u' - u0) + ∫⁻ x, ENNReal.ofReal ((u' x - u0 x) ^ 2) ∂volume) +
          2 * (E_form n β (u0 - v) + ∫⁻ x, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume) := by ring
      _ < 2 * ENNReal.ofReal (ε ^ 2 / 4) + 2 * ENNReal.ofReal (ε ^ 2 / 4) := by
          have h1 : 2 * (E_form n β (u' - u0) + ∫⁻ x, ENNReal.ofReal ((u' x - u0 x) ^ 2) ∂volume) <
              2 * ENNReal.ofReal (ε ^ 2 / 4) :=
            ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hcut
          have h2 : 2 * (E_form n β (u0 - v) + ∫⁻ x, ENNReal.ofReal ((u0 x - v x) ^ 2) ∂volume) <
              2 * ENNReal.ofReal (ε ^ 2 / 4) :=
            ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hmoll
          exact ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (ε ^ 2) := by
          have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2e, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
