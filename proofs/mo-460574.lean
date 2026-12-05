import OMAStatements.S_mo_460574
import Mathlib

namespace OMA.W97

open Real Filter Topology

lemma rp_eq {a b : ℝ} (t : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    a ^ (1 - t) * b ^ t = a * (b / a) ^ t := by
  rw [Real.div_rpow hb ha.le, Real.rpow_sub ha, Real.rpow_one]
  have : 0 < a ^ t := Real.rpow_pos_of_pos ha t
  field_simp

lemma termM {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (a - a ^ (1 - t) * b ^ t) / t ≤ (a - a ^ (1 - s) * b ^ s) / s := by
  rcases ha.eq_or_lt with h | ha
  · subst h
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp
  rw [rp_eq t ha hb, rp_eq s ha hb]
  set z := b / a with hz
  have hz0 : 0 ≤ z := div_nonneg hb ha.le
  have htpos : 0 < t := lt_of_lt_of_le hs hst
  set u := z ^ t with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hz0 t
  have hzs : z ^ s = u ^ (s / t) := by
    rw [hu, ← Real.rpow_mul hz0]
    congr 1
    field_simp
  have hB := rpow_one_add_le_one_add_mul_self (s := u - 1) (by linarith)
    (p := s / t) (div_nonneg hs.le htpos.le) ((div_le_one htpos).mpr hst)
  rw [show 1 + (u - 1) = u by ring] at hB
  rw [hzs, div_le_div_iff₀ htpos hs]
  have h1 : t * u ^ (s / t) ≤ t * (1 + s / t * (u - 1)) :=
    mul_le_mul_of_nonneg_left hB htpos.le
  have h2 : t * (1 + s / t * (u - 1)) = t + s * (u - 1) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans_eq h2) ha.le]

lemma termKL {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (ht0 : 0 < t)
    (ht1 : t < 1) : (a - a ^ (1 - t) * b ^ t) / t ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | ha
  · subst h
    rw [Real.zero_rpow (by linarith)]
    simp
  have hb : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · exact absurd (hab h.symm) ha.ne'
    · exact h
  rw [rp_eq t ha hb.le]
  have hz : 0 < b / a := div_pos hb ha
  have hexp : 1 + t * Real.log (b / a) ≤ (b / a) ^ t := by
    rw [Real.rpow_def_of_pos hz]
    have := Real.add_one_le_exp (Real.log (b / a) * t)
    linarith [mul_comm t (Real.log (b / a))]
  have hlog : Real.log (a / b) = - Real.log (b / a) := by
    rw [show a / b = (b / a)⁻¹ by rw [inv_div], Real.log_inv]
  rw [hlog, div_le_iff₀ ht0]
  nlinarith [mul_le_mul_of_nonneg_left hexp ha.le]

lemma termLim {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun t => (p - p ^ (1 - t) * q ^ t) / t) (𝓝[>] 0) (𝓝 (p * Real.log (p / q))) := by
  have hz : 0 < q / p := div_pos hq hp
  have hd := (Real.hasStrictDerivAt_const_rpow hz 0).hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add, Real.rpow_zero, one_mul, smul_eq_mul] at hd
  have hlog : p * Real.log (p / q) = -p * Real.log (q / p) := by
    rw [show p / q = (q / p)⁻¹ by rw [inv_div], Real.log_inv]; ring
  rw [hlog]
  refine (hd.const_mul (-p)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [rp_eq t hp hq.le]
  have : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

end OMA.W97

namespace OMA.W97

open Real Filter Topology OMA.S_mo_460574

noncomputable def rdLow {n : ℕ} (t : ℝ) (p q : Fin n → ℝ) : ℝ := (1 - powerSum (1 - t) p q) / t

noncomputable def tm (t a b : ℝ) : ℝ := (a - a ^ (1 - t) * b ^ t) / t

lemma rdLow_eq {n : ℕ} (t : ℝ) {p q : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    rdLow t p q = ∑ i, tm t (p i) (q i) := by
  unfold rdLow tm powerSum
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp]
  simp only [sub_sub_cancel]

lemma rdLow_anti {n : ℕ} {s t : ℝ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    rdLow t p q ≤ rdLow s p q := by
  rw [rdLow_eq t hp.2, rdLow_eq s hp.2]
  exact Finset.sum_le_sum fun i _ => termM (hp.1 i) (hq.1 i) hs hst ht

lemma rdLow_le_KL {n : ℕ} {t : ℝ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hac : ∀ i, q i = 0 → p i = 0) (ht0 : 0 < t) (ht : t < 1) :
    rdLow t p q ≤ ∑ i, p i * Real.log (p i / q i) := by
  rw [rdLow_eq t hp.2]
  exact Finset.sum_le_sum fun i _ => termKL (hp.1 i) (hq.1 i) (hac i) ht0 ht

lemma KL_le_renyi {n : ℕ} {α : ℝ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hac : ∀ i, q i = 0 → p i = 0) (hα : 1 < α) :
    ∑ i, p i * Real.log (p i / q i) ≤ 1 / (α - 1) * Real.log (powerSum α p q) := by
  set z : Fin n → ℝ := fun i => (p i / q i) ^ (α - 1) with hzdef
  have hS : powerSum α p q = ∑ i, p i * z i := by
    unfold powerSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hp.1 i).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]; simp
    · have hqi : 0 < q i := by
        rcases (hq.1 i).eq_or_lt with h' | h'
        · exact absurd (hac i h'.symm) h.ne'
        · exact h'
      simp only [hzdef]
      rw [Real.div_rpow h.le hqi.le, Real.rpow_sub_one h.ne', show 1 - α = -(α - 1) by ring,
        Real.rpow_neg hqi.le]
      have : 0 < q i ^ (α - 1) := Real.rpow_pos_of_pos hqi _
      field_simp
  have hz0 : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ =>
    Real.rpow_nonneg (div_nonneg (hp.1 i) (hq.1 i)) _
  have hG := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) p z
    (fun i _ => hp.1 i) hp.2 hz0
  have hfac : ∀ i, 0 < z i ^ p i ∧
      Real.log (z i ^ p i) = (α - 1) * (p i * Real.log (p i / q i)) := by
    intro i
    rcases (hp.1 i).eq_or_lt with h | h
    · rw [← h]; simp
    · have hqi : 0 < q i := by
        rcases (hq.1 i).eq_or_lt with h' | h'
        · exact absurd (hac i h'.symm) h.ne'
        · exact h'
      have hpq : 0 < p i / q i := div_pos h hqi
      have hzi : 0 < z i := Real.rpow_pos_of_pos hpq _
      refine ⟨Real.rpow_pos_of_pos hzi _, ?_⟩
      rw [Real.log_rpow hzi, hzdef]
      simp only
      rw [Real.log_rpow hpq]
      ring
  have hprod : 0 < ∏ i, z i ^ p i := Finset.prod_pos fun i _ => (hfac i).1
  have hlog : Real.log (∏ i, z i ^ p i) = (α - 1) * ∑ i, p i * Real.log (p i / q i) := by
    rw [Real.log_prod (fun i _ => (hfac i).1.ne'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hfac i).2
  have hle := Real.log_le_log hprod hG
  rw [hlog, ← hS] at hle
  have ha : 0 < α - 1 := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀ ha]
  linarith

lemma powerSum_pos {n : ℕ} {α : ℝ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (h : ∃ i, p i ≠ 0 ∧ q i ≠ 0) : 0 < powerSum α p q := by
  obtain ⟨j, hj1, hj2⟩ := h
  unfold powerSum
  refine Finset.sum_pos' (fun i _ => mul_nonneg (Real.rpow_nonneg (hp.1 i) _)
    (Real.rpow_nonneg (hq.1 i) _)) ⟨j, Finset.mem_univ _, ?_⟩
  exact mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (hp.1 j) (Ne.symm hj1)) _)
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (hq.1 j) (Ne.symm hj2)) _)

lemma low_le_renyi {n : ℕ} {α t : ℝ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (ht0 : 0 < t) (ht : t < 1) (hα : 1 - t ≤ α) :
    ((rdLow t p q : ℝ) : EReal) ≤ renyiDiv α p q := by
  unfold renyiDiv
  split_ifs with h1 h2 h3 h4
  · rw [EReal.coe_le_coe_iff]
    have hS := powerSum_pos (α := α) hp hq h2
    have hA := rdLow_anti hp hq (s := 1 - α) (t := t) (by linarith) (by linarith) ht
    have hB : rdLow (1 - α) p q = (1 - powerSum α p q) / (1 - α) := by
      unfold rdLow; rw [sub_sub_cancel]
    have hL := Real.log_le_sub_one_of_pos hS
    refine hA.trans (hB.le.trans ?_)
    have h1' : 0 < 1 - α := by linarith
    rw [div_le_iff₀ h1', show 1 / (α - 1) = -(1 / (1 - α)) by
      rw [show α - 1 = -(1 - α) by ring, div_neg]]
    have : 1 / (1 - α) * (1 - α) = 1 := by field_simp
    nlinarith
  · exact le_top
  · rw [EReal.coe_le_coe_iff]
    exact rdLow_le_KL hp hq h3 ht0 ht
  · rw [EReal.coe_le_coe_iff]
    exact (rdLow_le_KL hp hq h3 ht0 ht).trans
      (KL_le_renyi hp hq h3 (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h4)))
  · exact le_top

lemma lim_ac {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hac : ∀ i, q i = 0 → p i = 0) :
    Tendsto (fun t => rdLow t p q) (𝓝[>] 0) (𝓝 (∑ i, p i * Real.log (p i / q i))) := by
  simp only [rdLow_eq _ hp.2]
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases (hp.1 i).eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    unfold tm
    rw [Real.zero_rpow (by linarith [ht.2])]
    simp
  · have hqi : 0 < q i := by
      rcases (hq.1 i).eq_or_lt with h' | h'
      · exact absurd (hac i h'.symm) h.ne'
      · exact h'
    exact termLim h hqi

lemma lim_nac {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hac : ¬ ∀ i, q i = 0 → p i = 0) :
    Tendsto (fun t => rdLow t p q) (𝓝[>] 0) atTop := by
  push Not at hac
  obtain ⟨j, hqj, hpj⟩ := hac
  have hpj' : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm hpj)
  set C := ∑ i ∈ Finset.univ.erase j, tm (1 / 2) (p i) (q i)
  have hT : Tendsto (fun t : ℝ => p j * t⁻¹ + C) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hpj' tendsto_inv_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ hT
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  rw [rdLow_eq _ hp.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h1 : tm t (p j) (q j) = p j * t⁻¹ := by
    unfold tm
    rw [hqj, Real.zero_rpow ht.1.ne']
    simp [div_eq_mul_inv]
  rw [h1]
  have hC : C ≤ ∑ i ∈ Finset.univ.erase j, tm t (p i) (q i) :=
    Finset.sum_le_sum fun i _ => termM (hp.1 i) (hq.1 i) ht.1 ht.2.le (by norm_num)
  linarith

end OMA.W97

namespace OMA.W97

open Real Filter Topology OMA.S_mo_460574

lemma termCont {n : ℕ} (J : Finset (Fin n)) (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ))
    (h0 : 0 < x0.1) (h1 : ∀ i ∈ J, x0.2.2 i ≠ 0 ∨ 0 < 1 - x0.1) :
    ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i ∈ J, x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1)) x0 := by
  refine tendsto_finsetSum _ fun i hi => ?_
  have hp : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => x.2.1 i) x0 :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt
  have hq : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => x.2.2 i) x0 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have ha : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => x.1) x0 :=
    continuous_fst.continuousAt
  exact (hp.rpow ha (Or.inr h0)).mul (hq.rpow (continuousAt_const.sub ha) (h1 i hi))

lemma lowCont {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 1) :
    Continuous (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => rdLow t x.2.1 x.2.2) := by
  unfold rdLow powerSum
  refine (continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)).div_const t
  refine Continuous.mul ?_ ?_
  · exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).rpow_const
      fun _ => Or.inr (by linarith)
  · exact ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).rpow_const
      fun _ => Or.inr (by linarith)

end OMA.W97

open Real Filter Topology OMA.S_mo_460574 OMA.W97 in
theorem OMA.solution : type_of% @OMA.S_mo_460574.main := by
  intro n
  rintro ⟨α0, p0, q0⟩ ⟨hα0, hp0, hq0⟩ y hy
  simp only [Set.mem_Ioi] at hα0
  simp only at hy
  set s : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
    Set.Ioi (0 : ℝ) ×ˢ (stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin n)) with hs
  have hmem : ∀ᶠ x in 𝓝[s] (α0, p0, q0), x ∈ s := self_mem_nhdsWithin
  have hnear : ∀ {P : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → Prop},
      (∀ᶠ x in 𝓝 (α0, p0, q0), P x) → ∀ᶠ x in 𝓝[s] (α0, p0, q0), P x :=
    fun h => nhdsWithin_le_nhds h
  have hαev : ∀ {U : Set ℝ}, IsOpen U → α0 ∈ U → ∀ᶠ x in 𝓝[s] (α0, p0, q0), x.1 ∈ U :=
    fun hU h => hnear (continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds h))
  have hcoe : ∀ {g : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ}, ContinuousAt g (α0, p0, q0) →
      y < ((g (α0, p0, q0) : ℝ) : EReal) → ∀ᶠ x in 𝓝[s] (α0, p0, q0), y < ((g x : ℝ) : EReal) :=
    fun hg h => hnear ((continuous_coe_real_ereal.continuousAt.comp hg).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds h))
  by_cases hlt : α0 < 1
  · by_cases hat : ∃ i, p0 i ≠ 0 ∧ q0 i ≠ 0
    · -- continuous case
      obtain ⟨j, hj1, hj2⟩ := hat
      have hS := termCont Finset.univ (α0, p0, q0) hα0 (fun i _ => Or.inr (by simp; linarith))
      have hSpos : 0 < powerSum α0 p0 q0 := powerSum_pos hp0 hq0 ⟨j, hj1, hj2⟩
      have hg : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
          1 / (x.1 - 1) * Real.log (powerSum x.1 x.2.1 x.2.2)) (α0, p0, q0) := by
        refine ContinuousAt.mul ?_ ?_
        · exact continuousAt_const.div (continuous_fst.continuousAt.sub continuousAt_const)
            (by simp; linarith)
        · exact hS.log hSpos.ne'
      have hy' : y < (((1 / (α0 - 1) * Real.log (powerSum α0 p0 q0)) : ℝ) : EReal) := by
        rw [renyiDiv, if_pos hlt, if_pos ⟨j, hj1, hj2⟩] at hy; exact hy
      have hpj : ∀ᶠ x in 𝓝[s] (α0, p0, q0), x.2.1 j ≠ 0 := hnear
        ((((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousAt).eventually_ne hj1)
      have hqj : ∀ᶠ x in 𝓝[s] (α0, p0, q0), x.2.2 j ≠ 0 := hnear
        ((((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousAt).eventually_ne hj2)
      filter_upwards [hcoe hg hy', hαev isOpen_Iio hlt, hpj, hqj] with x h1 h2 h3 h4
      show y < renyiDiv x.1 x.2.1 x.2.2
      rw [renyiDiv, if_pos (show x.1 < 1 from h2), if_pos ⟨j, h3, h4⟩]
      exact h1
    · -- mutually singular, alpha < 1
      push Not at hat
      have hS := termCont Finset.univ (α0, p0, q0) hα0 (fun i _ => Or.inr (by simp; linarith))
      have hS0 : powerSum α0 p0 q0 = 0 := by
        unfold powerSum
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h : p0 i = 0
        · rw [h, Real.zero_rpow hα0.ne']; simp
        · rw [hat i h, Real.zero_rpow (by linarith)]; simp
      obtain ⟨M, hM1, -⟩ := EReal.lt_iff_exists_real_btwn.mp (hy.trans_le le_top)
      set c := max M 0 + 1
      have hev : ∀ᶠ x in 𝓝 (α0, p0, q0), powerSum x.1 x.2.1 x.2.2 < Real.exp (-c) := by
        have := hS.preimage_mem_nhds (Iio_mem_nhds (show powerSum α0 p0 q0 < Real.exp (-c) by
          rw [hS0]; exact Real.exp_pos _))
        exact this
      filter_upwards [hnear hev, hαev isOpen_Iio hlt, hmem] with x h1 h2 h3
      show y < renyiDiv x.1 x.2.1 x.2.2
      rw [renyiDiv, if_pos (show x.1 < 1 from h2)]
      split_ifs with h4
      · have hSp := powerSum_pos (α := x.1) h3.2.1 h3.2.2 h4
        have hlog : Real.log (powerSum x.1 x.2.1 x.2.2) < -c := by
          rw [Real.log_lt_iff_lt_exp hSp]; exact h1
        have hx0 : 0 < x.1 := h3.1
        have h2' : x.1 < 1 := h2
        have hval : -Real.log (powerSum x.1 x.2.1 x.2.2) ≤
            1 / (x.1 - 1) * Real.log (powerSum x.1 x.2.1 x.2.2) := by
          have h1a : 0 < 1 - x.1 := by linarith
          rw [show 1 / (x.1 - 1) * Real.log (powerSum x.1 x.2.1 x.2.2) =
            (-Real.log (powerSum x.1 x.2.1 x.2.2)) / (1 - x.1) by
              rw [show x.1 - 1 = -(1 - x.1) by ring]; field_simp]
          rw [le_div_iff₀ h1a]
          have : 0 < -Real.log (powerSum x.1 x.2.1 x.2.2) := by
            have : (0 : ℝ) ≤ max M 0 := le_max_right _ _
            linarith
          nlinarith
        refine hM1.trans ?_
        rw [EReal.coe_lt_coe_iff]
        have : M ≤ max M 0 := le_max_left _ _
        linarith
      · exact hM1.trans (EReal.coe_lt_top M)
  · have hge : 1 ≤ α0 := not_lt.mp hlt
    by_cases hC : 1 < α0 ∧ ∀ i, q0 i = 0 → p0 i = 0
    · -- alpha > 1, absolutely continuous
      obtain ⟨h1α, hac⟩ := hC
      classical
      set J := Finset.univ.filter (fun i => q0 i ≠ 0)
      have hS := termCont J (α0, p0, q0) hα0 (fun i hi => Or.inl (Finset.mem_filter.mp hi).2)
      have hSeq : ∑ i ∈ J, p0 i ^ α0 * q0 i ^ (1 - α0) = powerSum α0 p0 q0 := by
        unfold powerSum
        refine Finset.sum_filter_of_ne fun i _ h => ?_
        intro hq
        apply h
        rw [hac i hq, Real.zero_rpow hα0.ne']; simp
      have hsum : ∃ i, p0 i ≠ 0 := by
        by_contra! h
        have := hp0.2
        simp [h] at this
      obtain ⟨j, hj⟩ := hsum
      have hSpos : 0 < powerSum α0 p0 q0 :=
        powerSum_pos hp0 hq0 ⟨j, hj, fun h => hj (hac j h)⟩
      have hg : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
          1 / (x.1 - 1) * Real.log (∑ i ∈ J, x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1)))
          (α0, p0, q0) := by
        refine ContinuousAt.mul ?_ ?_
        · exact continuousAt_const.div (continuous_fst.continuousAt.sub continuousAt_const)
            (by simp; linarith)
        · exact hS.log (by simp only; rw [hSeq]; exact hSpos.ne')
      have hy' : y < (((1 / (α0 - 1) * Real.log
          (∑ i ∈ J, p0 i ^ α0 * q0 i ^ (1 - α0))) : ℝ) : EReal) := by
        rw [renyiDiv, if_neg hlt, if_pos hac, if_neg (ne_of_gt h1α)] at hy
        rw [hSeq]; exact hy
      have hpos : ∀ᶠ x in 𝓝 (α0, p0, q0), 0 < ∑ i ∈ J, x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1) :=
        hS.eventually (lt_mem_nhds (by simp only; rw [hSeq]; exact hSpos))
      filter_upwards [hcoe hg hy', hαev isOpen_Ioi h1α, hmem, hnear hpos] with x h1 h2 h3 h4
      show y < renyiDiv x.1 x.2.1 x.2.2
      have h2' : 1 < x.1 := h2
      rw [renyiDiv, if_neg (by linarith)]
      split_ifs with h5 h6
      · exact absurd h6 (ne_of_gt h2')
      · refine lt_of_lt_of_le h1 ?_
        rw [EReal.coe_le_coe_iff]
        refine mul_le_mul_of_nonneg_left ?_ (by rw [one_div]; exact inv_nonneg.mpr (by linarith))
        refine Real.log_le_log h4 ?_
        unfold powerSum
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => mul_nonneg (Real.rpow_nonneg (h3.2.1.1 i) _)
            (Real.rpow_nonneg (h3.2.2.1 i) _)
      · exact lt_of_lt_of_le h1 le_top
    · -- alpha0 = 1, or not absolutely continuous: use the lower bounds rdLow
      have hex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ y < ((rdLow t p0 q0 : ℝ) : EReal) := by
        have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
        by_cases hac : ∀ i, q0 i = 0 → p0 i = 0
        · have h1 : α0 = 1 := by
            by_contra h; exact hC ⟨lt_of_le_of_ne hge (Ne.symm h), hac⟩
          rw [renyiDiv, if_neg hlt, if_pos hac, if_pos h1] at hy
          have hT := (continuous_coe_real_ereal.tendsto _).comp (lim_ac hp0 hq0 hac)
          obtain ⟨t, ht1, ht2⟩ := (hIoo.and (hT.eventually (lt_mem_nhds hy))).exists
          exact ⟨t, ht1.1, ht1.2, ht2⟩
        · obtain ⟨M, hM1, -⟩ := EReal.lt_iff_exists_real_btwn.mp (hy.trans_le le_top)
          have hT := (lim_nac hp0 hq0 hac).eventually_gt_atTop M
          obtain ⟨t, ht1, ht2⟩ := (hIoo.and hT).exists
          exact ⟨t, ht1.1, ht1.2, hM1.trans (EReal.coe_lt_coe_iff.mpr ht2)⟩
      obtain ⟨t, ht0, ht1, hyt⟩ := hex
      have hcont := (lowCont (n := n) ht0 ht1).continuousAt (x := (α0, p0, q0))
      filter_upwards [hcoe hcont hyt, hαev isOpen_Ioi (show 1 - t < α0 by linarith), hmem]
        with x h1 h2 h3
      exact lt_of_lt_of_le h1 (low_le_renyi h3.2.1 h3.2.2 ht0 ht1 (le_of_lt h2))

