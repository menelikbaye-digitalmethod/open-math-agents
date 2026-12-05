import OMAStatements.S_mo_350468
import Mathlib

open MeasureTheory Set Filter Topology
open OMA.S_mo_350468

namespace OMA.P_mo_350468

/-- Complement form of a density point: the missing measure in `[x - r, x + r]` is
eventually at most `c * r`, for every `c > 0`. -/
def Small (A : Set ℝ) (x : ℝ) : Prop :=
  ∀ c : ENNReal, 0 < c → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume (Icc (x - r) (x + r) \ A) ≤ c * ENNReal.ofReal r

lemma vol_Icc_ne_top (x r : ℝ) (S : Set ℝ) : volume (Icc (x - r) (x + r) \ S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono sdiff_subset)

lemma add_eq {A : Set ℝ} {x : ℝ} (hA : NullMeasurableSet A volume) {r : ℝ} (hr : 0 < r) :
    (volume (A ∩ Icc (x - r) (x + r))).toReal + (volume (Icc (x - r) (x + r) \ A)).toReal
      = 2 * r := by
  have h := measure_inter_add_sdiff₀ (μ := volume) (Icc (x - r) (x + r)) hA
  rw [Real.volume_Icc] at h
  have h1 : volume (Icc (x - r) (x + r) ∩ A) ≠ ⊤ :=
    (ENNReal.add_ne_top.1 (h ▸ ENNReal.ofReal_ne_top)).1
  have h2 : volume (Icc (x - r) (x + r) \ A) ≠ ⊤ :=
    (ENNReal.add_ne_top.1 (h ▸ ENNReal.ofReal_ne_top)).2
  rw [inter_comm, ← ENNReal.toReal_add h1 h2, h, ENNReal.toReal_ofReal (by linarith)]
  ring

lemma small_of_dens {A : Set ℝ} {x : ℝ} (hA : NullMeasurableSet A volume)
    (h : IsDensityPoint A x) : Small A x := by
  intro c hc
  obtain ⟨e, he, hec⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ c := by
    rcases eq_or_ne c ⊤ with rfl | hct
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨c.toReal, ENNReal.toReal_pos hc.ne' hct, by rw [ENNReal.ofReal_toReal hct]⟩
  have h1 := (tendsto_order.1 h).1 (1 - e / 2) (by linarith)
  filter_upwards [h1, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hs := add_eq (x := x) hA hr0
  rw [lt_div_iff₀ (by positivity)] at hr
  have hd : (volume (Icc (x - r) (x + r) \ A)).toReal ≤ e * r := by nlinarith
  calc volume (Icc (x - r) (x + r) \ A)
      = ENNReal.ofReal ((volume (Icc (x - r) (x + r) \ A)).toReal) :=
        (ENNReal.ofReal_toReal (vol_Icc_ne_top x r A)).symm
    _ ≤ ENNReal.ofReal (e * r) := ENNReal.ofReal_le_ofReal hd
    _ = ENNReal.ofReal e * ENNReal.ofReal r := ENNReal.ofReal_mul he.le
    _ ≤ c * ENNReal.ofReal r := by gcongr

lemma dens_of_small {A : Set ℝ} {x : ℝ} (hA : NullMeasurableSet A volume)
    (h : Small A x) : IsDensityPoint A x := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h1 := h (ENNReal.ofReal (1 - b)) (by rw [ENNReal.ofReal_pos]; linarith)
    filter_upwards [h1, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    have hs := add_eq (x := x) hA hr0
    rw [← ENNReal.ofReal_mul (by linarith)] at hr
    have hd := ENNReal.toReal_le_of_le_ofReal (by nlinarith) hr
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
    have hs := add_eq (x := x) hA hr0
    have : 0 ≤ (volume (Icc (x - r) (x + r) \ A)).toReal := ENNReal.toReal_nonneg
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

lemma small_inter {A B : Set ℝ} {x : ℝ} (hA : Small A x) (hB : Small B x) :
    Small (A ∩ B) x := by
  intro c hc
  filter_upwards [hA (c / 2) (ENNReal.half_pos hc.ne'), hB (c / 2) (ENNReal.half_pos hc.ne')]
    with r h1 h2
  calc volume (Icc (x - r) (x + r) \ (A ∩ B))
      ≤ volume (Icc (x - r) (x + r) \ A) + volume (Icc (x - r) (x + r) \ B) := by
        rw [sdiff_inter]; exact measure_union_le _ _
    _ ≤ c / 2 * ENNReal.ofReal r + c / 2 * ENNReal.ofReal r := add_le_add h1 h2
    _ = c * ENNReal.ofReal r := by rw [← add_mul, ENNReal.add_halves]

lemma small_Ioo {x δ : ℝ} (hδ : 0 < δ) : Small (Ioo (x - δ) (x + δ)) x := by
  intro c _
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have : Icc (x - r) (x + r) \ Ioo (x - δ) (x + δ) = ∅ := by
    rw [sdiff_eq_empty]; exact Icc_subset_Ioo (by linarith [hr.2]) (by linarith [hr.2])
  simp [this]

/-- A positive antitone sequence below a given positive sequence and below `1 / (n + 1)`. -/
lemma seq (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) : ∃ s : ℕ → ℝ, Antitone s ∧ (∀ n, 0 < s n) ∧
    (∀ n, s n < t n) ∧ ∀ n, s n ≤ 1 / ((n : ℝ) + 1) := by
  let s : ℕ → ℝ := fun n => Nat.rec (min (t 0 / 2) 1)
    (fun n sn => min sn (min (t (n + 1) / 2) (1 / ((n : ℝ) + 2)))) n
  have h0 : s 0 = min (t 0 / 2) 1 := rfl
  have hS : ∀ n, s (n + 1) = min (s n) (min (t (n + 1) / 2) (1 / ((n : ℝ) + 2))) :=
    fun n => rfl
  refine ⟨s, antitone_nat_of_succ_le fun n => by rw [hS]; exact min_le_left _ _, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => rw [h0]; exact lt_min (by linarith [ht 0]) one_pos
    | succ n ih => rw [hS]; exact lt_min ih (lt_min (by linarith [ht (n + 1)]) (by positivity))
  · intro n
    cases n with
    | zero => rw [h0]; linarith [min_le_left (t 0 / 2) 1, ht 0]
    | succ n =>
      rw [hS]
      have := min_le_left (t (n + 1) / 2) (1 / ((n : ℝ) + 2))
      have := min_le_right (s n) (min (t (n + 1) / 2) (1 / ((n : ℝ) + 2)))
      linarith [ht (n + 1)]
  · intro n
    cases n with
    | zero => rw [h0]; simp
    | succ n =>
      rw [hS]
      have := min_le_right (t (n + 1) / 2) (1 / ((n : ℝ) + 2))
      have := min_le_right (s n) (min (t (n + 1) / 2) (1 / ((n : ℝ) + 2)))
      have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [e]; linarith

lemma two_inv_pow_pos (n : ℕ) : (0 : ENNReal) < 2⁻¹ ^ n :=
  ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n

theorem forward (f : ℝ → ℝ) (x₀ : ℝ) : ApproxContAt f x₀ → ApproxContAtEpsDelta f x₀ := by
  rintro ⟨A, hAm, hAd, hlim⟩ ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hδf⟩ := hlim ε hε
  refine ⟨δ, hδ, A, hAm, hAd, fun x hx => ?_⟩
  have := hδf hx.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1.1, hx.1.2])
  rwa [Real.dist_eq] at this

theorem backward (f : ℝ → ℝ) (x₀ : ℝ) : ApproxContAtEpsDelta f x₀ → ApproxContAt f x₀ := by
  intro h
  choose δ hδ A hAm hAd hAf using fun n : ℕ => h ((1 / 2) ^ n) (by positivity)
  set B : ℕ → Set ℝ := fun n => A n ∩ Ioo (x₀ - δ n) (x₀ + δ n) with hBdef
  have hBm : ∀ n, NullMeasurableSet (B n) volume :=
    fun n => (hAm n).inter measurableSet_Ioo.nullMeasurableSet
  have hBs : ∀ n, Small (B n) x₀ :=
    fun n => small_inter (small_of_dens (hAm n) (hAd n)) (small_Ioo (hδ n))
  let C : ℕ → Set ℝ := fun n => Nat.rec (B 0) (fun n Cn => Cn ∩ B (n + 1)) n
  have hC0 : C 0 = B 0 := rfl
  have hCS : ∀ n, C (n + 1) = C n ∩ B (n + 1) := fun n => rfl
  have hCm : ∀ n, NullMeasurableSet (C n) volume := by
    intro n
    induction n with
    | zero => rw [hC0]; exact hBm 0
    | succ n ih => rw [hCS]; exact ih.inter (hBm _)
  have hCs : ∀ n, Small (C n) x₀ := by
    intro n
    induction n with
    | zero => rw [hC0]; exact hBs 0
    | succ n ih => rw [hCS]; exact small_inter ih (hBs _)
  have hCB : ∀ n, C n ⊆ B n := by
    intro n
    cases n with
    | zero => rw [hC0]
    | succ n => rw [hCS]; exact inter_subset_right
  have hCa : Antitone C := antitone_nat_of_succ_le fun n => by rw [hCS]; exact inter_subset_left
  choose t ht htP using fun n =>
    mem_nhdsGT_iff_exists_Ioo_subset.1 (hCs n (2⁻¹ ^ n) (two_inv_pow_pos n))
  obtain ⟨s, hsa, hs0, hst, hs1⟩ := seq t ht
  have hP : ∀ n r, 0 < r → r ≤ s n →
      volume (Icc (x₀ - r) (x₀ + r) \ C n) ≤ 2⁻¹ ^ n * ENNReal.ofReal r :=
    fun n r hr hrs => htP n ⟨hr, lt_of_le_of_lt hrs (hst n)⟩
  set D : Set ℝ := ⋂ n, ((Metric.closedBall x₀ (s n))ᶜ ∪ C n) with hDdef
  have memD : ∀ x, x ∈ D ↔ ∀ n, |x - x₀| ≤ s n → x ∈ C n := by
    intro x
    simp only [hDdef, mem_iInter, mem_union, mem_compl_iff, Metric.mem_closedBall,
      Real.dist_eq]
    exact forall_congr' fun n => (imp_iff_not_or).symm
  have hDm : NullMeasurableSet D volume :=
    NullMeasurableSet.iInter fun n =>
      (Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet).union (hCm n)
  refine ⟨D, hDm, dens_of_small hDm ?_, ?_⟩
  · intro c hc
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.half_pos hc.ne').ne'
    filter_upwards [Ioo_mem_nhdsGT (hs0 m)] with r hr
    have hex : ∃ k, s (k + 1) < r := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr.1
      exact ⟨n, lt_of_le_of_lt (hsa (Nat.le_succ n)) (lt_of_le_of_lt (hs1 n) hn)⟩
    classical
    set k := Nat.find hex with hkdef
    have hk1 : s (k + 1) < r := Nat.find_spec hex
    have hk2 : r ≤ s k := by
      rcases Nat.eq_zero_or_eq_succ_pred k with hk | hk
      · rw [hk]; exact le_trans hr.2.le (hsa (Nat.zero_le m))
      · have := Nat.find_min hex (show k.pred < k by omega)
        rw [not_lt, show k.pred + 1 = k by omega] at this
        exact this
    have hmk : m ≤ k := by
      by_contra hlt
      have := hsa (show k + 1 ≤ m by omega)
      linarith [hr.2]
    have hcov : Icc (x₀ - r) (x₀ + r) \ D ⊆ (Icc (x₀ - r) (x₀ + r) \ C k) ∪
        ⋃ j, (Icc (x₀ - s (k + 1 + j)) (x₀ + s (k + 1 + j)) \ C (k + 1 + j)) := by
      rintro x ⟨hxI, hxD⟩
      rw [memD] at hxD
      push Not at hxD
      obtain ⟨n, hn1, hn2⟩ := hxD
      by_cases hnk : n ≤ k
      · exact Or.inl ⟨hxI, fun hx => hn2 (hCa hnk hx)⟩
      · refine Or.inr (mem_iUnion.2 ⟨n - (k + 1), ?_⟩)
        have e : k + 1 + (n - (k + 1)) = n := by omega
        rw [e]
        obtain ⟨h1, h2⟩ := abs_le.1 hn1
        exact ⟨⟨by linarith, by linarith⟩, hn2⟩
    have hsum : ∑' j : ℕ, (2⁻¹ : ENNReal) ^ (k + 1 + j) * ENNReal.ofReal r
        = 2⁻¹ ^ k * ENNReal.ofReal r := by
      calc ∑' j : ℕ, (2⁻¹ : ENNReal) ^ (k + 1 + j) * ENNReal.ofReal r
          = ∑' j : ℕ, (2⁻¹ ^ (k + 1) * ENNReal.ofReal r) * (2⁻¹ : ENNReal) ^ j := by
            congr 1; funext j; rw [pow_add]; ring
        _ = 2⁻¹ ^ (k + 1) * ENNReal.ofReal r * 2 := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        _ = 2⁻¹ ^ k * ENNReal.ofReal r * (2⁻¹ * 2) := by rw [pow_succ]; ring
        _ = 2⁻¹ ^ k * ENNReal.ofReal r := by
            rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    have hpow : (2⁻¹ : ENNReal) ^ k ≤ 2⁻¹ ^ m :=
      pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) hmk
    have h2m : 2 * (2⁻¹ : ENNReal) ^ m ≤ c := by
      calc 2 * (2⁻¹ : ENNReal) ^ m ≤ 2 * (c / 2) := by gcongr
        _ = c := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc volume (Icc (x₀ - r) (x₀ + r) \ D)
        ≤ volume (Icc (x₀ - r) (x₀ + r) \ C k) + volume (⋃ j,
            (Icc (x₀ - s (k + 1 + j)) (x₀ + s (k + 1 + j)) \ C (k + 1 + j))) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ 2⁻¹ ^ k * ENNReal.ofReal r +
            ∑' j : ℕ, (2⁻¹ : ENNReal) ^ (k + 1 + j) * ENNReal.ofReal r := by
          gcongr
          · exact hP k r hr.1 hk2
          · refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
            refine (hP _ _ (hs0 _) le_rfl).trans ?_
            gcongr
            exact (hsa (show k + 1 ≤ k + 1 + j by omega)).trans hk1.le
      _ = 2 * 2⁻¹ ^ k * ENNReal.ofReal r := by rw [hsum]; ring
      _ ≤ 2 * 2⁻¹ ^ m * ENNReal.ofReal r := by gcongr
      _ ≤ c * ENNReal.ofReal r := by gcongr
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨s n, hs0 n, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hxC : x ∈ C n := (memD x).1 hx n hdist.le
    have hxB := hCB n hxC
    exact lt_trans (hAf n x ⟨hxB.2, hxB.1⟩) hn

end OMA.P_mo_350468

theorem OMA.solution : type_of% @OMA.S_mo_350468.main :=
  fun f x₀ => ⟨OMA.P_mo_350468.forward f x₀, OMA.P_mo_350468.backward f x₀⟩
