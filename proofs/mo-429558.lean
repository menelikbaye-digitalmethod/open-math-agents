import OMAStatements.S_mo_429558
import Mathlib

namespace OMA.MO429558

open MeasureTheory Metric Real Filter
open scoped Topology

noncomputable section

private def Q (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

private def P (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

private def cVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ => (1 / 2 : ℝ)

private def K (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Q d ∩ Metric.closedBall (cVec d) R

private lemma isCompact_Q (d : ℕ) : IsCompact (Q d) := by
  have hP : IsCompact (P d) := isCompact_univ_pi fun _ => isCompact_Icc
  have hpre : Q d = (PiLp.homeomorph 2 fun _ : Fin d => ℝ) ⁻¹' P d := by
    ext x
    simp only [Q, P, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre]
  exact (PiLp.homeomorph 2 fun _ : Fin d => ℝ).isCompact_preimage.mpr hP

private lemma measurableSet_Q (d : ℕ) : MeasurableSet (Q d) :=
  (isCompact_Q d).isClosed.measurableSet

private lemma isCompact_K (d : ℕ) (R : ℝ) : IsCompact (K d R) :=
  (isCompact_Q d).inter_right isClosed_closedBall

private lemma convex_Q (d : ℕ) : Convex ℝ (Q d) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  have hxi := hx i
  have hyi := hy i
  constructor <;> nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]

private lemma convex_K (d : ℕ) (R : ℝ) : Convex ℝ (K d R) :=
  (convex_Q d).inter (convex_closedBall (cVec d) R)

private lemma volume_Q (d : ℕ) : volume (Q d) = 1 := by
  have hmeas : MeasurableSet (Q d) := measurableSet_Q d
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Q d = P d := by
    ext x
    simp only [Q, P, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [hpre, P, volume_pi_pi]
  simp [Real.volume_Icc]

private lemma integral_Icc_sq_sub_half :
    ∫ t : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun s => (s - 1 / 2 : ℝ) ^ 2) t = 1 / 12 := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ 2) (1 / 2 : ℝ)]
  norm_num [integral_pow]

private lemma integral_Icc_one :
    ∫ t : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t = 1 := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  simp

private lemma integrable_Q_norm_sq (d : ℕ) :
    Integrable ((Q d).indicator fun x : EuclideanSpace ℝ (Fin d) => ‖x - cVec d‖ ^ 2) := by
  rw [integrable_indicator_iff (measurableSet_Q d)]
  exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_Q d)

private lemma integral_Q_norm_sq (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (Q d).indicator (fun x => ‖x - cVec d‖ ^ 2) x =
      (d : ℝ) / 12 := by
  have heq :
      ∫ x : EuclideanSpace ℝ (Fin d), (Q d).indicator (fun x => ‖x - cVec d‖ ^ 2) x =
        ∫ y : Fin d → ℝ,
          (P d).indicator (fun y => ∑ j : Fin d, (y j - 1 / 2 : ℝ) ^ 2) y := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        fun x => (Q d).indicator (fun x => ‖x - cVec d‖ ^ 2) x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hy : ((@WithLp.toLp 2 (Fin d → ℝ) y) ∈ Q d) ↔ y ∈ P d := by
      simp only [Q, P, Set.mem_ofPred_eq, Set.mem_univ_pi]
    by_cases hp : y ∈ P d
    · rw [Set.indicator_of_mem (hy.mpr hp), Set.indicator_of_mem hp]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [cVec]
    · rw [Set.indicator_of_notMem (mt hy.mp hp), Set.indicator_of_notMem hp]
  rw [heq]
  let g : Fin d → Fin d → ℝ → ℝ := fun j i t =>
    if i = j then (Set.Icc (0 : ℝ) 1).indicator (fun s => (s - 1 / 2 : ℝ) ^ 2) t
    else (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t
  have hsplit :
      (fun y : Fin d → ℝ => (P d).indicator (fun y => ∑ j : Fin d, (y j - 1 / 2 : ℝ) ^ 2) y) =
        fun y : Fin d → ℝ => ∑ j : Fin d, ∏ i : Fin d, g j i (y i) := by
    ext y
    by_cases hp : y ∈ P d
    · rw [Set.indicator_of_mem hp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_eq_single j]
      · simp only [g, ↓reduceIte]
        rw [Set.indicator_of_mem (hp j (Set.mem_univ j))]
      · intro i _ hij
        simp only [g, if_neg hij]
        rw [Set.indicator_of_mem (hp i (Set.mem_univ i))]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · rw [Set.indicator_of_notMem hp]
      simp only [P, Set.mem_univ_pi, not_forall] at hp
      obtain ⟨i₀, hi₀⟩ := hp
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      by_cases hij : i₀ = j
      · subst hij; simp [g, Set.indicator_of_notMem hi₀]
      · simp [g, hij, Set.indicator_of_notMem hi₀]
  rw [hsplit]
  have hint : ∀ j ∈ Finset.univ, Integrable (fun y : Fin d → ℝ => ∏ i : Fin d, g j i (y i)) := by
    intro j _
    have hP_meas : MeasurableSet (P d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hP_comp : IsCompact (P d) := isCompact_univ_pi fun _ => isCompact_Icc
    have hfun :
        (fun y : Fin d → ℝ => ∏ i : Fin d, g j i (y i)) =
          (P d).indicator (fun y => (y j - 1 / 2 : ℝ) ^ 2) := by
      ext y
      by_cases hp : y ∈ P d
      · rw [Set.indicator_of_mem hp, Finset.prod_eq_single j]
        · simp [g, Set.indicator_of_mem (hp j (Set.mem_univ j))]
        · intro i _ hij; simp [g, hij, Set.indicator_of_mem (hp i (Set.mem_univ i))]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · rw [Set.indicator_of_notMem hp]
        simp only [P, Set.mem_univ_pi, not_forall] at hp
        obtain ⟨i₀, hi₀⟩ := hp
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        by_cases hij : i₀ = j
        · subst hij; simp [g, Set.indicator_of_notMem hi₀]
        · simp [g, hij, Set.indicator_of_notMem hi₀]
    rw [hfun, integrable_indicator_iff hP_meas]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hP_comp
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ j : Fin d, ∫ y : Fin d → ℝ, (∏ i : Fin d, g j i (y i)) = 1 / 12 := by
    intro j
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (g j)]
    rw [Finset.prod_eq_single j]
    · simp only [g, ↓reduceIte, integral_Icc_sq_sub_half]
    · intro i _ hij
      simp only [g, if_neg hij, integral_Icc_one]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp [hterm, div_eq_mul_inv]

private lemma exists_radius_half (d : ℕ) [NeZero d] :
    ∃ R ∈ Set.Icc (0 : ℝ) √((d : ℝ) / 6), volume (K d R) = (1 / 2 : ENNReal) := by
  let φ : ℝ → ℝ := fun r => (volume (K d r)).toReal
  let ψ : ℝ → ℝ := fun r => (volume (Metric.closedBall (cVec d) r)).toReal
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let C : ℝ := √π ^ d / Gamma ((d : ℝ) / 2 + 1)
  have hC_nn : 0 ≤ C := by positivity
  have hψ_eq : ∀ r : ℝ, 0 ≤ r → ψ r = r ^ d * C := by
    intro r hr
    simp only [ψ]
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hC_nn]
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := by
    have hcont : ContinuousOn (fun r : ℝ => r ^ d * C) (Set.Ici 0) :=
      (Continuous.continuousOn (by fun_prop))
    exact hcont.congr fun r hr => hψ_eq r hr
  have hφ_lip : ∀ r ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), |φ s - φ r| ≤ |ψ s - ψ r| := by
    have hstep : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → |φ b - φ a| ≤ |ψ b - ψ a| := by
      intro a b ha hab
      have hKa_sub : K d a ⊆ K d b :=
        Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hab)
      have hK_meas : MeasurableSet (K d a) := (isCompact_K d a).isClosed.measurableSet
      have hKb_fin : volume (K d b) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono Set.inter_subset_left).trans_eq (volume_Q d))
      have hKa_fin : volume (K d a) ≠ ⊤ :=
        ne_top_of_le_ne_top hKb_fin (measure_mono hKa_sub)
      have hB_fin : volume (Metric.closedBall (cVec d) b) ≠ ⊤ := by
        rw [EuclideanSpace.volume_closedBall]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      have hBa_fin : volume (Metric.closedBall (cVec d) a) ≠ ⊤ :=
        ne_top_of_le_ne_top hB_fin (measure_mono (Metric.closedBall_subset_closedBall hab))
      have hdiff_sub : K d b \ K d a ⊆ Metric.closedBall (cVec d) b \ Metric.closedBall (cVec d) a := by
        intro x hx
        exact ⟨hx.1.2, fun hxB => hx.2 ⟨hx.1.1, hxB⟩⟩
      have hK_add : volume (K d b) = volume (K d a) + volume (K d b \ K d a) := by
        rw [add_comm, measure_sdiff hKa_sub hK_meas.nullMeasurableSet hKa_fin,
          tsub_add_cancel_of_le (measure_mono hKa_sub)]
      have hB_add : volume (Metric.closedBall (cVec d) b) =
          volume (Metric.closedBall (cVec d) a) +
            volume (Metric.closedBall (cVec d) b \ Metric.closedBall (cVec d) a) := by
        rw [add_comm, measure_sdiff (Metric.closedBall_subset_closedBall hab)
            isClosed_closedBall.nullMeasurableSet hBa_fin,
          tsub_add_cancel_of_le (measure_mono (Metric.closedBall_subset_closedBall hab))]
      have hdiff_le : (volume (K d b \ K d a)).toReal ≤
          (volume (Metric.closedBall (cVec d) b \ Metric.closedBall (cVec d) a)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top hB_fin (measure_mono Set.sdiff_subset))
          (measure_mono hdiff_sub)
      have hK_real : φ b = φ a + (volume (K d b \ K d a)).toReal := by
        simp only [φ]
        rw [hK_add, ENNReal.toReal_add hKa_fin (ne_top_of_le_ne_top hKb_fin (measure_mono Set.sdiff_subset))]
      have hB_real : ψ b = ψ a +
          (volume (Metric.closedBall (cVec d) b \ Metric.closedBall (cVec d) a)).toReal := by
        simp only [ψ]
        rw [hB_add, ENNReal.toReal_add hBa_fin (ne_top_of_le_ne_top hB_fin (measure_mono Set.sdiff_subset))]
      have hφ_nonneg : 0 ≤ φ b - φ a := by
        rw [hK_real, add_sub_cancel_left]
        exact ENNReal.toReal_nonneg
      have hψ_nonneg : 0 ≤ ψ b - ψ a := by
        rw [hB_real, add_sub_cancel_left]
        exact ENNReal.toReal_nonneg
      rw [abs_of_nonneg hφ_nonneg, abs_of_nonneg hψ_nonneg]
      linarith
    intro r hr s hs
    rcases le_total r s with hrs | hsr
    · exact hstep hr hrs
    · rw [abs_sub_comm (φ s) (φ r), abs_sub_comm (ψ s) (ψ r)]
      exact hstep hs hsr
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨δ, hδ, hψδ⟩ := (Metric.continuousOn_iff.mp hψ_cont) r hr ε hε
    refine ⟨δ, hδ, fun s hs hdist => lt_of_le_of_lt ?_ (hψδ s hs hdist)⟩
    simpa [Real.dist_eq] using hφ_lip r hr s hs
  have hφ_zero : φ 0 = 0 := by
    simp only [φ, K, Metric.closedBall_zero]
    have hv : volume (Q d ∩ {cVec d}) = 0 :=
      measure_mono_null Set.inter_subset_right (by simp)
    simp [hv]
  let R0 : ℝ := √((d : ℝ) / 6)
  have hR0_nn : 0 ≤ R0 := Real.sqrt_nonneg _
  have hφ_R0 : 1 / 2 ≤ φ R0 := by
    let f : EuclideanSpace ℝ (Fin d) → ℝ := (Q d).indicator fun x => ‖x - cVec d‖ ^ 2
    have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x => by
      by_cases hx : x ∈ Q d
      · simp only [f, Set.indicator_of_mem hx]; positivity
      · simp [f, Set.indicator_of_notMem hx]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn (integrable_Q_norm_sq d) ((d : ℝ) / 6)
    rw [integral_Q_norm_sq d] at hmarkov
    have hsub_ge : Q d \ Metric.closedBall (cVec d) R0 ⊆ {x | (d : ℝ) / 6 ≤ f x} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, f, Set.indicator_of_mem hx.1]
      have hdist : R0 < dist x (cVec d) := not_le.mp hx.2
      rw [dist_eq_norm] at hdist
      have hsq : R0 ^ 2 ≤ ‖x - cVec d‖ ^ 2 := by
        nlinarith [hR0_nn, norm_nonneg (x - cVec d)]
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hdiff_le : volume.real (Q d \ Metric.closedBall (cVec d) R0) ≤
        volume.real {x | (d : ℝ) / 6 ≤ f x} := by
      have hfin : volume {x | (d : ℝ) / 6 ≤ f x} ≠ ⊤ := by
        have hsubQ : {x | (d : ℝ) / 6 ≤ f x} ⊆ Q d := by
          intro x hx
          by_contra hxn
          have hfx : f x = 0 := Set.indicator_of_notMem hxn _
          simp only [Set.mem_ofPred_eq, hfx] at hx
          linarith
        exact ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono hsubQ).trans_eq (volume_Q d))
      exact measureReal_mono hsub_ge hfin
    have hdiff_real : volume.real (Q d \ Metric.closedBall (cVec d) R0) ≤ 1 / 2 := by
      have h1 : (d : ℝ) / 6 * volume.real (Q d \ Metric.closedBall (cVec d) R0) ≤ (d : ℝ) / 12 :=
        (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans hmarkov
      nlinarith [hd_pos]
    have hadd : volume (Q d) =
        volume (Q d ∩ Metric.closedBall (cVec d) R0) +
          volume (Q d \ Metric.closedBall (cVec d) R0) :=
      (measure_inter_add_sdiff (Q d) isClosed_closedBall.measurableSet).symm
    have hQR_fin : volume (Q d ∩ Metric.closedBall (cVec d) R0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono Set.inter_subset_left).trans_eq (volume_Q d))
    have hQd_fin : volume (Q d \ Metric.closedBall (cVec d) R0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono Set.sdiff_subset).trans_eq (volume_Q d))
    have hadd_real : 1 = φ R0 + volume.real (Q d \ Metric.closedBall (cVec d) R0) := by
      have h1 := congrArg ENNReal.toReal hadd
      rw [volume_Q d, ENNReal.toReal_one, ENNReal.toReal_add hQR_fin hQd_fin] at h1
      simpa [φ, K, measureReal_def] using h1
    linarith
  have hivt : (1 / 2 : ℝ) ∈ Set.Icc (φ 0) (φ R0) := ⟨by linarith, hφ_R0⟩
  obtain ⟨R, hR_mem, hR_eq⟩ :=
    intermediate_value_Icc hR0_nn (hφ_cont.mono Set.Icc_subset_Ici_self) hivt
  refine ⟨R, hR_mem, ?_⟩
  have hKR_fin : volume (K d R) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono Set.inter_subset_left).trans_eq (volume_Q d))
  rw [← ENNReal.ofReal_toReal hKR_fin]
  change ENNReal.ofReal (φ R) = (1 / 2 : ENNReal)
  rw [hR_eq, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private lemma elekes_hull_subset {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 ≤ R)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : ∀ p ∈ S, p ∈ Metric.closedBall c R) :
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ p ∈ S, Metric.closedBall ((2 : ℝ)⁻¹ • (c + p)) (R / 2) := by
  intro x hx
  rw [Finset.mem_convexHull'] at hx
  obtain ⟨w, hw₀, hw₁, hwx⟩ := hx
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at hw₁
    norm_num at hw₁
  let u : EuclideanSpace ℝ (Fin d) := x - c
  have hinner_sum : ∑ p ∈ S, w p * inner ℝ u (p - c) = ‖u‖ ^ 2 := by
    have hlin : ∑ p ∈ S, w p * inner ℝ u (p - c) = inner ℝ u (∑ p ∈ S, w p • (p - c)) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_smul_right]
    rw [hlin]
    have hsum_eq : ∑ p ∈ S, w p • (p - c) = u := by
      simp only [smul_sub, Finset.sum_sub_distrib, hwx, ← Finset.sum_smul, hw₁, one_smul, u]
    rw [hsum_eq, real_inner_self_eq_norm_sq]
  have hp_ex : ∃ p ∈ S, ‖u‖ ^ 2 ≤ inner ℝ u (p - c) := by
    by_contra hno
    push Not at hno
    have hw_pos : ∃ p₀ ∈ S, 0 < w p₀ := by
      by_contra hno_pos
      push Not at hno_pos
      have hw_zero : ∀ p ∈ S, w p = 0 := fun p hp => le_antisymm (hno_pos p hp) (hw₀ p hp)
      rw [Finset.sum_eq_zero hw_zero] at hw₁
      norm_num at hw₁
    obtain ⟨p₀, hp₀S, hwp₀⟩ := hw_pos
    have hlt := Finset.sum_lt_sum (f := fun p => w p * inner ℝ u (p - c))
      (g := fun p => w p * ‖u‖ ^ 2)
      (fun p hp => mul_le_mul_of_nonneg_left (hno p hp).le (hw₀ p hp))
      ⟨p₀, hp₀S, mul_lt_mul_of_pos_left (hno p₀ hp₀S) hwp₀⟩
    rw [hinner_sum, ← Finset.sum_mul, hw₁, one_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨p, hpS, hp_in⟩ := hp_ex
  refine Set.mem_iUnion₂.mpr ⟨p, hpS, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hdiff : x - (2 : ℝ)⁻¹ • (c + p) = u - (2 : ℝ)⁻¹ • (p - c) := by
    simp only [u]
    module
  have hsq : ‖x - (2 : ℝ)⁻¹ • (c + p)‖ ^ 2 ≤ (R / 2) ^ 2 := by
    rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hpc : ‖p - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS p hpS
    have hpc_sq : ‖p - c‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (p - c)]) hpc
    nlinarith
  have hR2 : 0 ≤ R / 2 := by linarith
  exact le_of_sq_le_sq hsq hR2

private lemma exists_even_dim_small (A k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ ((A * (2 * m) ^ k + A : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m < δ := by
  let b : ℝ := Real.log (4 / 3)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have htend : Tendsto (fun m : ℕ => ((b * (m : ℝ)) ^ k * Real.exp (-(b * (m : ℝ))))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  let M : ℝ := (A : ℝ) * 2 ^ k + A
  have hM_nn : 0 ≤ M := by positivity
  have hscale :
      Tendsto (fun m : ℕ => (M / b ^ k) * ((b * (m : ℝ)) ^ k * Real.exp (-(b * (m : ℝ)))))
        atTop (𝓝 0) := by
    simpa using htend.const_mul (M / b ^ k)
  have hev := (hscale.eventually (gt_mem_nhds hδ)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨m, hm_lt, hm1⟩ := hev.exists
  refine ⟨m, hm1, ?_⟩
  have hpow : Real.exp (-(b * (m : ℝ))) = (3 / 4 : ℝ) ^ m := by
    rw [Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast,
      ← inv_pow, inv_div]
  have hpoly : ((A * (2 * m) ^ k + A : ℕ) : ℝ) ≤ M * (m : ℝ) ^ k := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmk : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ hm1R
    push_cast
    rw [mul_pow]
    nlinarith [show (0 : ℝ) ≤ A by positivity]
  have hterm : M * (m : ℝ) ^ k * (3 / 4 : ℝ) ^ m =
      (M / b ^ k) * ((b * (m : ℝ)) ^ k * Real.exp (-(b * (m : ℝ)))) := by
    rw [hpow, mul_pow]
    have hb_ne : b ^ k ≠ 0 := pow_ne_zero _ hb.ne'
    field_simp
  have hle : ((A * (2 * m) ^ k + A : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m ≤ M * (m : ℝ) ^ k * (3 / 4 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  linarith [hle, hterm, hm_lt]

private lemma ball_even_dim_le (m : ℕ) (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin (2 * m))) (R : ℝ)
    (hR_nn : 0 ≤ R) (hR_sq : R ^ 2 ≤ ((2 * m : ℕ) : ℝ) / 6) :
    volume (Metric.closedBall x (R / 2)) ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * m))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [InnerProductSpace.volume_closedBall_of_dim_even
      (k := m) (finrank_euclideanSpace_fin)]
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow_sq : (R / 2) ^ (2 * m) = (R ^ 2 / 4) ^ m := by
    rw [pow_mul]
    congr 1
    ring
  have hball_le : (R ^ 2 / 4) ^ m ≤ ((m : ℝ) / 12) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    push_cast at hR_sq
    linarith
  have hfact : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hexp_eq : Real.exp m = (Real.exp 1) ^ m := by
    rw [← Real.rpow_natCast, ← Real.exp_mul, one_mul]
  have hpe : π * Real.exp 1 / 12 ≤ 3 / 4 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  calc
    (R / 2) ^ (2 * m) * (π ^ m / (Nat.factorial m : ℝ))
      = (R ^ 2 / 4) ^ m * (π ^ m / (Nat.factorial m : ℝ)) := by rw [hpow_sq]
    _ ≤ ((m : ℝ) / 12) ^ m * (π ^ m / (Nat.factorial m : ℝ)) :=
      mul_le_mul_of_nonneg_right hball_le (by positivity)
    _ = (π / 12) ^ m * ((m : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
      rw [div_pow, div_pow]
      ring
    _ ≤ (π / 12) ^ m * (Real.exp 1) ^ m := by
      refine mul_le_mul_of_nonneg_left (hfact.trans_eq hexp_eq) (by positivity)
    _ = (π * Real.exp 1 / 12) ^ m := by
      rw [← mul_pow, div_mul_eq_mul_div]
    _ ≤ (3 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hpe m

end

end OMA.MO429558

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429558.main) := by
  rintro ⟨A, k, δ, hδ, H⟩
  obtain ⟨m, hm1, hm_lt⟩ := OMA.MO429558.exists_even_dim_small A k δ hδ
  let d : ℕ := 2 * m
  have : NeZero d := ⟨by omega⟩
  obtain ⟨R, hR_mem, hKR⟩ := OMA.MO429558.exists_radius_half d
  have hR_nn : 0 ≤ R := hR_mem.1
  have hR_sq : R ^ 2 ≤ ((d : ℕ) : ℝ) / 6 := by
    have h1 := pow_le_pow_left₀ hR_nn hR_mem.2 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  obtain ⟨S, hS_card, hS_front, hS_vol⟩ :=
    H d (OMA.MO429558.K d R) (OMA.MO429558.isCompact_K d R) (OMA.MO429558.convex_K d R)
      Set.inter_subset_left hKR
  have hS_ball : ∀ p ∈ S, p ∈ Metric.closedBall (OMA.MO429558.cVec d) R := by
    intro p hp
    have hpK : p ∈ OMA.MO429558.K d R := by
      have hpf : p ∈ closure (OMA.MO429558.K d R) := frontier_subset_closure (hS_front hp)
      rwa [(OMA.MO429558.isCompact_K d R).isClosed.closure_eq] at hpf
    exact hpK.2
  have hcov : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ p ∈ S, Metric.closedBall ((2 : ℝ)⁻¹ • (OMA.MO429558.cVec d + p)) (R / 2) :=
    OMA.MO429558.elekes_hull_subset (OMA.MO429558.cVec d) R hR_nn S hS_ball
  have hvol_le : MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ≤
      (S.card : ENNReal) * ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by
    calc
      MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
        ≤ MeasureTheory.volume
            (⋃ p ∈ S, Metric.closedBall ((2 : ℝ)⁻¹ • (OMA.MO429558.cVec d + p)) (R / 2)) :=
          MeasureTheory.measure_mono hcov
      _ ≤ ∑ p ∈ S, MeasureTheory.volume
            (Metric.closedBall ((2 : ℝ)⁻¹ • (OMA.MO429558.cVec d + p)) (R / 2)) :=
          MeasureTheory.measure_biUnion_finset_le S _
      _ ≤ ∑ _p ∈ S, ENNReal.ofReal ((3 / 4 : ℝ) ^ m) :=
          Finset.sum_le_sum fun p _ => OMA.MO429558.ball_even_dim_le m hm1 _ R hR_nn hR_sq
      _ = (S.card : ENNReal) * ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (S.card : ENNReal) * ENNReal.ofReal ((3 / 4 : ℝ) ^ m) ≤
      ENNReal.ofReal (((A * d ^ k + A : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m) := by
    have hsc : (S.card : ENNReal) ≤ ((A * d ^ k + A : ℕ) : ENNReal) := by exact_mod_cast hS_card
    calc
      (S.card : ENNReal) * ENNReal.ofReal ((3 / 4 : ℝ) ^ m)
        ≤ ((A * d ^ k + A : ℕ) : ENNReal) * ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by gcongr
      _ = ENNReal.ofReal ((A * d ^ k + A : ℕ) : ℝ) * ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((A * d ^ k + A : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
  have hlt : ENNReal.ofReal (((A * d ^ k + A : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m) < ENNReal.ofReal δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hm_lt
  exact not_lt_of_ge hS_vol (lt_of_le_of_lt (hvol_le.trans hcard_le) hlt)
