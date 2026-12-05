import OMAStatements.S_mo_470988
import Mathlib

namespace MO470988
open OMA.S_mo_470988
open scoped BigOperators Matrix ENNReal
open Set Filter

private abbrev Series := FormalMultilinearSeries ℝ Plane ℝ

private theorem sample_coefficients (N : ℕ) :
    ∃ t : Fin (N+1) → ℝ, (∀ i, t i ∈ Icc 0 1) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ (a : Fin (N+1) → ℝ) B,
      0 ≤ B → (∀ i, |∑ j, a j * t i ^ (j : ℕ)| ≤ B) → ‖a‖ ≤ L * B := by
  classical
  let t : Fin (N+1) → ℝ := fun i => (i : ℕ) / (N+1 : ℝ)
  have hden : (0 : ℝ) < N+1 := by positivity
  have ht : ∀ i, t i ∈ Icc 0 1 := by
    intro i
    constructor
    · positivity
    · exact (div_le_one hden).2 (by exact_mod_cast i.isLt.le)
  have hinj : Function.Injective t := by
    intro i j hij
    apply Fin.ext
    have hh : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      exact (div_left_inj' hden.ne').mp hij
    exact_mod_cast hh
  let M := Matrix.vandermonde t
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  let L : ℝ := 1 + ∑ i, ∑ j, |M⁻¹ i j|
  have hL : 0 < L := by unfold L; positivity
  refine ⟨t, ht, L, hL, fun a B hB hsample => ?_⟩
  have hm' : M⁻¹ *ᵥ (M *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hm, Matrix.one_mulVec]
  have hs (i : Fin (N+1)) : |(M *ᵥ a) i| ≤ B := by
    simpa [M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hsample i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL.le hB)).2
  intro i
  rw [Real.norm_eq_abs, ← hm']
  change |∑ j, M⁻¹ i j * (M *ᵥ a) j| ≤ _
  calc
    |∑ j, M⁻¹ i j * (M *ᵥ a) j| ≤ ∑ j, |M⁻¹ i j * (M *ᵥ a) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M⁻¹ i j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    _ = (∑ j, |M⁻¹ i j|) * B := by rw [Finset.sum_mul]
    _ ≤ L * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      have h := Finset.single_le_sum
        (f := fun i => ∑ j, |M⁻¹ i j|) (fun z _ => by positivity) (Finset.mem_univ i)
      dsimp [L]
      linarith

private theorem taylor_smul (p : Series) (v : Plane) (s : ℝ) (n : ℕ) :
    p n (fun _ => s • v) = s^n * p n (fun _ => v) := by
  rw [(p n).map_smul_univ (fun _ => s) (fun _ => v)]
  simp

private theorem radial_dirs (δ : ℝ) (f : Plane → ℝ) (hδ : 0 < δ) (hf0 : f 0 = 0)
    (hmono : ∀ v : Plane, ‖v‖ = 1 → StrictMonoOn (fun r : ℝ => f (r • v)) (Icc 0 δ))
    (p : Series) (hp : HasFPowerSeriesAt f p 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : Plane, ‖v‖ = 1 → ∃ n ≤ N, p n (fun _ => v) ≠ 0 := by
  classical
  obtain ⟨R, hR⟩ := hp
  obtain ⟨R', hR'pos, hR'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  let r := min (δ / 2) ((R' : ℝ) / 2)
  have hr : 0 < r := by
    apply lt_min (by positivity)
    exact half_pos (by exact_mod_cast hR'pos)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (by linarith)
  have hrad (v : Plane) (hv : ‖v‖ = 1) : ∃ n, p n (fun _ => v) ≠ 0 := by
    by_contra! hn
    have hb : r • v ∈ Metric.eball (0 : Plane) R := by
      apply Metric.eball_subset_eball hR'.le
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hv, mul_one]
      exact (min_le_right _ _).trans_lt (by
        have : (0 : ℝ) < R' := by exact_mod_cast hR'pos
        linarith)
    have hsum := hR.hasSum hb
    simp_rw [zero_add, taylor_smul, hn, mul_zero] at hsum
    have hz : f (r • v) = 0 := hsum.unique hasSum_zero
    have hp' := hmono v hv (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩)
      (show r ∈ Icc 0 δ from ⟨hr.le, hrδ⟩) hr
    simp only [zero_smul, hf0] at hp'
    exact hp'.ne' hz
  let U (n : ℕ) : Set Plane := {v | p n (fun _ => v) ≠ 0}
  have hU (n : ℕ) : IsOpen (U n) := by
    have hcont : Continuous (fun v : Plane => p n (fun _ => v)) :=
      (p n).coe_continuous.comp (continuous_pi fun _ => continuous_id)
    exact isOpen_ne_fun hcont continuous_const
  have hcover : Metric.sphere (0 : Plane) 1 ⊆ ⋃ n, U n := by
    intro v hv
    rw [Metric.mem_sphere, dist_zero_right] at hv
    exact mem_iUnion.mpr (hrad v hv)
  obtain ⟨ns, hns⟩ := (isCompact_sphere (0 : Plane) 1).elim_finite_subcover U hU hcover
  let N := ns.sup id + 1
  refine ⟨N, by dsimp [N]; omega, fun v hv => ?_⟩
  have h := hns (by simpa [Metric.mem_sphere] using hv : v ∈ Metric.sphere (0 : Plane) 1)
  simp only [mem_iUnion] at h
  obtain ⟨n, hn, hnv⟩ := h
  exact ⟨n, (Finset.le_sup (f := id) hn).trans (Nat.le_succ _), hnv⟩

private theorem coefficient_min (p : Series) (N : ℕ)
    (hfirst : ∀ v : Plane, ‖v‖ = 1 → ∃ n ≤ N, p n (fun _ => v) ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : Plane, ‖v‖ = 1 →
      η ≤ ‖(fun j : Fin (N+1) => p j.val (fun _ => v))‖ := by
  let A (v : Plane) (j : Fin (N+1)) : ℝ := p j.val (fun _ => v)
  have hcont : Continuous (fun v => ‖A v‖) := by
    apply Continuous.norm
    exact continuous_pi fun j => (p j.val).coe_continuous.comp (continuous_pi fun _ => continuous_id)
  have hne : (Metric.sphere (0 : Plane) 1).Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp
  obtain ⟨v, hv, hmin⟩ :=
    (isCompact_sphere (0 : Plane) 1).exists_isMinOn hne hcont.continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hv
  obtain ⟨n, hn, hnn⟩ := hfirst v hv
  let j : Fin (N+1) := ⟨n, by omega⟩
  have hj : 0 < ‖A v j‖ := norm_pos_iff.mpr hnn
  exact ⟨‖A v‖, hj.trans_le (norm_le_pi_norm (A v) j),
    fun w hw => hmin (by simpa [Metric.mem_sphere] using hw)⟩

private theorem uniform_bound (δ : ℝ) (f : Plane → ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hf0 : f 0 = 0)
    (hmono : ∀ v : Plane, ‖v‖ = 1 → StrictMonoOn (fun r : ℝ => f (r • v)) (Icc 0 δ))
    (p : Series) (N : ℕ) (hp : HasFPowerSeriesAt f p 0) (hN : 0 < N)
    (hfirst : ∀ v : Plane, ‖v‖ = 1 → ∃ n ≤ N, p n (fun _ => v) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, ‖x‖ ≤ δ → c * ‖x‖ ^ N ≤ f x := by
  obtain ⟨η, hη, hmin⟩ := coefficient_min p N hfirst
  obtain ⟨t, ht, L, hL, hrecover⟩ := sample_coefficients N
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (hp.isBigO_sub_partialSum_pow (N+1))
  obtain ⟨ε, hε, hrem⟩ := Metric.mem_nhds_iff.mp hC₀
  let C := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have herror (x : Plane) (hx : ‖x‖ < ε) :
      |f x - p.partialSum (N+1) x| ≤ C * ‖x‖^(N+1) := by
    have hh := hrem (show x ∈ Metric.ball (0 : Plane) ε by simpa using hx)
    change ‖f (0+x) - p.partialSum (N+1) x‖ ≤ C₀ * ‖‖x‖^(N+1)‖ at hh
    rw [zero_add, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^(N+1))] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let ρ := min δ (min (ε/2) (η / (2*(L*C))))
  have hρ : 0 < ρ := lt_min hδ (lt_min (half_pos hε) (by positivity))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρε : ρ < ε :=
    ((min_le_right δ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρsmall : ρ ≤ η / (2*(L*C)) :=
    (min_le_right δ _).trans (min_le_right _ _)
  let A (v : Plane) (r : ℝ) (j : Fin (N+1)) := r^j.val * p j.val (fun _ => v)
  have hlocal (v : Plane) (hv : ‖v‖ = 1) (r : ℝ) (hr : 0 ≤ r) (hρr : r ≤ ρ) :
      (η / (2*L)) * r^N ≤ f (r • v) := by
    have hrδ := hρr.trans hρδ
    have hr1 := hrδ.trans hδ1.le
    have hm := hmono v hv
    have hpos (s : ℝ) (hs : s ∈ Icc 0 δ) : 0 ≤ f (s • v) := by
      simpa [hf0] using hm.monotoneOn (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩) hs hs.1
    have hmul (i : Fin (N+1)) : 0 ≤ (t i)*r ∧ (t i)*r ≤ r := by
      exact ⟨mul_nonneg (ht i).1 hr, mul_le_of_le_one_left hr (ht i).2⟩
    have hsample (i : Fin (N+1)) : |∑ j, A v r j * t i ^ (j : ℕ)| ≤
        f (r • v) + C * r^(N+1) := by
      have hs := hmul i
      have hsδ : (t i)*r ∈ Icc 0 δ := ⟨hs.1, hs.2.trans hrδ⟩
      have hf := hm.monotoneOn hsδ (show r ∈ Icc 0 δ from ⟨hr, hrδ⟩) hs.2
      have hn : ‖((t i)*r) • v‖ = (t i)*r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hv, mul_one]
      have herr := herror (((t i)*r) • v) (by rw [hn]; exact (hs.2.trans hρr).trans_lt hρε)
      rw [hn] at herr
      have eqsample :
          (∑ j, A v r j * t i ^ (j : ℕ)) = p.partialSum (N+1) (((t i)*r) • v) := by
        unfold FormalMultilinearSeries.partialSum
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        rw [taylor_smul, mul_pow]
        dsimp [A]
        ring
      have hb : C * ((t i)*r)^(N+1) ≤ C * r^(N+1) := by gcongr <;> first | exact hs.1 | exact hs.2
      rw [eqsample, abs_le]
      rw [abs_le] at herr
      have hpt := hpos ((t i)*r) hsδ
      constructor <;> linarith [herr.1, herr.2]
    have hup := hrecover (A v r) _ (by positivity [hpos r ⟨hr, hrδ⟩]) hsample
    let raw : Fin (N+1) → ℝ := fun j => p j.val (fun _ => v)
    have hdown : η * r^N ≤ ‖A v r‖ := by
      calc
        _ ≤ ‖raw‖ * r^N := mul_le_mul_of_nonneg_right (hmin v hv) (by positivity)
        _ = ‖(r^N : ℝ) • raw‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
        _ ≤ _ := by
          apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          intro j
          simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (pow_nonneg hr _)]
          calc
            _ ≤ r^j.val * |raw j| := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hr hr1 (by omega)) (abs_nonneg _)
            _ = ‖A v r j‖ := by rw [Real.norm_eq_abs]; simp [A, raw, abs_mul, abs_of_nonneg hr]
            _ ≤ _ := norm_le_pi_norm (A v r) j
    have hsmall : (2*(L*C))*r ≤ η := by
      have := (le_div_iff₀ (by positivity : 0 < 2*(L*C))).1 (hρr.trans hρsmall)
      linarith
    have htiny : (L*C) * r^(N+1) ≤ (η/2)*r^N := by
      rw [pow_succ]
      calc
        _ = ((L*C)*r) * r^N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 2*L by positivity)).2
    nlinarith [hdown.trans hup]
  let c := (η / (2*L)) * ρ^N
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro x hx
  let r := ‖x‖
  by_cases hr0 : r = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hr0
    subst x
    rw [hf0]
    simp only [norm_zero]
    simp [zero_pow hN.ne']
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (fun h => hr0 h.symm)
  let v := r⁻¹ • x
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hrv : r • v = x := by simp [v, smul_smul, mul_inv_cancel₀ hr.ne']
  have hnorm_le : r^N ≤ 1 := pow_le_one₀ hr.le (hx.trans hδ1.le)
  by_cases hl : r ≤ ρ
  · have hb := hlocal v hv r hr.le hl
    rw [hrv] at hb
    have hρpow : ρ^N ≤ 1 := pow_le_one₀ hρ.le (hρδ.trans hδ1.le)
    calc
      _ ≤ (η / (2*L))*r^N := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hρpow) (by positivity)
      _ ≤ _ := hb
  · have hb := hlocal v hv ρ hρ.le le_rfl
    have hm := (hmono v hv).monotoneOn (show ρ ∈ Icc 0 δ from ⟨hρ.le, hρδ⟩)
      (show r ∈ Icc 0 δ from ⟨hr.le, hx⟩) (le_of_not_ge hl)
    rw [hrv] at hm
    exact (mul_le_of_le_one_right hc.le hnorm_le).trans (hb.trans hm)

end MO470988

theorem OMA.solution : type_of% @OMA.S_mo_470988.main := by
  intro δ f hδ hδ1 hanalytic hf0 hmono
  have hp0 := hanalytic 0 (by simpa using hδ.le : (0 : OMA.S_mo_470988.Plane) ∈
    Metric.closedBall 0 δ)
  obtain ⟨p, hp⟩ := hp0
  obtain ⟨N, hN, hfirst⟩ := MO470988.radial_dirs δ f hδ hf0 hmono p hp
  obtain ⟨c, hc, hbound⟩ := MO470988.uniform_bound δ f hδ hδ1 hf0 hmono p N hp hN hfirst
  exact ⟨⟨N, c, hN, hc, hbound⟩,
    fun p' N' hp' hN' hfirst' => MO470988.uniform_bound δ f hδ hδ1 hf0 hmono p' N' hp' hN' hfirst'⟩
