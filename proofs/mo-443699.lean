import OMAStatements.S_mo_443699

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_443699

namespace OMA.P_mo_443699

/-! ### Section 0: Basic Quadratic Form, Rayleigh Quotient & Elementary Cauchy–Schwarz -/

private lemma euclidNormSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ euclidNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma euclidNormSq_pos_iff {n : ℕ} (u : Fin n → ℝ) :
    0 < euclidNormSq u ↔ u ≠ 0 := by
  unfold euclidNormSq
  constructor
  · intro hpos hu
    subst hu
    simp at hpos
  · intro hne
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (u j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

private lemma ellipsoidQuad_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (u : Fin n → ℝ) :
    0 ≤ ellipsoidQuad a u :=
  Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (ha j).le

private lemma ellipsoidQuad_pos_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (u : Fin n → ℝ) :
    0 < ellipsoidQuad a u ↔ u ≠ 0 := by
  unfold ellipsoidQuad
  constructor
  · intro hpos hu
    subst hu
    simp at hpos
  · intro hne
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (ha j).le)
      ⟨j₀, Finset.mem_univ j₀, div_pos (sq_pos_of_ne_zero hj₀) (ha j₀)⟩

private lemma euclidNormSq_smul {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    euclidNormSq (c • u) = c ^ 2 * euclidNormSq u := by
  unfold euclidNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow]

private lemma ellipsoidQuad_smul {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (u : Fin n → ℝ) :
    ellipsoidQuad a (c • u) = c ^ 2 * ellipsoidQuad a u := by
  unfold ellipsoidQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow, mul_div_assoc]

private lemma rayleigh_smul {n : ℕ} (a : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (u : Fin n → ℝ) :
    rayleigh a (c • u) = rayleigh a u := by
  unfold rayleigh
  rw [euclidNormSq_smul, ellipsoidQuad_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private lemma continuous_euclidNormSq (n : ℕ) : Continuous (euclidNormSq (n := n)) := by
  unfold euclidNormSq
  fun_prop

private lemma continuous_ellipsoidQuad {n : ℕ} (a : Fin n → ℝ) :
    Continuous (ellipsoidQuad a) := by
  unfold ellipsoidQuad
  fun_prop

private lemma aMax_pos {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a := by
  have h0 : a ⟨0, hn⟩ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a :=
    Finset.le_sup' a (Finset.mem_univ ⟨0, hn⟩)
  exact lt_of_lt_of_le (ha ⟨0, hn⟩) h0

private lemma aMin_pos {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a := by
  rw [Finset.lt_inf'_iff]
  intro j _
  exact ha j

private lemma euclidNormSq_le_aMax_mul_quad {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (u : Fin n → ℝ) :
    euclidNormSq u ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a * ellipsoidQuad a u := by
  set M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a
  unfold euclidNormSq ellipsoidQuad
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : a j ≤ M := Finset.le_sup' a (Finset.mem_univ j)
  have haj : 0 < a j := ha j
  calc (u j) ^ 2 = a j * ((u j) ^ 2 / a j) := by field_simp [haj.ne']
    _ ≤ M * ((u j) ^ 2 / a j) := mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) haj.le)

private lemma aMin_mul_quad_le_euclidNormSq {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (u : Fin n → ℝ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a * ellipsoidQuad a u ≤
      euclidNormSq u := by
  set m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a
  unfold euclidNormSq ellipsoidQuad
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : m ≤ a j := Finset.inf'_le a (Finset.mem_univ j)
  have haj : 0 < a j := ha j
  calc m * ((u j) ^ 2 / a j) ≤ a j * ((u j) ^ 2 / a j) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) haj.le)
    _ = (u j) ^ 2 := by field_simp [haj.ne']

private lemma rayleigh_le_aMax {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (u : Fin n → ℝ) :
    rayleigh a u ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a := by
  unfold rayleigh
  by_cases hu : u = 0
  · subst hu
    simp only [euclidNormSq, ellipsoidQuad, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, Finset.sum_const_zero, div_zero]
    exact (aMax_pos hn ha).le
  · have hq : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu
    rw [div_le_iff₀ hq]
    exact euclidNormSq_le_aMax_mul_quad hn ha u

private lemma aMin_le_rayleigh {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) {u : Fin n → ℝ} (hu : u ≠ 0) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a ≤ rayleigh a u := by
  unfold rayleigh
  have hq : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu
  rw [le_div_iff₀ hq]
  exact aMin_mul_quad_le_euclidNormSq hn ha u

private lemma rayleigh_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (u : Fin n → ℝ) :
    0 ≤ rayleigh a u :=
  div_nonneg (euclidNormSq_nonneg u) (ellipsoidQuad_nonneg ha u)

private lemma lambdaA_bddAbove {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (K : Submodule ℝ (Fin n → ℝ)) :
    BddAbove ((fun u => euclidNormSq u) '' ((K : Set (Fin n → ℝ)) ∩ ellipsoid a)) := by
  refine ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a, ?_⟩
  rintro r ⟨u, ⟨_, huU⟩, rfl⟩
  have h1 := euclidNormSq_le_aMax_mul_quad hn ha u
  have h2 : ellipsoidQuad a u ≤ 1 := huU
  have hM : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a := (aMax_pos hn ha).le
  nlinarith

private lemma lambdaA_nonempty {n : ℕ} {a : Fin n → ℝ} (K : Submodule ℝ (Fin n → ℝ)) :
    ((fun u => euclidNormSq u) '' ((K : Set (Fin n → ℝ)) ∩ ellipsoid a)).Nonempty := by
  refine ⟨0, 0, ⟨K.zero_mem, ?_⟩, by simp [euclidNormSq]⟩
  simp [ellipsoid, ellipsoidQuad]

private lemma lambdaA_nonneg {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (K : Submodule ℝ (Fin n → ℝ)) : 0 ≤ lambdaA a K := by
  unfold lambdaA
  refine le_csSup (lambdaA_bddAbove hn ha K) ⟨0, ⟨K.zero_mem, ?_⟩, by simp [euclidNormSq]⟩
  simp [ellipsoid, ellipsoidQuad]

private lemma lambdaA_le_aMax {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (K : Submodule ℝ (Fin n → ℝ)) :
    lambdaA a K ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a := by
  unfold lambdaA
  refine csSup_le (lambdaA_nonempty K) ?_
  rintro r ⟨u, ⟨_, huU⟩, rfl⟩
  have h1 := euclidNormSq_le_aMax_mul_quad hn ha u
  have h2 : ellipsoidQuad a u ≤ 1 := huU
  have hM : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a := (aMax_pos hn ha).le
  nlinarith

private lemma rayleigh_le_lambdaA {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {K : Submodule ℝ (Fin n → ℝ)} {u : Fin n → ℝ} (huK : u ∈ K) (hu0 : u ≠ 0) :
    rayleigh a u ≤ lambdaA a K := by
  have hq : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu0
  set c := (Real.sqrt (ellipsoidQuad a u))⁻¹
  have hc2 : c ^ 2 = (ellipsoidQuad a u)⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hq.le]
  have hmem : c • u ∈ (K : Set (Fin n → ℝ)) ∩ ellipsoid a := by
    refine ⟨K.smul_mem c huK, ?_⟩
    show ellipsoidQuad a (c • u) ≤ 1
    rw [ellipsoidQuad_smul, hc2, inv_mul_cancel₀ hq.ne']
  have hnorm : euclidNormSq (c • u) = rayleigh a u := by
    rw [euclidNormSq_smul, hc2, rayleigh, div_eq_inv_mul]
  rw [← hnorm]
  exact le_csSup (lambdaA_bddAbove hn ha K) ⟨c • u, hmem, rfl⟩

private lemma lambdaA_bot {n : ℕ} (a : Fin n → ℝ) :
    lambdaA a (⊥ : Submodule ℝ (Fin n → ℝ)) = 0 := by
  unfold lambdaA
  have hset : (fun u => euclidNormSq u) '' ((⊥ : Submodule ℝ (Fin n → ℝ)) ∩ ellipsoid a) = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_bot,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨rfl, _⟩, rfl⟩
      simp [euclidNormSq]
    · rintro rfl
      exact ⟨0, ⟨rfl, by simp [ellipsoid, ellipsoidQuad]⟩, by simp [euclidNormSq]⟩
  rw [hset, csSup_singleton]

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ}
    (hA2 : Integrable (fun x => (A x) ^ 2) μ)
    (hB2 : Integrable (fun x => (B x) ^ 2) μ)
    (hAB : Integrable (fun x => A x * B x) μ) :
    |∫ x, A x * B x ∂μ| ≤
      Real.sqrt (∫ x, (A x) ^ 2 ∂μ) * Real.sqrt (∫ x, (B x) ^ 2 ∂μ) := by
  set a := ∫ x, (A x) ^ 2 ∂μ
  set b := ∫ x, A x * B x ∂μ
  set c := ∫ x, (B x) ^ 2 ∂μ
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg (A x)
  have hc : 0 ≤ c := integral_nonneg fun x => sq_nonneg (B x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * A x + B x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : Integrable (fun x => t ^ 2 * (A x) ^ 2) μ := hA2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => (2 * t) * (A x * B x)) μ := hAB.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (A x) ^ 2 + (2 * t) * (A x * B x)) μ := h1.add h2
    have hexp : (fun x => (t * A x + B x) ^ 2) =
        fun x => (t ^ 2 * (A x) ^ 2 + (2 * t) * (A x * B x)) + (B x) ^ 2 := by
      ext x; ring
    rw [hexp, integral_add h12 hB2, integral_add h1 h2, integral_const_mul,
        integral_const_mul] at hnn
    linarith
  have hdisc : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb0 : b = 0 := by
        by_contra hbne
        have h := hquad (-(c + 1) / (2 * b))
        rw [← ha0] at h
        have hsimp : (-(c + 1) / (2 * b)) ^ 2 * 0 + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
          field_simp [hbne]; ring
        linarith
      rw [hb0, ← ha0]; norm_num
    · have h := hquad (-b / a)
      have hsimp : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = c - b ^ 2 / a := by
        field_simp [hapos.ne']; ring
      rw [hsimp] at h
      have h1 : b ^ 2 / a ≤ c := by linarith
      have h2 := (div_le_iff₀ hapos).mp h1
      linarith
  calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha c

/-! ### Section 1: Rayleigh-Quotient Characterization, Attainment, and Constant Weight -/

private lemma exists_min_on_unit_sphere {n : ℕ} {a : Fin n → ℝ}
    {K : Submodule ℝ (Fin n → ℝ)} (hK : 1 ≤ Module.finrank ℝ K) :
    ∃ u₀ : Fin n → ℝ, u₀ ∈ K ∧ euclidNormSq u₀ = 1 ∧
      ∀ u ∈ K, euclidNormSq u = 1 → ellipsoidQuad a u₀ ≤ ellipsoidQuad a u := by
  let S : Set (Fin n → ℝ) := (K : Set (Fin n → ℝ)) ∩ {u | euclidNormSq u = 1}
  have hK_closed : IsClosed (K : Set (Fin n → ℝ)) := Submodule.closed_of_finiteDimensional K
  have hS_closed : IsClosed S :=
    hK_closed.inter (isClosed_singleton.preimage (continuous_euclidNormSq n))
  have hS_sub : S ⊆ Metric.closedBall 0 1 := by
    intro u ⟨_, hu1⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    have hsq : (u j) ^ 2 ≤ 1 := by
      have hle : (u j) ^ 2 ≤ euclidNormSq u :=
        Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
      linarith [show euclidNormSq u = 1 from hu1]
    nlinarith [sq_abs (u j)]
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
    hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    have hne : K ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hK
      omega
    obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpos : 0 < euclidNormSq v := (euclidNormSq_pos_iff v).mpr hv0
    refine ⟨(Real.sqrt (euclidNormSq v))⁻¹ • v, K.smul_mem _ hvK, ?_⟩
    show euclidNormSq ((Real.sqrt (euclidNormSq v))⁻¹ • v) = 1
    rw [euclidNormSq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_compact.exists_isMinOn hS_ne
    (continuous_ellipsoidQuad a).continuousOn
  exact ⟨u₀, hu₀S.1, hu₀S.2, fun u huK hu1 => hu₀_min ⟨huK, hu1⟩⟩

private lemma part1 :
    ∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ j, 0 < a j) →
        ∀ (K : Submodule ℝ (Fin n → ℝ)), 1 ≤ Module.finrank ℝ K →
          (lambdaA a K = sSup {r : ℝ | ∃ u ∈ K, u ≠ 0 ∧ r = rayleigh a u}) ∧
          ((lambdaA a K)⁻¹ =
            sInf {r : ℝ | ∃ u ∈ K, euclidNormSq u = 1 ∧ r = ellipsoidQuad a u}) ∧
          (∃ u ∈ (K : Set (Fin n → ℝ)) ∩ ellipsoid a, euclidNormSq u = lambdaA a K) ∧
          (∀ α : ℝ, (∀ j, a j = α) → lambdaA a K = α) := by
  intro n hn a ha K hK
  obtain ⟨u₀, hu₀K, hu₀1, hu₀min⟩ := exists_min_on_unit_sphere (a := a) hK
  have hu₀0 : u₀ ≠ 0 := (euclidNormSq_pos_iff u₀).mp (by linarith)
  set q₀ := ellipsoidQuad a u₀
  have hq₀_pos : 0 < q₀ := (ellipsoidQuad_pos_iff ha u₀).mpr hu₀0
  have hray_le : ∀ u ∈ K, u ≠ 0 → rayleigh a u ≤ q₀⁻¹ := by
    intro u huK hu0
    have hnu : 0 < euclidNormSq u := (euclidNormSq_pos_iff u).mpr hu0
    have hqu : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu0
    set w := (Real.sqrt (euclidNormSq u))⁻¹ • u
    have hw1 : euclidNormSq w = 1 := by
      rw [euclidNormSq_smul, inv_pow, Real.sq_sqrt hnu.le, inv_mul_cancel₀ hnu.ne']
    have hqw : q₀ ≤ ellipsoidQuad a w := hu₀min w (K.smul_mem _ huK) hw1
    rw [ellipsoidQuad_smul, inv_pow, Real.sq_sqrt hnu.le] at hqw
    have hmul : q₀ * euclidNormSq u ≤ ellipsoidQuad a u := by
      have h := mul_le_mul_of_nonneg_right hqw hnu.le
      rwa [mul_right_comm, inv_mul_cancel₀ hnu.ne', one_mul] at h
    unfold rayleigh
    rw [div_le_iff₀ hqu]
    have h1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hq₀_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hq₀_pos.ne', one_mul] at h1
  set v₀ := (Real.sqrt q₀)⁻¹ • u₀
  have hv₀_mem : v₀ ∈ (K : Set (Fin n → ℝ)) ∩ ellipsoid a := by
    refine ⟨K.smul_mem _ hu₀K, ?_⟩
    show ellipsoidQuad a v₀ ≤ 1
    rw [ellipsoidQuad_smul, inv_pow, Real.sq_sqrt hq₀_pos.le, inv_mul_cancel₀ hq₀_pos.ne']
  have hv₀_norm : euclidNormSq v₀ = q₀⁻¹ := by
    rw [euclidNormSq_smul, inv_pow, Real.sq_sqrt hq₀_pos.le, hu₀1, mul_one]
  have hlam_eq : lambdaA a K = q₀⁻¹ := by
    refine le_antisymm ?_ ?_
    · unfold lambdaA
      refine csSup_le (lambdaA_nonempty K) ?_
      rintro r ⟨u, ⟨huK, huU⟩, rfl⟩
      by_cases hu0 : u = 0
      · subst hu0
        simp only [euclidNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
        exact inv_nonneg.mpr hq₀_pos.le
      · have hqu : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu0
        have h1 : rayleigh a u ≤ q₀⁻¹ := hray_le u huK hu0
        have h2 : ellipsoidQuad a u ≤ 1 := huU
        have h3 : euclidNormSq u ≤ q₀⁻¹ * ellipsoidQuad a u := (div_le_iff₀ hqu).mp h1
        nlinarith [inv_nonneg.mpr hq₀_pos.le]
    · rw [← hv₀_norm]
      exact le_csSup (lambdaA_bddAbove hn ha K) ⟨v₀, hv₀_mem, rfl⟩
  have h1 : lambdaA a K = sSup {r : ℝ | ∃ u ∈ K, u ≠ 0 ∧ r = rayleigh a u} := by
    rw [hlam_eq]
    symm
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨rayleigh a u₀, u₀, hu₀K, hu₀0, rfl⟩ ?_
      rintro r ⟨u, huK, hu0, rfl⟩
      exact hray_le u huK hu0
    · have hbdd : BddAbove {r : ℝ | ∃ u ∈ K, u ≠ 0 ∧ r = rayleigh a u} :=
        ⟨q₀⁻¹, fun r ⟨u, huK, hu0, hr⟩ => hr ▸ hray_le u huK hu0⟩
      have hray0 : rayleigh a u₀ = q₀⁻¹ := by
        unfold rayleigh
        rw [hu₀1, one_div]
      rw [← hray0]
      exact le_csSup hbdd ⟨u₀, hu₀K, hu₀0, rfl⟩
  have h2 : (lambdaA a K)⁻¹ =
      sInf {r : ℝ | ∃ u ∈ K, euclidNormSq u = 1 ∧ r = ellipsoidQuad a u} := by
    rw [hlam_eq, inv_inv]
    symm
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow {r : ℝ | ∃ u ∈ K, euclidNormSq u = 1 ∧ r = ellipsoidQuad a u} :=
        ⟨q₀, fun r ⟨u, huK, hu1, hr⟩ => hr ▸ hu₀min u huK hu1⟩
      exact csInf_le hbdd ⟨u₀, hu₀K, hu₀1, rfl⟩
    · refine le_csInf ⟨q₀, u₀, hu₀K, hu₀1, rfl⟩ ?_
      rintro r ⟨u, huK, hu1, rfl⟩
      exact hu₀min u huK hu1
  have h3 : ∃ u ∈ (K : Set (Fin n → ℝ)) ∩ ellipsoid a, euclidNormSq u = lambdaA a K :=
    ⟨v₀, hv₀_mem, hv₀_norm.trans hlam_eq.symm⟩
  have h4 : ∀ α : ℝ, (∀ j, a j = α) → lambdaA a K = α := by
    intro α hα
    have hq_alpha : q₀ = α⁻¹ := by
      dsimp only [q₀]
      unfold ellipsoidQuad
      simp_rw [hα, ← Finset.sum_div]
      change euclidNormSq u₀ / α = α⁻¹
      rw [hu₀1, one_div]
    rw [hlam_eq, hq_alpha, inv_inv]
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 2: Symmetries, Monotonicity, and Sharp Courant–Fischer Range -/

private lemma lambdaA_perm {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (K : Submodule ℝ (Fin n → ℝ)) :
    lambdaA (a ∘ σ) (K.map (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap) = lambdaA a K := by
  have hfun : ∀ u : Fin n → ℝ, LinearEquiv.funCongrLeft ℝ ℝ σ u = u ∘ σ := by
    intro u; ext j; simp [LinearEquiv.funCongrLeft_apply]
  unfold lambdaA
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_map,
    LinearEquiv.coe_coe, ellipsoid, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨⟨u, huK, rfl⟩, hvU⟩, rfl⟩
    refine ⟨u, ⟨huK, ?_⟩, ?_⟩
    · have hq : ellipsoidQuad (a ∘ σ) (u ∘ σ) = ellipsoidQuad a u :=
        Equiv.sum_comp σ (fun j => (u j) ^ 2 / a j)
      rwa [hfun u, hq] at hvU
    · rw [hfun u]
      exact (Equiv.sum_comp σ (fun j => (u j) ^ 2)).symm
  · rintro ⟨u, ⟨huK, huU⟩, rfl⟩
    refine ⟨LinearEquiv.funCongrLeft ℝ ℝ σ u, ⟨⟨u, huK, rfl⟩, ?_⟩, ?_⟩
    · rw [hfun u, show ellipsoidQuad (a ∘ σ) (u ∘ σ) = ellipsoidQuad a u from
        Equiv.sum_comp σ (fun j => (u j) ^ 2 / a j)]
      exact huU
    · rw [hfun u]
      exact Equiv.sum_comp σ (fun j => (u j) ^ 2)

private lemma lambdaA_mono {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {K₁ K₂ : Submodule ℝ (Fin n → ℝ)} (hK : K₁ ≤ K₂) :
    lambdaA a K₁ ≤ lambdaA a K₂ := by
  unfold lambdaA
  refine csSup_le_csSup (lambdaA_bddAbove hn ha K₂) (lambdaA_nonempty K₁) ?_
  exact Set.image_mono (Set.inter_subset_inter_left _ hK)

private lemma coordSubmodule_finrank {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    let W : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {u | ∀ j : Fin n, ¬ p j → u j = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {u v} hu hv j hj => by simp [hu j hj, hv j hj]
        smul_mem' := fun c {u} hu j hj => by simp [hu j hj] }
    Module.finrank ℝ W = Fintype.card {j : Fin n // p j} := by
  intro W
  let e : W ≃ₗ[ℝ] ({j : Fin n // p j} → ℝ) :=
    { toFun := fun u j => u.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v =>
        ⟨fun j => if hj : p j then v ⟨j, hj⟩ else 0, fun j hj => by simp [hj]⟩
      left_inv := fun u => by
        ext j
        by_cases hj : p j
        · simp [hj]
        · simp [hj, u.2 j hj]
      right_inv := fun v => by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [e.finrank_eq, Module.finrank_pi]

private lemma lambdaA_le_top_sorted {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (hmono : Monotone a) (K : Submodule ℝ (Fin n → ℝ)) :
    lambdaA a K ≤ a ⟨n - 1, by omega⟩ := by
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a ≤ a ⟨n - 1, by omega⟩ := by
    rw [Finset.sup'_le_iff]
    intro j _
    have hj : j.val < n := j.isLt
    exact hmono (Fin.le_def.mpr (show j.val ≤ n - 1 by omega))
  exact (lambdaA_le_aMax hn ha K).trans hsup

private lemma lambdaA_ge_sorted {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (hmono : Monotone a) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {K : Submodule ℝ (Fin n → ℝ)} (hdim : Module.finrank ℝ K = d) :
    a ⟨d - 1, by omega⟩ ≤ lambdaA a K := by
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {u | ∀ j : Fin n, ¬ (d - 1 ≤ j.val) → u j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv j hj => by simp [hu j hj, hv j hj]
      smul_mem' := fun c {u} hu j hj => by simp [hu j hj] }
  have hW_dim : Module.finrank ℝ W = n - (d - 1) := by
    rw [coordSubmodule_finrank (fun j : Fin n => d - 1 ≤ j.val)]
    have hcard : Fintype.card {j : Fin n // d - 1 ≤ j.val} =
        (Finset.univ.filter (fun j : Fin n => d - 1 ≤ j.val)).card := Fintype.card_subtype _
    rw [hcard]
    have hbij : (Finset.univ.filter (fun j : Fin n => d - 1 ≤ j.val)).card =
        (Finset.Ico (d - 1) n).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨hj.2, j.isLt⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K W
  have hsup_le : Module.finrank ℝ (K ⊔ W : Submodule ℝ (Fin n → ℝ)) ≤ n := by
    calc Module.finrank ℝ (K ⊔ W : Submodule ℝ (Fin n → ℝ))
        ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      _ = n := by simp
  have hinf_pos : 1 ≤ Module.finrank ℝ (K ⊓ W : Submodule ℝ (Fin n → ℝ)) := by omega
  have hinf_ne : (K ⊓ W : Submodule ℝ (Fin n → ℝ)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨u, huKW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  rcases huKW with ⟨huK, huW⟩
  have hquad_le : a ⟨d - 1, by omega⟩ * ellipsoidQuad a u ≤ euclidNormSq u := by
    unfold ellipsoidQuad euclidNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : d - 1 ≤ j.val
    · have haj : a ⟨d - 1, by omega⟩ ≤ a j := hmono (Fin.le_def.mpr hj)
      have hpos : 0 < a j := ha j
      calc a ⟨d - 1, by omega⟩ * ((u j) ^ 2 / a j)
          ≤ a j * ((u j) ^ 2 / a j) :=
            mul_le_mul_of_nonneg_right haj (div_nonneg (sq_nonneg _) hpos.le)
        _ = (u j) ^ 2 := by field_simp [hpos.ne']
    · have huj0 : u j = 0 := huW j hj
      simp [huj0]
  have hray_ge : a ⟨d - 1, by omega⟩ ≤ rayleigh a u := by
    unfold rayleigh
    have hq : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu0
    exact (le_div_iff₀ hq).mpr hquad_le
  exact hray_ge.trans (rayleigh_le_lambdaA hn ha huK hu0)

private lemma part2 :
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (∀ (σ : Equiv.Perm (Fin n)) (K : Submodule ℝ (Fin n → ℝ)),
          lambdaA (a ∘ σ) (K.map (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap) =
            lambdaA a K) ∧
        (∀ K₁ K₂ : Submodule ℝ (Fin n → ℝ), K₁ ≤ K₂ → lambdaA a K₁ ≤ lambdaA a K₂) ∧
        (Monotone a → ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
          (∀ K : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ K = d →
            a ⟨d - 1, by omega⟩ ≤ lambdaA a K ∧ lambdaA a K ≤ a ⟨n - 1, by omega⟩) ∧
          (∃ K : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ K = d ∧ lambdaA a K = a ⟨d - 1, by omega⟩) ∧
          (∃ K : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ K = d ∧ lambdaA a K = a ⟨n - 1, by omega⟩)) := by
  intro n hn a ha
  refine ⟨lambdaA_perm a, fun _ _ h => lambdaA_mono hn ha h, ?_⟩
  intro hmono d hd1 hdn
  refine ⟨fun K hdim => ⟨lambdaA_ge_sorted hn ha hmono hd1 hdn hdim,
    lambdaA_le_top_sorted hn ha hmono K⟩, ?_, ?_⟩
  · -- Lower endpoint attained by K_low = {u | ∀ j, d ≤ j.val → u j = 0}
    let K_low : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {u | ∀ j : Fin n, ¬ (j.val < d) → u j = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {u v} hu hv j hj => by simp [hu j hj, hv j hj]
        smul_mem' := fun c {u} hu j hj => by simp [hu j hj] }
    have hdim_low : Module.finrank ℝ K_low = d := by
      rw [coordSubmodule_finrank (fun j : Fin n => j.val < d)]
      rw [Fintype.card_subtype]
      have hbij : (Finset.univ.filter (fun j : Fin n => j.val < d)).card =
          (Finset.range d).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    refine ⟨K_low, hdim_low, le_antisymm ?_ (lambdaA_ge_sorted hn ha hmono hd1 hdn hdim_low)⟩
    unfold lambdaA
    refine csSup_le (lambdaA_nonempty K_low) ?_
    rintro r ⟨u, ⟨huK, huU⟩, rfl⟩
    have hle_quad : euclidNormSq u ≤ a ⟨d - 1, by omega⟩ * ellipsoidQuad a u := by
      unfold euclidNormSq ellipsoidQuad
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j.val < d
      · have haj : a j ≤ a ⟨d - 1, by omega⟩ := hmono (Fin.le_def.mpr (show j.val ≤ d - 1 by omega))
        have hpos : 0 < a j := ha j
        calc (u j) ^ 2 = a j * ((u j) ^ 2 / a j) := by field_simp [hpos.ne']
          _ ≤ a ⟨d - 1, by omega⟩ * ((u j) ^ 2 / a j) :=
              mul_le_mul_of_nonneg_right haj (div_nonneg (sq_nonneg _) hpos.le)
      · have huj0 : u j = 0 := huK j hj
        simp [huj0]
    have hU : ellipsoidQuad a u ≤ 1 := huU
    nlinarith [ha ⟨d - 1, by omega⟩]
  · -- Upper endpoint attained by K_high = {u | ∀ j, j.val < n - d → u j = 0}
    let K_high : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {u | ∀ j : Fin n, ¬ (n - d ≤ j.val) → u j = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {u v} hu hv j hj => by simp [hu j hj, hv j hj]
        smul_mem' := fun c {u} hu j hj => by simp [hu j hj] }
    have hdim_high : Module.finrank ℝ K_high = d := by
      rw [coordSubmodule_finrank (fun j : Fin n => n - d ≤ j.val)]
      rw [Fintype.card_subtype]
      have hbij : (Finset.univ.filter (fun j : Fin n => n - d ≤ j.val)).card =
          (Finset.Ico (n - d) n).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      omega
    refine ⟨K_high, hdim_high, le_antisymm (lambdaA_le_top_sorted hn ha hmono K_high) ?_⟩
    let e : Fin n → ℝ := Pi.single ⟨n - 1, by omega⟩ 1
    have heK : e ∈ K_high := by
      intro j hj
      have hne : j ≠ ⟨n - 1, by omega⟩ := by
        intro h
        have hval : j.val = n - 1 := congrArg Fin.val h
        exact hj (by omega)
      simp [e, hne]
    have he0 : e ≠ 0 := by
      intro h
      have := congrFun h ⟨n - 1, by omega⟩
      simp [e] at this
    have hray_e : rayleigh a e = a ⟨n - 1, by omega⟩ := by
      unfold rayleigh euclidNormSq ellipsoidQuad
      have h1 : ∑ j : Fin n, (e j) ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp [e]
        · intro j _ hne; simp [e, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ j : Fin n, (e j) ^ 2 / a j = (a ⟨n - 1, by omega⟩)⁻¹ := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp [e]
        · intro j _ hne; simp [e, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, div_inv_eq_mul, one_mul]
    rw [← hray_e]
    exact rayleigh_le_lambdaA hn ha heK he0

/-! ### Section 3: Gaussian Measure Utilities & d = 1 Harmonic/Arithmetic Mean Bounds -/

private lemma gaussVec_isProb (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec
  infer_instance

private lemma gaussMat_isProb (d n : ℕ) : IsProbabilityMeasure (gaussMat d n) := by
  have := gaussVec_isProb n
  unfold gaussMat
  infer_instance

private lemma gaussVec_eq_withDensity (n : ℕ) :
    gaussVec n = (volume : Measure (Fin n → ℝ)).withDensity
      (fun g => ENNReal.ofReal (∏ j : Fin n, gaussianPDFReal 0 1 (g j))) := by
  unfold gaussVec
  refine Measure.pi_eq (μ := fun _ : Fin n => gaussianReal 0 1) fun s hs => ?_
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  have hint_prod : Integrable (fun g : Fin n → ℝ => ∏ j : Fin n, gaussianPDFReal 0 1 (g j)) volume :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1
  have hprod_nn : ∀ g : Fin n → ℝ, 0 ≤ ∏ j : Fin n, gaussianPDFReal 0 1 (g j) :=
    fun g => Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 1 (g j)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← ofReal_integral_eq_lintegral_ofReal hint_prod.integrableOn
        (Filter.Eventually.of_forall hprod_nn),
      ← integral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator
      (fun g : Fin n → ℝ => ∏ j : Fin n, gaussianPDFReal 0 1 (g j)) =
      fun g => ∏ j : Fin n, (s j).indicator (gaussianPDFReal 0 1) (g j) := by
    ext g
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hg j trivial)]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_pi, Set.mem_univ, forall_const] at hg
      push Not at hg
      obtain ⟨j₀, hj₀⟩ := hg
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)
  rw [hind, integral_fintype_prod_volume_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun j _ =>
        integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_indicator (hs j),
      ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
        (Filter.Eventually.of_forall fun t => gaussianPDFReal_nonneg 0 1 t),
      gaussianReal_of_var_ne_zero 0 h1, withDensity_apply _ (hs j)]
  rfl

private lemma gaussVec_submodule_eq_zero {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Fin n → ℝ)) = 0 := by
  have hvol : (volume : Measure (Fin n → ℝ)) (W : Set (Fin n → ℝ)) = 0 :=
    Measure.addHaar_submodule volume W hW
  rw [gaussVec_eq_withDensity n,
      withDensity_apply _ (Submodule.closed_of_finiteDimensional W).measurableSet,
      Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]

private lemma ae_gaussVec_ne_zero {n : ℕ} (hn : 0 < n) :
    ∀ᵐ g : Fin n → ℝ ∂(gaussVec n), g ≠ 0 := by
  have hbot : (⊥ : Submodule ℝ (Fin n → ℝ)) ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ (⊥ : Submodule ℝ (Fin n → ℝ)) =
        Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) := by rw [h]
    simp at h1
    omega
  have hnull : gaussVec n ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) = 0 := by
    simpa using gaussVec_submodule_eq_zero (⊥ : Submodule ℝ (Fin n → ℝ)) hbot
  rw [ae_iff]
  simpa using hnull

private lemma integral_gaussVec_coord_sq_div_normSq {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Integrable (fun g : Fin n → ℝ => (g j) ^ 2 / euclidNormSq g) (gaussVec n) ∧
    ∫ g : Fin n → ℝ, (g j) ^ 2 / euclidNormSq g ∂(gaussVec n) = (n : ℝ)⁻¹ := by
  have := gaussVec_isProb n
  have hm : ∀ k : Fin n, Measurable (fun g : Fin n → ℝ => (g k) ^ 2 / euclidNormSq g) := fun k =>
    ((measurable_pi_apply k).pow_const 2).div (continuous_euclidNormSq n).measurable
  have hbound : ∀ k : Fin n, ∀ g : Fin n → ℝ, ‖(g k) ^ 2 / euclidNormSq g‖ ≤ 1 := by
    intro k g
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (euclidNormSq_nonneg g))]
    by_cases hg : g = 0
    · subst hg
      simp [euclidNormSq]
    · have hpos : 0 < euclidNormSq g := (euclidNormSq_pos_iff g).mpr hg
      rw [div_le_one hpos]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (g i)) (Finset.mem_univ k)
  have hint : ∀ k : Fin n, Integrable (fun g : Fin n → ℝ => (g k) ^ 2 / euclidNormSq g) (gaussVec n) :=
    fun k => (integrable_const (1 : ℝ)).mono' (hm k).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbound k))
  refine ⟨hint j, ?_⟩
  have hsymm : ∀ k : Fin n,
      ∫ g : Fin n → ℝ, (g k) ^ 2 / euclidNormSq g ∂(gaussVec n) =
        ∫ g : Fin n → ℝ, (g j) ^ 2 / euclidNormSq g ∂(gaussVec n) := by
    intro k
    let σ : Equiv.Perm (Fin n) := Equiv.swap k j
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ)
        (gaussVec n) (gaussVec n) :=
      measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 1) σ
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    have hpi : ∀ i : Fin n, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ g) i = g (σ.symm i) := by
      intro i
      simpa [MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ g (σ.symm i)
    have hnorm : euclidNormSq (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ g) =
        euclidNormSq g := by
      unfold euclidNormSq
      simp_rw [hpi]
      exact Equiv.sum_comp σ.symm (fun i => (g i) ^ 2)
    rw [hpi k, hnorm]
    have hsk : σ.symm k = j := by simp [σ]
    rw [hsk]
  have hsum_one : ∀ᵐ g : Fin n → ℝ ∂(gaussVec n),
      ∑ k : Fin n, (g k) ^ 2 / euclidNormSq g = 1 := by
    filter_upwards [ae_gaussVec_ne_zero hn] with g hg0
    rw [← Finset.sum_div]
    exact div_self ((euclidNormSq_pos_iff g).mpr hg0).ne'
  have hsum_int : ∑ k : Fin n, ∫ g : Fin n → ℝ, (g k) ^ 2 / euclidNormSq g ∂(gaussVec n) = 1 := by
    rw [← integral_finsetSum _ fun k _ => hint k, integral_congr_ae hsum_one,
        integral_const, probReal_univ, one_smul]
  rw [Finset.sum_congr rfl fun k _ => hsymm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_int
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc ∫ g : Fin n → ℝ, (g j) ^ 2 / euclidNormSq g ∂(gaussVec n)
      = (n : ℝ)⁻¹ * ((n : ℝ) * ∫ g : Fin n → ℝ, (g j) ^ 2 / euclidNormSq g ∂(gaussVec n)) := by
          field_simp [hn0]
    _ = (n : ℝ)⁻¹ := by rw [hsum_int, mul_one]

private lemma integrable_rayleigh {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    Integrable (fun g : Fin n → ℝ => rayleigh a g) (gaussVec n) := by
  have := gaussVec_isProb n
  have hm : Measurable (fun g : Fin n → ℝ => rayleigh a g) :=
    (continuous_euclidNormSq n).measurable.div (continuous_ellipsoidQuad a).measurable
  refine (integrable_const (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (rayleigh_nonneg ha g)]
  exact rayleigh_le_aMax hn ha g

private lemma lambdaA_span_single {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {g : Fin n → ℝ} (hg0 : g ≠ 0) :
    lambdaA a (Submodule.span ℝ ({g} : Set (Fin n → ℝ))) = rayleigh a g := by
  have hK1 : 1 ≤ Module.finrank ℝ (Submodule.span ℝ ({g} : Set (Fin n → ℝ))) := by
    rw [finrank_span_singleton hg0]
  rw [(part1 n hn a ha _ hK1).1]
  have hset : {r : ℝ | ∃ u ∈ Submodule.span ℝ ({g} : Set (Fin n → ℝ)), u ≠ 0 ∧ r = rayleigh a u} =
      {rayleigh a g} := by
    ext r
    simp only [Set.mem_ofPred_eq, Submodule.mem_span_singleton, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨c, rfl⟩, hu0, rfl⟩
      have hc0 : c ≠ 0 := by
        intro hc; subst hc; exact hu0 (zero_smul ℝ g)
      exact rayleigh_smul a hc0 g
    · rintro rfl
      exact ⟨g, ⟨1, one_smul ℝ g⟩, hg0, rfl⟩
  rw [hset, csSup_singleton]

private lemma muD_one_eq_mu1 {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    muD 1 a = mu1 a := by
  have := gaussVec_isProb n
  have := gaussMat_isProb 1 n
  unfold muD mu1
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1)) (gaussMat 1 n) (gaussVec n) :=
    measurePreserving_eval (fun _ : Fin 1 => gaussVec n) 0
  have hae_ne : ∀ᵐ G : Fin 1 → Fin n → ℝ ∂(gaussMat 1 n), G 0 ≠ 0 := by
    have hnull : gaussMat 1 n {G : Fin 1 → Fin n → ℝ | G 0 = 0} = 0 := by
      have hpre : {G : Fin 1 → Fin n → ℝ | G 0 = 0} =
          (Function.eval (0 : Fin 1) : (Fin 1 → Fin n → ℝ) → Fin n → ℝ) ⁻¹'
            ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) := rfl
      rw [hpre, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
      have h := ae_gaussVec_ne_zero hn
      rw [ae_iff] at h
      simpa using h
    rw [ae_iff]
    simpa using hnull
  have hae_eq : ∀ᵐ G : Fin 1 → Fin n → ℝ ∂(gaussMat 1 n),
      lambdaA a (Submodule.span ℝ (Set.range G)) = rayleigh a (G 0) := by
    filter_upwards [hae_ne] with G hG0
    have hrange : Set.range G = {G 0} := by
      ext v
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Fin.eq_zero i]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hrange]
    exact lambdaA_span_single hn ha hG0
  rw [integral_congr_ae hae_eq]
  have hm : Measurable (rayleigh a) :=
    (continuous_euclidNormSq n).measurable.div (continuous_ellipsoidQuad a).measurable
  have h := integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable hm.aestronglyMeasurable
    (μ := gaussMat 1 n)
  change ∫ g : Fin n → ℝ, rayleigh a g ∂(Measure.map (Function.eval (0 : Fin 1)) (gaussMat 1 n)) =
    ∫ G : Fin 1 → Fin n → ℝ, rayleigh a (G 0) ∂(gaussMat 1 n) at h
  rw [hmp.map_eq] at h
  exact h.symm

private lemma part3 :
    ∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹ ≤ mu1 a) ∧
        (mu1 a ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, a j) ∧
        (muD 1 a = mu1 a) := by
  intro n hn a ha
  have := gaussVec_isProb n
  have hcoord := fun j : Fin n => integral_gaussVec_coord_sq_div_normSq hn j
  have hint_ray := integrable_rayleigh hn ha
  -- Upper bound: mu1 a ≤ arithmetic mean
  have hupper : mu1 a ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, a j := by
    have hpt : ∀ᵐ g : Fin n → ℝ ∂(gaussVec n),
        rayleigh a g ≤ ∑ j : Fin n, a j * ((g j) ^ 2 / euclidNormSq g) := by
      filter_upwards [ae_gaussVec_ne_zero hn] with g hg0
      have hnu : 0 < euclidNormSq g := (euclidNormSq_pos_iff g).mpr hg0
      have hqu : 0 < ellipsoidQuad a g := (ellipsoidQuad_pos_iff ha g).mpr hg0
      have hcs : (euclidNormSq g) ^ 2 ≤
          ellipsoidQuad a g * (∑ j : Fin n, a j * (g j) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun j : Fin n => |g j| / Real.sqrt (a j))
          (g := fun j : Fin n => |g j| * Real.sqrt (a j))
        have hL : ∑ j : Fin n, (|g j| / Real.sqrt (a j)) * (|g j| * Real.sqrt (a j)) =
            euclidNormSq g := by
          unfold euclidNormSq
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : Real.sqrt (a j) ≠ 0 := (Real.sqrt_pos.mpr (ha j)).ne'
          calc (|g j| / Real.sqrt (a j)) * (|g j| * Real.sqrt (a j))
              = |g j| ^ 2 := by field_simp [hsq]
            _ = (g j) ^ 2 := sq_abs (g j)
        have hR1 : ∑ j : Fin n, (|g j| / Real.sqrt (a j)) ^ 2 = ellipsoidQuad a g := by
          unfold ellipsoidQuad
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [div_pow, sq_abs, Real.sq_sqrt (ha j).le]
        have hR2 : ∑ j : Fin n, (|g j| * Real.sqrt (a j)) ^ 2 = ∑ j : Fin n, a j * (g j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, sq_abs, Real.sq_sqrt (ha j).le, mul_comm]
        rwa [hL, hR1, hR2] at h
      have hsum_eq : ∑ j : Fin n, a j * ((g j) ^ 2 / euclidNormSq g) =
          (∑ j : Fin n, a j * (g j) ^ 2) / euclidNormSq g := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum_eq, rayleigh, div_le_div_iff₀ hqu hnu]
      linarith [show euclidNormSq g * euclidNormSq g = (euclidNormSq g) ^ 2 by ring]
    have hint_rhs : Integrable (fun g : Fin n → ℝ =>
        ∑ j : Fin n, a j * ((g j) ^ 2 / euclidNormSq g)) (gaussVec n) :=
      integrable_finsetSum _ fun j _ => (hcoord j).1.const_mul (a j)
    calc mu1 a = ∫ g : Fin n → ℝ, rayleigh a g ∂(gaussVec n) := rfl
      _ ≤ ∫ g : Fin n → ℝ, (∑ j : Fin n, a j * ((g j) ^ 2 / euclidNormSq g)) ∂(gaussVec n) :=
            integral_mono_ae hint_ray hint_rhs hpt
      _ = ∑ j : Fin n, a j * ∫ g : Fin n → ℝ, (g j) ^ 2 / euclidNormSq g ∂(gaussVec n) := by
            rw [integral_finsetSum _ fun j _ => (hcoord j).1.const_mul (a j)]
            refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      _ = ∑ j : Fin n, a j * (n : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun j _ => by rw [(hcoord j).2]
      _ = (n : ℝ)⁻¹ * ∑ j : Fin n, a j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Lower bound: harmonic mean ≤ mu1 a via Cauchy–Schwarz on √(rayleigh) * √(rayleigh⁻¹)
  have hlower : ((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹ ≤ mu1 a := by
    let A : (Fin n → ℝ) → ℝ := fun g => Real.sqrt (rayleigh a g)
    let B : (Fin n → ℝ) → ℝ := fun g => Real.sqrt ((rayleigh a g)⁻¹)
    have hA2_eq : (fun g => (A g) ^ 2) = fun g => rayleigh a g := by
      ext g
      exact Real.sq_sqrt (rayleigh_nonneg ha g)
    have hB2_eq : (fun g => (B g) ^ 2) = fun g => (rayleigh a g)⁻¹ := by
      ext g
      exact Real.sq_sqrt (inv_nonneg.mpr (rayleigh_nonneg ha g))
    have hB2_ae : (fun g : Fin n → ℝ => (rayleigh a g)⁻¹) =ᵐ[gaussVec n]
        fun g => ∑ j : Fin n, (a j)⁻¹ * ((g j) ^ 2 / euclidNormSq g) := by
      filter_upwards [ae_gaussVec_ne_zero hn] with g _
      unfold rayleigh ellipsoidQuad
      rw [inv_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hint_B2_rhs : Integrable (fun g : Fin n → ℝ =>
        ∑ j : Fin n, (a j)⁻¹ * ((g j) ^ 2 / euclidNormSq g)) (gaussVec n) :=
      integrable_finsetSum _ fun j _ => (hcoord j).1.const_mul (a j)⁻¹
    have hA2_int : Integrable (fun g => (A g) ^ 2) (gaussVec n) := by
      rw [hA2_eq]; exact hint_ray
    have hB2_int : Integrable (fun g => (B g) ^ 2) (gaussVec n) := by
      rw [hB2_eq]
      exact hint_B2_rhs.congr hB2_ae.symm
    have hAB_ae : (fun g : Fin n → ℝ => A g * B g) =ᵐ[gaussVec n] fun _ => (1 : ℝ) := by
      filter_upwards [ae_gaussVec_ne_zero hn] with g hg0
      have hpos : 0 < rayleigh a g :=
        div_pos ((euclidNormSq_pos_iff g).mpr hg0) ((ellipsoidQuad_pos_iff ha g).mpr hg0)
      dsimp only [A, B]
      rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
    have hAB_int : Integrable (fun g => A g * B g) (gaussVec n) :=
      (integrable_const (1 : ℝ)).congr hAB_ae.symm
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hA2_int hB2_int hAB_int
    have hAB_one : ∫ g : Fin n → ℝ, A g * B g ∂(gaussVec n) = 1 := by
      rw [integral_congr_ae hAB_ae, integral_const, probReal_univ, one_smul]
    have hB2_val : ∫ g : Fin n → ℝ, (B g) ^ 2 ∂(gaussVec n) = (n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹ := by
      rw [hB2_eq, integral_congr_ae hB2_ae,
          integral_finsetSum _ fun j _ => (hcoord j).1.const_mul (a j)⁻¹]
      have hterm : ∀ j : Fin n,
          ∫ g : Fin n → ℝ, (a j)⁻¹ * ((g j) ^ 2 / euclidNormSq g) ∂(gaussVec n) =
            (n : ℝ)⁻¹ * (a j)⁻¹ := fun j => by
        rw [integral_const_mul, (hcoord j).2, mul_comm]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    rw [hAB_one, abs_one, hA2_eq, hB2_val] at hcs
    have hmu_nn : 0 ≤ mu1 a := integral_nonneg fun g => rayleigh_nonneg ha g
    have hH_pos : 0 < (n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsum_pos : 0 < ∑ j : Fin n, (a j)⁻¹ :=
        Finset.sum_pos (fun j _ => inv_pos.mpr (ha j)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      exact mul_pos (inv_pos.mpr hn_pos) hsum_pos
    have hsq : 1 ≤ mu1 a * ((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹) := by
      have h1 : (1 : ℝ) ^ 2 ≤
          (Real.sqrt (mu1 a) * Real.sqrt ((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)) ^ 2 :=
        pow_le_pow_left₀ zero_le_one hcs 2
      rw [one_pow, mul_pow, Real.sq_sqrt hmu_nn, Real.sq_sqrt hH_pos.le] at h1
      exact h1
    exact (inv_le_iff_one_le_mul₀' hH_pos).mpr (by linarith)
  exact ⟨hlower, hupper, muD_one_eq_mu1 hn ha⟩

/-! ### Section 4: Exact Closed Form for n = 2, d = 1 (Geometric Mean √(a₀ * a₁)) -/

private lemma trig_integral_geom_mean {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁)⁻¹ =
      Real.sqrt (a₀ * a₁) := by
  let g : ℝ → ℝ := fun θ => (Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁)⁻¹
  have hg_pos : ∀ θ : ℝ, 0 < Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁ := by
    intro θ
    have h1 := Real.cos_sq_add_sin_sq θ
    have hm : 0 < min a₀⁻¹ a₁⁻¹ := lt_min (inv_pos.mpr ha₀) (inv_pos.mpr ha₁)
    have h2 : min a₀⁻¹ a₁⁻¹ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤
        Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁ := by
      rw [mul_add, div_eq_mul_inv, div_eq_mul_inv]
      exact add_le_add
        (by rw [mul_comm (Real.cos θ ^ 2)]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (by rw [mul_comm (Real.sin θ ^ 2)]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [h1, mul_one] at h2
    linarith
  have hg_cont : Continuous g :=
    Continuous.inv₀
      (((Real.continuous_cos.pow 2).div_const a₀).add ((Real.continuous_sin.pow 2).div_const a₁))
      fun θ => (hg_pos θ).ne'
  have hg_pi : ∀ θ : ℝ, g (θ + Real.pi) = g θ := by
    intro θ
    simp [g, Real.cos_add_pi, Real.sin_add_pi]
  have hg_sub : ∀ θ : ℝ, g (Real.pi - θ) = g θ := by
    intro θ
    simp [g, Real.cos_pi_sub, Real.sin_pi_sub]
  -- Reduce [0, 2π] to 4 * [0, π/2]
  have hhalf : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
    have h2 : ∫ θ in Real.pi..(2 * Real.pi), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      have hshift := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
      simp only [zero_add, ← two_mul] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun θ _ => hg_pi θ
    rw [h1, h2, two_mul]
  have hquarter : ∫ θ in (0 : ℝ)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
    have h2 : ∫ θ in (Real.pi / 2)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
      have hsub := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      have hpi2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      rw [sub_zero, hpi2] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ => hg_sub θ
    rw [h1, h2, two_mul]
  -- Evaluate ∫_0^{π/2} g θ dθ = (π / 2) * √(a₀ * a₁) via antiderivative F on [0, b] as b → (π/2)⁻
  let c : ℝ := Real.sqrt (a₀ / a₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos ha₀ ha₁)
  let F : ℝ → ℝ := fun θ => Real.sqrt (a₀ * a₁) * Real.arctan (c * Real.tan θ)
  have hF_deriv : ∀ θ : ℝ, θ ∈ Set.Ico (0 : ℝ) (Real.pi / 2) → HasDerivAt F (g θ) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hcos_pos.ne'
    have hctan : HasDerivAt (fun x => c * Real.tan x) (c * (1 / Real.cos θ ^ 2)) θ :=
      htan.const_mul c
    have harctan := (Real.hasDerivAt_arctan (c * Real.tan θ)).comp θ hctan
    have hF' := harctan.const_mul (Real.sqrt (a₀ * a₁))
    refine hF'.congr_deriv ?_
    have hsc : Real.sqrt (a₀ * a₁) * c = a₀ := by
      dsimp only [c]
      rw [← Real.sqrt_mul (mul_pos ha₀ ha₁).le]
      have heq : a₀ * a₁ * (a₀ / a₁) = a₀ ^ 2 := by field_simp [ha₁.ne']
      rw [heq, Real.sqrt_sq ha₀.le]
    have hc2 : c ^ 2 = a₀ / a₁ := Real.sq_sqrt (div_pos ha₀ ha₁).le
    have hcos2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos_pos.ne'
    have hden_pos := hg_pos θ
    dsimp only [g]
    rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow, hc2, one_div, one_div]
    calc Real.sqrt (a₀ * a₁) * ((1 + a₀ / a₁ * (Real.sin θ ^ 2 / Real.cos θ ^ 2))⁻¹ *
            (c * (Real.cos θ ^ 2)⁻¹))
        = (Real.sqrt (a₀ * a₁) * c) *
            ((1 + a₀ / a₁ * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) * Real.cos θ ^ 2)⁻¹ := by
            rw [mul_inv]; ring
      _ = a₀ * (Real.cos θ ^ 2 + a₀ / a₁ * Real.sin θ ^ 2)⁻¹ := by
            rw [hsc]
            congr 2
            field_simp [hcos2]
      _ = (Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁)⁻¹ := by
            field_simp [ha₀.ne', ha₁.ne', hden_pos.ne']
  have hIb : ∀ b : ℝ, b ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) →
      ∫ θ in (0 : ℝ)..b, g θ = F b := by
    intro b hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hF_deriv θ ⟨(Set.uIcc_of_le hb.1.le ▸ hθ).1,
        lt_of_le_of_lt (Set.uIcc_of_le hb.1.le ▸ hθ).2 hb.2⟩)
      (hg_cont.intervalIntegrable 0 b)
    have hF0 : F 0 = 0 := by simp [F]
    rw [hftc, hF0, sub_zero]
  have hlim_lhs : Tendsto (fun b => ∫ θ in (0 : ℝ)..b, g θ) (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ)) := by
    have hcont : Continuous (fun b => ∫ θ in (0 : ℝ)..b, g θ) :=
      intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto F (𝓝[<] (Real.pi / 2))
      (𝓝 (Real.sqrt (a₀ * a₁) * (Real.pi / 2))) := by
    have htan : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop :=
      Real.tendsto_tan_pi_div_two
    have hctan : Tendsto (fun θ => c * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Tendsto.const_mul_atTop hc_pos htan
    have harctan : Tendsto (fun θ => Real.arctan (c * Real.tan θ)) (𝓝[<] (Real.pi / 2))
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hctan
    exact harctan.const_mul (Real.sqrt (a₀ * a₁))
  have hev : (fun b => ∫ θ in (0 : ℝ)..b, g θ) =ᶠ[𝓝[<] (Real.pi / 2)] F := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with b hb
    exact hIb b hb
  have hq_val : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ = Real.sqrt (a₀ * a₁) * (Real.pi / 2) :=
    tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  rw [hhalf, hquarter, hq_val]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi0]

private lemma integral_abs_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, |x| * Real.exp (-c * x ^ 2) = c⁻¹ := by
  have hint_all : Integrable (fun x : ℝ => |x| * Real.exp (-c * x ^ 2)) volume := by
    have h1 : Integrable (fun x : ℝ => x * Real.exp (-c * x ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq hc
    have heq : (fun x : ℝ => |x| * Real.exp (-c * x ^ 2)) =
        fun x => |x * Real.exp (-c * x ^ 2)| := by
      ext x
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [heq]
    exact h1.abs
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-c * x ^ 2) = (2 * c)⁻¹ := by
    let G : ℝ → ℝ := fun x => -(2 * c)⁻¹ * Real.exp (-c * x ^ 2)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt G (x * Real.exp (-c * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -c * t ^ 2) (-c * (2 * x)) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact hp.const_mul (-c)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2))
          (Real.exp (-c * x ^ 2) * (-c * (2 * x))) x := h1.exp
      refine (h2.const_mul (-(2 * c)⁻¹)).congr_deriv ?_
      field_simp [hc.ne']
    have hlim : Tendsto G atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg : Tendsto (fun x : ℝ => -c * x ^ 2) atTop atBot := by
        have h1 : Tendsto (fun x : ℝ => -(c * x ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc hsq)
        simpa [neg_mul] using h1
      have hexp : Tendsto (fun x : ℝ => Real.exp (-c * x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa [G] using hexp.const_mul (-(2 * c)⁻¹)
    have hint_Ioi : IntegrableOn (fun x : ℝ => x * Real.exp (-c * x ^ 2)) (Set.Ioi 0) volume :=
      (integrable_mul_exp_neg_mul_sq hc).integrableOn
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi hlim
    simpa [G] using hval
  have hsplit := intervalIntegral.integral_Iic_add_Ioi
    (f := fun x : ℝ => |x| * Real.exp (-c * x ^ 2)) (b := (0 : ℝ))
    hint_all.integrableOn hint_all.integrableOn
  have hpos_part : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-c * x ^ 2) = (2 * c)⁻¹ := by
    rw [← hIoi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]
  have hneg_part : ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-c * x ^ 2) = (2 * c)⁻¹ := by
    have hneg_map : ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-c * x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-c * x ^ 2) := by
      have := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x : ℝ => |x| * Real.exp (-c * x ^ 2))
      simpa [abs_neg, neg_sq] using this.symm
    rw [hneg_map]
    exact hpos_part
  rw [← hsplit, hneg_part, hpos_part]
  field_simp [hc.ne']
  ring

private lemma integral_inv_quad_real {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∫ t : ℝ, (a₀⁻¹ + t ^ 2 / a₁)⁻¹ = Real.pi * Real.sqrt (a₀ * a₁) := by
  let c : ℝ := Real.sqrt (a₀ / a₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos ha₀ ha₁)
  let F : ℝ → ℝ := fun t => Real.sqrt (a₀ * a₁) * Real.arctan (c * t)
  have hderiv : ∀ t : ℝ, HasDerivAt F (a₀⁻¹ + t ^ 2 / a₁)⁻¹ t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (c * x)) (1 / (1 + (c * t) ^ 2) * c) t :=
      (Real.hasDerivAt_arctan (c * t)).comp t h1
    refine (h2.const_mul (Real.sqrt (a₀ * a₁))).congr_deriv ?_
    have hsc : Real.sqrt (a₀ * a₁) * c = a₀ := by
      dsimp only [c]
      rw [← Real.sqrt_mul (mul_pos ha₀ ha₁).le]
      have : a₀ * a₁ * (a₀ / a₁) = a₀ ^ 2 := by field_simp [ha₁.ne']
      rw [this, Real.sqrt_sq ha₀.le]
    have hc2 : c ^ 2 = a₀ / a₁ := Real.sq_sqrt (div_pos ha₀ ha₁).le
    have hpos : 0 < a₀⁻¹ + t ^ 2 / a₁ := by positivity
    rw [one_div, mul_pow, hc2]
    calc Real.sqrt (a₀ * a₁) * ((1 + a₀ / a₁ * t ^ 2)⁻¹ * c)
        = (Real.sqrt (a₀ * a₁) * c) * (1 + a₀ / a₁ * t ^ 2)⁻¹ := by ring
      _ = a₀ * (1 + a₀ / a₁ * t ^ 2)⁻¹ := by rw [hsc]
      _ = (a₀⁻¹ + t ^ 2 / a₁)⁻¹ := by
          field_simp [ha₀.ne', ha₁.ne', hpos.ne']
  have hint : Integrable (fun t : ℝ => (a₀⁻¹ + t ^ 2 / a₁)⁻¹) volume := by
    let M : ℝ := max a₀ a₁
    have hM_pos : 0 < M := lt_max_of_lt_left ha₀
    have hcont : Continuous (fun t : ℝ => (a₀⁻¹ + t ^ 2 / a₁)⁻¹) :=
      Continuous.inv₀ (continuous_const.add ((continuous_id.pow 2).div_const a₁))
        fun t => by positivity
    refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    have hpos : 0 < a₀⁻¹ + t ^ 2 / a₁ := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hle : M⁻¹ * (1 + t ^ 2) ≤ a₀⁻¹ + t ^ 2 / a₁ := by
      rw [mul_add, mul_one, div_eq_mul_inv]
      exact add_le_add
        (inv_anti₀ ha₀ (le_max_left a₀ a₁))
        (by rw [mul_comm (t ^ 2)]; exact mul_le_mul_of_nonneg_right (inv_anti₀ ha₁ (le_max_right a₀ a₁)) (sq_nonneg t))
    calc (a₀⁻¹ + t ^ 2 / a₁)⁻¹ ≤ (M⁻¹ * (1 + t ^ 2))⁻¹ :=
          inv_anti₀ (mul_pos (inv_pos.mpr hM_pos) (by positivity)) hle
      _ = M * (1 + t ^ 2)⁻¹ := by rw [mul_inv, inv_inv]
  have htop : Tendsto F atTop (𝓝 (Real.sqrt (a₀ * a₁) * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Tendsto.const_mul_atTop hc_pos tendsto_id)).const_mul _
  have hbot : Tendsto F atBot (𝓝 (Real.sqrt (a₀ * a₁) * (-(Real.pi / 2)))) := by
    have hct : Tendsto (fun t : ℝ => c * t) atBot atBot :=
      Tendsto.const_mul_atBot hc_pos tendsto_id
    exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hct).const_mul _
  have hval := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [hval]
  ring

private lemma mu1_two_eq_geom_mean {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    mu1 ![a₀, a₁] = Real.sqrt (a₀ * a₁) := by
  have ha : ∀ j : Fin 2, 0 < (![a₀, a₁] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> simpa
  -- Convert gaussVec 2 to (gaussianReal 0 1).prod (gaussianReal 0 1) via finTwoArrow
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp2 : MeasurePreserving e2 (gaussVec 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨e2.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply e2.measurable (hs.prod ht)]
    have hpre : e2 ⁻¹' (s ×ˢ t) = Set.univ.pi ![s, t] := by
      ext g
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, e2,
        MeasurableEquiv.finTwoArrow_apply]
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i <;> simpa
      · intro h
        exact ⟨by simpa using h 0, by simpa using h 1⟩
    rw [hpre]
    unfold gaussVec
    rw [Measure.pi_pi, Fin.prod_univ_two]
    rfl
  have hmu_prod : mu1 ![a₀, a₁] =
      ∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2) / (p.1 ^ 2 / a₀ + p.2 ^ 2 / a₁))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    unfold mu1
    rw [← hmp2.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only [e2, MeasurableEquiv.finTwoArrow_apply, rayleigh, euclidNormSq, ellipsoidQuad]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  rw [hmu_prod]
  -- Expand the product integral into Lebesgue integral on ℝ × ℝ
  let R2 : ℝ → ℝ → ℝ := fun x y => (x ^ 2 + y ^ 2) / (x ^ 2 / a₀ + y ^ 2 / a₁)
  have hR2_nn : ∀ x y : ℝ, 0 ≤ R2 x y := fun x y => by
    dsimp only [R2]; positivity
  have hR2_le : ∀ x y : ℝ, R2 x y ≤ max a₀ a₁ := by
    intro x y
    dsimp only [R2]
    by_cases hxy : x = 0 ∧ y = 0
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div,
        div_zero]
      exact le_max_of_le_left ha₀.le
    · have hden : 0 < x ^ 2 / a₀ + y ^ 2 / a₁ := by
        by_cases hx : x = 0
        · have hy : y ≠ 0 := fun hy => hxy ⟨hx, hy⟩
          have : 0 < y ^ 2 / a₁ := div_pos (sq_pos_of_ne_zero hy) ha₁
          positivity
        · have : 0 < x ^ 2 / a₀ := div_pos (sq_pos_of_ne_zero hx) ha₀
          positivity
      rw [div_le_iff₀ hden]
      have h1 : x ^ 2 ≤ max a₀ a₁ * (x ^ 2 / a₀) := by
        calc x ^ 2 = a₀ * (x ^ 2 / a₀) := by field_simp [ha₀.ne']
          _ ≤ max a₀ a₁ * (x ^ 2 / a₀) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (sq_nonneg _) ha₀.le)
      have h2 : y ^ 2 ≤ max a₀ a₁ * (y ^ 2 / a₁) := by
        calc y ^ 2 = a₁ * (y ^ 2 / a₁) := by field_simp [ha₁.ne']
          _ ≤ max a₀ a₁ * (y ^ 2 / a₁) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (sq_nonneg _) ha₁.le)
      linarith
  have hR2_m : Measurable (fun p : ℝ × ℝ => R2 p.1 p.2) :=
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).div
      (((measurable_fst.pow_const 2).div_const a₀).add ((measurable_snd.pow_const 2).div_const a₁))
  have hR2_int : Integrable (fun p : ℝ × ℝ => R2 p.1 p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (max a₀ a₁)).mono' hR2_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hR2_nn p.1 p.2)]
        exact hR2_le p.1 p.2)
  rw [integral_prod _ hR2_int]
  have h1ne : (1 : NNReal) ≠ 0 := one_ne_zero
  have hpdf_eq : ∀ u : ℝ, gaussianPDFReal 0 1 u =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
    intro u
    simp [gaussianPDFReal]
  have hto_leb : ∫ x : ℝ, (∫ y : ℝ, R2 x y ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) =
      (2 * Real.pi)⁻¹ *
        ∫ x : ℝ, (∫ y : ℝ, R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by
    rw [integral_gaussianReal_eq_integral_smul h1ne]
    simp_rw [integral_gaussianReal_eq_integral_smul h1ne, smul_eq_mul, hpdf_eq]
    have hinner : ∀ x : ℝ,
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
          (∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) * R2 x y) =
        (2 * Real.pi)⁻¹ * ∫ y : ℝ, R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
      intro x
      rw [← integral_const_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hexp : Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2) =
          Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) * R2 x y)
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2)) * R2 x y := by ring
        _ = (2 * Real.pi)⁻¹ * (R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by
              rw [hsq, hexp]; ring
    simp_rw [hinner]
    rw [integral_const_mul]
  rw [hto_leb]
  -- Substitute y = x * t for each x ≠ 0, then swap integrals by Fubini!
  let H : ℝ × ℝ → ℝ := fun p =>
    ((1 + p.2 ^ 2) / (a₀⁻¹ + p.2 ^ 2 / a₁)) * (|p.1| * Real.exp (-((1 + p.2 ^ 2) / 2) * p.1 ^ 2))
  have hsubst : ∀ x : ℝ, x ≠ 0 →
      ∫ y : ℝ, R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2) = ∫ t : ℝ, H (x, t) := by
    intro x hx0
    have hmul := Measure.integral_comp_mul_left
      (fun y : ℝ => R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2)) x
    have hrew : ∫ y : ℝ, R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2) =
        |x| * ∫ t : ℝ, R2 x (x * t) * Real.exp (-(x ^ 2 + (x * t) ^ 2) / 2) := by
      rw [hmul, smul_eq_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hx0), one_mul]
    rw [hrew, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have hR : R2 x (x * t) = (1 + t ^ 2) / (a₀⁻¹ + t ^ 2 / a₁) := by
      dsimp only [R2]
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      have h1 : x ^ 2 + (x * t) ^ 2 = x ^ 2 * (1 + t ^ 2) := by ring
      have h2 : x ^ 2 / a₀ + (x * t) ^ 2 / a₁ = x ^ 2 * (a₀⁻¹ + t ^ 2 / a₁) := by
        field_simp [ha₀.ne', ha₁.ne']
      rw [h1, h2, mul_div_mul_left _ _ hx2]
    have hexp : -(x ^ 2 + (x * t) ^ 2) / 2 = -((1 + t ^ 2) / 2) * x ^ 2 := by ring
    rw [hR, hexp]
    dsimp only [H]
    ring
  have hae_x0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  have houter_eq : ∫ x : ℝ, (∫ y : ℝ, R2 x y * Real.exp (-(x ^ 2 + y ^ 2) / 2)) =
      ∫ x : ℝ, ∫ t : ℝ, H (x, t) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_x0] with x hx
    exact hsubst x hx
  -- Prove H is integrable on volume.prod volume via Tonelli
  have hH_nn : ∀ p : ℝ × ℝ, 0 ≤ H p := fun p => by
    dsimp only [H]
    positivity
  have hH_m : Measurable H :=
    ((measurable_const.add (measurable_snd.pow_const 2)).div
      (measurable_const.add ((measurable_snd.pow_const 2).div_const a₁))).mul
      (measurable_fst.abs.mul
        (Real.continuous_exp.measurable.comp
          ((((measurable_const.add (measurable_snd.pow_const 2)).div_const 2).neg).mul
            (measurable_fst.pow_const 2))))
  have hH_int : Integrable H (volume.prod volume) := by
    refine ⟨hH_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun p : ℝ × ℝ => ‖H p‖ₑ) = fun p => ENNReal.ofReal (H p) := by
      ext p
      rw [Real.enorm_eq_ofReal (hH_nn p)]
    rw [heq, lintegral_prod_symm _ hH_m.ennreal_ofReal.aemeasurable]
    have hinner_t : ∀ t : ℝ,
        ∫⁻ x : ℝ, ENNReal.ofReal (H (x, t)) ∂volume =
          ENNReal.ofReal (2 * (a₀⁻¹ + t ^ 2 / a₁)⁻¹) := by
      intro t
      have hc_pos : 0 < (1 + t ^ 2) / 2 := by positivity
      have hint_x : Integrable (fun x : ℝ => H (x, t)) volume := by
        have h1 : Integrable (fun x : ℝ => |x| * Real.exp (-((1 + t ^ 2) / 2) * x ^ 2)) volume := by
          have := (integrable_mul_exp_neg_mul_sq hc_pos).abs
          refine this.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact h1.const_mul ((1 + t ^ 2) / (a₀⁻¹ + t ^ 2 / a₁))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Filter.Eventually.of_forall fun x => hH_nn (x, t))]
      dsimp only [H]
      rw [integral_const_mul, integral_abs_mul_exp_neg_mul_sq hc_pos]
      congr 1
      have h1t : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [h1t]
    simp_rw [hinner_t]
    have hint_t : Integrable (fun t : ℝ => 2 * (a₀⁻¹ + t ^ 2 / a₁)⁻¹) volume := by
      let M : ℝ := max a₀ a₁
      have hM_pos : 0 < M := lt_max_of_lt_left ha₀
      have hcont : Continuous (fun t : ℝ => 2 * (a₀⁻¹ + t ^ 2 / a₁)⁻¹) :=
        continuous_const.mul (Continuous.inv₀
          (continuous_const.add ((continuous_id.pow 2).div_const a₁)) fun t => by positivity)
      refine ((integrable_inv_one_add_sq.const_mul M).const_mul 2).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      have hpos : 0 < a₀⁻¹ + t ^ 2 / a₁ := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : M⁻¹ * (1 + t ^ 2) ≤ a₀⁻¹ + t ^ 2 / a₁ := by
        rw [mul_add, mul_one, div_eq_mul_inv]
        exact add_le_add (inv_anti₀ ha₀ (le_max_left a₀ a₁))
          (by rw [mul_comm (t ^ 2)]; exact mul_le_mul_of_nonneg_right (inv_anti₀ ha₁ (le_max_right a₀ a₁)) (sq_nonneg t))
      have hinv : (a₀⁻¹ + t ^ 2 / a₁)⁻¹ ≤ M * (1 + t ^ 2)⁻¹ := by
        calc (a₀⁻¹ + t ^ 2 / a₁)⁻¹ ≤ (M⁻¹ * (1 + t ^ 2))⁻¹ :=
              inv_anti₀ (mul_pos (inv_pos.mpr hM_pos) (by positivity)) hle
          _ = M * (1 + t ^ 2)⁻¹ := by rw [mul_inv, inv_inv]
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun t => by positivity)]
    exact ENNReal.ofReal_lt_top
  rw [houter_eq, integral_integral_swap hH_int]
  have hinner_eval : ∀ t : ℝ, ∫ x : ℝ, H (x, t) = 2 * (a₀⁻¹ + t ^ 2 / a₁)⁻¹ := by
    intro t
    have hc_pos : 0 < (1 + t ^ 2) / 2 := by positivity
    dsimp only [H]
    rw [integral_const_mul, integral_abs_mul_exp_neg_mul_sq hc_pos]
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [h1t]
  simp_rw [hinner_eval]
  rw [integral_const_mul, integral_inv_quad_real ha₀ ha₁]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi0]

private lemma part4 :
    ∀ (a₀ a₁ : ℝ), 0 < a₀ → 0 < a₁ →
        ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁)⁻¹ =
          Real.sqrt (a₀ * a₁)) ∧
        (mu1 ![a₀, a₁] = Real.sqrt (a₀ * a₁)) :=
  fun _ _ ha₀ ha₁ => ⟨trig_integral_geom_mean ha₀ ha₁, mu1_two_eq_geom_mean ha₀ ha₁⟩

/-! ### Section 5: General 1 ≤ d ≤ n Random-Subspace Bounds & Dimension Monotonicity -/

private lemma lambdaA_span_eq_iSup_rat {n d : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (G : Fin d → Fin n → ℝ) :
    lambdaA a (Submodule.span ℝ (Set.range G)) =
      ⨆ q : Fin d → ℚ, rayleigh a (∑ k : Fin d, (q k : ℝ) • G k) := by
  set K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range G)
  have hbdd : BddAbove (Set.range fun q : Fin d → ℚ => rayleigh a (∑ k : Fin d, (q k : ℝ) • G k)) :=
    ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a,
      fun _ ⟨q, hq⟩ => hq ▸ rayleigh_le_aMax hn ha _⟩
  by_cases hKbot : K = ⊥
  · rw [hKbot, lambdaA_bot]
    have hall0 : ∀ q : Fin d → ℚ, rayleigh a (∑ k : Fin d, (q k : ℝ) • G k) = 0 := by
      intro q
      have hmem : ∑ k : Fin d, (q k : ℝ) • G k ∈ K :=
        Submodule.sum_mem K fun k _ => Submodule.smul_mem K _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [hKbot, Submodule.mem_bot] at hmem
      rw [hmem]
      simp [rayleigh, euclidNormSq, ellipsoidQuad]
    simp [hall0]
  · have hK1 : 1 ≤ Module.finrank ℝ K := by
      by_contra h0
      push Not at h0
      have hfin0 : Module.finrank ℝ K = 0 := by omega
      exact hKbot (Submodule.finrank_eq_zero.mp hfin0)
    refine le_antisymm ?_ ?_
    · obtain ⟨u, ⟨huK, huU⟩, hu_eq⟩ := (part1 n hn a ha K hK1).2.2.1
      have hlam_pos : 0 < lambdaA a K := by
        obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKbot
        have hpos : 0 < rayleigh a v :=
          div_pos ((euclidNormSq_pos_iff v).mpr hv0) ((ellipsoidQuad_pos_iff ha v).mpr hv0)
        exact lt_of_lt_of_le hpos (rayleigh_le_lambdaA hn ha hvK hv0)
      have hu0 : u ≠ 0 := (euclidNormSq_pos_iff u).mp (by linarith)
      have hray_u : lambdaA a K ≤ rayleigh a u := by
        have hqu : 0 < ellipsoidQuad a u := (ellipsoidQuad_pos_iff ha u).mpr hu0
        have hU : ellipsoidQuad a u ≤ 1 := huU
        rw [← hu_eq, rayleigh, le_div_iff₀ hqu]
        nlinarith [euclidNormSq_nonneg u]
      -- Express u ∈ span(range G) as ∑ k, c k • G k
      have hu_comb : ∃ c : Fin d → ℝ, ∑ k : Fin d, c k • G k = u := by
        have hmem : u ∈ Submodule.span ℝ (Set.range G) := huK
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        obtain ⟨c, rfl⟩ := hmem
        refine ⟨fun k => c k, ?_⟩
        symm
        exact Finsupp.sum_fintype c (fun i a => a • G i) (fun _ => zero_smul ℝ _)
      obtain ⟨c, rfl⟩ := hu_comb
      let φ : (Fin d → ℝ) → ℝ := fun w => rayleigh a (∑ k : Fin d, w k • G k)
      have hφ_cont : ContinuousAt φ c := by
        have hlin : Continuous (fun w : Fin d → ℝ => ∑ k : Fin d, w k • G k) := by
          fun_prop
        have hnum : ContinuousAt (fun w : Fin d → ℝ => euclidNormSq (∑ k : Fin d, w k • G k)) c :=
          ((continuous_euclidNormSq n).comp hlin).continuousAt
        have hden : ContinuousAt (fun w : Fin d → ℝ => ellipsoidQuad a (∑ k : Fin d, w k • G k)) c :=
          ((continuous_ellipsoidQuad a).comp hlin).continuousAt
        exact hnum.div hden ((ellipsoidQuad_pos_iff ha _).mpr hu0).ne'
      -- Approximate c by explicit rational tuples q_m : Fin d → ℚ
      let qseq : ℕ → Fin d → ℚ := fun m k => (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℚ) / (m + 1 : ℕ)
      have hq_lim : Tendsto (fun m => fun k : Fin d => (qseq m k : ℝ)) atTop (𝓝 c) := by
        refine tendsto_pi_nhds.mpr fun k => ?_
        have hdist : ∀ m : ℕ, |(qseq m k : ℝ) - c k| ≤ ((m : ℝ) + 1)⁻¹ := by
          intro m
          have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hcast : (qseq m k : ℝ) = (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℝ) / ((m : ℝ) + 1) := by
            simp [qseq]
          rw [hcast]
          have hfl : (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℝ) ≤ ((m : ℝ) + 1) * c k := by
            simpa using Int.floor_le (((m + 1 : ℕ) : ℝ) * c k)
          have hlt : ((m : ℝ) + 1) * c k - 1 ≤ (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℝ) := by
            have h1 := Int.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * c k)
            have h2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
            rw [h2] at h1
            linarith [show (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℝ) = (⌊((m : ℝ) + 1) * c k⌋ : ℝ) by rw [h2]]
          rw [abs_le]
          constructor
          · have h1 : -1 ≤ (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℝ) - ((m : ℝ) + 1) * c k := by linarith
            have h2 := div_le_div_of_nonneg_right h1 hm_pos.le
            rw [sub_div, mul_div_cancel_left₀ _ hm_pos.ne'] at h2
            linarith [show (-1 : ℝ) / ((m : ℝ) + 1) = -((m : ℝ) + 1)⁻¹ by ring]
          · have h1 : (⌊((m + 1 : ℕ) : ℝ) * c k⌋ : ℝ) - ((m : ℝ) + 1) * c k ≤ 0 := by linarith
            have h2 := div_le_div_of_nonneg_right h1 hm_pos.le
            rw [sub_div, mul_div_cancel_left₀ _ hm_pos.ne', zero_div] at h2
            linarith [inv_nonneg.mpr hm_pos.le]
        have hzero : Tendsto (fun m : ℕ => |(qseq m k : ℝ) - c k|) atTop (𝓝 0) :=
          squeeze_zero (fun _ => abs_nonneg _) hdist
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)
      have hφ_lim : Tendsto (fun m => φ (fun k => (qseq m k : ℝ))) atTop (𝓝 (φ c)) :=
        hφ_cont.tendsto.comp hq_lim
      have hle_sup : ∀ m : ℕ, φ (fun k => (qseq m k : ℝ)) ≤
          ⨆ q : Fin d → ℚ, rayleigh a (∑ k : Fin d, (q k : ℝ) • G k) :=
        fun m => le_ciSup hbdd (qseq m)
      have hlim_le : φ c ≤ ⨆ q : Fin d → ℚ, rayleigh a (∑ k : Fin d, (q k : ℝ) • G k) :=
        le_of_tendsto hφ_lim (Filter.Eventually.of_forall hle_sup)
      exact hray_u.trans hlim_le
    · refine ciSup_le fun q => ?_
      set v := ∑ k : Fin d, (q k : ℝ) • G k
      have hvK : v ∈ K :=
        Submodule.sum_mem K fun k _ => Submodule.smul_mem K _ (Submodule.subset_span ⟨k, rfl⟩)
      by_cases hv0 : v = 0
      · rw [hv0]
        simp only [rayleigh, euclidNormSq, ellipsoidQuad, Pi.zero_apply, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Finset.sum_const_zero,
          div_zero]
        exact lambdaA_nonneg hn ha K
      · exact rayleigh_le_lambdaA hn ha hvK hv0

private lemma integrable_lambdaA_span (d : ℕ) {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) :
    Integrable (fun G : Fin d → Fin n → ℝ => lambdaA a (Submodule.span ℝ (Set.range G)))
      (gaussMat d n) := by
  have := gaussMat_isProb d n
  have hm : Measurable (fun G : Fin d → Fin n → ℝ => lambdaA a (Submodule.span ℝ (Set.range G))) := by
    have heq : (fun G : Fin d → Fin n → ℝ => lambdaA a (Submodule.span ℝ (Set.range G))) =
        fun G => ⨆ q : Fin d → ℚ, rayleigh a (∑ k : Fin d, (q k : ℝ) • G k) := by
      ext G
      exact lambdaA_span_eq_iSup_rat hn ha G
    rw [heq]
    refine Measurable.iSup fun q => ?_
    have hlin : Measurable (fun G : Fin d → Fin n → ℝ => ∑ k : Fin d, (q k : ℝ) • G k) :=
      Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_smul (q k : ℝ)
    exact ((continuous_euclidNormSq n).measurable.comp hlin).div
      ((continuous_ellipsoidQuad a).measurable.comp hlin)
  refine (integrable_const (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun G => ?_)
  rw [Real.norm_of_nonneg (lambdaA_nonneg hn ha _)]
  exact lambdaA_le_aMax hn ha _

private lemma muD_step_le (d : ℕ) {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    muD d a ≤ muD (d + 1) a := by
  have := gaussVec_isProb n
  have := gaussMat_isProb d n
  have := gaussMat_isProb (d + 1) n
  let init : (Fin (d + 1) → Fin n → ℝ) → (Fin d → Fin n → ℝ) := fun G k => G k.castSucc
  have hmp_init : MeasurePreserving init (gaussMat (d + 1) n) (gaussMat d n) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin n → ℝ) (Fin.last d)
    have hmp_e : MeasurePreserving e (gaussMat (d + 1) n) ((gaussVec n).prod (gaussMat d n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussVec n) (Fin.last d)
    have hmp_snd : MeasurePreserving Prod.snd ((gaussVec n).prod (gaussMat d n)) (gaussMat d n) :=
      measurePreserving_snd
    have hcomp : Prod.snd ∘ e = init := by
      ext G k j
      simp [e, init, Fin.init]
    rw [← hcomp]
    exact hmp_snd.comp hmp_e
  have hinit_int : Integrable
      (fun G : Fin (d + 1) → Fin n → ℝ => lambdaA a (Submodule.span ℝ (Set.range (init G))))
      (gaussMat (d + 1) n) :=
    hmp_init.integrable_comp_of_integrable (integrable_lambdaA_span d hn ha)
  have hinit_eq : muD d a =
      ∫ G : Fin (d + 1) → Fin n → ℝ,
        lambdaA a (Submodule.span ℝ (Set.range (init G))) ∂(gaussMat (d + 1) n) := by
    unfold muD
    have hm := (integrable_lambdaA_span d hn ha).aestronglyMeasurable
    have h := integral_map hmp_init.measurable.aemeasurable
      (by rwa [hmp_init.map_eq])
    rw [hmp_init.map_eq] at h
    exact h
  rw [hinit_eq]
  refine integral_mono hinit_int (integrable_lambdaA_span (d + 1) hn ha) fun G => ?_
  refine lambdaA_mono hn ha (Submodule.span_mono ?_)
  rintro v ⟨k, rfl⟩
  exact ⟨k.castSucc, rfl⟩

private lemma muD_mono_dim {d₁ d₂ n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (h12 : d₁ ≤ d₂) : muD d₁ a ≤ muD d₂ a := by
  induction h12 with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (muD_step_le _ hn ha)

private def gramMatrix {d n : ℕ} (G : Fin d → Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∑ k : Fin n, G i k * G j k

private lemma continuous_gramDet (d n : ℕ) :
    Continuous (fun G : Fin d → Fin n → ℝ => (gramMatrix G).det) := by
  have hm : Continuous (gramMatrix (d := d) (n := n)) := by
    unfold gramMatrix
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun G : Fin d → Fin n → ℝ => ∑ k : Fin n, G i k * G j k)
    fun_prop
  exact continuous_id.matrix_det.comp hm

private lemma linearIndependent_iff_gramDet_ne_zero {d n : ℕ} (G : Fin d → Fin n → ℝ) :
    LinearIndependent ℝ G ↔ (gramMatrix G).det ≠ 0 := by
  have hker : ∀ c : Fin d → ℝ,
      (gramMatrix G).mulVec c = 0 ↔ ∑ i : Fin d, c i • G i = 0 := by
    intro c
    constructor
    · intro hmul
      have hquad : ∑ k : Fin n, (∑ i : Fin d, c i * G i k) ^ 2 = 0 := by
        have hdot : ∑ i : Fin d, c i * (gramMatrix G).mulVec c i = 0 := by
          simp [hmul]
        have heq : ∑ i : Fin d, c i * (gramMatrix G).mulVec c i =
            ∑ k : Fin n, (∑ i : Fin d, c i * G i k) ^ 2 := by
          simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply]
          calc ∑ i : Fin d, c i * ∑ j : Fin d, (∑ k : Fin n, G i k * G j k) * c j
              = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin n, (c i * G i k) * (c j * G j k) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ i : Fin d, ∑ k : Fin n, ∑ j : Fin d, (c i * G i k) * (c j * G j k) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  exact Finset.sum_comm
            _ = ∑ k : Fin n, ∑ i : Fin d, ∑ j : Fin d, (c i * G i k) * (c j * G j k) :=
                  Finset.sum_comm
            _ = ∑ k : Fin n, (∑ i : Fin d, c i * G i k) ^ 2 := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [sq, Finset.sum_mul_sum]
        linarith
      ext k
      have hk0 : (∑ i : Fin d, c i * G i k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hquad k (Finset.mem_univ k)
      have hk : ∑ i : Fin d, c i * G i k = 0 := sq_eq_zero_iff.mp hk0
      simpa [Finset.sum_apply, smul_eq_mul] using hk
    · intro hsum
      ext i
      simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply]
      calc ∑ j : Fin d, (∑ k : Fin n, G i k * G j k) * c j
          = ∑ k : Fin n, G i k * (∑ j : Fin d, c j * G j k) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              have hk : ∑ j : Fin d, c j * G j k = 0 := by
                have := congrFun hsum k
                simpa [Finset.sum_apply, smul_eq_mul] using this
              rw [hk, mul_zero]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet0
    obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hc0 (funext (hli c ((hker c).mp hmul)))
  · intro hdet c hsum
    by_contra hne
    have hc0 : c ≠ 0 := fun hc => hne fun i => by simp [hc]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc0, (hker c).mpr hsum⟩)

private lemma ae_gaussMat_linearIndependent :
    ∀ {d n : ℕ}, d ≤ n →
      ∀ᵐ G : Fin d → Fin n → ℝ ∂(gaussMat d n), LinearIndependent ℝ G := by
  intro d
  induction d with
  | zero =>
      intro n _
      exact Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
  | succ d ih =>
      intro n hdn
      have := gaussVec_isProb n
      have := gaussMat_isProb d n
      have := gaussMat_isProb (d + 1) n
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin n → ℝ) 0
      have hmp : MeasurePreserving e (gaussMat (d + 1) n) ((gaussVec n).prod (gaussMat d n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussVec n) 0
      have hae_rest : ∀ᵐ H : Fin d → Fin n → ℝ ∂(gaussMat d n), LinearIndependent ℝ H :=
        ih (Nat.le_of_succ_le hdn)
      have hmeas_li : MeasurableSet {G : Fin (d + 1) → Fin n → ℝ | LinearIndependent ℝ G} := by
        have heq : {G : Fin (d + 1) → Fin n → ℝ | LinearIndependent ℝ G} =
            (fun G => (gramMatrix G).det) ⁻¹' {(0 : ℝ)}ᶜ := by
          ext G
          simp [linearIndependent_iff_gramDet_ne_zero]
        rw [heq]
        exact (isOpen_compl_singleton.preimage (continuous_gramDet (d + 1) n)).measurableSet
      let S_pair : Set ((Fin n → ℝ) × (Fin d → Fin n → ℝ)) :=
        {p | LinearIndependent ℝ (e.symm p)}
      have hmeas_pair : MeasurableSet S_pair := e.symm.measurable hmeas_li
      let S_swap : Set ((Fin d → Fin n → ℝ) × (Fin n → ℝ)) := Prod.swap ⁻¹' S_pair
      have hmeas_swap : MeasurableSet S_swap := measurable_swap hmeas_pair
      have hswap : ∀ᵐ p : (Fin d → Fin n → ℝ) × (Fin n → ℝ)
          ∂((gaussMat d n).prod (gaussVec n)), p ∈ S_swap := by
        refine (Measure.ae_prod_iff_ae_ae hmeas_swap).mpr ?_
        filter_upwards [hae_rest] with H hH
        have hW_ne_top : Submodule.span ℝ (Set.range H) ≠ ⊤ := by
          intro htop
          have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range H)) = d := by
            simpa using finrank_span_eq_card hH
          rw [htop, finrank_top] at h1
          simp at h1
          omega
        have hnull : gaussVec n (Submodule.span ℝ (Set.range H) : Set (Fin n → ℝ)) = 0 :=
          gaussVec_submodule_eq_zero _ hW_ne_top
        have hae_v : ∀ᵐ v : Fin n → ℝ ∂(gaussVec n), v ∉ Submodule.span ℝ (Set.range H) := by
          rw [ae_iff]
          simpa using hnull
        filter_upwards [hae_v] with v hv
        show LinearIndependent ℝ (e.symm (v, H))
        have he_eq : e.symm (v, H) = Fin.cons v H := by
          ext k j
          simp [e]
        rw [he_eq]
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_succ] at hc
        simp only [Fin.cons_zero, Fin.cons_succ] at hc
        have hc0 : c 0 = 0 := by
          by_contra hne
          apply hv
          have hveq : v = ∑ i : Fin d, (-(c 0)⁻¹ * c i.succ) • H i := by
            have h1 : c 0 • v = -(∑ i : Fin d, c i.succ • H i) := eq_neg_of_add_eq_zero_left hc
            have h2 := congrArg ((c 0)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum,
                ← Finset.sum_neg_distrib] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, ← neg_smul, neg_mul]
          rw [hveq]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [hc0, zero_smul, zero_add] at hc
        have hcrest : ∀ i : Fin d, c i.succ = 0 := Fintype.linearIndependent_iff.mp hH _ hc
        intro k
        refine Fin.cases hc0 hcrest k
      have hmp_swap : MeasurePreserving Prod.swap ((gaussVec n).prod (gaussMat d n))
          ((gaussMat d n).prod (gaussVec n)) := Measure.measurePreserving_swap
      have hnull_swap : ((gaussMat d n).prod (gaussVec n)) S_swapᶜ = 0 := by
        rw [ae_iff] at hswap
        exact hswap
      have hnull_pair : ((gaussVec n).prod (gaussMat d n)) S_pairᶜ = 0 := by
        have hpre : S_pairᶜ = Prod.swap ⁻¹' S_swapᶜ := rfl
        rw [hpre, hmp_swap.measure_preimage hmeas_swap.compl.nullMeasurableSet]
        exact hnull_swap
      have hnull_G : gaussMat (d + 1) n
          {G : Fin (d + 1) → Fin n → ℝ | ¬ LinearIndependent ℝ G} = 0 := by
        have hpre : {G : Fin (d + 1) → Fin n → ℝ | ¬ LinearIndependent ℝ G} = e ⁻¹' S_pairᶜ := by
          ext G
          simp [S_pair]
        rw [hpre, hmp.measure_preimage hmeas_pair.compl.nullMeasurableSet]
        exact hnull_pair
      rw [ae_iff]
      exact hnull_G

private lemma part5 :
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (∀ d : ℕ, 1 ≤ d → d < n → muD d a ≤ muD (d + 1) a) ∧
        (Monotone a →
          (muD n a = a ⟨n - 1, by omega⟩) ∧
          ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
            max (a ⟨d - 1, by omega⟩) (((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹) ≤ muD d a ∧
            muD d a ≤ a ⟨n - 1, by omega⟩) := by
  intro n hn a ha
  refine ⟨fun d _ _ => muD_step_le d hn ha, ?_⟩
  intro hmono
  have := gaussMat_isProb n n
  have hbound : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
      a ⟨d - 1, by omega⟩ ≤ muD d a ∧ muD d a ≤ a ⟨n - 1, by omega⟩ := by
    intro d hd1 hdn
    have := gaussMat_isProb d n
    have hint := integrable_lambdaA_span d hn ha
    have hae_li := ae_gaussMat_linearIndependent (d := d) (n := n) hdn
    have hae_lo : ∀ᵐ G : Fin d → Fin n → ℝ ∂(gaussMat d n),
        a ⟨d - 1, by omega⟩ ≤ lambdaA a (Submodule.span ℝ (Set.range G)) := by
      filter_upwards [hae_li] with G hG
      exact lambdaA_ge_sorted hn ha hmono hd1 hdn (by simpa using finrank_span_eq_card hG)
    have hpt_hi : ∀ G : Fin d → Fin n → ℝ,
        lambdaA a (Submodule.span ℝ (Set.range G)) ≤ a ⟨n - 1, by omega⟩ :=
      fun G => lambdaA_le_top_sorted hn ha hmono _
    constructor
    · calc a ⟨d - 1, by omega⟩
          = ∫ _G : Fin d → Fin n → ℝ, a ⟨d - 1, by omega⟩ ∂(gaussMat d n) := by
              rw [integral_const, probReal_univ, one_smul]
        _ ≤ muD d a := integral_mono_ae (integrable_const _) hint hae_lo
    · calc muD d a
          ≤ ∫ _G : Fin d → Fin n → ℝ, a ⟨n - 1, by omega⟩ ∂(gaussMat d n) :=
              integral_mono hint (integrable_const _) hpt_hi
        _ = a ⟨n - 1, by omega⟩ := by rw [integral_const, probReal_univ, one_smul]
  have hfull : muD n a = a ⟨n - 1, by omega⟩ := by
    obtain ⟨h1, h2⟩ := hbound n hn le_rfl
    exact le_antisymm h2 h1
  refine ⟨hfull, fun d hd1 hdn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound d hd1 hdn
  have hharm : ((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹ ≤ muD d a := by
    calc ((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹
        ≤ mu1 a := (part3 n hn a ha).1
      _ = muD 1 a := (part3 n hn a ha).2.2.symm
      _ ≤ muD d a := muD_mono_dim hn ha hd1
  exact ⟨max_le hlo hharm, hhi⟩

end OMA.P_mo_443699

theorem OMA.solution : type_of% @OMA.S_mo_443699.main :=
  ⟨OMA.P_mo_443699.part1, OMA.P_mo_443699.part2, OMA.P_mo_443699.part3,
   OMA.P_mo_443699.part4, OMA.P_mo_443699.part5⟩

