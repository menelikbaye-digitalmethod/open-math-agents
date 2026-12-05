import OMAStatements.S_mo_491917

namespace OMA.P_mo_491917

open OMA.S_mo_491917

variable {K X Y : Type*} [RCLike K] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace K X] [NormedSpace K Y]

lemma scaled_norm (z : X) {r : ℝ} (hr : 0 < r) :
    ‖(((r⁻¹ : ℝ) : K) • z)‖ = ‖z‖ / r := by
  rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hr, div_eq_inv_mul]

lemma unscale (z : X) {r : ℝ} (hr : 0 < r) :
    (r : K) • (((r⁻¹ : ℝ) : K) • z) = z := by
  rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr.ne', RCLike.ofReal_one, one_smul]

lemma approximate (T : X →L[K] Y)
    (hT : T '' Metric.ball (0 : X) 1 = Metric.ball (0 : Y) 1)
    (y : Y) {r : ℝ} (hyr : ‖y‖ < r) : ∃ x, T x = y ∧ ‖x‖ < r := by
  have hr := (norm_nonneg y).trans_lt hyr
  have hmem : (((r⁻¹ : ℝ) : K) • y) ∈ T '' Metric.ball (0 : X) 1 := by
    rw [hT, Metric.mem_ball, dist_zero_right, scaled_norm (K := K) y hr, div_lt_iff₀ hr]
    simpa using hyr
  obtain ⟨z, hz, hzT⟩ := hmem
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  refine ⟨(r : K) • z, ?_, ?_⟩
  · rw [map_smul, hzT, unscale _ hr]
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left hz' hr

lemma contraction (T : X →L[K] Y)
    (hT : T '' Metric.ball (0 : X) 1 = Metric.ball (0 : Y) 1) (x : X) :
    ‖T x‖ ≤ ‖x‖ := by
  by_contra! h
  have hr := (norm_nonneg x).trans_lt h
  have hx : ((((‖T x‖)⁻¹ : ℝ) : K) • x) ∈ Metric.ball (0 : X) 1 := by
    rw [Metric.mem_ball, dist_zero_right, scaled_norm (K := K) x hr, div_lt_iff₀ hr]
    simpa using h
  have hTx : T ((((‖T x‖)⁻¹ : ℝ) : K) • x) ∈ Metric.ball (0 : Y) 1 := by
    rw [← hT]
    exact ⟨_, hx, rfl⟩
  rw [map_smul, Metric.mem_ball, dist_zero_right, scaled_norm (K := K) (T x) hr,
    div_self hr.ne'] at hTx
  exact (lt_irrefl 1) hTx

lemma closed_iff (T : X →L[K] Y)
    (hT : T '' Metric.ball (0 : X) 1 = Metric.ball (0 : Y) 1) :
    T '' Metric.closedBall (0 : X) 1 = Metric.closedBall (0 : Y) 1 ↔ AttainsQuotientNorm T := by
  constructor
  · intro h y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy], by simp [hy]⟩
    let r := ‖y‖
    have hr : 0 < r := norm_pos_iff.mpr hy
    have hmem : (((r⁻¹ : ℝ) : K) • y) ∈ T '' Metric.closedBall (0 : X) 1 := by
      rw [h, Metric.mem_closedBall, dist_zero_right, scaled_norm (K := K) y hr]
      exact (div_self hr.ne').le
    obtain ⟨z, hz, hzT⟩ := hmem
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
    have he : T ((r : K) • z) = y := by rw [map_smul, hzT, unscale _ hr]
    refine ⟨(r : K) • z, he, le_antisymm ?_ ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left hz' hr.le
    · simpa [he] using contraction T hT ((r : K) • z)
  · intro h
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (contraction T hT x).trans hx
    · intro hy
      obtain ⟨x, hTx, hx⟩ := h y
      exact ⟨x, hx.trans_le hy, hTx⟩

lemma finite_kernel (T : X →L[K] Y)
    (hT : T '' Metric.ball (0 : X) 1 = Metric.ball (0 : Y) 1)
    [FiniteDimensional K (T : X →ₗ[K] Y).ker] : AttainsQuotientNorm T := by
  intro y
  obtain ⟨x₀, hx₀, _⟩ := approximate T hT y (r := ‖y‖ + 1) (by linarith)
  let E := (T : X →ₗ[K] Y).ker
  let : ProperSpace E := FiniteDimensional.proper K E
  let B := Metric.closedBall (0 : E) (2 * ‖x₀‖ + 1)
  have hzero : (0 : E) ∈ B := by
    apply Metric.mem_closedBall.mpr
    simp only [dist_self]
    positivity
  have hB : IsCompact B := isCompact_closedBall _ _
  have hf : Continuous (fun u : E => ‖x₀ + (u : X)‖) :=
    (continuous_const.add continuous_subtype_val).norm
  obtain ⟨u, _, hmin⟩ := hB.exists_isMinOn ⟨0, hzero⟩ hf.continuousOn
  let x := x₀ + (u : X)
  have hx : T x = y := by
    have hu : T (u : X) = 0 := u.property
    simp [x, hx₀, hu]
  have hminimal (z : X) (hz : T z = y) : ‖x‖ ≤ ‖z‖ := by
    let v : E := ⟨z - x₀, by
      change T (z - x₀) = 0
      rw [map_sub, hz, hx₀, sub_self]⟩
    by_cases hv : v ∈ B
    · have h := hmin hv
      change ‖x‖ ≤ ‖x₀ + (z - x₀)‖ at h
      simpa [add_comm x₀, sub_add_cancel] using h
    · have hv' : 2 * ‖x₀‖ + 1 < ‖z - x₀‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, v, not_le] using hv
      have hx' : ‖x‖ ≤ ‖x₀‖ := by
        have h := hmin hzero
        change ‖x‖ ≤ ‖x₀ + ((0 : E) : X)‖ at h
        simpa using h
      linarith [norm_sub_le z x₀]
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := approximate T hT y h
    exact (not_lt_of_ge (hminimal z hz)) hz'
  · simpa [hx] using contraction T hT x

end OMA.P_mo_491917

open OMA.S_mo_491917 OMA.P_mo_491917

theorem OMA.solution : type_of% @OMA.S_mo_491917.main := by
  intro K X Y _ _ _ _ _ _ _ T hT
  exact ⟨closed_iff T hT, fun _ => finite_kernel T hT⟩
