import OMAStatements.S_opg_continous_analogue_of_hirsch_conjecture

-- Reduction opg-continous-analogue-of-hirsch-conjecture.R2 of Continous analogue of Hirsch conjecture
-- Credit: @pmcao
-- Splits the negative resolution of the continuous Hirsch conjecture into:
--   H1: Existence of bounded strictly-feasible LPs with discrete barrier KKT witnesses whose
--       projection along a unit vector alternates sign superlinearly many times in the facet count
--       (the Allamigeon-Benchimol-Gaubert-Joswig tropical counterexample family).
--   H2: Universal existence of an interior barrier KKT stationary point for every positive barrier
--       parameter on any norm-bounded strictly-feasible polytope.
-- Proves in Lean 4: polytope compactness, first-order KKT sufficiency for global log-barrier
-- optimality, KKT uniqueness on bounded polytopes, rank-one directional rescaling invariance of
-- central paths, amplification of 1D coordinate reversals into full-dimensional obtuse turns,
-- and the polygonal turning-angle sum lower bound.

namespace OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2

open scoped BigOperators
open OMA.S_opg_continous_analogue_of_hirsch_conjecture

def H1 : Prop :=
  ∀ K : ℝ, 0 < K →
    ∃ (d n m : ℕ) (A : Fin n → Space d) (b : Fin n → ℝ) (c w : Space d) (R : ℝ)
      (time : Fin (m + 2) → ℝ) (pts : Fin (m + 2) → Space d),
      (∀ x : Space d, (∀ i : Fin n, inner ℝ (A i) x ≤ b i) → ‖x‖ ≤ R) ∧
      c ≠ 0 ∧ ‖w‖ = 1 ∧
      StrictMono time ∧ (∀ k : Fin (m + 2), 0 < time k) ∧
      (∀ k : Fin (m + 2), pts k ∈ strictRegion A b ∧
        c + ∑ i : Fin n, (time k / (b i - inner ℝ (A i) (pts k))) • A i = 0) ∧
      (∀ k : Fin m,
        inner ℝ w (pts k.succ.castSucc - pts k.castSucc.castSucc) *
          inner ℝ w (pts k.succ.succ - pts k.succ.castSucc) < 0) ∧
      K * (n : ℝ) < (m : ℝ)

def H2 : Prop :=
  ∀ (d n : ℕ) (A : Fin n → Space d) (b : Fin n → ℝ) (c : Space d) (R μ : ℝ),
    (∀ x : Space d, (∀ i : Fin n, inner ℝ (A i) x ≤ b i) → ‖x‖ ≤ R) →
    (strictRegion A b).Nonempty →
    0 < μ →
    ∃ x : Space d, x ∈ strictRegion A b ∧
      c + ∑ i : Fin n, (μ / (b i - inner ℝ (A i) x)) • A i = 0

lemma polytope_isCompact_of_norm_bound {d n : ℕ} (A : Fin n → Space d) (b : Fin n → ℝ) (R : ℝ)
    (hbdd : ∀ x : Space d, (∀ i : Fin n, inner ℝ (A i) x ≤ b i) → ‖x‖ ≤ R) :
    IsCompact {x : Space d | ∀ i : Fin n, inner ℝ (A i) x ≤ b i} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have h_eq : {x : Space d | ∀ i : Fin n, inner ℝ (A i) x ≤ b i} =
        ⋂ i : Fin n, {x : Space d | inner ℝ (A i) x ≤ b i} := by
      ext x
      simp
    rw [h_eq]
    exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Space d)]
    refine ⟨R, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd x hx

lemma kkt_imp_isPrimalPath {d n : ℕ} (A : Fin n → Space d) (b : Fin n → ℝ)
    (c : Space d) (path : ℝ → Space d)
    (h_strict : ∀ μ : ℝ, 0 < μ → path μ ∈ strictRegion A b)
    (h_kkt : ∀ μ : ℝ, 0 < μ →
      c + ∑ i : Fin n, (μ / (b i - inner ℝ (A i) (path μ))) • A i = 0) :
    IsPrimalPath A b c path := by
  intro μ hμ
  refine ⟨h_strict μ hμ, ?_⟩
  intro y hy
  change (inner ℝ c (path μ) - μ * ∑ i, Real.log (b i - inner ℝ (A i) (path μ))) ≤
    inner ℝ c y - μ * ∑ i, Real.log (b i - inner ℝ (A i) y)
  have hp : path μ ∈ strictRegion A b := h_strict μ hμ
  have hsum_ineq :
      ∑ i : Fin n, (Real.log (b i - inner ℝ (A i) y) - Real.log (b i - inner ℝ (A i) (path μ))) ≤
        ∑ i : Fin n, (-(inner ℝ (A i) (y - path μ)) / (b i - inner ℝ (A i) (path μ))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpy : 0 < b i - inner ℝ (A i) y := sub_pos.mpr (hy i)
    have hpp : 0 < b i - inner ℝ (A i) (path μ) := sub_pos.mpr (hp i)
    have hquot : 0 < (b i - inner ℝ (A i) y) / (b i - inner ℝ (A i) (path μ)) :=
      div_pos hpy hpp
    have hlog := Real.log_le_sub_one_of_pos hquot
    rw [Real.log_div hpy.ne' hpp.ne'] at hlog
    have hsub :
        (b i - inner ℝ (A i) y) / (b i - inner ℝ (A i) (path μ)) - 1 =
          -(inner ℝ (A i) (y - path μ)) / (b i - inner ℝ (A i) (path μ)) := by
      rw [inner_sub_right]
      field_simp [hpp.ne']
      ring
    linarith
  have hmul :
      μ * ∑ i : Fin n, (Real.log (b i - inner ℝ (A i) y) - Real.log (b i - inner ℝ (A i) (path μ))) ≤
        μ * ∑ i : Fin n, (-(inner ℝ (A i) (y - path μ)) / (b i - inner ℝ (A i) (path μ))) :=
    mul_le_mul_of_nonneg_left hsum_ineq hμ.le
  rw [Finset.sum_sub_distrib] at hmul
  have hrhs :
      μ * ∑ i : Fin n, (-(inner ℝ (A i) (y - path μ)) / (b i - inner ℝ (A i) (path μ))) =
        inner ℝ c (y - path μ) := by
    have hk := congrArg (fun v => inner ℝ v (y - path μ)) (h_kkt μ hμ)
    simp only [inner_zero_left, inner_add_left, sum_inner, real_inner_smul_left] at hk
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin n,
        μ * (-(inner ℝ (A i) (y - path μ)) / (b i - inner ℝ (A i) (path μ))) =
          -((μ / (b i - inner ℝ (A i) (path μ))) * inner ℝ (A i) (y - path μ)) := by
      intro i
      ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    linarith
  rw [inner_sub_right] at hrhs
  linarith

lemma kkt_unique {d n : ℕ} (A : Fin n → Space d) (b : Fin n → ℝ) (c : Space d) (R μ : ℝ)
    (hbdd : ∀ z : Space d, (∀ i : Fin n, inner ℝ (A i) z ≤ b i) → ‖z‖ ≤ R)
    (hμ : 0 < μ) {x y : Space d}
    (hx : x ∈ strictRegion A b) (hy : y ∈ strictRegion A b)
    (hkx : c + ∑ i : Fin n, (μ / (b i - inner ℝ (A i) x)) • A i = 0)
    (hky : c + ∑ i : Fin n, (μ / (b i - inner ℝ (A i) y)) • A i = 0) :
    x = y := by
  have hdiff : ∑ i : Fin n,
      (μ / (b i - inner ℝ (A i) x) - μ / (b i - inner ℝ (A i) y)) • A i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    have hx' : ∑ i : Fin n, (μ / (b i - inner ℝ (A i) x)) • A i = -c :=
      eq_neg_of_add_eq_zero_right hkx
    have hy' : ∑ i : Fin n, (μ / (b i - inner ℝ (A i) y)) • A i = -c :=
      eq_neg_of_add_eq_zero_right hky
    rw [hx', hy', sub_self]
  have hinner := congrArg (fun v => inner ℝ v (x - y)) hdiff
  simp only [inner_zero_left, sum_inner, real_inner_smul_left] at hinner
  have hterm_eq : ∀ i : Fin n,
      (μ / (b i - inner ℝ (A i) x) - μ / (b i - inner ℝ (A i) y)) * inner ℝ (A i) (x - y) =
        μ * (inner ℝ (A i) (x - y)) ^ 2 /
          ((b i - inner ℝ (A i) x) * (b i - inner ℝ (A i) y)) := by
    intro i
    have hsx : (b i - inner ℝ (A i) x) ≠ 0 := (sub_pos.mpr (hx i)).ne'
    have hsy : (b i - inner ℝ (A i) y) ≠ 0 := (sub_pos.mpr (hy i)).ne'
    have hsub : (b i - inner ℝ (A i) y) - (b i - inner ℝ (A i) x) = inner ℝ (A i) (x - y) := by
      rw [inner_sub_right]
      ring
    field_simp [hsx, hsy]
    rw [hsub]
    ring
  simp_rw [hterm_eq] at hinner
  have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      μ * (inner ℝ (A i) (x - y)) ^ 2 /
        ((b i - inner ℝ (A i) x) * (b i - inner ℝ (A i) y)) = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hinner
    intro i _
    have hsx : 0 < b i - inner ℝ (A i) x := sub_pos.mpr (hx i)
    have hsy : 0 < b i - inner ℝ (A i) y := sub_pos.mpr (hy i)
    positivity
  have hker : ∀ i : Fin n, inner ℝ (A i) (x - y) = 0 := by
    intro i
    have hi := hall_zero i (Finset.mem_univ i)
    have hsx : 0 < b i - inner ℝ (A i) x := sub_pos.mpr (hx i)
    have hsy : 0 < b i - inner ℝ (A i) y := sub_pos.mpr (hy i)
    have hden : ((b i - inner ℝ (A i) x) * (b i - inner ℝ (A i) y)) ≠ 0 := (mul_pos hsx hsy).ne'
    rw [div_eq_zero_iff] at hi
    rcases hi with hnum | hfalse
    · have hsq : (inner ℝ (A i) (x - y)) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hnum with hμ0 | hsq0
        · linarith
        · exact hsq0
      exact sq_eq_zero_iff.mp hsq
    · exact absurd hfalse hden
  by_contra hxy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
  have hx_norm : ‖x‖ ≤ R := hbdd x (fun i => (hx i).le)
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg x) hx_norm
  let t : ℝ := (R + ‖x‖ + 1) / ‖x - y‖
  have ht_nonneg : 0 ≤ t := by positivity
  have hmem : ∀ i : Fin n, inner ℝ (A i) (x + t • (x - y)) ≤ b i := by
    intro i
    rw [inner_add_right, real_inner_smul_right, hker i, mul_zero, add_zero]
    exact (hx i).le
  have hzt_norm : ‖x + t • (x - y)‖ ≤ R := hbdd (x + t • (x - y)) hmem
  have htri : ‖t • (x - y)‖ ≤ ‖x + t • (x - y)‖ + ‖x‖ := by
    calc ‖t • (x - y)‖ = ‖(x + t • (x - y)) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + t • (x - y)‖ + ‖x‖ := norm_sub_le (x + t • (x - y)) x
  rw [norm_smul, Real.norm_of_nonneg ht_nonneg] at htri
  have ht_mul : t * ‖x - y‖ = R + ‖x‖ + 1 := div_mul_cancel₀ (R + ‖x‖ + 1) hvpos.ne'
  linarith

lemma angle_ge_pi_div_two_of_inner_nonpos {d : ℕ} {u v : Space d}
    (huv : inner ℝ u v ≤ 0) :
    Real.pi / 2 ≤ InnerProductGeometry.angle u v := by
  rw [InnerProductGeometry.angle, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg huv (by positivity))

lemma turningSum_ge_of_obtuse {d m : ℕ} (points : Fin (m + 2) → Space d)
    (hobt : ∀ k : Fin m,
      inner ℝ (points k.succ.castSucc - points k.castSucc.castSucc)
        (points k.succ.succ - points k.succ.castSucc) ≤ 0) :
    (m : ℝ) * (Real.pi / 2) ≤ turningSum points := by
  calc (m : ℝ) * (Real.pi / 2)
      = ∑ _ : Fin m, (Real.pi / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin m, InnerProductGeometry.angle
          (points k.succ.castSucc - points k.castSucc.castSucc)
          (points k.succ.succ - points k.succ.castSucc) :=
        Finset.sum_le_sum fun k _ => angle_ge_pi_div_two_of_inner_nonpos (hobt k)

lemma scale_inner {d : ℕ} {w : Space d} (hw : ‖w‖ = 1) (a b : ℝ) (u v : Space d) :
    inner ℝ (u + (a - 1) • inner ℝ w u • w) (v + (b - 1) • inner ℝ w v • w) =
      inner ℝ u v + (a * b - 1) * (inner ℝ w u * inner ℝ w v) := by
  have hww : inner ℝ w w = 1 := by
    rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hwu : inner ℝ u w = inner ℝ w u := real_inner_comm w u
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hww, hwu]
  ring

lemma scale_comp {d : ℕ} {w : Space d} (hw : ‖w‖ = 1) (a b : ℝ) (x : Space d) :
    (x + (b - 1) • inner ℝ w x • w) +
      (a - 1) • inner ℝ w (x + (b - 1) • inner ℝ w x • w) • w =
    x + (a * b - 1) • inner ℝ w x • w := by
  have hww : inner ℝ w w = 1 := by
    rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hwx : inner ℝ w (x + (b - 1) • inner ℝ w x • w) = b * inner ℝ w x := by
    simp only [inner_add_right, real_inner_smul_right, hww]
    ring
  rw [hwx, add_assoc, smul_smul, smul_smul, smul_smul, ← add_smul]
  apply congrArg (x + ·)
  apply congrArg (· • w)
  ring

lemma scale_sub {d : ℕ} (w : Space d) (a : ℝ) (x y : Space d) :
    (x + (a - 1) • inner ℝ w x • w) - (y + (a - 1) • inner ℝ w y • w) =
      (x - y) + (a - 1) • inner ℝ w (x - y) • w := by
  rw [inner_sub_right, sub_smul (inner ℝ w x) (inner ℝ w y) w, smul_sub]
  abel

theorem main : H1 → H2 → type_of% @OMA.S_opg_continous_analogue_of_hirsch_conjecture.main := by
  intro h1 h2 C hC
  have hpi : 0 < Real.pi := Real.pi_pos
  let K : ℝ := 2 * C / Real.pi
  have hK : 0 < K := by positivity
  rcases h1 K hK with
    ⟨d, n, m, A, b, c, w, R, time, pts, hbdd, hc, hw, htime_mono, htime_pos, hpts, hosc, hm_gt⟩
  have hnonempty : (strictRegion A b).Nonempty := ⟨pts 0, (hpts 0).1⟩
  have hKn_nonneg : 0 ≤ K * (n : ℝ) := by positivity
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt hKn_nonneg hm_gt
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_real_pos
  let path0 : ℝ → Space d := fun μ =>
    if hμ : 0 < μ then Classical.choose (h2 d n A b c R μ hbdd hnonempty hμ) else pts 0
  have hpath0_spec : ∀ μ : ℝ, 0 < μ →
      path0 μ ∈ strictRegion A b ∧
        c + ∑ i : Fin n, (μ / (b i - inner ℝ (A i) (path0 μ))) • A i = 0 := by
    intro μ hμ
    have hdef : path0 μ = Classical.choose (h2 d n A b c R μ hbdd hnonempty hμ) := dif_pos hμ
    rw [hdef]
    exact Classical.choose_spec (h2 d n A b c R μ hbdd hnonempty hμ)
  have hpath0_primal : IsPrimalPath A b c path0 :=
    kkt_imp_isPrimalPath A b c path0
      (fun μ hμ => (hpath0_spec μ hμ).1)
      (fun μ hμ => (hpath0_spec μ hμ).2)
  have hpath0_pts : ∀ k : Fin (m + 2), path0 (time k) = pts k := by
    intro k
    exact kkt_unique A b c R (time k) hbdd (htime_pos k)
      (hpath0_spec (time k) (htime_pos k)).1 (hpts k).1
      (hpath0_spec (time k) (htime_pos k)).2 (hpts k).2
  let u : Fin m → Space d := fun k => pts k.succ.castSucc - pts k.castSucc.castSucc
  let v : Fin m → Space d := fun k => pts k.succ.succ - pts k.succ.castSucc
  let q : Fin m → ℝ := fun k => -(inner ℝ w (u k) * inner ℝ w (v k))
  have hq_pos : ∀ k : Fin m, 0 < q k := fun k => neg_pos.mpr (hosc k)
  let M : ℝ := 1 + ∑ k : Fin m, |inner ℝ (u k) (v k)| / q k
  have hsum_nonneg : 0 ≤ ∑ k : Fin m, |inner ℝ (u k) (v k)| / q k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hq_pos k).le
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  let T : ℝ → Space d → Space d := fun a x => x + (a - 1) • inner ℝ w x • w
  have hT_inv_left : ∀ x : Space d, T M⁻¹ (T M x) = x := by
    intro x
    dsimp [T]
    rw [scale_comp hw M⁻¹ M x, inv_mul_cancel₀ hM_ne, sub_self, zero_smul, add_zero]
  have hT_inv_right : ∀ x : Space d, T M (T M⁻¹ x) = x := by
    intro x
    dsimp [T]
    rw [scale_comp hw M M⁻¹ x, mul_inv_cancel₀ hM_ne, sub_self, zero_smul, add_zero]
  have hT_pair : ∀ x y : Space d, inner ℝ (T M⁻¹ x) (T M y) = inner ℝ x y := by
    intro x y
    dsimp [T]
    rw [scale_inner hw M⁻¹ M x y, inv_mul_cancel₀ hM_ne, sub_self, zero_mul, add_zero]
  let A' : Fin n → Space d := fun i => T M⁻¹ (A i)
  let c' : Space d := T M⁻¹ c
  let path : ℝ → Space d := fun μ => T M (path0 μ)
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (pts 0)) (hbdd (pts 0) (fun i => ((hpts 0).1 i).le))
  have hbdd' : ∀ y : Space d, (∀ i : Fin n, inner ℝ (A' i) y ≤ b i) → ‖y‖ ≤ M * R := by
    intro y hy
    have hx_le : ∀ i : Fin n, inner ℝ (A i) (T M⁻¹ y) ≤ b i := by
      intro i
      have hi := hy i
      have heq : inner ℝ (A' i) y = inner ℝ (A i) (T M⁻¹ y) := by
        calc inner ℝ (A' i) y = inner ℝ (T M⁻¹ (A i)) (T M (T M⁻¹ y)) := by rw [hT_inv_right]
          _ = inner ℝ (A i) (T M⁻¹ y) := hT_pair (A i) (T M⁻¹ y)
      linarith
    have hx_norm : ‖T M⁻¹ y‖ ≤ R := hbdd (T M⁻¹ y) hx_le
    have hy_eq : y = T M (T M⁻¹ y) := (hT_inv_right y).symm
    rw [hy_eq]
    dsimp [T]
    have hcs : |inner ℝ w (T M⁻¹ y)| ≤ ‖T M⁻¹ y‖ := by
      calc |inner ℝ w (T M⁻¹ y)| ≤ ‖w‖ * ‖T M⁻¹ y‖ := abs_real_inner_le_norm w (T M⁻¹ y)
        _ = ‖T M⁻¹ y‖ := by rw [hw, one_mul]
    calc ‖T M⁻¹ y + (M - 1) • inner ℝ w (T M⁻¹ y) • w‖
        ≤ ‖T M⁻¹ y‖ + ‖(M - 1) • inner ℝ w (T M⁻¹ y) • w‖ := norm_add_le _ _
      _ = ‖T M⁻¹ y‖ + |M - 1| * (|inner ℝ w (T M⁻¹ y)| * ‖w‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = ‖T M⁻¹ y‖ + (M - 1) * |inner ℝ w (T M⁻¹ y)| := by
          rw [hw, mul_one, abs_of_nonneg (by linarith : 0 ≤ M - 1)]
      _ ≤ R + (M - 1) * R := by nlinarith
      _ = M * R := by ring
  refine ⟨d, n, m, A', b, c', path, time, ?_, ?_, ?_, ?_, htime_mono, htime_pos, ?_, ?_⟩
  · exact polytope_isCompact_of_norm_bound A' b (M * R) hbdd'
  · refine ⟨T M (pts 0), fun i => ?_⟩
    show inner ℝ (T M⁻¹ (A i)) (T M (pts 0)) < b i
    rw [hT_pair]
    exact (hpts 0).1 i
  · intro hc'
    apply hc
    calc c = T M c' := (hT_inv_right c).symm
      _ = T M 0 := by rw [hc']
      _ = 0 := by dsimp [T]; simp
  · intro μ hμ
    have hp0 := hpath0_primal μ hμ
    refine ⟨?_, ?_⟩
    · intro i
      show inner ℝ (T M⁻¹ (A i)) (T M (path0 μ)) < b i
      rw [hT_pair]
      exact hp0.1 i
    · intro y hy
      change (inner ℝ c' (path μ) - μ * ∑ i, Real.log (b i - inner ℝ (A' i) (path μ))) ≤
        inner ℝ c' y - μ * ∑ i, Real.log (b i - inner ℝ (A' i) y)
      have hy0 : T M⁻¹ y ∈ strictRegion A b := by
        intro i
        have hi : inner ℝ (A' i) y < b i := hy i
        have heq : inner ℝ (A' i) y = inner ℝ (A i) (T M⁻¹ y) := by
          calc inner ℝ (A' i) y = inner ℝ (T M⁻¹ (A i)) (T M (T M⁻¹ y)) := by rw [hT_inv_right]
            _ = inner ℝ (A i) (T M⁻¹ y) := hT_pair (A i) (T M⁻¹ y)
        linarith
      have hmin : (inner ℝ c (path0 μ) - μ * ∑ i, Real.log (b i - inner ℝ (A i) (path0 μ))) ≤
          inner ℝ c (T M⁻¹ y) - μ * ∑ i, Real.log (b i - inner ℝ (A i) (T M⁻¹ y)) :=
        hp0.2 hy0
      have hc_p : inner ℝ c' (path μ) = inner ℝ c (path0 μ) := hT_pair c (path0 μ)
      have hA_p : ∀ i : Fin n, inner ℝ (A' i) (path μ) = inner ℝ (A i) (path0 μ) :=
        fun i => hT_pair (A i) (path0 μ)
      have hc_y : inner ℝ c' y = inner ℝ c (T M⁻¹ y) := by
        calc inner ℝ c' y = inner ℝ (T M⁻¹ c) (T M (T M⁻¹ y)) := by rw [hT_inv_right]
          _ = inner ℝ c (T M⁻¹ y) := hT_pair c (T M⁻¹ y)
      have hA_y : ∀ i : Fin n, inner ℝ (A' i) y = inner ℝ (A i) (T M⁻¹ y) := by
        intro i
        calc inner ℝ (A' i) y = inner ℝ (T M⁻¹ (A i)) (T M (T M⁻¹ y)) := by rw [hT_inv_right]
          _ = inner ℝ (A i) (T M⁻¹ y) := hT_pair (A i) (T M⁻¹ y)
      simp_rw [hc_p, hA_p, hc_y, hA_y]
      exact hmin
  · intro i heq
    have hpts_eq : pts i.castSucc = pts i.succ := by
      have h0 : path0 (time i.castSucc) = path0 (time i.succ) := by
        calc path0 (time i.castSucc) = T M⁻¹ (path (time i.castSucc)) := (hT_inv_left _).symm
          _ = T M⁻¹ (path (time i.succ)) := by rw [heq]
          _ = path0 (time i.succ) := hT_inv_left _
      rw [← hpath0_pts i.castSucc, ← hpath0_pts i.succ, h0]
    have hzero : inner ℝ w (pts i.succ - pts i.castSucc) = 0 := by
      rw [hpts_eq, sub_self, inner_zero_right]
    by_cases hi : i.val < m
    · let k : Fin m := ⟨i.val, hi⟩
      have hk1 : k.castSucc.castSucc = i.castSucc := Fin.ext rfl
      have hk2 : k.succ.castSucc = i.succ := Fin.ext rfl
      have hlt := hosc k
      rw [hk1, hk2, hzero, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    · let k : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
      have hi_eq : i.val = m := by omega
      have hk1 : k.succ.castSucc = i.castSucc := by
        ext
        change (m - 1) + 1 = i.val
        omega
      have hk2 : k.succ.succ = i.succ := by
        ext
        change (m - 1) + 1 + 1 = i.val + 1
        omega
      have hlt := hosc k
      rw [hk1, hk2, hzero, mul_zero] at hlt
      exact lt_irrefl 0 hlt
  · have hobt : ∀ k : Fin m,
        inner ℝ ((path ∘ time) k.succ.castSucc - (path ∘ time) k.castSucc.castSucc)
          ((path ∘ time) k.succ.succ - (path ∘ time) k.succ.castSucc) ≤ 0 := by
      intro k
      change inner ℝ (T M (path0 (time k.succ.castSucc)) - T M (path0 (time k.castSucc.castSucc)))
        (T M (path0 (time k.succ.succ)) - T M (path0 (time k.succ.castSucc))) ≤ 0
      rw [hpath0_pts, hpath0_pts, hpath0_pts]
      dsimp [T]
      rw [scale_sub w M (pts k.castSucc.succ) (pts k.castSucc.castSucc),
        scale_sub w M (pts k.succ.succ) (pts k.castSucc.succ)]
      change inner ℝ (u k + (M - 1) • inner ℝ w (u k) • w)
        (v k + (M - 1) • inner ℝ w (v k) • w) ≤ 0
      rw [scale_inner hw M M (u k) (v k)]
      have hle_sum : |inner ℝ (u k) (v k)| / q k ≤ M - 1 := by
        have hsingle : |inner ℝ (u k) (v k)| / q k ≤ ∑ j : Fin m, |inner ℝ (u j) (v j)| / q j :=
          Finset.single_le_sum (f := fun j => |inner ℝ (u j) (v j)| / q j)
            (fun j _ => div_nonneg (abs_nonneg _) (hq_pos j).le) (Finset.mem_univ k)
        dsimp [M]
        linarith
      have hle_M2 : |inner ℝ (u k) (v k)| / q k ≤ M ^ 2 - 1 := by
        have hM2 : M - 1 ≤ M ^ 2 - 1 := by nlinarith
        linarith
      have hmul_q : |inner ℝ (u k) (v k)| ≤ (M ^ 2 - 1) * q k := by
        have h1 := mul_le_mul_of_nonneg_right hle_M2 (hq_pos k).le
        rwa [div_mul_cancel₀ _ (hq_pos k).ne'] at h1
      have hub : inner ℝ (u k) (v k) ≤ |inner ℝ (u k) (v k)| := le_abs_self _
      have hq_def : inner ℝ w (u k) * inner ℝ w (v k) = -q k := by dsimp [q]; ring
      rw [hq_def]
      nlinarith
    have hturn : (m : ℝ) * (Real.pi / 2) ≤ turningSum (path ∘ time) :=
      turningSum_ge_of_obtuse (path ∘ time) hobt
    have hCn : C * (n : ℝ) < (m : ℝ) * (Real.pi / 2) := by
      have hmul := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < Real.pi / 2)
      have hlhs : K * (n : ℝ) * (Real.pi / 2) = C * (n : ℝ) := by
        dsimp [K]
        field_simp [hpi.ne']
      linarith
    linarith

end OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2
