import OMAStatements.S_mo_461308

namespace OMA.P_mo_461308

open scoped Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def activeTop {n : ℕ} (M : Fin n → ℝ) (y : E n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => y i = M i)

private noncomputable def activeBot {n : ℕ} (M : Fin n → ℝ) (y : E n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => y i = -M i)

private def inCone {n : ℕ} (L : AffineSubspace ℝ (E n)) (A B : Finset (Fin n)) (v : E n) : Prop :=
  v ∈ L.direction ∧ (∀ i ∈ A, v i ≤ 0) ∧ (∀ i ∈ B, 0 ≤ v i)

private lemma pythagorean_of_perp {n : ℕ} {L : AffineSubspace ℝ (E n)} {x z p : E n}
    (hzL : z ∈ L) (hpL : p ∈ L) (hperp : x - p ∈ L.directionᗮ) :
    inner ℝ (z - p) (p - x) = 0 ∧ ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 + ‖p - x‖ ^ 2 := by
  have hzp : z - p ∈ L.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hzL hpL
  have hpx : p - x ∈ L.directionᗮ := by
    simpa [neg_sub] using L.directionᗮ.neg_mem hperp
  have h0 : inner ℝ (z - p) (p - x) = 0 := (Submodule.mem_orthogonal _ _).mp hpx (z - p) hzp
  refine ⟨h0, ?_⟩
  rw [show z - x = (z - p) + (p - x) by abel, norm_add_sq_real, h0]
  ring

private lemma abs_cos_angle_eq {n : ℕ} {L : AffineSubspace ℝ (E n)} {x y p : E n}
    (hxL : x ∉ L) (hyL : y ∈ L) (hpL : p ∈ L) (hperp : x - p ∈ L.directionᗮ) :
    0 < ‖y - x‖ ∧
    ‖y - x‖ ^ 2 = ‖p - y‖ ^ 2 + ‖p - x‖ ^ 2 ∧
    |Real.cos (InnerProductGeometry.angle (y - x) (p - x))| = ‖p - x‖ / ‖y - x‖ := by
  obtain ⟨h0, hpyth⟩ := pythagorean_of_perp hyL hpL hperp
  have hpx_ne : p - x ≠ 0 := sub_ne_zero.mpr fun h => hxL (h ▸ hpL)
  have hpx_pos : 0 < ‖p - x‖ := norm_pos_iff.mpr hpx_ne
  have hyx_pos : 0 < ‖y - x‖ := by
    have hsq : 0 < ‖y - x‖ ^ 2 := by nlinarith [norm_nonneg (y - p)]
    nlinarith [norm_nonneg (y - x)]
  have hpyth' : ‖y - x‖ ^ 2 = ‖p - y‖ ^ 2 + ‖p - x‖ ^ 2 := by
    simpa [norm_sub_rev] using hpyth
  have hinner : inner ℝ (y - x) (p - x) = ‖p - x‖ ^ 2 := by
    rw [show y - x = (y - p) + (p - x) by abel, inner_add_left, h0, zero_add,
      real_inner_self_eq_norm_sq]
  have hcos : Real.cos (InnerProductGeometry.angle (y - x) (p - x)) = ‖p - x‖ / ‖y - x‖ := by
    rw [InnerProductGeometry.cos_angle, hinner]
    field_simp [hpx_pos.ne', hyx_pos.ne']
  refine ⟨hyx_pos, hpyth', ?_⟩
  rw [hcos, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]

private lemma dist_min_to_proj {n : ℕ} {M : Fin n → ℝ} {L : AffineSubspace ℝ (E n)}
    {x y p : E n} (hyL : y ∈ L) (hpL : p ∈ L) (hperp : x - p ∈ L.directionᗮ)
    (hmin : ∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → dist x y ≤ dist x z) :
    ∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → ‖p - y‖ ^ 2 ≤ ‖p - z‖ ^ 2 := by
  intro z hzM hzL
  have hy_pyth := (pythagorean_of_perp hyL hpL hperp).2
  have hz_pyth := (pythagorean_of_perp hzL hpL hperp).2
  have hdist : dist x y ^ 2 ≤ dist x z ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hmin z hzM hzL) 2
  rw [dist_comm x y, dist_comm x z, dist_eq_norm, dist_eq_norm] at hdist
  rw [norm_sub_rev p y, norm_sub_rev p z]
  linarith

private lemma inner_le_zero_of_inCone {n : ℕ} (hn : 0 < n) {M : Fin n → ℝ}
    {L : AffineSubspace ℝ (E n)} {y p v : E n}
    (hyM : y ∈ OMA.S_mo_461308.rectangle M) (hyL : y ∈ L)
    (hmin_p : ∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → ‖p - y‖ ^ 2 ≤ ‖p - z‖ ^ 2)
    (hv : inCone L (activeTop M y) (activeBot M y) v) :
    inner ℝ (p - y) v ≤ 0 := by
  have hcoord : ∀ i : Fin n, ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.Ioc 0 t, |y i + s * v i| ≤ M i := by
    intro i
    have hyi : -M i ≤ y i ∧ y i ≤ M i := abs_le.mp (hyM i)
    rcases lt_trichotomy (v i) 0 with hvi | hvi | hvi
    · have hne : y i ≠ -M i := fun h => by
        have := hv.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        linarith
      have hpos : 0 < y i + M i := by linarith [lt_of_le_of_ne hyi.1 (Ne.symm hne)]
      refine ⟨(y i + M i) / (-v i), div_pos hpos (neg_pos.mpr hvi), fun s hs => ?_⟩
      have h1 : s * (-v i) ≤ y i + M i := (le_div_iff₀ (neg_pos.mpr hvi)).mp hs.2
      have h2 : s * v i < 0 := mul_neg_of_pos_of_neg hs.1 hvi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨1, zero_lt_one, fun s _ => ?_⟩
      simpa [hvi] using hyM i
    · have hne : y i ≠ M i := fun h => by
        have := hv.2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        linarith
      have hpos : 0 < M i - y i := by linarith [lt_of_le_of_ne hyi.2 hne]
      refine ⟨(M i - y i) / v i, div_pos hpos hvi, fun s hs => ?_⟩
      have h1 : s * v i ≤ M i - y i := (le_div_iff₀ hvi).mp hs.2
      have h2 : 0 < s * v i := mul_pos hs.1 hvi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  choose t ht_pos ht_bound using hcoord
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let t₀ : ℝ := Finset.univ.inf' huniv t
  have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff huniv).mpr fun i _ => ht_pos i
  have hstep : ∀ s ∈ Set.Ioc 0 t₀, 2 * inner ℝ (p - y) v ≤ s * ‖v‖ ^ 2 := by
    intro s hs
    have hzM : y + s • v ∈ OMA.S_mo_461308.rectangle M := by
      intro i
      have hle : t₀ ≤ t i := Finset.inf'_le t (Finset.mem_univ i)
      exact ht_bound i s ⟨hs.1, le_trans hs.2 hle⟩
    have hzL : y + s • v ∈ L := by
      have hmem := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem s hv.1) hyL
      simpa [vadd_eq_add, add_comm] using hmem
    have hle := hmin_p (y + s • v) hzM hzL
    have hsq : ‖p - (y + s • v)‖ ^ 2 =
        ‖p - y‖ ^ 2 - 2 * (s * inner ℝ (p - y) v) + s ^ 2 * ‖v‖ ^ 2 := by
      rw [show p - (y + s • v) = (p - y) - s • v by abel, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.1.le, mul_pow]
    have hmul : s * (2 * inner ℝ (p - y) v) ≤ s * (s * ‖v‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul hs.1
  by_contra hpos
  push Not at hpos
  let s : ℝ := min t₀ (inner ℝ (p - y) v / (‖v‖ ^ 2 + 1))
  have hden : 0 < ‖v‖ ^ 2 + 1 := by positivity
  have hs_pos : 0 < s := lt_min ht₀_pos (div_pos hpos hden)
  have hs_le : s ≤ t₀ := min_le_left _ _
  have hs_bound : s * (‖v‖ ^ 2 + 1) ≤ inner ℝ (p - y) v := (le_div_iff₀ hden).mp (min_le_right _ _)
  have h2 := hstep s ⟨hs_pos, hs_le⟩
  linarith

private lemma coord_le_norm {n : ℕ} (w : E n) (i : Fin n) : |w i| ≤ ‖w‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i

theorem main_proof : type_of% @OMA.S_mo_461308.main := by
  intro n k hk hkn M L _ _
  have hn : 0 < n := by omega
  by_contra hno
  have hex : ∀ m : ℕ, ∃ x y p : E n,
      x ∈ OMA.S_mo_461308.rectangle M ∧ x ∉ L ∧
      y ∈ OMA.S_mo_461308.rectangle M ∧ y ∈ L ∧
      (∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → dist x y ≤ dist x z) ∧
      p ∈ L ∧ x - p ∈ L.directionᗮ ∧
      |Real.cos (InnerProductGeometry.angle (y - x) (p - x))| < 1 / ((m : ℝ) + 2) := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have hnot : ¬ (∀ x ∈ OMA.S_mo_461308.rectangle M, x ∉ L →
        ∀ y ∈ OMA.S_mo_461308.rectangle M, y ∈ L →
        (∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → dist x y ≤ dist x z) →
        ∀ p ∈ L, x - p ∈ L.directionᗮ →
        1 / ((m : ℝ) + 2) ≤ |Real.cos (InnerProductGeometry.angle (y - x) (p - x))|) :=
      fun h => hno ⟨1 / ((m : ℝ) + 2), hm, h⟩
    push Not at hnot
    obtain ⟨x, hxM, hxL, y, hyM, hyL, hmin, p, hpL, hperp, hlt⟩ := hnot
    exact ⟨x, y, p, hxM, hxL, hyM, hyL, hmin, hpL, hperp, hlt⟩
  choose x y p hxM hxL hyM hyL hmin hpL hperp hlt using hex
  have hratio : ∀ m : ℕ, 0 < ‖p m - y m‖ ∧ ‖p m - x m‖ / ‖p m - y m‖ < 2 / ((m : ℝ) + 2) := by
    intro m
    obtain ⟨hyx_pos, hpyth, hcos⟩ := abs_cos_angle_eq (hxL m) (hyL m) (hpL m) (hperp m)
    have hlt' : ‖p m - x m‖ / ‖y m - x m‖ < 1 / ((m : ℝ) + 2) := by
      rw [← hcos]
      exact hlt m
    have hm_le : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpx_half : ‖p m - x m‖ ≤ (1 / 2) * ‖y m - x m‖ :=
      (div_le_iff₀ hyx_pos).mp (le_trans hlt'.le hm_le)
    have hpy_sq : ((1 / 2) * ‖y m - x m‖) ^ 2 ≤ ‖p m - y m‖ ^ 2 := by
      nlinarith [norm_nonneg (p m - x m)]
    have hpy_ge : (1 / 2) * ‖y m - x m‖ ≤ ‖p m - y m‖ := by
      by_contra hlt_py
      push Not at hlt_py
      nlinarith [norm_nonneg (p m - y m)]
    have hpy_pos : 0 < ‖p m - y m‖ := by linarith
    refine ⟨hpy_pos, (div_lt_iff₀ hpy_pos).mpr ?_⟩
    have hpx_lt : ‖p m - x m‖ < (1 / ((m : ℝ) + 2)) * ‖y m - x m‖ := (div_lt_iff₀ hyx_pos).mp hlt'
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have h2 : (1 / ((m : ℝ) + 2)) * ‖y m - x m‖ ≤ (2 / ((m : ℝ) + 2)) * ‖p m - y m‖ := by
      have : (2 / ((m : ℝ) + 2)) * ‖p m - y m‖ = (1 / ((m : ℝ) + 2)) * (2 * ‖p m - y m‖) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    exact lt_of_lt_of_le hpx_lt h2
  let u : ℕ → E n := fun m => (‖p m - y m‖)⁻¹ • (p m - y m)
  have hu_sphere : ∀ m : ℕ, u m ∈ Metric.sphere (0 : E n) 1 := by
    intro m
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hratio m).1.ne'
  have hu_dir : ∀ m : ℕ, u m ∈ L.direction := by
    intro m
    have hpy : p m - y m ∈ L.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hpL m) (hyL m)
    exact L.direction.smul_mem _ hpy
  have hu_top : ∀ m : ℕ, ∀ i ∈ activeTop M (y m), u m i < 2 / ((m : ℝ) + 2) := by
    intro m i hi
    have hyi : y m i = M i := (Finset.mem_filter.mp hi).2
    have hxi : x m i ≤ M i := (abs_le.mp (hxM m i)).2
    have hdiff : (p m - y m) i ≤ ‖p m - x m‖ := by
      have h1 : (p m - x m) i ≤ ‖p m - x m‖ := (abs_le.mp (coord_le_norm (p m - x m) i)).2
      simp only [PiLp.sub_apply] at h1 ⊢
      linarith
    have hinv_pos : 0 < (‖p m - y m‖)⁻¹ := inv_pos.mpr (hratio m).1
    calc
      u m i = (‖p m - y m‖)⁻¹ * (p m - y m) i := rfl
      _ ≤ (‖p m - y m‖)⁻¹ * ‖p m - x m‖ := mul_le_mul_of_nonneg_left hdiff hinv_pos.le
      _ = ‖p m - x m‖ / ‖p m - y m‖ := by rw [div_eq_inv_mul]
      _ < 2 / ((m : ℝ) + 2) := (hratio m).2
  have hu_bot : ∀ m : ℕ, ∀ i ∈ activeBot M (y m), -(2 / ((m : ℝ) + 2)) < u m i := by
    intro m i hi
    have hyi : y m i = -M i := (Finset.mem_filter.mp hi).2
    have hxi : -M i ≤ x m i := (abs_le.mp (hxM m i)).1
    have hdiff : -‖p m - x m‖ ≤ (p m - y m) i := by
      have h1 : -‖p m - x m‖ ≤ (p m - x m) i := (abs_le.mp (coord_le_norm (p m - x m) i)).1
      simp only [PiLp.sub_apply] at h1 ⊢
      linarith
    have hinv_pos : 0 < (‖p m - y m‖)⁻¹ := inv_pos.mpr (hratio m).1
    calc
      -(2 / ((m : ℝ) + 2)) < -(‖p m - x m‖ / ‖p m - y m‖) := neg_lt_neg (hratio m).2
      _ = (‖p m - y m‖)⁻¹ * (-‖p m - x m‖) := by rw [div_eq_inv_mul]; ring
      _ ≤ (‖p m - y m‖)⁻¹ * (p m - y m) i := mul_le_mul_of_nonneg_left hdiff hinv_pos.le
      _ = u m i := rfl
  let f : ℕ → Finset (Fin n) × Finset (Fin n) := fun m => (activeTop M (y m), activeBot M (y m))
  obtain ⟨⟨A, B⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hinf' : (f ⁻¹' {(A, B)}).Infinite := Set.infinite_coe_iff.mp hinf
  let φ : ℕ → ℕ := Nat.nth (· ∈ f ⁻¹' {(A, B)})
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf'
  have hφ_eq : ∀ j : ℕ, activeTop M (y (φ j)) = A ∧ activeBot M (y (φ j)) = B := by
    intro j
    have hmem : f (φ j) = (A, B) := Nat.nth_mem_of_infinite hinf' j
    exact Prod.mk.inj hmem
  obtain ⟨uStar, huStar_mem, ψ, hψ_mono, huStar_lim⟩ :=
    (isCompact_sphere (0 : E n) 1).tendsto_subseq (fun j => hu_sphere (φ j))
  have hφψ_top : Filter.Tendsto (fun j => φ (ψ j)) Filter.atTop Filter.atTop :=
    (hφ_mono.comp hψ_mono).tendsto_atTop
  have hbound_lim : Filter.Tendsto (fun j => (2 : ℝ) / ((φ (ψ j) : ℝ) + 2)) Filter.atTop (𝓝 0) := by
    have hnat : Filter.Tendsto (fun j => (φ (ψ j) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hφψ_top
    have hadd : Filter.Tendsto (fun j => (φ (ψ j) : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add hnat tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  have huStar_dir : uStar ∈ L.direction :=
    (Submodule.closed_of_finiteDimensional L.direction).mem_of_tendsto huStar_lim
      (Filter.Eventually.of_forall fun j => hu_dir (φ (ψ j)))
  have huStar_top : ∀ i ∈ A, uStar i ≤ 0 := by
    intro i hi
    have hlim_i : Filter.Tendsto (fun j => u (φ (ψ j)) i) Filter.atTop (𝓝 (uStar i)) :=
      ((EuclideanSpace.proj i).continuous.continuousAt.tendsto).comp huStar_lim
    exact le_of_tendsto_of_tendsto hlim_i hbound_lim
      (Filter.Eventually.of_forall fun j => (hu_top (φ (ψ j)) i ((hφ_eq (ψ j)).1.symm ▸ hi)).le)
  have huStar_bot : ∀ i ∈ B, 0 ≤ uStar i := by
    intro i hi
    have hlim_i : Filter.Tendsto (fun j => u (φ (ψ j)) i) Filter.atTop (𝓝 (uStar i)) :=
      ((EuclideanSpace.proj i).continuous.continuousAt.tendsto).comp huStar_lim
    have hneg_lim : Filter.Tendsto (fun j => -((2 : ℝ) / ((φ (ψ j) : ℝ) + 2)))
        Filter.atTop (𝓝 0) := by
      simpa using hbound_lim.neg
    exact le_of_tendsto_of_tendsto hneg_lim hlim_i
      (Filter.Eventually.of_forall fun j => (hu_bot (φ (ψ j)) i ((hφ_eq (ψ j)).2.symm ▸ hi)).le)
  have hinner_le : ∀ j : ℕ, inner ℝ (u (φ (ψ j))) uStar ≤ 0 := by
    intro j
    have hcone : inCone L (activeTop M (y (φ (ψ j)))) (activeBot M (y (φ (ψ j)))) uStar := by
      rw [(hφ_eq (ψ j)).1, (hφ_eq (ψ j)).2]
      exact ⟨huStar_dir, huStar_top, huStar_bot⟩
    have hmin_p := dist_min_to_proj (hyL (φ (ψ j))) (hpL (φ (ψ j))) (hperp (φ (ψ j))) (hmin (φ (ψ j)))
    have hpy_le := inner_le_zero_of_inCone hn (hyM (φ (ψ j))) (hyL (φ (ψ j))) hmin_p hcone
    change inner ℝ ((‖p (φ (ψ j)) - y (φ (ψ j))‖)⁻¹ • (p (φ (ψ j)) - y (φ (ψ j)))) uStar ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hpy_le
  have hinner_lim : Filter.Tendsto (fun j => inner ℝ (u (φ (ψ j))) uStar) Filter.atTop
      (𝓝 (inner ℝ uStar uStar)) :=
    ((Continuous.inner continuous_id continuous_const).continuousAt.tendsto).comp huStar_lim
  have hself_le : inner ℝ uStar uStar ≤ 0 :=
    le_of_tendsto hinner_lim (Filter.Eventually.of_forall hinner_le)
  have hnorm_one : ‖uStar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem
  rw [real_inner_self_eq_norm_sq, hnorm_one] at hself_le
  norm_num at hself_le

end OMA.P_mo_461308

theorem OMA.solution : type_of% @OMA.S_mo_461308.main :=
  OMA.P_mo_461308.main_proof
