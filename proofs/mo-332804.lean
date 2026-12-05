import OMAStatements.S_mo_332804

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory Asymptotics

namespace OMA.S_mo_332804.Proof

/-- A uniform axis-aligned grid covers any closed `l_∞` box in `ℝ^k` to within `δ` in `l_2` norm,
with every grid point lying inside the box. -/
private lemma exists_grid_cover_box (k : ℕ) (u₀ : EuclideanSpace ℝ (Fin k))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin k)),
      (∀ q ∈ Q, ∀ i : Fin k, |q.ofLp i - u₀.ofLp i| ≤ r) ∧
      (∀ u : EuclideanSpace ℝ (Fin k), (∀ i : Fin k, |u.ofLp i - u₀.ofLp i| ≤ r) →
        ∃ q ∈ Q, ‖u - q‖ < δ) ∧
      (Q.card : ℝ) ≤ ((((k : ℝ) + 1) * r) / δ + 1) ^ k := by
  let m : ℕ := Nat.floor ((((k : ℝ) + 1) * r) / δ) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_gt : (((k : ℝ) + 1) * r) / δ < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Nat.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ (((k : ℝ) + 1) * r) / δ + 1 := by
    dsimp [m]
    push_cast
    have hnn : 0 ≤ (((k : ℝ) + 1) * r) / δ := by positivity
    linarith [Nat.floor_le hnn]
  let gridPt : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k) := fun a =>
    WithLp.toLp 2 (fun i : Fin k => u₀.ofLp i - r + (2 * (a i : ℝ) + 1) * (r / (m : ℝ)))
  refine ⟨Finset.univ.image gridPt, ?_, ?_, ?_⟩
  · intro q hq i
    rcases Finset.mem_image.mp hq with ⟨a, -, rfl⟩
    have ha0 : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
    have ha1 : (a i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (a i).isLt
    have hrm : 0 < r / (m : ℝ) := div_pos hr hm_real_pos
    have hsub : (gridPt a).ofLp i - u₀.ofLp i = -r + (2 * (a i : ℝ) + 1) * (r / (m : ℝ)) := by
      simp [gridPt]
      ring
    rw [hsub, abs_le]
    constructor
    · nlinarith
    · have h2 : (2 * (a i : ℝ) + 1) * (r / (m : ℝ)) ≤ 2 * (m : ℝ) * (r / (m : ℝ)) := by
        nlinarith
      have h3 : 2 * (m : ℝ) * (r / (m : ℝ)) = 2 * r := by field_simp
      linarith
  · intro u hu
    let idx : Fin k → Fin m := fun i =>
      ⟨min (m - 1) (Nat.floor ((u.ofLp i - (u₀.ofLp i - r)) * (m : ℝ) / (2 * r))),
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_pos Nat.one_pos)⟩
    refine ⟨gridPt idx, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hcoord : ∀ i : Fin k, |u.ofLp i - (gridPt idx).ofLp i| ≤ r / (m : ℝ) := by
      intro i
      have hui := abs_le.mp (hu i)
      set t : ℝ := (u.ofLp i - (u₀.ofLp i - r)) * (m : ℝ) / (2 * r)
      have ht0 : 0 ≤ t := by
        dsimp [t]
        have : 0 ≤ u.ofLp i - (u₀.ofLp i - r) := by linarith
        positivity
      have htm : t ≤ (m : ℝ) := by
        dsimp [t]
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * r)]
        nlinarith
      have hdiff_t : |t - ((idx i : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        dsimp [idx]
        by_cases hle : Nat.floor t ≤ m - 1
        · rw [min_eq_right hle, abs_le]
          have h1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
          have h2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
          constructor <;> linarith
        · push Not at hle
          rw [min_eq_left (le_of_lt hle)]
          have hm1 : m ≤ Nat.floor t := by omega
          have hmt : (m : ℝ) ≤ t := le_trans (by exact_mod_cast hm1) (Nat.floor_le ht0)
          have hteq : t = (m : ℝ) := le_antisymm htm hmt
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos), Nat.cast_one]
          rw [hteq, hcast]
          have hhalf : (m : ℝ) - ((m : ℝ) - 1 + 1 / 2) = 1 / 2 := by ring
          rw [hhalf]
          norm_num
      have heq : u.ofLp i - (gridPt idx).ofLp i =
          (2 * r / (m : ℝ)) * (t - ((idx i : ℝ) + 1 / 2)) := by
        simp only [gridPt, t]
        field_simp
        ring
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * r / (m : ℝ))]
      calc (2 * r / (m : ℝ)) * |t - ((idx i : ℝ) + 1 / 2)|
          ≤ (2 * r / (m : ℝ)) * (1 / 2) := by gcongr
        _ = r / (m : ℝ) := by ring
    have hnorm_sq : ‖u - gridPt idx‖ ^ 2 ≤ (((k : ℝ) + 1) * (r / (m : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖(u - gridPt idx).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin k, (r / (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : ‖(u - gridPt idx).ofLp i‖ = |u.ofLp i - (gridPt idx).ofLp i| := by
              simp [Real.norm_eq_abs]
            rw [h1]
            exact sq_le_sq' (by linarith [abs_nonneg (u.ofLp i - (gridPt idx).ofLp i), hcoord i])
              (hcoord i)
        _ = (k : ℝ) * (r / (m : ℝ)) ^ 2 := by simp
        _ ≤ ((k : ℝ) + 1) ^ 2 * (r / (m : ℝ)) ^ 2 := by
            have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
            gcongr
        _ = (((k : ℝ) + 1) * (r / (m : ℝ))) ^ 2 := by ring
    have hnorm_le : ‖u - gridPt idx‖ ≤ ((k : ℝ) + 1) * (r / (m : ℝ)) := by
      have hnn : 0 ≤ ((k : ℝ) + 1) * (r / (m : ℝ)) := by positivity
      nlinarith [norm_nonneg (u - gridPt idx)]
    have hlt : ((k : ℝ) + 1) * (r / (m : ℝ)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ hm_real_pos]
      have := (div_lt_iff₀ hδ).mp hm_gt
      linarith
    exact lt_of_le_of_lt hnorm_le hlt
  · have hcard : (Finset.univ.image gridPt).card ≤ m ^ k := by
      calc (Finset.univ.image gridPt).card
          ≤ (Finset.univ : Finset (Fin k → Fin m)).card := Finset.card_image_le
        _ = m ^ k := by simp
    have hcard_r : ((Finset.univ.image gridPt).card : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast hcard
    exact le_trans hcard_r (pow_le_pow_left₀ (by positivity) hm_le k)

/-- Around each point `x ∈ M`, there is an open neighborhood whose image under `ι` can be covered
by `O(1 / ε^k)` Euclidean balls of radius `ε` for all `ε ∈ (0, 1]`. -/
private lemma exists_local_cover_bound {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    [IsManifold (𝓡 k) ∞ M]
    {ι : M → EuclideanSpace ℝ (Fin d)}
    (hι : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ ι) (x : M) :
    ∃ (W : Set M) (C : ℝ), IsOpen W ∧ x ∈ W ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
          (P.card : ℝ) ≤ C * (1 / ε ^ k) ∧
          ∀ y ∈ W, ∃ p ∈ P, ‖ι y - p‖ < ε := by
  let φ := chartAt (EuclideanSpace ℝ (Fin k)) x
  let u₀ := φ x
  have hxφ : x ∈ φ.source := mem_chart_source _ x
  have hu₀ : u₀ ∈ φ.target := φ.map_source hxφ
  have hcomp_mdiff : ContMDiffAt (𝓡 k) (𝓡 d) ∞ (ι ∘ φ.symm) u₀ := by
    have h1 : ContMDiffAt (𝓡 k) (𝓡 d) ∞ ι (φ.symm u₀) := hι.contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓡 k) (𝓡 k) ∞ φ.symm u₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hu₀
    exact h1.comp u₀ h2
  have hcomp_diff : ContDiffAt ℝ ∞ (ι ∘ φ.symm) u₀ :=
    contMDiffAt_iff_contDiffAt.mp hcomp_mdiff
  have hstrict := hcomp_diff.hasStrictFDerivAt (by simp)
  rcases hstrict.exists_lipschitzOnWith with ⟨K, U, hU_nhds, hU_lip⟩
  have hUφ : U ∩ φ.target ∈ 𝓝 u₀ :=
    Filter.inter_mem hU_nhds (φ.open_target.mem_nhds hu₀)
  rcases Metric.mem_nhds_iff.mp hUφ with ⟨R, hR_pos, hball_sub⟩
  let r : ℝ := R / (2 * ((k : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hbox_sub : ∀ u : EuclideanSpace ℝ (Fin k),
      (∀ i : Fin k, |u.ofLp i - u₀.ofLp i| ≤ r) → u ∈ U ∩ φ.target := by
    intro u hu
    apply hball_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖u - u₀‖ ^ 2 ≤ (((k : ℝ) + 1) * r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖(u - u₀).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin k, r ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : ‖(u - u₀).ofLp i‖ = |u.ofLp i - u₀.ofLp i| := by
              simp [Real.norm_eq_abs]
            rw [h1]
            exact sq_le_sq' (by linarith [abs_nonneg (u.ofLp i - u₀.ofLp i), hu i]) (hu i)
        _ = (k : ℝ) * r ^ 2 := by simp
        _ ≤ ((k : ℝ) + 1) ^ 2 * r ^ 2 := by
            have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
            gcongr
        _ = (((k : ℝ) + 1) * r) ^ 2 := by ring
    have hle : ‖u - u₀‖ ≤ ((k : ℝ) + 1) * r := by
      have hnn : 0 ≤ ((k : ℝ) + 1) * r := by positivity
      nlinarith [norm_nonneg (u - u₀)]
    have hrR : ((k : ℝ) + 1) * r = R / 2 := by
      dsimp [r]
      field_simp
    linarith
  let W : Set M := φ.source ∩ φ ⁻¹' Metric.ball u₀ r
  have hW_open : IsOpen W :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxφ, Metric.mem_ball_self hr_pos⟩
  let L : ℝ := (K : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  let C : ℝ := (((k : ℝ) + 1) * r * L + 1) ^ k
  refine ⟨W, C, hW_open, hxW, by positivity, ?_⟩
  intro ε hε hε1
  have hδ : 0 < ε / L := div_pos hε hL_pos
  rcases exists_grid_cover_box k u₀ hr_pos hδ with ⟨Q, hQ_box, hQ_cov, hQ_card⟩
  refine ⟨Q.image (ι ∘ φ.symm), ?_, ?_⟩
  · have hcard : ((Q.image (ι ∘ φ.symm)).card : ℝ) ≤ (Q.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hstep : (((k : ℝ) + 1) * r) / (ε / L) + 1 ≤
        (((k : ℝ) + 1) * r * L + 1) / ε := by
      have h1 : (((k : ℝ) + 1) * r) / (ε / L) = (((k : ℝ) + 1) * r * L) / ε := by
        field_simp
      rw [h1, add_div]
      have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
      linarith
    calc ((Q.image (ι ∘ φ.symm)).card : ℝ)
        ≤ (Q.card : ℝ) := hcard
      _ ≤ ((((k : ℝ) + 1) * r) / (ε / L) + 1) ^ k := hQ_card
      _ ≤ ((((k : ℝ) + 1) * r * L + 1) / ε) ^ k :=
          pow_le_pow_left₀ (by positivity) hstep k
      _ = C * (1 / ε ^ k) := by
          dsimp [C]
          rw [div_pow, mul_one_div]
  · intro y hy
    rcases hy with ⟨hy_src, hy_ball⟩
    have hy_box : ∀ i : Fin k, |(φ y).ofLp i - u₀.ofLp i| ≤ r := by
      intro i
      have h1 : |(φ y).ofLp i - u₀.ofLp i| ≤ ‖φ y - u₀‖ := by
        have := PiLp.norm_apply_le (φ y - u₀) i
        simpa [Real.norm_eq_abs] using this
      have h2 : ‖φ y - u₀‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      exact le_of_lt (lt_of_le_of_lt h1 h2)
    rcases hQ_cov (φ y) hy_box with ⟨q, hqQ, hdist⟩
    refine ⟨(ι ∘ φ.symm) q, Finset.mem_image_of_mem _ hqQ, ?_⟩
    have hφy_U : φ y ∈ U := (hbox_sub (φ y) hy_box).1
    have hq_U : q ∈ U := (hbox_sub q (hQ_box q hqQ)).1
    have hlip := hU_lip.dist_le_mul (φ y) hφy_U q hq_U
    have hleft : φ.symm (φ y) = y := φ.left_inv hy_src
    have hdist_eq : ‖ι y - (ι ∘ φ.symm) q‖ = dist ((ι ∘ φ.symm) (φ y)) ((ι ∘ φ.symm) q) := by
      simp [Function.comp_apply, hleft, dist_eq_norm]
    rw [hdist_eq]
    calc dist ((ι ∘ φ.symm) (φ y)) ((ι ∘ φ.symm) q)
        ≤ (K : ℝ) * dist (φ y) q := hlip
      _ ≤ L * ‖φ y - q‖ := by
          rw [dist_eq_norm]
          have hKL : (K : ℝ) ≤ L := by dsimp [L]; linarith
          gcongr
      _ < L * (ε / L) := by gcongr
      _ = ε := by field_simp

/-- Global covering upper bound from compactness of `M`: for every `ε ∈ (0, 1]`, there exists an
`ε`-cover of `Set.range ι` of cardinality at most `C₂ / ε^k`. -/
private lemma exists_global_cover_bound {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    [IsManifold (𝓡 k) ∞ M] [CompactSpace M]
    {ι : M → EuclideanSpace ℝ (Fin d)}
    (hι : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ ι) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
        (P.card : ℝ) ≤ C₂ * (1 / ε ^ k) ∧
        ∀ z ∈ Set.range ι, ∃ p ∈ P, ‖z - p‖ < ε := by
  choose W C hW_open hxW hC_nn hcov using fun x : M => exists_local_cover_bound hι x
  have huniv : (Set.univ : Set M) ⊆ ⋃ x : M, W x := fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩
  rcases isCompact_univ.elim_finite_subcover W hW_open huniv with ⟨F, hF_cov⟩
  refine ⟨∑ x ∈ F, C x, Finset.sum_nonneg fun x _ => hC_nn x, ?_⟩
  intro ε hε hε1
  choose P hP_card hP_cov using fun x : M => hcov x ε hε hε1
  refine ⟨F.biUnion P, ?_, ?_⟩
  · have h1 : ((F.biUnion P).card : ℝ) ≤ ∑ x ∈ F, ((P x).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.card_biUnion_le
    calc ((F.biUnion P).card : ℝ)
        ≤ ∑ x ∈ F, ((P x).card : ℝ) := h1
      _ ≤ ∑ x ∈ F, C x * (1 / ε ^ k) := Finset.sum_le_sum fun x _ => hP_card x
      _ = (∑ x ∈ F, C x) * (1 / ε ^ k) := by rw [Finset.sum_mul]
  · intro z hz
    rcases hz with ⟨y, rfl⟩
    have hy : y ∈ ⋃ x ∈ F, W x := hF_cov (Set.mem_univ y)
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hxF, hyW⟩
    rcases hP_cov x y hyW with ⟨p, hpP, hpdist⟩
    exact ⟨p, Finset.mem_biUnion.mpr ⟨x, hxF, hpP⟩, hpdist⟩

/-- Volume-comparison lower bound: near any point `x₀ ∈ M`, the immersion normal form gives a local
Lipschitz left-inverse `g : ℝ^d → ℝ^k` mapping any `ε`-cover of `Set.range ι` to a `(L * ε)`-cover
of a `k`-dimensional ball of fixed radius `r > 0`. -/
private lemma lower_bound {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    [IsManifold (𝓡 k) ∞ M] [CompactSpace M] [Nonempty M]
    {ι : M → EuclideanSpace ℝ (Fin d)}
    (hι : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ ι) :
    (fun ε : ℝ => 1 / ε ^ k) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => (coveringNumber (Set.range ι) ε : ℝ)) := by
  let x₀ : M := Classical.arbitrary M
  rcases hι.isImmersion with ⟨F, _, _, himm_all⟩
  have himm := himm_all x₀
  let φ := himm.domChart
  let ψ := himm.codChart
  let e := himm.equiv
  let u₀ : EuclideanSpace ℝ (Fin k) := φ x₀
  let y₀ : EuclideanSpace ℝ (Fin d) := ι x₀
  have hx₀φ : x₀ ∈ φ.source := himm.mem_domChart_source
  have hy₀ψ : y₀ ∈ ψ.source := himm.mem_codChart_source
  have hu₀ : u₀ ∈ φ.target := φ.map_source hx₀φ
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) := fun y => (e.symm (ψ y)).1
  have hψ_diff : ContDiffAt ℝ ∞ ψ y₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_of_mem_maximalAtlas himm.codChart_mem_maximalAtlas hy₀ψ)
  have hg_diff : ContDiffAt ℝ ∞ g y₀ := by
    let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) F).comp e.symm.toContinuousLinearMap
    have hge : g = proj ∘ ψ := rfl
    rw [hge]
    exact proj.contDiff.contDiffAt.comp y₀ hψ_diff
  rcases (hg_diff.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith with ⟨K, V, hV_nhds, hV_lip⟩
  rcases Metric.mem_nhds_iff.mp hV_nhds with ⟨ρ, hρ_pos, hballV⟩
  have hleft_inv : ∀ u ∈ φ.target, g (ι (φ.symm u)) = u := by
    intro u hu
    have hw := himm.writtenInCharts
    have hu' : u ∈ (φ.extend (𝓡 k)).target := by simpa [OpenPartialHomeomorph.extend_target] using hu
    have hval := hw hu'
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hval
    dsimp [g]
    rw [hval, e.symm_apply_apply]
  have hcont : ContinuousAt (ι ∘ φ.symm) u₀ := by
    have h1 : ContinuousAt ι (φ.symm u₀) := hι.contMDiff.continuous.continuousAt
    have h2 : ContinuousAt φ.symm u₀ := φ.continuousAt_symm hu₀
    exact h1.comp h2
  have hmap_u₀ : (ι ∘ φ.symm) u₀ = y₀ := by
    simp [Function.comp_apply, u₀, y₀, φ.left_inv hx₀φ]
  have hpre : (ι ∘ φ.symm) ⁻¹' Metric.ball y₀ (ρ / 2) ∈ 𝓝 u₀ := by
    apply hcont.preimage_mem_nhds
    rw [hmap_u₀]
    exact Metric.ball_mem_nhds y₀ (half_pos hρ_pos)
  have hpre_inter : ((ι ∘ φ.symm) ⁻¹' Metric.ball y₀ (ρ / 2)) ∩ φ.target ∈ 𝓝 u₀ :=
    Filter.inter_mem hpre (φ.open_target.mem_nhds hu₀)
  rcases Metric.mem_nhds_iff.mp hpre_inter with ⟨r, hr_pos, hr_sub⟩
  rcases exists_global_cover_bound hι with ⟨_, _, hglobal⟩
  let L : ℝ := (K : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  let δ₀ : ℝ := min 1 (ρ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (half_pos hρ_pos)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(L / r) ^ k, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
  rcases hε with ⟨hε_pos, hε_lt⟩
  have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))
  have hερ : ε < ρ / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let S_cov : Set ℕ :=
    {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧
      ∀ z ∈ Set.range ι, ∃ p ∈ P, ‖z - p‖ < ε}
  have hS_ne : S_cov.Nonempty := by
    rcases hglobal ε hε_pos hε1 with ⟨P, -, hP⟩
    exact ⟨P.card, P, rfl, hP⟩
  rcases Nat.sInf_mem hS_ne with ⟨P, hP_card, hP_cov⟩
  have hball_cov : Metric.ball u₀ r ⊆ ⋃ p ∈ P, Metric.ball (g p) (L * ε) := by
    intro u hu
    have hu_in := hr_sub hu
    have hu_tgt : u ∈ φ.target := hu_in.2
    have hy_ball : ι (φ.symm u) ∈ Metric.ball y₀ (ρ / 2) := hu_in.1
    rcases hP_cov (ι (φ.symm u)) ⟨φ.symm u, rfl⟩ with ⟨p, hpP, hdist_yp⟩
    have hy_V : ι (φ.symm u) ∈ V := by
      apply hballV
      rw [Metric.mem_ball] at hy_ball ⊢
      linarith
    have hp_V : p ∈ V := by
      apply hballV
      rw [Metric.mem_ball] at hy_ball ⊢
      have h1 : dist p (ι (φ.symm u)) < ε := by
        rw [dist_comm, dist_eq_norm]
        exact hdist_yp
      calc dist p y₀ ≤ dist p (ι (φ.symm u)) + dist (ι (φ.symm u)) y₀ := dist_triangle _ _ _
        _ < ε + ρ / 2 := add_lt_add h1 hy_ball
        _ < ρ := by linarith
    have hlip := hV_lip.dist_le_mul (ι (φ.symm u)) hy_V p hp_V
    rw [hleft_inv u hu_tgt] at hlip
    refine Set.mem_iUnion₂.mpr ⟨p, hpP, ?_⟩
    rw [Metric.mem_ball]
    have hKL : (K : ℝ) ≤ L := by dsimp [L]; linarith
    calc dist u (g p) ≤ (K : ℝ) * dist (ι (φ.symm u)) p := hlip
      _ ≤ (K : ℝ) * ε := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (le_of_lt hdist_yp) (NNReal.coe_nonneg K)
      _ < L * ε := by
          have : (K : ℝ) < L := by dsimp [L]; linarith
          nlinarith
  have hvol_le : volume (Metric.ball u₀ r) ≤
      ∑ p ∈ P, volume (Metric.ball (g p) (L * ε)) :=
    le_trans (measure_mono hball_cov) (measure_biUnion_finset_le P _)
  have hLε_pos : 0 < L * ε := mul_pos hL_pos hε_pos
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hvol_lhs : volume (Metric.ball u₀ r) =
      ENNReal.ofReal (r ^ k) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    rw [Measure.addHaar_ball_of_pos volume u₀ hr_pos, hfinrank]
  have hvol_rhs : ∀ p : EuclideanSpace ℝ (Fin d),
      volume (Metric.ball (g p) (L * ε)) =
        ENNReal.ofReal ((L * ε) ^ k) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    intro p
    rw [Measure.addHaar_ball_of_pos volume (g p) hLε_pos, hfinrank]
  rw [hvol_lhs] at hvol_le
  simp_rw [hvol_rhs, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hball1_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume 0 zero_lt_one))
      (ne_of_lt (measure_ball_lt_top (μ := volume)))
  have hreal_mul : r ^ k * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal ≤
      (P.card : ℝ) * (L * ε) ^ k *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal := by
    have hfin : (P.card : ℝ≥0∞) * ENNReal.ofReal ((L * ε) ^ k) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        (ne_of_lt (measure_ball_lt_top (μ := volume)))
    have htoReal := ENNReal.toReal_mono hfin hvol_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le k),
      ENNReal.toReal_ofReal (pow_nonneg hLε_pos.le k)] using htoReal
  have hreal_le : r ^ k ≤ (P.card : ℝ) * (L * ε) ^ k :=
    le_of_mul_le_mul_right hreal_mul hball1_pos
  have hcov_ge : 1 / ε ^ k ≤ (L / r) ^ k * (coveringNumber (Set.range ι) ε : ℝ) := by
    have hPeq : (P.card : ℝ) = (coveringNumber (Set.range ι) ε : ℝ) := by
      exact_mod_cast hP_card
    rw [← hPeq, div_pow, mul_pow] at *
    have hεk : 0 < ε ^ k := pow_pos hε_pos k
    have hrk : 0 < r ^ k := pow_pos hr_pos k
    rw [div_le_iff₀ hεk]
    have h1 : r ^ k ≤ (P.card : ℝ) * (L ^ k * ε ^ k) := hreal_le
    calc (1 : ℝ) = r ^ k / r ^ k := by field_simp
      _ ≤ ((P.card : ℝ) * (L ^ k * ε ^ k)) / r ^ k := by gcongr
      _ = L ^ k / r ^ k * (P.card : ℝ) * ε ^ k := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hcov_ge

end OMA.S_mo_332804.Proof

theorem OMA.solution : type_of% @OMA.S_mo_332804.main := by
  intro d k M _ _ _ _ _ ι hι
  refine ⟨?_, OMA.S_mo_332804.Proof.lower_bound hι⟩
  rcases OMA.S_mo_332804.Proof.exists_global_cover_bound hι with ⟨C₂, hC₂_nn, hglobal⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₂, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  rcases hε with ⟨hε_pos, hε1⟩
  rcases hglobal ε hε_pos hε1 with ⟨P, hP_card, hP_cov⟩
  have hle_nat : OMA.S_mo_332804.coveringNumber (Set.range ι) ε ≤ P.card :=
    Nat.sInf_le ⟨P, rfl, hP_cov⟩
  have hle_real : (OMA.S_mo_332804.coveringNumber (Set.range ι) ε : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast hle_nat
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact le_trans hle_real hP_card
