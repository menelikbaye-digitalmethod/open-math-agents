import FormalConjectures.Wikipedia.InscribedSquare
import Mathlib

/-!
Three-part smooth annular reduction of the Inscribed Square Problem (Toeplitz conjecture):

1. H1 (Jordan Curve Interior): every continuous Jordan curve bounds a nonempty, bounded,
   connected open domain whose frontier is the curve trace.
2. H2 (Smooth Interior Exhaustion): every Jordan domain can be approximated arbitrarily
   closely from the inside by C-infinity smooth Jordan curves enclosing any compact ball
   inside the domain.
3. H3 (Smooth Annular Quantitative Square Peg Conjecture): for every outer radius R > 1,
   there is a positive lower bound c on the side length of an inscribed square for every
   C-infinity smooth Jordan curve bounding a connected open domain trapped between the
   unit ball and the ball of radius R (generalizing Matschke's annulus theorem from
   R <= 1 + sqrt(2) to arbitrary R > 1).

Theorem main proves H1 -> H2 -> H3 -> InscribedSquare.inscribed_square_problem via affine
rescaling of smooth embeddings and compactness of the 4-torus (Circle)^4.
-/

namespace OMA.R_InscribedSquare_inscribed_square_problem_R2

open Filter Manifold Set Topology
open scoped ContDiff EuclideanGeometry

/-- Every Jordan curve bounds a nonempty, bounded, connected open domain whose
topological frontier equals the trace of the curve. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ →
    ∃ U : Set ℝ², IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ IsConnected U ∧
      frontier U = Set.range γ

/-- Every Jordan domain can be exhausted from the inside by smooth Jordan curves
staying arbitrarily close to the boundary while enclosing any compact ball inside
the domain. -/
def H2 : Prop :=
  ∀ (γ : Circle → ℝ²) (U : Set ℝ²), IsEmbedding γ →
    IsOpen U → Bornology.IsBounded U → IsConnected U →
    frontier U = Set.range γ →
    ∀ (p₀ : ℝ²) (r : ℝ), 0 < r → Metric.closedBall p₀ r ⊆ U →
      ∀ δ : ℝ, 0 < δ →
        ∃ (α : Circle → ℝ²) (V : Set ℝ²),
          IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α ∧
          IsOpen V ∧ Bornology.IsBounded V ∧ IsConnected V ∧
          frontier V = Set.range α ∧
          Metric.ball p₀ r ⊆ V ∧ V ⊆ U ∧
          ∀ s : Circle, ∃ t : Circle, dist (α s) (γ t) ≤ δ

/-- For every outer radius R > 1, there is a positive lower bound c on the side length
of an inscribed square for every smooth Jordan curve bounding a connected open domain
trapped between the unit ball and the ball of radius R. -/
def H3 : Prop :=
  ∀ R : ℝ, 1 < R →
    ∃ c : ℝ, 0 < c ∧
      ∀ (α : Circle → ℝ²) (V : Set ℝ²),
        IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α →
        IsOpen V → Bornology.IsBounded V → IsConnected V →
        frontier V = Set.range α →
        Metric.ball (0 : ℝ²) 1 ⊆ V → V ⊆ Metric.ball (0 : ℝ²) R →
        ∃ (a b : ℝ²),
          c ≤ ‖b‖ ∧
          a ∈ Set.range α ∧
          a + b ∈ Set.range α ∧
          a + b + !₂[-b 1, b 0] ∈ Set.range α ∧
          a + !₂[-b 1, b 0] ∈ Set.range α

/-- Affine rescaling x ↦ r⁻¹ • (x - p₀) preserves C-infinity smooth embeddings into ℝ². -/
lemma smoothEmbedding_affine_rescale (α : Circle → ℝ²)
    (hα : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α) (p₀ : ℝ²) {r : ℝ} (hr : 0 < r) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun s : Circle => r⁻¹ • (α s - p₀)) := by
  let φ : ℝ² ≃ₜ ℝ² :=
    { toFun := fun x => r⁻¹ • (x - p₀)
      invFun := fun y => p₀ + r • y
      left_inv := fun x => by
        simp [smul_smul, mul_inv_cancel₀ hr.ne', add_sub_cancel]
      right_inv := fun y => by
        simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hinv_diff : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : ℝ² => p₀ + r • y) := by fun_prop
  have hto_diff : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : ℝ² => r⁻¹ • (x - p₀)) := by fun_prop
  have hinv_mdiff : ContMDiff (𝓡 2) (𝓡 2) ∞ (φ.symm : ℝ² → ℝ²) := by
    rw [contMDiff_iff_contDiff]; exact hinv_diff
  have hto_mdiff : ContMDiff (𝓡 2) (𝓡 2) ∞ (φ : ℝ² → ℝ²) := by
    rw [contMDiff_iff_contDiff]; exact hto_diff
  constructor
  · rcases hα.isImmersion with ⟨F, hF_add, hF_mod, hImm⟩
    refine ⟨F, hF_add, hF_mod, fun x => ?_⟩
    have hx := hImm x
    let c' : OpenPartialHomeomorph ℝ² ℝ² := φ.symm.toOpenPartialHomeomorph.trans hx.codChart
    have hc'_mem : c' ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ℝ² := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · have hcod := contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas
        exact hcod.comp hinv_mdiff.contMDiffOn (fun y hy => by
          simpa [c', OpenPartialHomeomorph.trans_source,
            Homeomorph.toOpenPartialHomeomorph_source] using hy)
      · have hcod' := contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas
        have hsub : c'.target ⊆ hx.codChart.target := by
          intro y hy
          simpa [c', OpenPartialHomeomorph.trans_target,
            Homeomorph.toOpenPartialHomeomorph_target] using hy
        exact hto_mdiff.comp_contMDiffOn (hcod'.mono hsub)
    refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart c'
      hx.mem_domChart_source ?_ hx.domChart_mem_maximalAtlas hc'_mem ?_ ?_
    · simpa [c', φ, smul_smul, mul_inv_cancel₀ hr.ne', add_sub_cancel] using hx.mem_codChart_source
    · intro y hy
      have hαy : α y ∈ hx.codChart.source := hx.source_subset_preimage_source hy
      simpa [c', φ, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, smul_smul, mul_inv_cancel₀ hr.ne',
        add_sub_cancel] using hαy
    · intro u hu
      have h := hx.writtenInCharts hu
      simpa [c', φ, Function.comp, OpenPartialHomeomorph.extend, smul_smul,
        mul_inv_cancel₀ hr.ne', add_sub_cancel] using h
  · exact φ.isEmbedding.comp hα.isEmbedding

/-- Algebraic square identities for corner a, side b, and quarter-turn d = (-b 1, b 0). -/
lemma square_identities (a b : ℝ²) :
    let d : ℝ² := !₂[-b 1, b 0]
    a + (a + b + d) = (a + b) + (a + d) ∧
      dist a (a + b + d) = dist (a + b) (a + d) ∧
      dist a (a + b) = dist (a + b) (a + b + d) ∧
      dist a (a + b) = ‖b‖ := by
  dsimp only
  refine ⟨by abel, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, PiLp.add_apply]
    ring
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, sq_abs, PiLp.add_apply]
    ring
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]

/-- Compactness passage from arbitrarily close squares of uniformly positive side length
to an exact inscribed square on γ. -/
lemma inscribe_of_approx (γ : Circle → ℝ²) (hc : Continuous γ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (z : Fin 4 → ℝ²) (t : Fin 4 → Circle),
      z 0 + z 2 = z 1 + z 3 ∧ dist (z 0) (z 2) = dist (z 1) (z 3) ∧
      dist (z 0) (z 1) = dist (z 1) (z 2) ∧ ρ ≤ dist (z 0) (z 1) ∧
      ∀ k, dist (z k) (γ (t k)) ≤ ε) :
    ∃ t₁ t₂ t₃ t₄, InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) 1 := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose z t hmid hdiag hside hbound hnear using fun n => ha (ε n) (he n)
  obtain ⟨s, φ, hφ, hs⟩ := CompactSpace.tendsto_subseq t
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz (k : Fin 4) : Tendsto (fun n => z (φ n) k) atTop (𝓝 (γ (s k))) := by
    have ht := hc.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hs) k)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hnear0 : Tendsto (fun n => dist (z (φ n) k) (γ (t (φ n) k))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => hnear (φ n) k) (he0.comp hφ.tendsto_atTop)
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (z (φ n) k) (γ (t (φ n) k)) (γ (s k)))
      (by simpa using hnear0.add (tendsto_iff_dist_tendsto_zero.mp ht))
  have mid := tendsto_nhds_unique_of_eventuallyEq ((hz 0).add (hz 2))
    ((hz 1).add (hz 3)) (Eventually.of_forall (fun n => hmid (φ n)))
  have diag := tendsto_nhds_unique_of_eventuallyEq ((hz 0).dist (hz 2))
    ((hz 1).dist (hz 3)) (Eventually.of_forall (fun n => hdiag (φ n)))
  have side := tendsto_nhds_unique_of_eventuallyEq ((hz 0).dist (hz 1))
    ((hz 1).dist (hz 2)) (Eventually.of_forall (fun n => hside (φ n)))
  have pos : 0 < dist (γ (s 0)) (γ (s 1)) :=
    hρ.trans_le (ge_of_tendsto' ((hz 0).dist (hz 1)) (fun n => hbound (φ n)))
  have pos' := side ▸ pos
  exact ⟨s 0, s 1, s 2, s 3, mid, diag, dist_pos.mp pos, dist_pos.mp pos',
    by rw [side, div_self pos'.ne']⟩

theorem main : H1 → H2 → H3 → type_of% @InscribedSquare.inscribed_square_problem := by
  intro h1 h2 h3 γ hγ
  obtain ⟨U, hU_open, ⟨p₀, hp₀⟩, hU_bdd, hU_conn, hU_front⟩ := h1 γ hγ
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hclosed : Metric.closedBall p₀ r ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    have hx' : dist x p₀ ≤ r₀ / 2 := Metric.mem_closedBall.mp hx
    linarith
  obtain ⟨R₀, hU_sub₀⟩ := hU_bdd.subset_ball p₀
  let R : ℝ := max R₀ (2 * r)
  have hrR : r < R := lt_of_lt_of_le (by linarith) (le_max_right R₀ (2 * r))
  have hU_sub : U ⊆ Metric.ball p₀ R :=
    hU_sub₀.trans (Metric.ball_subset_ball (le_max_left R₀ (2 * r)))
  have hR_gt : 1 < R / r := (one_lt_div hr).mpr hrR
  obtain ⟨c, hc, hsq⟩ := h3 (R / r) hR_gt
  apply inscribe_of_approx γ hγ.continuous (c * r) (mul_pos hc hr)
  intro ε hε
  obtain ⟨α, V, hα_sm, hV_open, hV_bdd, hV_conn, hV_front, hV_in, hV_sub, hα_near⟩ :=
    h2 γ U hγ hU_open hU_bdd hU_conn hU_front p₀ r hr hclosed ε hε
  let φ : ℝ² ≃ₜ ℝ² :=
    { toFun := fun x => r⁻¹ • (x - p₀)
      invFun := fun y => p₀ + r • y
      left_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hr.ne', add_sub_cancel]
      right_inv := fun y => by simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let α' : Circle → ℝ² := fun s => φ (α s)
  let V' : Set ℝ² := φ '' V
  have hα'_sm : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α' :=
    smoothEmbedding_affine_rescale α hα_sm p₀ hr
  have hV'_open : IsOpen V' := φ.isOpen_image.mpr hV_open
  have hV'_conn : IsConnected V' := hV_conn.image φ φ.continuous.continuousOn
  have hV'_out : V' ⊆ Metric.ball (0 : ℝ²) (R / r) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxR : dist x p₀ < R := Metric.mem_ball.mp (hU_sub (hV_sub hx))
    rw [Metric.mem_ball, dist_zero_right]
    show ‖r⁻¹ • (x - p₀)‖ < R / r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, ← dist_eq_norm]
    exact (div_lt_div_iff_of_pos_right hr).mpr hxR
  have hV'_bdd : Bornology.IsBounded V' := Metric.isBounded_ball.subset hV'_out
  have hV'_front : frontier V' = Set.range α' := by
    rw [← φ.image_frontier, hV_front, ← Set.range_comp]
    rfl
  have hV'_in : Metric.ball (0 : ℝ²) 1 ⊆ V' := by
    intro y hy
    refine ⟨φ.symm y, hV_in ?_, φ.apply_symm_apply y⟩
    rw [Metric.mem_ball] at hy ⊢
    rw [dist_zero_right] at hy
    show dist (p₀ + r • y) p₀ < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  obtain ⟨a', b', hb'_len, ha'0, ha'1, ha'2, ha'3⟩ :=
    hsq α' V' hα'_sm hV'_open hV'_bdd hV'_conn hV'_front hV'_in hV'_out
  let a : ℝ² := p₀ + r • a'
  let b : ℝ² := r • b'
  let d : ℝ² := !₂[-b 1, b 0]
  have hb_len : c * r ≤ ‖b‖ := by
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hmem_back : ∀ y : ℝ², y ∈ Set.range α' → p₀ + r • y ∈ Set.range α := by
    rintro y ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have := congrArg φ.symm hs
    simpa [α', φ, smul_smul, mul_inv_cancel₀ hr.ne', add_sub_cancel] using this
  have hrot_smul : d = r • !₂[-b' 1, b' 0] := by
    ext k; fin_cases k <;> simp [d, b, PiLp.smul_apply]
  let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
  have hz_range : ∀ k : Fin 4, z k ∈ Set.range α := by
    intro k
    fin_cases k
    · exact hmem_back a' ha'0
    · have := hmem_back (a' + b') ha'1
      simpa [z, a, b, smul_add, add_assoc] using this
    · have := hmem_back (a' + b' + !₂[-b' 1, b' 0]) ha'2
      simpa [z, a, b, hrot_smul, smul_add, add_assoc] using this
    · have := hmem_back (a' + !₂[-b' 1, b' 0]) ha'3
      simpa [z, a, hrot_smul, smul_add, add_assoc] using this
  have hz_near : ∀ k : Fin 4, ∃ t : Circle, dist (z k) (γ t) ≤ ε := by
    intro k
    rcases hz_range k with ⟨s, hs⟩
    obtain ⟨t, ht⟩ := hα_near s
    exact ⟨t, hs ▸ ht⟩
  choose t ht using hz_near
  obtain ⟨hmid, hdiag, hside, hnorm⟩ := square_identities a b
  refine ⟨z, t, ?_, ?_, ?_, ?_, ht⟩
  · exact hmid
  · exact hdiag
  · exact hside
  · show c * r ≤ dist a (a + b)
    rw [hnorm]
    exact hb_len

end OMA.R_InscribedSquare_inscribed_square_problem_R2
