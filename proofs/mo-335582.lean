import OMAStatements.S_mo_335582
import Mathlib

/-!
Proof for mo-335582: the quotient integral formula for a continuous integrable function with
convergent fibre integrals. Idea: the set where f is nonzero lies in a sigma-compact set (an open
set of finite Haar measure meets only countably many cosets of an open sigma-compact subgroup),
so f is a pointwise limit of truncations chi_n f with chi_n continuous of compact support and
0 <= chi_n <= 1. Fatou applied to chi_n |f| shows that the fibre integral of |f| is integrable
on the quotient; dominated convergence on the fibres, on the quotient and on the group then
passes the formula from chi_n f to f.
-/

namespace OMA.P335582

open MeasureTheory Filter Set Topology
open OMA.S_mo_335582
open scoped Pointwise ENNReal

section sigma

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem isCompact_pow {W : Set G} (hW : IsCompact W) (n : ℕ) : IsCompact (W ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Set.singleton_one]
    exact isCompact_singleton
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hW

/-- A locally compact group has an open sigma-compact subgroup. -/
theorem exists_open_sigmaCompact_subgroup :
    ∃ G0 : Subgroup G, IsOpen (G0 : Set G) ∧ IsSigmaCompact (G0 : Set G) := by
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : G)
  set W : Set G := V ∪ V⁻¹ with hWdef
  have hW : IsCompact W := hV.union hV.inv
  have hWinv : W⁻¹ = W := by rw [hWdef, Set.union_inv, inv_inv, Set.union_comm]
  let G0 : Subgroup G :=
    { carrier := ⋃ n : ℕ, W ^ n
      one_mem' := Set.mem_iUnion.2 ⟨0, by simp⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
        exact Set.mem_iUnion.2 ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hm hn⟩
      inv_mem' := by
        intro a ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        refine Set.mem_iUnion.2 ⟨m, ?_⟩
        have h : a⁻¹ ∈ (W ^ m)⁻¹ := Set.inv_mem_inv.2 hm
        rwa [← inv_pow, hWinv] at h }
  refine ⟨G0, ?_, ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds G0 (g := 1)
    refine mem_of_superset hV1 ?_
    intro x hx
    exact Set.mem_iUnion.2 ⟨1, by rw [pow_one]; exact Or.inl hx⟩
  · exact isSigmaCompact_iUnion_of_isCompact _ (fun n => isCompact_pow hW n)

/-- An open set of finite measure (for a measure positive on open sets) lies in a
sigma-compact set. -/
theorem exists_sigmaCompact_superset (μ : Measure G) [μ.IsOpenPosMeasure] {A : Set G}
    (hA : IsOpen A) (hμ : μ A < ∞) : ∃ S, IsSigmaCompact S ∧ A ⊆ S := by
  obtain ⟨G0, hG0, hσ⟩ := exists_open_sigmaCompact_subgroup (G := G)
  have : DiscreteTopology (G ⧸ G0) := QuotientGroup.discreteTopology hG0
  let B : G ⧸ G0 → Set G := fun q => A ∩ ((↑) : G → G ⧸ G0) ⁻¹' {q}
  have hBo : ∀ q, IsOpen (B q) := fun q =>
    hA.inter ((isOpen_discrete _).preimage QuotientGroup.continuous_mk)
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro p q hpq
    refine Set.disjoint_left.2 ?_
    rintro x ⟨_, hx1⟩ ⟨_, hx2⟩
    exact hpq (hx1.symm.trans hx2)
  have hfin : μ (⋃ q, B q) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.iUnion_subset fun q => Set.inter_subset_left)) hμ).ne
  have hcount : Set.Countable {q | 0 < μ (B q)} :=
    Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (fun q => (hBo q).measurableSet) hdisj hfin
  refine ⟨⋃ q ∈ {q | 0 < μ (B q)}, (fun y => Quotient.out q * y) '' (G0 : Set G),
    isSigmaCompact_biUnion hcount (fun q _ => hσ.image (continuous_const.mul continuous_id)), ?_⟩
  intro a ha
  have hpos : 0 < μ (B (a : G ⧸ G0)) := (hBo _).measure_pos μ ⟨a, ha, rfl⟩
  refine Set.mem_biUnion hpos ⟨(Quotient.out (a : G ⧸ G0))⁻¹ * a, ?_, by group⟩
  exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

/-- Cut-off functions which are eventually `1` at every point of the support of a continuous
integrable function. -/
theorem exists_cutoffs [T2Space G] (μ : Measure G) [μ.IsOpenPosMeasure] {f : G → ℂ}
    (hf : Continuous f) (hint : Integrable f μ) :
    ∃ χ : ℕ → G → ℝ, (∀ n, Continuous (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧
      ∀ x, f x ≠ 0 → ∀ᶠ n in atTop, χ n x = 1 := by
  have h1 : ∀ n : ℕ, ∃ S, IsSigmaCompact S ∧ {x | 1 / ((n : ℝ) + 1) < ‖f x‖} ⊆ S := fun n =>
    exists_sigmaCompact_superset μ (isOpen_lt continuous_const hf.norm)
      (hint.measure_norm_gt_lt_top (by positivity))
  choose S hS hAS using h1
  have hσ : IsSigmaCompact (⋃ n, S n) := isSigmaCompact_iUnion _ hS
  obtain ⟨K, hK, hKS⟩ := hσ
  have hK' : ∀ n, IsCompact (⋃ k ∈ Finset.range (n + 1), K k) := fun n =>
    Finset.isCompact_biUnion _ (fun k _ => hK k)
  have h2 : ∀ n, ∃ g : C(G, ℝ), EqOn g 1 (⋃ k ∈ Finset.range (n + 1), K k) ∧ EqOn g 0 ∅ ∧
      HasCompactSupport g ∧ ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun n =>
    exists_continuous_one_zero_of_isCompact (hK' n) isClosed_empty (Set.disjoint_empty _)
  choose g hg1 _ hgc hg01 using h2
  refine ⟨fun n => g n, fun n => (g n).continuous, hgc, fun n x => (hg01 n x).1,
    fun n x => (hg01 n x).2, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
  have hxK : x ∈ ⋃ n, K n := by
    rw [hKS]
    exact Set.mem_iUnion.2 ⟨n, hAS n hn⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hxK
  filter_upwards [eventually_ge_atTop m] with k hk
  exact hg1 k (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) hm)

end sigma

section main

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

/-- Fibre integrals of continuous compactly supported functions converge. -/
theorem fib_cc (hH : IsClosed (H : Set G)) (ν : Measure H) [ν.IsHaarMeasure] {ψ : G → ℂ}
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) (g : G) :
    Integrable (fun h : H => ψ (g * (h : G))) ν := by
  have he : IsClosedEmbedding (fun h : H => g * (h : G)) :=
    (Homeomorph.mulLeft g).isClosedEmbedding.comp hH.isClosedEmbedding_subtypeVal
  exact (hc.comp he.continuous).integrable_of_hasCompactSupport (hs.comp_isClosedEmbedding he)

/-- The fibre integral of a continuous compactly supported function is integrable on the
quotient: this is forced by the hypothesis, since a Bochner integral which is not zero is the
integral of an integrable function. -/
theorem phi_integrable (hH : IsClosed (H : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (lam : @Measure (G ⧸ H) (borel (G ⧸ H)))
    (hlam : ∀ phi : G → ℂ, Continuous phi → HasCompactSupport phi →
      ∫ g, phi g ∂μ = ∫ x, fiberIntegral ν phi x ∂lam)
    {ψ : G → ℂ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fiberIntegral ν ψ) lam := by
  have key : ∀ φ : G → ℂ, Continuous φ → HasCompactSupport φ → ∫ g, φ g ∂μ ≠ 0 →
      Integrable (fiberIntegral ν φ) lam := by
    intro φ h1 h2 h3
    by_contra hni
    exact h3 ((hlam φ h1 h2).trans (integral_undef hni))
  by_cases h0 : ∫ g, ψ g ∂μ = 0
  swap
  · exact key ψ hc hs h0
  set p : G → ℂ := fun g => ((‖ψ g‖ : ℝ) : ℂ) with hp
  have hpc : Continuous p := Complex.continuous_ofReal.comp hc.norm
  have hps : HasCompactSupport p := hs.norm.comp_left Complex.ofReal_zero
  by_cases hp0 : ∫ g, p g ∂μ = 0
  · have hz : ψ = 0 := by
      have h1 : ∫ g, ‖ψ g‖ ∂μ = 0 := by
        have hp0' : ∫ g, ((‖ψ g‖ : ℝ) : ℂ) ∂μ = 0 := hp0
        rw [integral_complex_ofReal] at hp0'
        exact_mod_cast hp0'
      have h2 : (fun g => ‖ψ g‖) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun g => norm_nonneg _)
          (hc.integrable_of_hasCompactSupport hs).norm).1 h1
      have h3 : (fun g => ‖ψ g‖) = 0 :=
        (Continuous.ae_eq_iff_eq μ hc.norm continuous_const).1 h2
      funext g
      exact norm_eq_zero.1 (congrFun h3 g)
    have h4 : fiberIntegral ν ψ = fun _ => 0 := by
      funext x
      simp [fiberIntegral, hz]
    rw [h4]
    exact integrable_zero _ _ _
  · have hi1 := key p hpc hps hp0
    have hi2 : Integrable (fiberIntegral ν (fun g => ψ g + p g)) lam := by
      refine key _ (hc.add hpc) (hs.add hps) ?_
      rw [integral_add (hc.integrable_of_hasCompactSupport hs)
        (hpc.integrable_of_hasCompactSupport hps), h0, zero_add]
      exact hp0
    have h4 : fiberIntegral ν ψ =
        fun x => fiberIntegral ν (fun g => ψ g + p g) x - fiberIntegral ν p x := by
      funext x
      simp only [fiberIntegral]
      rw [integral_add (fib_cc hH ν hc hs _) (fib_cc hH ν hpc hps _)]
      ring
    rw [h4]
    exact hi2.sub hi1

/-- Dominated convergence on each fibre. -/
theorem fiber_tendsto (hH : IsClosed (H : Set G)) (ν : Measure H) [ν.IsHaarMeasure] {F : G → ℂ}
    (hF : ∀ g, Integrable (fun h : H => F (g * (h : G))) ν) {ψ : ℕ → G → ℂ}
    (hc : ∀ n, Continuous (ψ n)) (hs : ∀ n, HasCompactSupport (ψ n))
    (hb : ∀ n g, ‖ψ n g‖ ≤ ‖F g‖) (hl : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (F g)))
    (x : G ⧸ H) :
    Tendsto (fun n => fiberIntegral ν (ψ n) x) atTop (𝓝 (fiberIntegral ν F x)) := by
  unfold fiberIntegral
  exact tendsto_integral_of_dominated_convergence (fun h : H => ‖F (Quotient.out x * (h : G))‖)
    (fun n => (fib_cc hH ν (hc n) (hs n) _).aestronglyMeasurable) (hF _).norm
    (fun n => Eventually.of_forall fun h => hb n _) (Eventually.of_forall fun h => hl _)

/-- The fibre integral of the (complexified) norm. -/
theorem fiber_norm_eq (ν : Measure H) (f : G → ℂ) (x : G ⧸ H) :
    fiberIntegral ν (fun g => ((‖f g‖ : ℝ) : ℂ)) x =
      ((∫ h : H, ‖f (Quotient.out x * (h : G))‖ ∂ν : ℝ) : ℂ) := by
  unfold fiberIntegral
  exact integral_ofReal

theorem fiber_norm_le (ν : Measure H) {f ψ : G → ℂ}
    (hfib : ∀ g : G, Integrable (fun h : H => f (g * (h : G))) ν)
    (hb : ∀ g, ‖ψ g‖ ≤ ‖f g‖) (x : G ⧸ H) :
    ‖fiberIntegral ν ψ x‖ ≤ ‖fiberIntegral ν (fun g => ((‖f g‖ : ℝ) : ℂ)) x‖ := by
  rw [fiber_norm_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun h => norm_nonneg _)]
  exact norm_integral_le_of_norm_le (hfib _).norm (Eventually.of_forall fun h => hb _)

theorem core (hH : IsClosed (H : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (lam : @Measure (G ⧸ H) (borel (G ⧸ H)))
    (hlam : ∀ phi : G → ℂ, Continuous phi → HasCompactSupport phi →
      ∫ g, phi g ∂μ = ∫ x, fiberIntegral ν phi x ∂lam)
    (f : G → ℂ) (hf : Continuous f) (hint : Integrable f μ)
    (hfib : ∀ g : G, Integrable (fun h : H => f (g * (h : G))) ν) :
    Integrable (fiberIntegral ν f) lam ∧ ∫ g, f g ∂μ = ∫ x, fiberIntegral ν f x ∂lam := by
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  obtain ⟨χ, hχc, hχs, hχ0, hχ1, hχe⟩ := exists_cutoffs μ hf hint
  -- the truncations of a continuous function vanishing where `f` does
  have cut : ∀ F0 : G → ℂ, Continuous F0 → (∀ g, f g = 0 → F0 g = 0) →
      (∀ n, Continuous (fun g => (χ n g : ℂ) * F0 g)) ∧
      (∀ n, HasCompactSupport (fun g => (χ n g : ℂ) * F0 g)) ∧
      (∀ n g, ‖(χ n g : ℂ) * F0 g‖ ≤ ‖F0 g‖) ∧
      (∀ g, Tendsto (fun n => (χ n g : ℂ) * F0 g) atTop (𝓝 (F0 g))) := by
    intro F0 hF0 hz
    refine ⟨fun n => (Complex.continuous_ofReal.comp (hχc n)).mul hF0, fun n => ?_,
      fun n g => ?_, fun g => ?_⟩
    · exact ((hχs n).comp_left Complex.ofReal_zero).mul_right
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 n g)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 n g)
    · by_cases hg : f g = 0
      · simp [hz g hg]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχe g hg] with n hn
        simp [hn]
  set F' : G → ℂ := fun g => ((‖f g‖ : ℝ) : ℂ) with hF'
  have hF'c : Continuous F' := Complex.continuous_ofReal.comp hf.norm
  have hF'n : ∀ g, ‖F' g‖ = ‖f g‖ := fun g => by simp [hF']
  have hF'fib : ∀ g : G, Integrable (fun h : H => F' (g * (h : G))) ν := fun g =>
    (hfib g).norm.ofReal
  obtain ⟨hθc, hθs, hθb, hθl⟩ := cut F' hF'c (fun g hg => by simp [hF', hg])
  obtain ⟨hψc, hψs, hψb, hψl⟩ := cut f hf (fun g hg => hg)
  set θ : ℕ → G → ℂ := fun n g => (χ n g : ℂ) * F' g with hθ
  set ψ : ℕ → G → ℂ := fun n g => (χ n g : ℂ) * f g with hψ
  have hθint : ∀ n, Integrable (fiberIntegral ν (θ n)) lam := fun n =>
    phi_integrable hH μ ν lam hlam (hθc n) (hθs n)
  have hψint : ∀ n, Integrable (fiberIntegral ν (ψ n)) lam := fun n =>
    phi_integrable hH μ ν lam hlam (hψc n) (hψs n)
  have tend1 : ∀ x, Tendsto (fun n => fiberIntegral ν (θ n) x) atTop
      (𝓝 (fiberIntegral ν F' x)) := fiber_tendsto hH ν hF'fib hθc hθs hθb hθl
  have tend2 : ∀ x, Tendsto (fun n => fiberIntegral ν (ψ n) x) atTop
      (𝓝 (fiberIntegral ν f x)) := fiber_tendsto hH ν hfib hψc hψs hψb hψl
  -- Step 1: the fibre integral of the norm is integrable on the quotient (Fatou)
  have hDmeas : AEStronglyMeasurable[borel (G ⧸ H)] (fiberIntegral ν F') lam :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hθint n).aestronglyMeasurable)
      (Eventually.of_forall tend1)
  have hθre : ∀ n x, ‖fiberIntegral ν (θ n) x‖ = (fiberIntegral ν (θ n) x).re := by
    intro n x
    have h1 : fiberIntegral ν (θ n) x =
        ((∫ h : H, χ n (Quotient.out x * (h : G)) * ‖f (Quotient.out x * (h : G))‖ ∂ν : ℝ) : ℂ) := by
      unfold fiberIntegral
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp [hθ, hF']
    rw [h1, Complex.norm_real, Complex.ofReal_re]
    exact Real.norm_of_nonneg (integral_nonneg fun h => mul_nonneg (hχ0 _ _) (norm_nonneg _))
  have hbound : ∀ n, ∫ x, ‖fiberIntegral ν (θ n) x‖ ∂lam ≤ ∫ g, ‖f g‖ ∂μ := by
    intro n
    calc ∫ x, ‖fiberIntegral ν (θ n) x‖ ∂lam
        = ∫ x, (fiberIntegral ν (θ n) x).re ∂lam :=
          integral_congr_ae (Eventually.of_forall fun x => hθre n x)
      _ = (∫ x, fiberIntegral ν (θ n) x ∂lam).re := integral_re (hθint n)
      _ = (∫ g, θ n g ∂μ).re := by rw [hlam (θ n) (hθc n) (hθs n)]
      _ ≤ ‖∫ g, θ n g ∂μ‖ := Complex.re_le_norm _
      _ ≤ ∫ g, ‖f g‖ ∂μ := norm_integral_le_of_norm_le hint.norm
          (Eventually.of_forall fun g => (hθb n g).trans (hF'n g).le)
  have hDfin : ∫⁻ x, ‖fiberIntegral ν F' x‖ₑ ∂lam ≤ ENNReal.ofReal (∫ g, ‖f g‖ ∂μ) := by
    calc ∫⁻ x, ‖fiberIntegral ν F' x‖ₑ ∂lam
        = ∫⁻ x, liminf (fun n => ‖fiberIntegral ν (θ n) x‖ₑ) atTop ∂lam :=
          lintegral_congr fun x =>
            (((continuous_enorm.tendsto _).comp (tend1 x)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖fiberIntegral ν (θ n) x‖ₑ ∂lam) atTop :=
          lintegral_liminf_le' fun n => (hθint n).aestronglyMeasurable.enorm
      _ ≤ ENNReal.ofReal (∫ g, ‖f g‖ ∂μ) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hθint n)]
          exact ENNReal.ofReal_le_ofReal (hbound n)
  have hDint : Integrable (fiberIntegral ν F') lam :=
    ⟨hDmeas, lt_of_le_of_lt hDfin ENNReal.ofReal_lt_top⟩
  -- Step 2: dominated convergence on the quotient and on the group
  have hΦmeas : AEStronglyMeasurable[borel (G ⧸ H)] (fiberIntegral ν f) lam :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hψint n).aestronglyMeasurable)
      (Eventually.of_forall tend2)
  have hΦint : Integrable (fiberIntegral ν f) lam :=
    hDint.norm.mono' hΦmeas (Eventually.of_forall fun x => fiber_norm_le ν hfib (fun g => le_rfl) x)
  have lim1 : Tendsto (fun n => ∫ x, fiberIntegral ν (ψ n) x ∂lam) atTop
      (𝓝 (∫ x, fiberIntegral ν f x ∂lam)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖fiberIntegral ν F' x‖)
      (fun n => (hψint n).aestronglyMeasurable) hDint.norm
      (fun n => Eventually.of_forall fun x => fiber_norm_le ν hfib (hψb n) x)
      (Eventually.of_forall tend2)
  have lim2 : Tendsto (fun n => ∫ g, ψ n g ∂μ) atTop (𝓝 (∫ g, f g ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun g => ‖f g‖)
      (fun n => ((hψc n).integrable_of_hasCompactSupport (hψs n)).aestronglyMeasurable) hint.norm
      (fun n => Eventually.of_forall fun g => hψb n g) (Eventually.of_forall hψl)
  have heq : ∀ n, ∫ g, ψ n g ∂μ = ∫ x, fiberIntegral ν (ψ n) x ∂lam := fun n =>
    hlam (ψ n) (hψc n) (hψs n)
  exact ⟨hΦint, tendsto_nhds_unique lim2 (lim1.congr fun n => (heq n).symm)⟩

end main

end OMA.P335582

theorem OMA.solution : type_of% @OMA.S_mo_335582.main := by
  intro G _ _ _ _ _ _ _ H hH mu _ nu _ lam hlam f hf hint hfib
  exact OMA.P335582.core hH mu nu lam hlam f hf hint hfib
