import OMAStatements.S_mo_343012
import Mathlib

/-!
Solution for the statement of MathOverflow 343012 filed in pull request 118802 (the statement is
already the negated claim).

Counterexample: K is the one-point compactification of ℕ (countably infinite, compact, metrizable).
Write q = 1/2 and p(n, r) for the isolated point `Nat.pair n r` of K. Let
  X = { μ | for every n there is r < 2^n with μ{p(n, r)} ≥ q^(n+1) },
a closed set. For j : ℕ the measure ν_j = ∑ n, q^(n+1) δ_{p(n, j mod 2^n)} lies in X, and
A_N = 2^(-N) ∑_{j < 2^N} ν_j lies in the convex hull of X. Since Delta K is compact, the sequence
A_N has a cluster point x₀, which lies in the closed convex hull of X, and
x₀{p(m, r)} ≤ q^(m+1) q^m for all m, r because A_N{p(m, r)} ≤ q^(m+1) q^m for N ≥ m.

Let Y ⊆ X be closed and countable, with an injection ι : Y → ℕ. Each y in Y has a point
a_y = p(ι y + 3, r_y) with y{a_y} ≥ q^(ι y + 4) > q^(ι y + 5). The open sets
V_y = { μ | μ{a_y} > q^(ι y + 5) } cover the compact set Y, so finitely many (y in F) suffice.
The function Φ(μ) = ∑_{y in F} 2^(ι y + 5) μ{a_y} is continuous and affine, and Φ ≥ 1 on Y, hence on
the closed convex hull of Y. Here the closed convex hull is the closure of the convex hull of the
image under the moment map into the product space of real functions on bounded continuous functions;
Φ is read there through the indicator functions of the isolated points a_y. But Φ(x₀) ≤ ∑_{y in F} q^(ι y + 2) ≤ ∑_k q^(k+2) = 1/2 < 1.
-/

namespace OMA.P343012

open MeasureTheory Filter Topology Set
open OMA.S_mo_343012

noncomputable section

/-- The number one half in `ENNReal`. -/
abbrev q : ENNReal := 2⁻¹

theorem two_mul_q_pow (n : ℕ) : (2 : ENNReal) ^ n * q ^ n = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

theorem q_pow_lt (n : ℕ) : q ^ (n + 1) < q ^ n := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_lt_inv]
  exact_mod_cast (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n) : 2 ^ n < 2 ^ (n + 1))

theorem tsum_q : ∑' n : ℕ, q ^ (n + 1) = 1 := by
  simp only [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem sum_mod (h : ℕ → ENNReal) (Q c : ℕ) :
    ∑ j ∈ Finset.range (Q * c), h (j % Q) = c * ∑ i ∈ Finset.range Q, h i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range Q, h ((Q * c + x) % Q) = ∑ x ∈ Finset.range Q, h x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    rw [this]
    push_cast
    ring

section core

variable {K : Type} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Evaluation at an isolated point is weak* continuous. -/
theorem cont_eval (a : K) (ha : IsOpen ({a} : Set K)) :
    Continuous fun μ : ProbabilityMeasure K => (μ : Measure K) {a} := by
  have hcl : IsClopen ({a} : Set K) := ⟨isClosed_singleton, ha⟩
  let f : BoundedContinuousFunction K NNReal :=
    BoundedContinuousFunction.mkOfCompact
      ⟨Set.indicator {a} (fun _ => (1 : NNReal)), hcl.continuous_indicator continuous_const⟩
  have hf : ∀ μ : ProbabilityMeasure K,
      ∫⁻ x, (f x : ENNReal) ∂(μ : Measure K) = (μ : Measure K) {a} := by
    intro μ
    rw [← lintegral_indicator_one (measurableSet_singleton a)]
    apply lintegral_congr
    intro x
    by_cases hx : x = a <;> simp [f, hx]
  rw [continuous_iff_continuousAt]
  intro μ
  have h := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (tendsto_id (x := 𝓝 μ))) f
  simp only [id, hf] at h
  exact h

variable (e : ℕ → K)

/-- The measure `ν_j = ∑ n, q^(n+1) δ_{p(n, j mod 2^n)}`. -/
def nu (j : ℕ) : Measure K :=
  Measure.sum fun n => q ^ (n + 1) • Measure.dirac (e (Nat.pair n (j % 2 ^ n)))

instance nu_prob (j : ℕ) : IsProbabilityMeasure (nu e j) := ⟨by
  rw [nu, Measure.sum_apply _ MeasurableSet.univ]
  simp [tsum_q]⟩

theorem nu_ge (j n : ℕ) : q ^ (n + 1) ≤ nu e j {e (Nat.pair n (j % 2 ^ n))} := by
  rw [nu, Measure.sum_apply _ (measurableSet_singleton _)]
  refine le_trans ?_ (ENNReal.le_tsum n)
  simp

theorem nu_le (he : Function.Injective e) (j m r : ℕ) :
    nu e j {e (Nat.pair m r)} ≤ q ^ (m + 1) * (if j % 2 ^ m = r then 1 else 0) := by
  rw [nu, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single m]
  · simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : j % 2 ^ m = r
    · simp [h]
    · simp [h, he.eq_iff]
  · intro n hn
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), he.eq_iff, hn]

/-- The average `A_N` of `ν_j` over `j < 2^N`, as a measure. -/
def mixM (N : ℕ) : Measure K := ∑ j : Fin (2 ^ N), q ^ N • nu e j

theorem sum_const_q (N : ℕ) : ∑ _j : Fin (2 ^ N), q ^ N = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  exact two_mul_q_pow N

instance mixM_prob (N : ℕ) : IsProbabilityMeasure (mixM e N) := ⟨by
  rw [mixM, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact sum_const_q N⟩

/-- `ν_j` as a probability measure. -/
def nuP (j : ℕ) : ProbabilityMeasure K := ⟨nu e j, inferInstance⟩

/-- `A_N` as a probability measure. -/
def A (N : ℕ) : ProbabilityMeasure K := ⟨mixM e N, inferInstance⟩

/-- The closed set `X` of the counterexample. -/
def Xset : Set (ProbabilityMeasure K) :=
  ⋂ n : ℕ, ⋃ r ∈ Finset.range (2 ^ n),
    {μ : ProbabilityMeasure K | q ^ (n + 1) ≤ (μ : Measure K) {e (Nat.pair n r)}}

theorem X_closed (ho : ∀ n, IsOpen ({e n} : Set K)) : IsClosed (Xset e) :=
  isClosed_iInter fun _ => isClosed_biUnion_finset fun _ _ =>
    isClosed_le continuous_const (cont_eval _ (ho _))

theorem nuP_mem (j : ℕ) : nuP e j ∈ Xset e := by
  refine mem_iInter.mpr fun n => ?_
  refine mem_iUnion₂.mpr ⟨j % 2 ^ n, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  exact nu_ge e j n

/-- The indicator of an isolated point as a bounded continuous real function. -/
def indF (a : K) (ha : IsOpen ({a} : Set K)) : BoundedContinuousFunction K ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨Set.indicator {a} (1 : K → ℝ),
      IsClopen.continuous_indicator (s := ({a} : Set K)) ⟨isClosed_singleton, ha⟩ continuous_const⟩

theorem moments_indF (a : K) (ha : IsOpen ({a} : Set K)) (μ : ProbabilityMeasure K) :
    moments μ (indF a ha) = ((μ : Measure K) {a}).toReal := by
  show ∫ x, Set.indicator {a} (1 : K → ℝ) x ∂(μ : Measure K) = _
  rw [integral_indicator_one (measurableSet_singleton a)]
  rfl

theorem moments_cont : Continuous (moments : ProbabilityMeasure K → _) :=
  continuous_pi fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

theorem A_mem (N : ℕ) : moments (A e N) ∈ convexHull ℝ (moments '' Xset e) := by
  have hA : moments (A e N) = ∑ j : Fin (2 ^ N), (q ^ N).toReal • moments (nuP e j) := by
    funext f
    show ∫ x, f x ∂(mixM e N) = _
    rw [mixM, integral_finsetSum_measure (fun j _ =>
      (BoundedContinuousFunction.integrable _ f).smul_measure (by simp)), Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure]
    rfl
  rw [hA]
  refine Convex.sum_mem (convex_convexHull ℝ _) (fun _ _ => ENNReal.toReal_nonneg) ?_
    (fun j _ => subset_convexHull ℝ _ ⟨nuP e j, nuP_mem e j, rfl⟩)
  rw [← ENNReal.toReal_sum (fun _ _ => by simp), sum_const_q, ENNReal.toReal_one]

theorem A_le (he : Function.Injective e) (m d r : ℕ) :
    (A e (m + d) : Measure K) {e (Nat.pair m r)} ≤ q ^ (m + 1) * q ^ m := by
  show mixM e (m + d) _ ≤ _
  rw [mixM, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  calc ∑ j : Fin (2 ^ (m + d)), q ^ (m + d) * nu e j {e (Nat.pair m r)}
      ≤ ∑ j : Fin (2 ^ (m + d)),
          q ^ (m + d) * (q ^ (m + 1) * (if (j : ℕ) % 2 ^ m = r then 1 else 0)) :=
        Finset.sum_le_sum fun j _ => by
          gcongr
          exact nu_le e he _ _ _
    _ = ∑ j ∈ Finset.range (2 ^ m * 2 ^ d),
          q ^ (m + d) * (q ^ (m + 1) * (if j % 2 ^ m = r then 1 else 0)) := by
        rw [← pow_add]
        exact Fin.sum_univ_eq_sum_range
          (fun j => q ^ (m + d) * (q ^ (m + 1) * (if j % 2 ^ m = r then 1 else 0))) _
    _ = ((2 ^ d : ℕ) : ENNReal) * ∑ i ∈ Finset.range (2 ^ m),
          q ^ (m + d) * (q ^ (m + 1) * (if i = r then 1 else 0)) :=
        sum_mod (fun i => q ^ (m + d) * (q ^ (m + 1) * (if i = r then 1 else 0))) _ _
    _ ≤ ((2 ^ d : ℕ) : ENNReal) * (q ^ (m + d) * (q ^ (m + 1) * 1)) := by
        gcongr
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp
    _ = ((2 : ENNReal) ^ d * q ^ d) * (q ^ (m + 1) * q ^ m) := by
        push_cast
        ring
    _ = q ^ (m + 1) * q ^ m := by rw [two_mul_q_pow, one_mul]

theorem core [Countable K] (he : Function.Injective e) (ho : ∀ n, IsOpen ({e n} : Set K)) :
    ∃ (X : Set (ProbabilityMeasure K)) (x₀ : ProbabilityMeasure K), IsClosed X ∧
      moments x₀ ∈ closure (convexHull ℝ (moments '' X)) ∧
      ∀ Y : Set (ProbabilityMeasure K), Y ⊆ X → IsClosed Y → Countable Y →
        moments x₀ ∉ closure (convexHull ℝ (moments '' Y)) := by
  obtain ⟨x₀, hx⟩ := exists_clusterPt_of_compactSpace (map (A e) atTop)
  have hbound : ∀ m r, (x₀ : Measure K) {e (Nat.pair m r)} ≤ q ^ (m + 1) * q ^ m := by
    intro m r
    have hT : IsClosed {μ : ProbabilityMeasure K |
        (μ : Measure K) {e (Nat.pair m r)} ≤ q ^ (m + 1) * q ^ m} :=
      isClosed_le (cont_eval _ (ho _)) continuous_const
    have hcp : ClusterPt x₀ (𝓟 {μ : ProbabilityMeasure K |
        (μ : Measure K) {e (Nat.pair m r)} ≤ q ^ (m + 1) * q ^ m}) := by
      refine hx.mono ?_
      rw [le_principal_iff, mem_map]
      filter_upwards [eventually_ge_atTop m] with N hN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      exact A_le e he m d r
    have := mem_closure_iff_clusterPt.mpr hcp
    rwa [hT.closure_eq] at this
  refine ⟨Xset e, x₀, X_closed e ho, ?_, ?_⟩
  · have h0 : x₀ ∈ closure (Set.range (A e)) := by
      refine mem_closure_iff_clusterPt.mpr (hx.mono ?_)
      rw [le_principal_iff, mem_map]
      exact Filter.univ_mem' fun N => Set.mem_range_self N
    have h1 := image_closure_subset_closure_image moments_cont (Set.mem_image_of_mem moments h0)
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    exact A_mem e N
  intro Y hYX hYc hYcount hmem
  obtain ⟨ι, hι⟩ := exists_injective_nat Y
  have hr : ∀ y : Y, ∃ r,
      q ^ (ι y + 3 + 1) ≤ (y.1 : Measure K) {e (Nat.pair (ι y + 3) r)} := by
    intro y
    have h1 := mem_iInter.mp (hYX y.2) (ι y + 3)
    obtain ⟨r, -, h⟩ := mem_iUnion₂.mp h1
    exact ⟨r, h⟩
  choose rr hrr using hr
  let a : Y → K := fun y => e (Nat.pair (ι y + 3) (rr y))
  have hao : ∀ y, IsOpen ({a y} : Set K) := fun y => ho _
  let V : Y → Set (ProbabilityMeasure K) := fun y =>
    {μ : ProbabilityMeasure K | q ^ (ι y + 5) < (μ : Measure K) {a y}}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_lt continuous_const (cont_eval _ (ho _))
  have hcov : Y ⊆ ⋃ y, V y := by
    intro z hz
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    show q ^ (ι ⟨z, hz⟩ + 5) < _
    refine lt_of_lt_of_le ?_ (hrr ⟨z, hz⟩)
    exact q_pow_lt (ι ⟨z, hz⟩ + 3 + 1)
  obtain ⟨F, hF⟩ := hYc.isCompact.elim_finite_subcover V hVo hcov
  let Φ : ProbabilityMeasure K → ENNReal := fun μ =>
    ∑ y ∈ F, (2 : ENNReal) ^ (ι y + 5) * (μ : Measure K) {a y}
  let Ψ : (BoundedContinuousFunction K ℝ → ℝ) → ℝ := fun g =>
    ∑ y ∈ F, (2 : ℝ) ^ (ι y + 5) * g (indF (a y) (hao y))
  have hΨc : Continuous Ψ := continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_apply _)
  have hΨΦ : ∀ μ : ProbabilityMeasure K, Ψ (moments μ) = (Φ μ).toReal := by
    intro μ
    show ∑ y ∈ F, (2 : ℝ) ^ (ι y + 5) * moments μ (indF (a y) (hao y)) = _
    rw [ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [moments_indF, ENNReal.toReal_mul, ENNReal.toReal_pow]
    rfl
  have hΦY : ∀ z ∈ Y, 1 ≤ Φ z := by
    intro z hz
    obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hF hz)
    calc (1 : ENNReal) = 2 ^ (ι y + 5) * q ^ (ι y + 5) := (two_mul_q_pow _).symm
      _ ≤ 2 ^ (ι y + 5) * (z : Measure K) {a y} := by
          gcongr
          exact le_of_lt hzy
      _ ≤ Φ z := Finset.single_le_sum
          (f := fun y => (2 : ENNReal) ^ (ι y + 5) * (z : Measure K) {a y})
          (fun _ _ => by simp) hyF
  have hfin : ∀ μ : ProbabilityMeasure K, Φ μ ≠ ⊤ := fun μ =>
    ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hconv : Convex ℝ {g : BoundedContinuousFunction K ℝ → ℝ | 1 ≤ Ψ g} := by
    intro g hg g' hg' s t hs ht hst
    have hlin : Ψ (s • g + t • g') = s * Ψ g + t * Ψ g' := by
      simp only [Ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    show 1 ≤ Ψ (s • g + t • g')
    rw [hlin]
    have h1 : (1 : ℝ) ≤ Ψ g := hg
    have h2 : (1 : ℝ) ≤ Ψ g' := hg'
    nlinarith
  have hcl : IsClosed {g : BoundedContinuousFunction K ℝ → ℝ | 1 ≤ Ψ g} :=
    isClosed_le continuous_const hΨc
  have hsub : moments '' Y ⊆ {g : BoundedContinuousFunction K ℝ → ℝ | 1 ≤ Ψ g} := by
    rintro _ ⟨z, hz, rfl⟩
    show 1 ≤ Ψ (moments z)
    rw [hΨΦ, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (hfin z) (hΦY z hz)
  have h1 : 1 ≤ Ψ (moments x₀) := closure_minimal (convexHull_min hsub hconv) hcl hmem
  have hq2 : ∀ k : ℕ, q ^ (k + 2) = q ^ (k + 1) * q := fun k => pow_succ _ _
  have h2 : Φ x₀ ≤ q := by
    calc Φ x₀ ≤ ∑ y ∈ F, q ^ (ι y + 2) := Finset.sum_le_sum fun y _ => by
          calc (2 : ENNReal) ^ (ι y + 5) * (x₀ : Measure K) {a y}
              ≤ 2 ^ (ι y + 5) * (q ^ (ι y + 3 + 1) * q ^ (ι y + 3)) := by
                gcongr
                exact hbound _ _
            _ = (2 ^ (ι y + 5) * q ^ (ι y + 5)) * q ^ (ι y + 2) := by ring
            _ = q ^ (ι y + 2) := by rw [two_mul_q_pow, one_mul]
      _ = ∑ k ∈ F.image ι, q ^ (k + 2) :=
          (Finset.sum_image (f := fun k => q ^ (k + 2)) hι.injOn).symm
      _ ≤ ∑' k : ℕ, q ^ (k + 2) := ENNReal.sum_le_tsum _
      _ = q := by
          simp_rw [hq2]
          rw [ENNReal.tsum_mul_right, tsum_q, one_mul]
  have h3 : (Φ x₀).toReal ≤ q.toReal := ENNReal.toReal_mono (by simp) h2
  rw [hΨΦ] at h1
  have h4 : q.toReal = 2⁻¹ := by simp
  rw [h4] at h3
  norm_num at h3
  linarith

end core

end

end OMA.P343012

theorem OMA.solution : type_of% @OMA.S_mo_343012.main := by
  intro h
  let m : MetricSpace (OnePoint ℕ) := TopologicalSpace.metrizableSpaceMetric (OnePoint ℕ)
  let ms : MeasurableSpace (OnePoint ℕ) := borel (OnePoint ℕ)
  have hb : BorelSpace (OnePoint ℕ) := ⟨rfl⟩
  have hc : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  obtain ⟨X, x₀, hX, hx, hno⟩ := OMA.P343012.core (K := OnePoint ℕ)
    (fun n : ℕ => (n : OnePoint ℕ)) OnePoint.coe_injective (fun n => by
      have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete ({n} : Set ℕ))
      rwa [Set.image_singleton] at h1)
  obtain ⟨Y, hYc, hYX, hY, hcard⟩ := h (OnePoint ℕ) X hX x₀ hx
  exact hno Y hYX hYc
    (Cardinal.mk_le_aleph0_iff.mp (hcard.trans Cardinal.mk_le_aleph0)) hY
