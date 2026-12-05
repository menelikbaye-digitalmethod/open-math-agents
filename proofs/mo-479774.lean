import OMAStatements.S_mo_479774
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
On the Cantor cube, integration along the diagonal defines a continuous
functional. Its values on pairs of coordinate bits distinguish equal
indices from distinct indices by 1/4. A finite list of evaluations cannot
do this uniformly, by compactness in finite dimensions.
-/

open MeasureTheory Filter Topology OMA.S_mo_479774
noncomputable section

namespace DiagonalBits

private abbrev T := ℕ → Bool
private abbrev E := C(T, ℝ)
private abbrev M := forms E E

private def coord (i : ℕ) : E :=
  ⟨fun t => if t i then 1 else 0,
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (continuous_apply i)⟩

private lemma coord_norm (i : ℕ) : ‖coord i‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)).2
  intro t
  change ‖if t i then (1 : ℝ) else 0‖ ≤ 1
  split <;> norm_num

private def point (t : T) : Ball E :=
  ⟨StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ t), by
    change ‖(ContinuousMap.evalCLM ℝ t : E →L[ℝ] ℝ)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    simpa using f.norm_coe_le_norm t⟩

private def diag : C(T, K E E) :=
  have h : Continuous (fun t : T => (point t).val) :=
    WeakDual.continuous_of_continuous_eval fun f => f.continuous
  have hc : Continuous point := h.subtype_mk _
  ⟨fun t => (point t, point t), hc.prodMk hc⟩

private def kernel (i j : ℕ) : M := by
  let B : WeakDual ℝ E →ₗ[ℝ] WeakDual ℝ E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => u (coord i) * v (coord j))
      (by intro u v w; exact add_mul _ _ _)
      (by intro c u v; exact mul_assoc _ _ _)
      (by intro u v w; exact mul_add _ _ _)
      (by intro c u v; exact mul_left_comm _ _ _)
  let h : C(K E E, ℝ) := ⟨fun z => z.1.val (coord i) * z.2.val (coord j),
    ((WeakDual.eval_continuous _).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((WeakDual.eval_continuous _).comp (continuous_subtype_val.comp continuous_snd))⟩
  exact ⟨h, Submodule.subset_span ⟨B, fun _ => rfl⟩⟩

private lemma eval_bound (u : Ball E) (i : ℕ) : |u.val (coord i)| ≤ 1 := by
  calc |u.val (coord i)| ≤ ‖WeakDual.toStrongDual u.val‖ * ‖coord i‖ :=
         (WeakDual.toStrongDual u.val).le_opNorm _
       _ ≤ 1 * 1 := mul_le_mul u.property (coord_norm i) (norm_nonneg _) zero_le_one
       _ = 1 := one_mul _

private lemma kernel_bound (i j : ℕ) (w : K E E) : |(kernel i j).val w| ≤ 1 := by
  change |w.1.val (coord i) * w.2.val (coord j)| ≤ 1
  rw [abs_mul]
  simpa using mul_le_mul (eval_bound w.1 i) (eval_bound w.2 j) (abs_nonneg _) zero_le_one

private def coin := (PMF.bernoulli (1/2) (by norm_num)).toMeasure
private instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
private def law : Measure T := Measure.infinitePi (fun _ : ℕ => coin)
private instance : IsProbabilityMeasure law := by unfold law; infer_instance

private def φ : M →L[ℝ] ℝ :=
  (L1.integralCLM (μ := law)).comp ((ContinuousMap.toLp 1 law ℝ).comp
    ((ContinuousMap.compCLM ℝ ℝ diag).comp (forms E E).subtypeL))

private lemma coin_true : coin {true} = (1/2 : ENNReal) := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply]
  norm_num

private lemma moments (i j : ℕ) :
    φ (kernel i j) = if i = j then 1/2 else 1/4 := by
  let g : E := (kernel i j).val.comp diag
  let s : Finset ℕ := {i,j}
  let A : Set T := Set.pi (s : Set ℕ) (fun _ => ({true} : Set Bool))
  have hm : MeasurableSet A := MeasurableSet.pi s.finite_toSet.countable (fun _ _ => measurableSet_singleton _)
  have he (t : T) : t ∈ A ↔ t i = true ∧ t j = true := by
    simp [A, s]
  have hg (t : T) : g t = A.indicator 1 t := by
    change (if t i then (1 : ℝ) else 0) * (if t j then (1 : ℝ) else 0) = _
    by_cases hi : t i = true <;> by_cases hj : t j = true <;>
      simp [Set.indicator, he, hi, hj]
  have hmass : law A = ∏ _ ∈ s, (1/2 : ENNReal) := by
    unfold law A
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp only [coin_true]
  change L1.integralCLM (ContinuousMap.toLp 1 law ℝ g) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  calc
    _ = ∫ t, g t ∂law := integral_congr_ae (ContinuousMap.coeFn_toLp law g)
    _ = ∫ t, A.indicator 1 t ∂law := integral_congr_ae (Filter.Eventually.of_forall hg)
    _ = _ := by
      rw [integral_indicator_one hm, measureReal_def, hmass]
      by_cases h : i = j
      · subst j; norm_num [s]
      · norm_num [s, h]

private abbrev Interval := Set.Icc (-1 : ℝ) 1

private def entry (u : Ball E) (i : ℕ) : Interval :=
  ⟨u.val (coord i), abs_le.mp (eval_bound u i)⟩

private theorem impossible (h : type_of% @OMA.S_mo_479774.main) : False := by
  obtain ⟨n, z, c, hyp⟩ := h E E φ (1/16) (by norm_num)
  let rows (i : ℕ) (a : Fin n) : Interval × Interval :=
    (entry (z a).1 i, entry (z a).2 i)
  obtain ⟨w, σ, hσ, hw⟩ := CompactSpace.tendsto_subseq rows
  let L := ∑ a, c a * ((w a).1.val * (w a).2.val)
  let A (i j : ℕ) := ∑ a, c a * ((z a).1.val (coord i) * (z a).2.val (coord j))
  have left (a : Fin n) : Tendsto (fun m => (z a).1.val (coord (σ m))) atTop
      (𝓝 (w a).1.val) := by
    have ha : Tendsto (fun m => rows (σ m) a) atTop (𝓝 (w a)) := tendsto_pi_nhds.mp hw a
    exact (continuous_subtype_val.tendsto (w a).1).comp ((continuous_fst.tendsto (w a)).comp ha)
  have right (a : Fin n) : Tendsto (fun m => (z a).2.val (coord (σ m))) atTop
      (𝓝 (w a).2.val) := by
    have ha : Tendsto (fun m => rows (σ m) a) atTop (𝓝 (w a)) := tendsto_pi_nhds.mp hw a
    exact (continuous_subtype_val.tendsto (w a).2).comp ((continuous_snd.tendsto (w a)).comp ha)
  have hd : Tendsto (fun m => A (σ m) (σ m)) atTop (𝓝 L) :=
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ((left a).mul (right a))
  have ho : Tendsto (fun m => A (σ m) (σ (m+1))) atTop (𝓝 L) :=
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul
      ((left a).mul ((right a).comp (tendsto_add_atTop_nat 1)))
  have happ (i j : ℕ) : |(if i = j then (1:ℝ)/2 else 1/4) - A i j| < 1/16 := by
    rw [← moments]
    exact hyp (kernel i j) (kernel_bound i j)
  have hlow : 1/2 - 1/16 ≤ L := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hd
    intro m
    have hh := (abs_lt.mp (happ (σ m) (σ m))).2
    simp only [if_true] at hh
    linarith
  have hhigh : L ≤ 1/4 + 1/16 := by
    apply le_of_tendsto_of_tendsto' ho tendsto_const_nhds
    intro m
    have hh := (abs_lt.mp (happ (σ m) (σ (m+1)))).1
    rw [if_neg (hσ (Nat.lt_succ_self m)).ne] at hh
    linarith
  linarith

end DiagonalBits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479774.main) := by
  exact DiagonalBits.impossible
