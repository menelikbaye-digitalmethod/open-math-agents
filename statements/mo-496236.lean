import Mathlib

/-!
# MathOverflow 496236: Change of the set of rectifiable curves under a change of intrinsic metric

Source: https://mathoverflow.net/questions/496236
Credit: @YevhenDiachenko0

The post: `M` is a manifold, `d₀` a complete intrinsic metric on it, `L` a length structure defined
on the set of `d₀`-rectifiable curves, `d` the intrinsic metric of `L`, assumed complete and
inducing the same topology. Can there be `d`-rectifiable curves that are not `d₀`-rectifiable?
We state that this can happen (existence of such data and of such a curve).

Conventions. A manifold is a Hausdorff, second countable space with a charted space structure
over a Euclidean space which is a manifold of class `⊤` (analytic, hence smooth). Metrics are
`MetricSpace` structures whose topology is required to equal the topology `t` of `M`. A path is a
map `γ : ℝ → M` together with an interval `[a, b]`; its length for a metric is Mathlib's
`eVariationOn` on `Icc a b` (supremum of sums of distances over subdivisions); it is rectifiable
if it is continuous on `[a, b]` with finite length. A metric is intrinsic if the distance is the
infimum of the lengths of rectifiable curves joining the points. A length structure is taken in
the sense of Burago, Burago and Ivanov (A Course in Metric Geometry, 2.1), with the
`d₀`-rectifiable curves as admissible paths: `L γ a b ∈ [0, ∞]` depends only on the path, is
additive, depends continuously on the endpoint, is invariant under increasing or decreasing
homeomorphic changes of parameter, and paths leaving a neighbourhood of their starting point have
length bounded below. Its intrinsic metric is the infimum of `L` over admissible paths.
-/

namespace OMA.S_mo_496236

open Set Filter Topology ENNReal

variable {M : Type}

/-- The length of the curve `γ` restricted to `[a, b]`, measured with the metric `m`: the supremum
of the sums of distances over finite subdivisions (Mathlib's `eVariationOn`). -/
noncomputable def clen (m : MetricSpace M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  @eVariationOn ℝ _ M m.toPseudoMetricSpace.toPseudoEMetricSpace γ (Icc a b)

/-- `γ` restricted to `[a, b]` is a rectifiable curve for `m`: a continuous path (for the
topology `t`) of finite `m`-length. -/
def Rect (t : TopologicalSpace M) (m : MetricSpace M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a ≤ b ∧ @ContinuousOn ℝ M _ t γ (Icc a b) ∧ clen m γ a b ≠ ⊤

/-- The metric `m` induces the topology `t` and is complete. -/
def CompatComplete (t : TopologicalSpace M) (m : MetricSpace M) : Prop :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
    @CompleteSpace M m.toPseudoMetricSpace.toUniformSpace

/-- The intrinsic (extended) distance of a length functional `L` whose admissible curves are the
`m₀`-rectifiable ones: the infimum of `L` over the admissible curves from `x` to `y`. -/
noncomputable def pathDist (t : TopologicalSpace M) (m₀ : MetricSpace M)
    (L : (ℝ → M) → ℝ → ℝ → ℝ≥0∞) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (a : ℝ) (b : ℝ) (_ : Rect t m₀ γ a b ∧ γ a = x ∧ γ b = y), L γ a b

/-- The metric `m` is intrinsic: the distance is the infimum of the lengths of the rectifiable
curves joining the two points. -/
def Intrinsic (t : TopologicalSpace M) (m : MetricSpace M) : Prop :=
  ∀ x y : M, ENNReal.ofReal (@dist M m.toPseudoMetricSpace.toDist x y) = pathDist t m (clen m) x y

/-- `L` is a length structure (Burago, Burago, Ivanov, Section 2.1) whose class of admissible
paths is the class of `m₀`-rectifiable curves; `L γ a b` is the length of `γ` restricted to
`[a, b]`. -/
structure IsLengthStructure (t : TopologicalSpace M) (m₀ : MetricSpace M)
    (L : (ℝ → M) → ℝ → ℝ → ℝ≥0∞) : Prop where
  /-- the length only depends on the path -/
  congr : ∀ (γ γ' : ℝ → M) (a b : ℝ), EqOn γ γ' (Icc a b) → L γ a b = L γ' a b
  /-- additivity -/
  additive : ∀ (γ : ℝ → M) (a b c : ℝ), Rect t m₀ γ a b → c ∈ Icc a b →
    L γ a b = L γ a c + L γ c b
  /-- the length of a piece depends continuously on the piece -/
  cont : ∀ (γ : ℝ → M) (a b : ℝ), Rect t m₀ γ a b →
    ContinuousOn (fun s => L γ a s) (Icc a b)
  /-- invariance under reparametrization by a homeomorphism of intervals -/
  reparam : ∀ (γ : ℝ → M) (a b : ℝ) (φ : ℝ → ℝ) (a' b' : ℝ), Rect t m₀ γ a b → a' ≤ b' →
    ContinuousOn φ (Icc a' b') →
    ((StrictMonoOn φ (Icc a' b') ∧ φ a' = a ∧ φ b' = b) ∨
      (StrictAntiOn φ (Icc a' b') ∧ φ a' = b ∧ φ b' = a)) →
    L (γ ∘ φ) a' b' = L γ a b
  /-- agreement with the topology -/
  nhds_sep : ∀ (x : M) (U : Set M), U ∈ @nhds M t x → ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ (γ : ℝ → M) (a b : ℝ), Rect t m₀ γ a b → γ a = x → γ b ∉ U → ε ≤ L γ a b

theorem main :
    ∃ (n : ℕ) (M : Type) (t : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ⊤ M)
      (m₀ m : MetricSpace M) (L : (ℝ → M) → ℝ → ℝ → ℝ≥0∞),
      CompatComplete t m₀ ∧ Intrinsic t m₀ ∧ IsLengthStructure t m₀ L ∧
      (∀ x y : M, ENNReal.ofReal (@dist M m.toPseudoMetricSpace.toDist x y)
        = pathDist t m₀ L x y) ∧
      CompatComplete t m ∧
      ∃ c : ℝ → M, Rect t m c 0 1 ∧ ¬ Rect t m₀ c 0 1 := by
  sorry

end OMA.S_mo_496236
