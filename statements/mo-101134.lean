import Mathlib

/-!
# Convolution Estimates on a Smooth Manifold

Source: https://mathoverflow.net/questions/101134
Credit: @TeranUpchurch

The question recalls the Euclidean commutator estimate for mollifications of `a`-Hölder
functions `f, g`,
`‖(fg) * φ_ℓ - (f * φ_ℓ)(g * φ_ℓ)‖_{C^r} ≤ C ℓ^(2a - r) ‖f‖_{C^{0,a}} ‖g‖_{C^{0,a}}`,
`φ_ℓ(x) = ℓ^(-n) φ(x / ℓ)` with `φ` a standard mollifier, and asks about the claim that
*the same estimate holds true on a compact smooth manifold* (the proof should follow from a
partition of unity argument). That manifold claim is what `main` states.

The asker points (in a comment) to Conti, De Lellis, Székelyhidi, *h-principle and rigidity for
`C^{1,α}` isometric embeddings*, arXiv:0905.0370, page 17, where the claim appears. There
(Section 5.3) the objects on a compact manifold `M` are defined through a fixed finite atlas
with charts `Ω_i` and a partition of unity `ψ_i ∈ C_c^∞(Ω_i)`, `∑ ψ_i = 1`, with fixed
coordinates on each `Ω_i`:
* `‖u‖_{C^k(M)} := ∑_i ‖ψ_i u‖_{C^k}` (each `ψ_i u` read in the coordinates of `Ω_i`), and
  likewise for Hölder norms;
* mollification on `M` (their (33)): `u * φ_ℓ := ∑_i (ψ_i u) * φ_ℓ`, the `i`-th convolution
  computed in the coordinates of `Ω_i`;
and the paper states that the estimates of its Lemma 2.1, among them the commutator estimate
(5), continue to hold on `M` with these definitions. A second commenter describes the same
construction. We formalize exactly these definitions.

Translation choices.
* `M` is a compact Hausdorff `C^∞` manifold modelled on `ℝⁿ = EuclideanSpace ℝ (Fin n)`. The
  finite atlas is a family `e : ι → OpenPartialHomeomorph M ℝⁿ` of charts of the smooth
  structure (members of the maximal atlas), and `ψ` is a smooth partition of unity (Mathlib's
  `SmoothPartitionOfUnity`) subordinate to the chart domains. The sources cover `M`
  automatically since `∑ ψ_i = 1`. All of these are universally quantified: the estimate is
  claimed for every such choice, with a constant depending on the choice.
* A function `u` on `M` is read in the chart `e` as `x ↦ u (e.symm x)` on `e.target`,
  extended by zero (`inChart`). Since `tsupport ψ_i` is a compact subset of the chart domain,
  `ψ_i u` read in chart `i` is a function on all of `ℝⁿ`, as in the paper. A function on `ℝⁿ` is
  carried back to `M` by the chart, extended by zero outside its domain (`ofChart`).
* `‖v‖_{C^r}` on `ℝⁿ` is the supremum over `k ≤ r` and `x` of the operator norm of the `k`-th
  Fréchet derivative; this is equivalent, up to constants depending only on `n` and `r`, to the
  sum of the sup norms of partial derivatives used in the paper, and constants are absorbed
  into `C`. `‖v‖_{C^{0,a}}` is the sup norm plus the `a`-Hölder seminorm (Mathlib's
  `eHolderNorm`). Norms take values in `ℝ≥0∞`, so suprema are never junk values; the
  hypotheses that `‖f‖_{C^{0,a}(M)}` and `‖g‖_{C^{0,a}(M)}` are finite are the source's.
* `φ` is a standard mollifier: smooth, nonnegative, even, supported in the closed unit ball,
  of total mass one (the paper uses a symmetric kernel in `C_c^∞(B_1(0))`). The estimate is
  claimed for every such `φ`. Symmetry is not cosmetic here: on `M`, `∑_i ψ_i * φ_ℓ` differs
  from `1` at order `ℓ²` only for an even kernel.
* `0 < a ≤ 1` (Hölder exponent) and `r ∈ ℕ` (the order of the `C^r` norm).
* The estimate is claimed for all sufficiently small scales `0 < ℓ ≤ ℓ₀`. Chart-wise
  mollification only makes sense once `ℓ` is below the distance from `e_i(supp ψ_i)` to the
  boundary of the chart image; `ℓ₀` and `C` depend on `M`, the charts, `ψ`, `φ`, `a` and `r`,
  but not on `ℓ`, `f` or `g`.
* The Euclidean estimate itself is the background fact recalled in the question (Lemma 2.1 (5)
  of the paper, for functions on `ℝⁿ`), not what is asked, so it is not part of `main`.
-/

namespace OMA.S_mo_101134

open MeasureTheory Manifold
open scoped ENNReal NNReal ContDiff

/-- The model space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `C^r` norm on `ℝⁿ`: the supremum over orders `k ≤ r` and points `x` of `‖Dᵏ v x‖`. -/
noncomputable def crNorm {n : ℕ} (r : ℕ) (v : E n → ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : k ≤ r) (x : E n), ‖iteratedFDeriv ℝ k v x‖ₑ

/-- The `C^{0,a}` norm on `ℝⁿ`: sup norm plus `a`-Hölder seminorm. -/
noncomputable def holderNorm {n : ℕ} (a : ℝ≥0) (v : E n → ℝ) : ℝ≥0∞ :=
  (⨆ x, ‖v x‖ₑ) + eHolderNorm a v

/-- A standard mollifier on `ℝⁿ`: smooth, nonnegative, even, supported in the closed unit ball,
with total mass one. -/
def IsStandardMollifier {n : ℕ} (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
    tsupport φ ⊆ Metric.closedBall 0 1 ∧ ∫ x, φ x = 1

/-- The rescaled kernel `φ_ℓ(x) = ℓ⁻ⁿ φ(x / ℓ)`. -/
noncomputable def rescale {n : ℕ} (φ : E n → ℝ) (ℓ : ℝ) : E n → ℝ :=
  fun x => (ℓ ^ n)⁻¹ * φ (ℓ⁻¹ • x)

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- A function on `M` read in the chart `e`, extended by zero outside the chart image. -/
noncomputable def inChart (e : OpenPartialHomeomorph M (E n)) (u : M → ℝ) : E n → ℝ :=
  e.target.indicator (u ∘ e.symm)

/-- A function on `ℝⁿ` carried to `M` by the chart `e`, extended by zero outside its domain. -/
noncomputable def ofChart (e : OpenPartialHomeomorph M (E n)) (v : E n → ℝ) : M → ℝ :=
  e.source.indicator (v ∘ e)

variable {ι : Type*} [Fintype ι]

/-- `ψ_i u` read in the chart `e_i`. -/
noncomputable def localPiece (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (i : ι) (u : M → ℝ) : E n → ℝ :=
  inChart (e i) (fun p => ψ i p * u p)

/-- Mollification on `M` via the partition of unity (eq. (33) of the reference):
`u * φ_ℓ = ∑_i (ψ_i u) * φ_ℓ`, the `i`-th convolution taken in the chart `e_i`. -/
noncomputable def mollify (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (φ : E n → ℝ) (ℓ : ℝ) (u : M → ℝ) : M → ℝ :=
  fun p => ∑ i, ofChart (e i)
    (convolution (localPiece e ψ i u) (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume) p

/-- `‖u‖_{C^r(M)} = ∑_i ‖ψ_i u‖_{C^r}`, each term read in its chart. -/
noncomputable def crNormM (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (r : ℕ) (u : M → ℝ) : ℝ≥0∞ :=
  ∑ i, crNorm r (localPiece e ψ i u)

/-- `‖u‖_{C^{0,a}(M)} = ∑_i ‖ψ_i u‖_{C^{0,a}}`, each term read in its chart. -/
noncomputable def holderNormM (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (a : ℝ≥0) (u : M → ℝ) : ℝ≥0∞ :=
  ∑ i, holderNorm a (localPiece e ψ i u)

end Manifold

/-- The commutator estimate for mollification holds on every compact smooth manifold, with
mollification and norms defined through a finite atlas and a subordinate partition of unity. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
      (ι : Type) [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
      (ψ : SmoothPartitionOfUnity ι (𝓡 n) M),
      (∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) →
      ψ.IsSubordinate (fun i => (e i).source) →
      ∀ φ : E n → ℝ, IsStandardMollifier φ →
      ∀ a : ℝ≥0, 0 < a → a ≤ 1 → ∀ r : ℕ,
      ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ f g : M → ℝ, holderNormM e ψ a f ≠ ⊤ → holderNormM e ψ a g ≠ ⊤ →
          crNormM e ψ r (fun p => mollify e ψ φ ℓ (fun q => f q * g q) p -
              mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p) ≤
            ENNReal.ofReal (C * ℓ ^ (2 * (a : ℝ) - r)) *
              holderNormM e ψ a f * holderNormM e ψ a g := by
  sorry

end OMA.S_mo_101134
