import Mathlib

/-!
# Pettis Integrability and Laws of Large Numbers

Source: https://mathoverflow.net/questions/146477
Credit: @Andyi955

Let `(Ω, F, P)` be a probability space, and let `V` be a topological vector space over `ℝ` whose
continuous dual `V*` separates points. Let `v_n : Ω → V` be a sequence of Pettis integrable random
variables with Pettis integrals `E[v_n] ∈ V`, and let `v̄_N := (1 / N) ∑_{n=1}^N v_n` denote the
sample average, with Pettis integral `E[v̄_N] = (1 / N) ∑_{n=1}^N E[v_n]`.

Suppose that the Cesaro averages `(1 / N) ∑_{n=1}^N E[v̄_n]` converge unconditionally in the
topology of `V` to a vector `λ ∈ V` (meaning every rearrangement converges to `λ`), so that in
particular `E[v̄_N] → λ` weakly. Does it follow that `E[v̄_N] → λ` in the original topology of `V`?

Translation choices.
* `V` is a real topological vector space (`AddCommGroup V`, `Module ℝ V`, `TopologicalSpace V`,
  `IsTopologicalAddGroup V`, `ContinuousSMul ℝ V`) whose continuous dual `V →L[ℝ] ℝ` separates
  points (`DualSeparatesPoints V`).
* `HasPettisIntegral μ f I` encodes the standard Pettis integral definition: `φ ∘ f` is
  `μ`-integrable for every `φ : V →L[ℝ] ℝ`, every measurable set `A` admits a vector `I_A ∈ V`
  satisfying `φ I_A = ∫ ω in A, φ (f ω) ∂μ` for all `φ`, and `I` satisfies this on all of `Ω`.
* Sequences are `0`-indexed (`ℕ` in place of `ℕ+`), so `sampleAvg v N` averages `v 0, ..., v N`
  with weight `(N + 1 : ℝ)⁻¹`, and rearrangements range over `Equiv.Perm ℕ`.
-/

namespace OMA.S_mo_146477

/-- The continuous dual `V →L[ℝ] ℝ` separates points of `V`. -/
def DualSeparatesPoints (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ x y : V, (∀ φ : V →L[ℝ] ℝ, φ x = φ y) → x = y

/-- `f : Ω → V` is Pettis integrable with respect to `μ` with Pettis integral `I : V` over `Ω`. -/
def HasPettisIntegral {Ω V : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (f : Ω → V) (I : V) : Prop :=
  (∀ φ : V →L[ℝ] ℝ, MeasureTheory.Integrable (fun ω => φ (f ω)) μ) ∧
  (∀ A : Set Ω, MeasurableSet A →
    ∃ I_A : V, ∀ φ : V →L[ℝ] ℝ, φ I_A = ∫ ω in A, φ (f ω) ∂μ) ∧
  (∀ φ : V →L[ℝ] ℝ, φ I = ∫ ω, φ (f ω) ∂μ)

/-- The `(N + 1)`-th sample average `(N + 1)⁻¹ • ∑_{n=0}^{N} v n ω`. -/
noncomputable def sampleAvg {Ω V : Type} [AddCommGroup V] [Module ℝ V]
    (v : ℕ → Ω → V) (N : ℕ) (ω : Ω) : V :=
  ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), v n ω

/-- The `(N + 1)`-th Cesaro mean `(N + 1)⁻¹ • ∑_{n=0}^{N} x n` of a sequence in `V`. -/
noncomputable def cesaroAvg {V : Type} [AddCommGroup V] [Module ℝ V]
    (x : ℕ → V) (N : ℕ) : V :=
  ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), x n

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V],
      DualSeparatesPoints V →
      ∀ (v : ℕ → Ω → V) (E_v : ℕ → V) (lam : V),
        (∀ n, HasPettisIntegral μ (v n) (E_v n)) →
        (∀ N, HasPettisIntegral μ (sampleAvg v N) (cesaroAvg E_v N)) →
        (∀ σ : Equiv.Perm ℕ,
          Filter.Tendsto
            (fun N : ℕ => cesaroAvg (fun n => cesaroAvg E_v (σ n)) N)
            Filter.atTop (nhds lam)) →
        (∀ φ : V →L[ℝ] ℝ,
          Filter.Tendsto (fun N : ℕ => φ (cesaroAvg E_v N)) Filter.atTop (nhds (φ lam))) →
        Filter.Tendsto (fun N : ℕ => cesaroAvg E_v N) Filter.atTop (nhds lam) := by
  sorry

end OMA.S_mo_146477
