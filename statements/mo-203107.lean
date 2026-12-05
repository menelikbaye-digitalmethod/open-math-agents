import Mathlib

/-!
# Predictable quadratic variation of discretised continuous martingales

Source: https://mathoverflow.net/questions/203107
-- Credit: @max-otc

Let `(M_t)_{0 ≤ t ≤ 1}` be a continuous martingale with respect to a filtration
`(F_t)_{0 ≤ t ≤ 1}` with `E M_1^2 < ∞`. For `N`, the discrete martingale `(M_{n/N})_{0 ≤ n ≤ N}`
has predictable quadratic variation
`⟨M^N⟩ = ∑_{k=0}^{N-1} E((M_{(k+1)/N} - M_{k/N})^2 | F_{k/N})`.
The question asks whether `⟨M^N⟩ → ⟨M⟩` as `N → ∞`, where `⟨M⟩` is the predictable quadratic
variation of `M`, as is known for `[M^N] → [M]` and for Brownian motion. The claim is
stated at time `1` for every such `M`.

Conventions:
* time is `unitInterval = [0,1]`; the grid point `k/N` is `Set.projIcc 0 1 _ (k / N)`
  (for `k ≤ N` this is exactly `k/N`);
* `M` is a martingale with every path continuous and `M 1` is square integrable;
* `⟨M⟩` is the (a.s. unique) increasing, adapted, continuous process `A` with `A 0 = 0` such that
  `M^2 - A` is a martingale (for continuous `M` the predictable one is continuous, so this
  describes exactly `⟨M⟩`); the claim is that for such `A`, `⟨M^N⟩_1 → A 1`;
* the mode of convergence is convergence in probability (the same mode as `[M^N] → [M]`),
  i.e. `TendstoInMeasure`.
-/

namespace OMA.S_mo_203107

/-- The grid point `k / N` of `[0,1]`. -/
noncomputable def pt (N k : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (N : ℝ))

/-- The predictable quadratic variation `⟨M^N⟩` of the discretised martingale at time `1`:
`∑_{k<N} E((M_{(k+1)/N} - M_{k/N})^2 | F_{k/N})`. -/
noncomputable def predVarDisc {Ω : Type} {m : MeasurableSpace Ω} (μ : MeasureTheory.Measure Ω)
    (ℱ : MeasureTheory.Filtration unitInterval m) (M : unitInterval → Ω → ℝ)
    (N : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range N,
    MeasureTheory.condExp (ℱ (pt N k)) μ
      (fun ω => (M (pt N (k + 1)) ω - M (pt N k) ω) ^ 2)

theorem main :
    ∀ (Ω : Type) (m : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (ℱ : MeasureTheory.Filtration unitInterval m) (M : unitInterval → Ω → ℝ),
      MeasureTheory.Martingale M ℱ μ →
      (∀ ω, Continuous fun t => M t ω) →
      MeasureTheory.MemLp (M 1) 2 μ →
      ∀ A : unitInterval → Ω → ℝ,
        MeasureTheory.Adapted ℱ A →
        (∀ ω, Continuous fun t => A t ω) →
        (∀ ω, Monotone fun t => A t ω) →
        (∀ ω, A 0 ω = 0) →
        MeasureTheory.Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ μ →
        MeasureTheory.TendstoInMeasure μ (fun N => predVarDisc μ ℱ M N)
          Filter.atTop (A 1) := by
  sorry

end OMA.S_mo_203107
