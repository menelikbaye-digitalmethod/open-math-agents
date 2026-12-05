import Mathlib

/-!
MathOverflow 466045: Random partition of an interval - Dirichlet distributed?
Source: https://mathoverflow.net/questions/466045

Let X_1, ..., X_N ~ Unif[0, 1] be i.i.d. random variables, and consider the
lengths of the N + 1 intervals between successive order statistics:
  [0, X_{(1)}], [X_{(1)}, X_{(2)}], ..., [X_{(N)}, 1].
We formalize the theorem that this vector of interval lengths follows the
Dirichlet(1, ..., 1) distribution on the standard N-simplex in R^{N+1}.
-/

namespace OMA.S_mo_466045

/-- The sorted coordinates `X_{(1)} ≤ ⋯ ≤ X_{(N)}` of `x : Fin N → ℝ`. -/
noncomputable def orderStats {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  x ∘ Tuple.sort x

/-- The vector of `N + 1` interval lengths `[0, X_{(1)}], [X_{(1)}, X_{(2)}], ..., [X_{(N)}, 1]`
formed by the order statistics of `x : Fin N → ℝ` in `[0, 1]^N`. -/
noncomputable def intervalLengths (N : ℕ) (x : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  let endpoints : Fin (N + 2) → ℝ := Fin.snoc (Fin.cons 0 (orderStats x)) 1
  fun k => endpoints k.succ - endpoints k.castSucc

/-- Canonical embedding of the corner `N`-simplex `{u ≥ 0 | ∑ u ≤ 1}` into the standard
`N`-simplex `{y ≥ 0 | ∑ y = 1}` in `ℝ^{N+1}`, appending `1 - ∑ i, u i`. -/
noncomputable def simplexEmbed (N : ℕ) (u : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc u (1 - ∑ i, u i)

/-- The `Dirichlet(1, ..., 1)` distribution (`N + 1` parameters equal to `1`) on `ℝ^{N+1}`:
the pushforward of the normalized Lebesgue probability measure on the corner simplex
`{u : Fin N → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}` under `simplexEmbed N`. -/
noncomputable def dirichletOne (N : ℕ) : MeasureTheory.Measure (Fin (N + 1) → ℝ) :=
  MeasureTheory.Measure.map (simplexEmbed N)
    ((Nat.factorial N : ENNReal) •
      MeasureTheory.volume.restrict {u : Fin N → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1})

/-- For `N ≥ 1` i.i.d. `Unif[0, 1]` random variables `X_1, ..., X_N`, the vector of
successive order-statistic interval lengths `[0, X_{(1)}], [X_{(1)}, X_{(2)}], ..., [X_{(N)}, 1]`
has the `Dirichlet(1, ..., 1)` distribution. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] (X : Fin N → Ω → ℝ),
        (∀ i, MeasureTheory.Measure.map (X i) P =
          MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
        ProbabilityTheory.iIndepFun X P →
        MeasureTheory.Measure.map (fun ω => intervalLengths N (fun i => X i ω)) P =
          dirichletOne N := by
  sorry

end OMA.S_mo_466045
