import Mathlib

/-!
# Detection limits in the high-dimensional spiked rectangular model

Source: https://arxiv.org/abs/1802.07309
Credit: @myonlinecode1988

El Alaoui and Jordan, Conjecture 1 (Section 6).

Setting (Section 2). The priors `P_u`, `P_v` are probability measures on `ℝ` with zero mean,
unit variance and bounded support. One observes an `N × M` matrix
`Y = sqrt(β/N) u vᵀ + W`, where `u` has i.i.d. `P_u` entries, `v` has i.i.d. `P_v` entries and
`W` has i.i.d. standard Gaussian entries, all independent. This law is `ℙ_β`. The null `ℙ_0`
is the law of `W` alone. The likelihood ratio is `L(Y; β) = dℙ_β / dℙ_0`, and the paper writes
it explicitly as
`L(Y; β) = ∫ exp (∑_{i,j} sqrt(β/N) Y_ij u_i v_j - β/(2N) u_i² v_j²) dP_u^{⊗N}(u) dP_v^{⊗M}(v)`.
We use this explicit formula as the definition of `L`.

Replica-symmetric formula (Section 6). Let `z ~ N(0,1)`, `u* ~ P_u` and `v* ~ P_v`, all
independent.
`ψ_u(r) = E_{u*,z} log ∫ exp (sqrt r z u + r u u* - r/2 u²) dP_u(u)`, and `ψ_v` likewise.
`F(α, β, q_u, q_v) = ψ_u(β q_v) + α ψ_v(β q_u) - β q_u q_v / 2`.
`φ_RS(α, β) = sup_{q_v ≥ 0} inf_{q_u ≥ 0} F(α, β, q_u, q_v)`.
`Γ = {(α, β) ∈ ℝ_+² : φ_RS(α, β) = 0}`.
The sup and inf are taken in `EReal`, so that an unbounded inf or sup is not replaced by a
junk value.

Conjecture 1. Let `Γ'` be the interior of `Γ`. For all `(α, β) ∈ Γ'`, in the limit
`N → ∞` with `M/N → α`, we have
`log L(Y; β) ⇝ N(± 1/4 log(1 - αβ²), -1/2 log(1 - αβ²))`.
The plus sign holds under the null `ℙ_0` and the minus sign under the alternative `ℙ_β`.

Formalization choices.
* `Γ ⊆ ℝ × ℝ` and its interior is the topological interior in `ℝ × ℝ`.
* The joint limit `N → ∞`, `M/N → α` is taken along an arbitrary sequence `M : ℕ → ℕ` with
  `M N / N → α`. The conclusion is required for every such sequence.
* Convergence in distribution means convergence of `E[f(log L)]` for every bounded continuous
  `f : ℝ → ℝ`.
* The variance is passed to `gaussianReal` through `Real.toNNReal`. On `Γ'` we have
  `αβ² < 1` (Lemma 9 of the paper), so the variance is nonnegative there.
-/

namespace OMA.S_arxiv_1802_07309

open MeasureTheory ProbabilityTheory Filter Topology

/-- The null law `ℙ_0` on `N × M` real matrices: i.i.d. standard Gaussian entries. -/
noncomputable def nullLaw (N M : ℕ) : Measure (Fin N → Fin M → ℝ) :=
  Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin M => gaussianReal 0 1

/-- The spiked law `ℙ_β`: the law of `Y = sqrt(β/N) u vᵀ + W`. -/
noncomputable def spikedLaw (Pu Pv : Measure ℝ) (β : ℝ) (N M : ℕ) :
    Measure (Fin N → Fin M → ℝ) :=
  (((Measure.pi fun _ : Fin N => Pu).prod (Measure.pi fun _ : Fin M => Pv)).prod
      (nullLaw N M)).map
    fun p => fun i j => Real.sqrt (β / N) * p.1.1 i * p.1.2 j + p.2 i j

/-- The likelihood ratio `L(Y; β) = dℙ_β / dℙ_0`, written explicitly as in Section 2. -/
noncomputable def likelihoodRatio (Pu Pv : Measure ℝ) (β : ℝ) (N M : ℕ)
    (Y : Fin N → Fin M → ℝ) : ℝ :=
  ∫ u, ∫ v, Real.exp (∑ i, ∑ j,
      (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2))
    ∂(Measure.pi fun _ : Fin M => Pv) ∂(Measure.pi fun _ : Fin N => Pu)

/-- `ψ(r) = E_{x*, z} log ∫ exp (sqrt r z x + r x x* - r/2 x²) dP(x)`, where
`z ~ N(0,1)` and `x* ~ P`. -/
noncomputable def psi (P : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ z, ∫ xs, Real.log (∫ x, Real.exp (Real.sqrt r * z * x + r * x * xs - r / 2 * x ^ 2) ∂P) ∂P
    ∂(gaussianReal 0 1)

/-- The RS potential `F(α, β, q_u, q_v) = ψ_u(β q_v) + α ψ_v(β q_u) - β q_u q_v / 2`. -/
noncomputable def rsPotential (Pu Pv : Measure ℝ) (α β qu qv : ℝ) : ℝ :=
  psi Pu (β * qv) + α * psi Pv (β * qu) - β * qu * qv / 2

/-- The RS formula `φ_RS(α, β) = sup_{q_v ≥ 0} inf_{q_u ≥ 0} F(α, β, q_u, q_v)`, in `EReal`. -/
noncomputable def phiRS (Pu Pv : Measure ℝ) (α β : ℝ) : EReal :=
  ⨆ qv ∈ Set.Ici (0 : ℝ), ⨅ qu ∈ Set.Ici (0 : ℝ), ((rsPotential Pu Pv α β qu qv : ℝ) : EReal)

/-- `Γ = {(α, β) ∈ ℝ_+² : φ_RS(α, β) = 0}`. -/
def Gamma (Pu Pv : Measure ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ phiRS Pu Pv p.1 p.2 = 0}

/-- Admissible prior: a probability measure on `ℝ` with zero mean, unit variance and
bounded support. -/
def IsAdmissiblePrior (P : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ ∫ x, x ∂P = 0 ∧ ∫ x, x ^ 2 ∂P = 1 ∧
    ∃ K : ℝ, ∀ᵐ x ∂P, |x| ≤ K

/-- Conjecture 1 of El Alaoui and Jordan (arXiv:1802.07309). -/
theorem main :
    ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
      ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
        ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
          ∀ f : BoundedContinuousFunction ℝ ℝ,
            Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
                ∂(nullLaw N (M N))) atTop
              (𝓝 (∫ x, f x ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
                (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2)))))) ∧
            Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
                ∂(spikedLaw Pu Pv β N (M N))) atTop
              (𝓝 (∫ x, f x ∂(gaussianReal (-(1 / 4) * Real.log (1 - α * β ^ 2))
                (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2)))))) := by
  sorry

end OMA.S_arxiv_1802_07309
