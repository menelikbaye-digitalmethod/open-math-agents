import Mathlib

/-!
# Can any POVM be induced by a quantum instrument?

Source: https://mathoverflow.net/questions/422860

The question: an instrument `I` on a measurable space `(Ω, 𝓕)` and a Hilbert space `H` induces the
POVM `E_I(F) = I(F)^*(Id)`.  *Is that map surjective?  Namely, given a POVM `E`, can we find an
instrument `I` such that `E_I = E`?*  `main` is the affirmative claim, for every complex Hilbert
space `H` (no separability or dimension assumption), every measurable space `Ω` and every POVM `E`.
(The asker's weaker variant for projection-valued measures and the remarks on repeatability are
not formalized: the general POVM question is the question's main claim.)

## Conventions and reading choices

* Mathlib's inner product `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in `y`.
* Mathlib has no trace-class operators on an infinite-dimensional Hilbert space, so they are defined
  here through the classical nuclear characterisation (Schatten; Reed-Simon I, Thm VI.17 ff.):
  `T` is trace class iff `T = ∑ n, |x n⟩⟨y n|` (pointwise convergent series) with
  `∑ n, ‖x n‖ * ‖y n‖ < ∞`, and the trace norm `‖T‖₁` is the least value of that sum (it is
  attained by the Schmidt decomposition).  `HasTraceNormLE T c` says `‖T‖₁ ≤ c`.
* `trace T = ∑' i, ⟪b i, T (b i)⟫` for one fixed Hilbert basis `b` of `H` (for trace-class `T` the
  value does not depend on the basis; for other `T` it is a junk value that is never used: `trace`
  is only applied to trace-class operators, including `E F * ρ` with `ρ` trace class).
* A map on `𝓛₁(H)` is modelled as a function `Φ` on all bounded operators of which only the
  restriction to trace-class operators is constrained (`IsCPOnTraceClass`): it maps trace class to
  trace class, is `ℂ`-linear there, and is completely positive, i.e. for every `n` it sends an
  `n × n` matrix of trace-class operators that is positive as an operator on `H^n` to such a matrix.
  `MatrixPos ρ` says `∑ i j, ⟪v i, ρ i j (v j)⟫` is a nonnegative real for every `v : Fin n → H`.
* Positive-semidefinite operators: Mathlib's `ContinuousLinearMap.IsPositive`.
* POVM (`IsPOVM`): `E F` is positive for measurable `F`, `E univ = 1`, and `E` is countably additive
  in the weak operator topology (the usual, and weakest, notion) on pairwise disjoint measurable
  sequences.  Values on non-measurable sets are unconstrained.
* Instrument (`IsInstrument`), the question's three bullets: each `I F` (`F` measurable) is a
  completely positive map on `𝓛₁(H)`; `I` is countably additive in the strong sense of
  Davies-Lewis / Holevo, i.e. `∑ n, I (F n) ρ` converges to `I (⋃ n, F n) ρ` in trace norm for every
  trace-class `ρ`; `tr (I F ρ) ≤ tr ρ` for positive-semidefinite trace-class `ρ` (stated for real
  parts; both traces are real); `tr (I univ ρ) = tr ρ` for all trace-class `ρ`.
* `E_I = E`, i.e. `I(F)^*(Id) = E F` for the trace duality between `𝓛₁(H)` and `B(H)`, is stated
  as `tr (I F ρ) = tr (E F ρ)` for all measurable `F` and trace-class `ρ`.
-/

namespace OMA.S_mo_422860

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `‖T‖₁ ≤ c`: `T` has a nuclear representation `T v = ∑ n, ⟪y n, v⟫ • x n` with
`∑ n, ‖x n‖ * ‖y n‖ ≤ c`. -/
def HasTraceNormLE (T : H →L[ℂ] H) (c : ℝ) : Prop :=
  ∃ x y : ℕ → H, Summable (fun n => ‖x n‖ * ‖y n‖) ∧ ∑' n, ‖x n‖ * ‖y n‖ ≤ c ∧
    ∀ v : H, HasSum (fun n => ⟪y n, v⟫_ℂ • x n) (T v)

/-- `T` is a trace-class operator. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop := ∃ c : ℝ, HasTraceNormLE T c

/-- The index set of a fixed Hilbert basis of `H`. -/
noncomputable def basisIndex (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Set H := Classical.choose (exists_hilbertBasis ℂ H)

/-- A fixed Hilbert basis of `H`. -/
noncomputable def basis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : HilbertBasis (basisIndex H) ℂ H :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ H))

/-- The trace `∑ i, ⟪b i, T (b i)⟫` (meaningful for trace-class `T`). -/
noncomputable def trace (T : H →L[ℂ] H) : ℂ := ∑' i, ⟪basis H i, T (basis H i)⟫_ℂ

/-- The `n × n` operator matrix `ρ` is positive as an operator on `H^n`. -/
def MatrixPos {n : ℕ} (ρ : Fin n → Fin n → H →L[ℂ] H) : Prop :=
  ∀ v : Fin n → H, ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, ⟪v i, ρ i j (v j)⟫_ℂ = (r : ℂ)

/-- `Φ` restricts to a completely positive linear map of the trace class into itself. -/
def IsCPOnTraceClass (Φ : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  (∀ ρ, IsTraceClass ρ → IsTraceClass (Φ ρ)) ∧
  (∀ ρ σ, IsTraceClass ρ → IsTraceClass σ → Φ (ρ + σ) = Φ ρ + Φ σ) ∧
  (∀ (c : ℂ) ρ, IsTraceClass ρ → Φ (c • ρ) = c • Φ ρ) ∧
  ∀ (n : ℕ) (ρ : Fin n → Fin n → H →L[ℂ] H), (∀ i j, IsTraceClass (ρ i j)) → MatrixPos ρ →
    MatrixPos (fun i j => Φ (ρ i j))

/-- `E` is a positive operator-valued measure on `Ω` with values in `B(H)`. -/
def IsPOVM {Ω : Type*} [MeasurableSpace Ω] (E : Set Ω → H →L[ℂ] H) : Prop :=
  (∀ F, MeasurableSet F → (E F).IsPositive) ∧
  E Set.univ = 1 ∧
  ∀ F : ℕ → Set Ω, (∀ n, MeasurableSet (F n)) → Pairwise (fun m n => Disjoint (F m) (F n)) →
    ∀ x y : H, HasSum (fun n => ⟪x, E (F n) y⟫_ℂ) ⟪x, E (⋃ n, F n) y⟫_ℂ

/-- `I` is a quantum instrument on `Ω` acting on the trace class of `H`. -/
def IsInstrument {Ω : Type*} [MeasurableSpace Ω]
    (I : Set Ω → (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  (∀ F, MeasurableSet F → IsCPOnTraceClass (I F)) ∧
  (∀ F : ℕ → Set Ω, (∀ n, MeasurableSet (F n)) → Pairwise (fun m n => Disjoint (F m) (F n)) →
    ∀ ρ, IsTraceClass ρ → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      HasTraceNormLE (I (⋃ n, F n) ρ - ∑ n ∈ Finset.range N, I (F n) ρ) ε) ∧
  (∀ F, MeasurableSet F → ∀ ρ, IsTraceClass ρ → ρ.IsPositive →
    (trace (I F ρ)).re ≤ (trace ρ).re) ∧
  ∀ ρ, IsTraceClass ρ → trace (I Set.univ ρ) = trace ρ

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Type*) [MeasurableSpace Ω] (E : Set Ω → H →L[ℂ] H), IsPOVM E →
    ∃ I : Set Ω → (H →L[ℂ] H) → (H →L[ℂ] H), IsInstrument I ∧
      ∀ F, MeasurableSet F → ∀ ρ, IsTraceClass ρ → trace (I F ρ) = trace (E F * ρ) := by
  sorry

end OMA.S_mo_422860
