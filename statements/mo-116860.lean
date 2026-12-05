import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Spectrum of the Normal Operator associated to compact supported spectral measures

Source: https://mathoverflow.net/questions/116860

Let `H` be a complex Hilbert space and `E : Σ → L(H)` be a compactly supported spectral measure on
the Borel σ-algebra `Σ` of `ℂ`. For the bounded normal operator `A = ∫ id dE ∈ L(H)`, prove that
`E (spectrum ℂ A) = 1`.
-/

namespace OMA.S_mo_116860

/-- A Borel spectral measure on `ℂ` taking orthogonal projection values on a complex Hilbert space `H`. -/
structure SpectralMeasure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  meas : Set ℂ → (H →L[ℂ] H)
  empty : meas ∅ = 0
  univ : meas Set.univ = 1
  selfAdjoint : ∀ s, MeasurableSet s → IsSelfAdjoint (meas s)
  inter : ∀ s t, MeasurableSet s → MeasurableSet t → meas (s ∩ t) = meas s * meas t
  countable_union : ∀ (f : ℕ → Set ℂ), (∀ n, MeasurableSet (f n)) →
    Pairwise (fun m n => Disjoint (f m) (f n)) →
    ∀ x : H, HasSum (fun n => meas (f n) x) (meas (⋃ n, f n) x)

/-- Characterization of `A = ∫ id_ℂ dE` via uniform norm-approximation by simple-function
integrals on compact supports of `E`. -/
def IsSpectralIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : SpectralMeasure H) (A : H →L[ℂ] H) : Prop :=
  ∀ (K : Set ℂ), IsCompact K → E.meas Kᶜ = 0 →
    ∀ (ε : ℝ), 0 < ε →
      ∀ (m : ℕ) (B : Fin m → Set ℂ) (c : Fin m → ℂ),
        (∀ i, MeasurableSet (B i)) →
        Pairwise (fun i j => Disjoint (B i) (B j)) →
        (K ⊆ ⋃ i, B i) →
        (∀ i, ∀ z ∈ B i ∩ K, ‖z - c i‖ ≤ ε) →
        ‖A - ∑ i : Fin m, c i • E.meas (B i)‖ ≤ ε

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (E : SpectralMeasure H) (A : H →L[ℂ] H),
      (∃ K : Set ℂ, IsCompact K ∧ E.meas Kᶜ = 0) →
      IsSpectralIntegral E A →
      E.meas (spectrum ℂ A) = 1 := by
  sorry

end OMA.S_mo_116860
