import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Expected phase-alignment score of a complex Gaussian sample covariance matrix

Source: https://mathoverflow.net/questions/492230

The inputs are independent standard circular complex normal observations with deterministic
nonnegative edge weights. Positive sample normalization does not affect the Gram phases.
The finite approximation uses uniform order-statistic spacings and independent angular bins
for each normalized Gaussian row, followed by maximization on a phase grid. With m+1 samples,
its stated error tends to zero as J and K increase, determining the expected optimum.
-/

namespace OMA.S_mo_492230
open Finset
noncomputable section

/-- An undirected edge is represented by increasing endpoint indices. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def score {n : ℕ} (w φ : Edge n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ e : Edge n, w e * Real.cos (φ e - θ e.val.1 + θ e.val.2)

def inBox {n : ℕ} (θ : Fin n→ℝ) : Prop :=
  ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi

def best {n : ℕ} (w φ : Edge n → ℝ) : ℝ :=
  sSup {v | ∃ θ : Fin n → ℝ, inBox θ ∧ score w φ θ = v}

def meshAngle (K : ℕ) (j : Fin (K+1)) : ℝ :=
  -Real.pi+2*Real.pi*(j.val:ℝ)/(K:ℝ)

def meshBest {n : ℕ} (K : ℕ) (w φ : Edge n→ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun g : Fin n → Fin (K+1) => score w φ (fun i=>meshAngle K (g i)))

end
end OMA.S_mo_492230

namespace OMA.S_mo_492230
open MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate
noncomputable section

abbrev Sample (n m : ℕ) := Fin n → Fin m → ℝ × ℝ

def law (n m : ℕ) : Measure (Sample n m) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m =>
    (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))

def gramPhase {n m : ℕ} (u : Fin n → Fin m → ℂ) (e : Edge n) : ℝ :=
  (∑ j, u e.val.1 j * conj (u e.val.2 j)).arg

def expectedOpt {n : ℕ} (m : ℕ) (w : Edge n → ℝ) : ℝ :=
  ∫ s, best w (gramPhase fun i j => (⟨(s i j).1,(s i j).2⟩ : ℂ)) ∂law n m

/-- Midpoints of J equal subintervals of the unit interval. -/
def mid {J : ℕ} (j : Fin J) : ℝ := ((j.val:ℝ)+1/2)/(J:ℝ)

def cuts {m J : ℕ} (a : Fin m → Fin J) : List ℝ :=
  0 :: ((List.ofFn fun j => mid (a j)).mergeSort) ++ [1]

def gridRow {m J : ℕ} (a : Fin m → Fin J) (b : Fin (m+1) → Fin J) (i : Fin (m+1)) : ℂ :=
  let c := cuts a
  let r := Real.sqrt (c[i.val+1]?.getD 0 - c[i.val]?.getD 0)
  (r:ℂ) * Complex.exp ((2*Real.pi*mid (b i):ℝ)*Complex.I)

abbrev Grids (n m J : ℕ) := (Fin n → Fin m → Fin J) × (Fin n → Fin (m+1) → Fin J)

def quadrature {n : ℕ} (m J K : ℕ) (w : Edge n → ℝ) : ℝ :=
  (∑ g : Grids n m J, meshBest K w (gramPhase (fun i => gridRow (g.1 i) (g.2 i)))) /
    (Fintype.card (Grids n m J) : ℝ)

end
end OMA.S_mo_492230

namespace OMA.S_mo_492230
open Finset

/-- Explicit deterministic approximations to the expected optimized quality coefficient. -/
theorem main : ∀ (n m J K : ℕ), 0 < J → 0 < K → ∀ w : Edge n → ℝ, (∀ e, 0 ≤ w e) →
    |expectedOpt (m+1) w - quadrature m J K w| ≤
      (∑ e, w e) * (8 * Real.sqrt (m+1 : ℕ) *
        (Real.sqrt (((m+1 : ℕ) : ℝ) / (J:ℝ)) + Real.pi / (J:ℝ)) + 2*Real.pi/(K:ℝ)) := by
  sorry

end OMA.S_mo_492230
