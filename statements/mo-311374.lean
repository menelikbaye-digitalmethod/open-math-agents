import Mathlib

/-!
# Singular invariant measures on the cylinder of oriented lines

Source: https://mathoverflow.net/questions/311374

The source asks whether there are singular measures on the cylinder of oriented
lines that are bundleless, finite on compact sets, invariant under integer
translations, and outside its listed family of sums of measures in integer
directions. The theorem states that such a measure exists.

Formalization notes:
* The first coordinate is the angle modulo $2\pi$. Its cosine and sine give the
  unit normal. The second coordinate is the signed line offset.
* Singularity is relative to the product of angular Lebesgue measure and real
  Lebesgue measure. The pencil of lines through a point has measure zero,
  and all compact sets have finite measure, as in conditions (1) and (3).
* Each listed summand is Lebesgue measure weighted by a locally integrable
  nonnegative density of the specified period, placed on the ray direction of
  a nonzero integer vector. A countable series also expresses a finite sum
  by taking all remaining densities to be zero.
-/

open Set MeasureTheory

namespace OMA.S_mo_311374

noncomputable section

abbrev Direction := AddCircle (2 * Real.pi)
abbrev Cylinder := Direction × ℝ

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def pencil (x y : ℝ) : Set Cylinder :=
  {q | q.2 = x * Real.Angle.cos q.1 + y * Real.Angle.sin q.1}

def translate (m n : ℤ) (q : Cylinder) : Cylinder :=
  (q.1, q.2 + (m : ℝ) * Real.Angle.cos q.1 + (n : ℝ) * Real.Angle.sin q.1)

def embedOffset (θ : Direction) (t : ℝ) : Cylinder := (θ, t)

def vectorLength (m n : ℤ) : ℝ := Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)

def listedSum (μ : Measure Cylinder) : Prop :=
  ∃ (m n : ℕ → ℤ) (θ : ℕ → Direction) (f : ℕ → ℝ → ℝ),
    (∀ i, (m i ≠ 0 ∨ n i ≠ 0) ∧
      Real.Angle.cos (θ i) = (m i : ℝ) / vectorLength (m i) (n i) ∧
      Real.Angle.sin (θ i) = (n i : ℝ) / vectorLength (m i) (n i) ∧
      LocallyIntegrable (f i) volume ∧ (∀ᵐ t ∂volume, 0 ≤ f i t) ∧
      Function.Periodic (f i) ((Int.gcd (m i) (n i) : ℝ) / vectorLength (m i) (n i))) ∧
    μ = Measure.sum (fun i =>
      (volume.withDensity (fun t => ENNReal.ofReal (f i t))).map (embedOffset (θ i)))

theorem main : ∃ μ : Measure Cylinder,
    μ.MutuallySingular volume ∧
    (∀ x y : ℝ, μ (pencil x y) = 0) ∧
    (∀ K : Set Cylinder, IsCompact K → μ K < ⊤) ∧
    (∀ m n : ℤ, μ.map (translate m n) = μ) ∧
    ¬ listedSum μ := by
  sorry

end

end OMA.S_mo_311374
