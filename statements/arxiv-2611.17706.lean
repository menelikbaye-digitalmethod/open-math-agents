import Mathlib

namespace OMA.S_arxiv_2611_17706

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

abbrev QuadraticDatum := Σ d : ℕ, DirichletCharacter ℚ d

/-- The primitive quadratic characters underlying an even Teichmüller
twist, with the exceptional trivial-zero family removed at twist one. -/
def InFamily (p i : ℕ) (θ : QuadraticDatum) : Prop :=
  0 < θ.1 ∧ Nat.Coprime θ.1 p ∧ θ.2.IsPrimitive ∧
    θ.2 ≠ 1 ∧ θ.2 * θ.2 = 1 ∧
    θ.2 (-1) = (-1 : ℚ) ^ i ∧ (i = 1 → θ.2 (p : ZMod θ.1) ≠ 1)

/-- The disjoint union of the coefficient spaces (p Z_p)^d. -/
abbrev Distinguished (p : ℕ) [Fact p.Prime] :=
  Σ d : ℕ, Fin d → {a : ℤ_[p] // ‖a‖ < 1}

local instance (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] := borel ℤ_[p]

local instance (p : ℕ) [Fact p.Prime] : MeasurableSpace (Distinguished p) :=
  borel (Distinguished p)

def polynomial {p : ℕ} [Fact p.Prime] (P : Distinguished p) : Polynomial ℤ_[p] :=
  Polynomial.X ^ P.1 +
    ∑ j : Fin P.1, Polynomial.C (P.2 j).val * Polynomial.X ^ j.val

/-- The generalized Bernoulli formula for the value of L(1-k, θ). -/
def dirichletValue (θ : QuadraticDatum) (k : ℕ) : ℚ :=
  -((θ.1 : ℚ) ^ (k - 1) / k) *
    ∑ a ∈ Finset.Icc 1 θ.1,
      θ.2 (a : ZMod θ.1) * (Polynomial.bernoulli k).eval ((a : ℚ) / θ.1)

def interpolationPoint (p d k : ℕ) [Fact p.Prime] : ℚ_[p] :=
  (1 + (d : ℚ_[p]) * (p : ℚ_[p])) ^ (1 - (k : ℤ)) - 1

/-- Proposition 7.1 supplies a sequence of interpolation values for the
Iwasawa power series of the twist. These points accumulate inside the disk. -/
def IsIwasawaSeries {p : ℕ} [Fact p.Prime] (i : ℕ) (θ : QuadraticDatum)
    (F : PowerSeries ℤ_[p]) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let k := i + m * (p - 1)
    let x := interpolationPoint p θ.1 k
    HasSum (fun j : ℕ => ((PowerSeries.coeff j F : ℤ_[p]) : ℚ_[p]) * x ^ j)
      (((1 - θ.2 (p : ZMod θ.1) * (p : ℚ) ^ (k - 1)) * dirichletValue θ k : ℚ) : ℚ_[p])

def IsCharacterPolynomial {p : ℕ} [Fact p.Prime] (i : ℕ) (θ : QuadraticDatum)
    (P : Distinguished p) : Prop :=
  ∃ F U : PowerSeries ℤ_[p], IsIwasawaSeries i θ F ∧ IsUnit U ∧
    F = (polynomial P : PowerSeries ℤ_[p]) * U

abbrev MatrixEntries (p n : ℕ) [Fact p.Prime] := Fin n × Fin n → ℤ_[p]

def IsMatrixPolynomial {p n : ℕ} [Fact p.Prime] (a : MatrixEntries p n)
    (P : Distinguished p) : Prop :=
  let A : Matrix (Fin n) (Fin n) ℤ_[p] := fun i j => a (i, j)
  ∃ Q : Polynomial ℤ_[p], IsUnit (Q.coeff 0) ∧ A.charpoly = polynomial P * Q

structure MatrixLimit (p : ℕ) [Fact p.Prime] where
  haar : Measure ℤ_[p]
  haar_invariant : haar.IsAddHaarMeasure
  haar_probability : IsProbabilityMeasure haar
  factor : (n : ℕ) → MatrixEntries p n → Distinguished p
  factor_measurable : ∀ n, Measurable (factor n)
  factor_spec : ∀ n a, IsMatrixPolynomial a (factor n a)
  law : Measure (Distinguished p)
  law_probability : IsProbabilityMeasure law
  weak_limit : ∀ Φ : BoundedContinuousFunction (Distinguished p) ℝ,
    Tendsto (fun n : ℕ =>
      ∫ a : MatrixEntries p n, Φ (factor n a) ∂(Measure.pi (fun _ : Fin n × Fin n => haar)))
      atTop (𝓝 (∫ P, Φ P ∂law))

def average (F : Finset QuadraticDatum) (f : QuadraticDatum → ℝ) : ℝ :=
  (∑ θ ∈ F, f θ) / (F.card : ℝ)

def HasNegligibleTail {p : ℕ} [Fact p.Prime] (pFamily : Set QuadraticDatum)
    (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p) : Prop :=
  ∀ B ⊆ pFamily,
    Tendsto (fun D => average (F D) (B.indicator (fun _ => 1))) atTop (𝓝 (0 : ℝ)) →
    ∀ k : ℕ, Tendsto (fun D =>
      average (F D) (B.indicator (fun θ => ((P θ).1 : ℝ) ^ k))) atTop (𝓝 (0 : ℝ))

/-- Knospe, Shen and Van Peski, Conjectures 1 and 2. The distinguished
polynomials converge weakly to the random-matrix law and negligible
conductor-density subsets contribute vanishing degree moments. -/
theorem main :
    ∀ (p : ℕ) (hp : Fact p.Prime),
      letI := hp
      2 < p →
      ∃ M : MatrixLimit p, ∀ i : ℕ, i < p - 1 →
        ∃ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
          (∀ D θ, θ ∈ F D ↔ InFamily p i θ ∧ θ.1 ≤ D) ∧
          (∀ θ, InFamily p i θ → IsCharacterPolynomial i θ (P θ)) ∧
          (∀ Φ : BoundedContinuousFunction (Distinguished p) ℝ,
            Tendsto (fun D => average (F D) (fun θ => Φ (P θ))) atTop
              (𝓝 (∫ Q, Φ Q ∂M.law))) ∧
          HasNegligibleTail {θ | InFamily p i θ} F P := by
  sorry

end

end OMA.S_arxiv_2611_17706
