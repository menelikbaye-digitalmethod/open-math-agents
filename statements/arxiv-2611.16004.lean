import Mathlib

namespace OMA.S_arxiv_2611_16004

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

structure CauchyData where
  position : ℝ → ℝ
  spatialDerivative : ℝ → ℝ
  velocity : ℝ → ℝ

def UniformlyLocalL2 (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧
    ∀ x : ℝ, (∫⁻ y in Icc (x - 1) (x + 1), ENNReal.ofReal (f y ^ 2)) ≤ B

def IsEnergyData (D : CauchyData) : Prop :=
  UniformlyLocalL2 D.position ∧ UniformlyLocalL2 D.spatialDerivative ∧
  UniformlyLocalL2 D.velocity ∧
  ∀ x y : ℝ, D.position y - D.position x = ∫ z in x..y, D.spatialDerivative z

def nonlinearity (p a v : ℝ) : ℝ :=
  |v| ^ (p - 1) * v * (Real.log (v ^ 2 + 2)) ^ a

abbrev Solution := ℝ × ℝ → ℝ

def influenceDomain (T : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 < T z.1}

/-- The continuous energy solution given by the d'Alembert–Duhamel equation. -/
def Solves (p a : ℝ) (D : CauchyData) (T : ℝ → ℝ) (u : Solution) : Prop :=
  LipschitzWith 1 T ∧ (∀ x : ℝ, 0 < T x) ∧ ContinuousOn u (influenceDomain T) ∧
  ∀ (x t : ℝ), 0 ≤ t → t < T x →
    u (x, t) = (D.position (x - t) + D.position (x + t)) / 2 +
      (∫ y in (x - t)..(x + t), D.velocity y) / 2 +
      (∫ τ in (0 : ℝ)..t,
        ∫ y in (x - (t - τ))..(x + (t - τ)), nonlinearity p a (u (y, τ))) / 2

def IsBlowupSolution (p a : ℝ) (D : CauchyData) (T : ℝ → ℝ) (u : Solution) : Prop :=
  Solves p a D T u ∧
    ∀ (T' : ℝ → ℝ) (u' : Solution), Solves p a D T' u' →
      (∀ x, T x ≤ T' x) → EqOn u' u (influenceDomain T) → T' = T

def IsCharacteristic (T : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ¬ ∃ (δ t₀ : ℝ), 0 < δ ∧ δ < 1 ∧ 0 ≤ t₀ ∧ t₀ < T x₀ ∧
    ∀ x t : ℝ, t₀ ≤ t → t < T x₀ - δ * |x - x₀| → t < T x

def dataNorm (D : CauchyData) (x₀ T₀ : ℝ) : ℝ :=
  Real.sqrt (∫ x in Ioo (x₀ - T₀) (x₀ + T₀),
    D.position x ^ 2 + D.spatialDerivative x ^ 2 + D.velocity x ^ 2)

/-- Spatial and time derivatives obtained by differentiating the two cone endpoints. -/
def solutionDerivatives (p a : ℝ) (D : CauchyData) (u : Solution) (x t : ℝ) : ℝ × ℝ :=
  let left := (D.spatialDerivative (x - t) - D.velocity (x - t) -
    ∫ τ in (0 : ℝ)..t, nonlinearity p a (u (x - (t - τ), τ))) / 2
  let right := (D.spatialDerivative (x + t) + D.velocity (x + t) +
    ∫ τ in (0 : ℝ)..t, nonlinearity p a (u (x + (t - τ), τ))) / 2
  (left + right, right - left)

def similarityScale (p a s : ℝ) : ℝ :=
  Real.exp (2 * s / (p - 1)) * s ^ (-a / (p - 1))

/-- The similarity profile, its spatial derivative and its time derivative. -/
def similarityState (p a : ℝ) (D : CauchyData) (u : Solution)
    (x₀ T₀ s y : ℝ) : ℝ × ℝ × ℝ :=
  let radius := Real.exp (-s)
  let x := x₀ + y * radius
  let t := T₀ - radius
  let φ := similarityScale p a s
  let w := u (x, t) / φ
  let (ux, ut) := solutionDerivatives p a D u x t
  (w, radius * ux / φ,
    radius * (ut - y * ux) / φ - (2 / (p - 1) - a / ((p - 1) * s)) * w)

def similarityWeight (p y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ (2 / (p - 1))

def quadraticDensity (p c d : ℝ) (state : ℝ × ℝ × ℝ) (y : ℝ) : ℝ :=
  (c * (state.2.1 ^ 2 * (1 - y ^ 2) + state.2.2 ^ 2) + d * state.1 ^ 2) *
    similarityWeight p y

def nonlinearDensity (p a s w y : ℝ) : ℝ :=
  |w| ^ (p + 1) * (Real.log (2 + (similarityScale p a s * w) ^ 2)) ^ a /
    s ^ a * similarityWeight p y

def HasEnergyBounds (p a : ℝ) (D : CauchyData) (u : Solution)
    (x₀ T₀ K : ℝ) : Prop :=
  let state := similarityState p a D u x₀ T₀
  let interval := Ioo (-1 : ℝ) 1
  let nonlinear := fun s y => nonlinearDensity p a s (state s y).1 y
  (∀ s ≥ 2 - Real.log T₀,
    let total := fun y => quadraticDensity p 1 1 (state s y) y + nonlinear s y
    IntegrableOn total interval ∧ (∫ y in interval, total y) ≤ K) ∧
  ∃ E : ℝ, 0 ≤ E ∧
    Tendsto (fun s =>
      ∫ y in interval, quadraticDensity p (1 / 2) ((p + 1) / (p - 1) ^ 2) (state s y) y)
      atTop (𝓝 ((p + 1) / (p - 1) * E)) ∧
    Tendsto (fun s => ∫ y in interval, nonlinear s y)
      atTop (𝓝 ((2 * p + 2) / (p - 1) * E))

/-- The characteristic-point blow-up bound and both limits in Hamza–Zaag, Theorem 1. -/
theorem main :
    ∀ (p a : ℝ), 1 < p → a < 0 →
      ∃ Tstar : ℝ, 0 < Tstar ∧ Tstar < 1 ∧
        ∀ T₀ : ℝ, 0 < T₀ → T₀ ≤ Tstar → ∀ N : ℝ, 0 ≤ N →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : CauchyData) (T : ℝ → ℝ)
              (u : Solution) (x₀ : ℝ),
            IsEnergyData D → IsBlowupSolution p a D T u →
            IsCharacteristic T x₀ → T x₀ = T₀ → dataNorm D x₀ T₀ = N →
            HasEnergyBounds p a D u x₀ T₀ K := by
  sorry

end

end OMA.S_arxiv_2611_16004
