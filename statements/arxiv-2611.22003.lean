import Mathlib

namespace OMA.S_arxiv_2611_22003

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev L2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

/-- Euclidean frequency in the Fourier convention with a factor of 2π. -/
def frequency {n : ℕ} (ξ : Space n) : ℝ :=
  2 * Real.pi * ‖ξ‖

def power (n : ℕ) (s : ℝ) : ℝ := 4 * s / n

def pair {n : ℕ} (u : L2 n) (φ : SchwartzMap (Space n) ℂ) : ℂ :=
  ∫ x : Space n, u x * star (φ x)

def fractionalPair {n : ℕ} (s : ℝ) (u : L2 n) (φ : SchwartzMap (Space n) ℂ) : ℂ :=
  ∫ ξ : Space n, ((frequency ξ ^ (2 * s) : ℝ) : ℂ) * (𝓕 u) ξ * star ((𝓕 φ) ξ)

def nonlinearPair {n : ℕ} (s : ℝ) (u : L2 n) (φ : SchwartzMap (Space n) ℂ) : ℂ :=
  ∫ x : Space n, ((‖u x‖ ^ power n s : ℝ) : ℂ) * u x * star (φ x)

def energy {n : ℕ} (s : ℝ) (u : L2 n) : ℝ :=
  (1 / 2) * (∫ ξ : Space n, frequency ξ ^ (2 * s) * ‖(𝓕 u) ξ‖ ^ 2) -
    (1 / (power n s + 2)) * (∫ x : Space n, ‖u x‖ ^ (power n s + 2))

def IsRadial {n : ℕ} (u : L2 n) : Prop :=
  ∃ f : ℝ → ℂ, ∀ᵐ x : Space n ∂volume, u x = f ‖x‖

def IsBesselLift {n : ℕ} (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : L2 n) (v : Lp ℂ p (volume : Measure (Space n))) : Prop :=
  TemperedDistribution.besselPotential (Space n) ℂ s (u : 𝓢'(Space n, ℂ)) =
    (v : 𝓢'(Space n, ℂ))

def lifespan (backward forward : ℝ≥0∞) : Set ℝ :=
  {t | ENNReal.ofReal (-t) < backward ∧ ENNReal.ofReal t < forward}

/-- The local Bessel-potential Strichartz condition with the indices from
the energy-space well-posedness theorem. -/
def HasLocalStrichartz {n : ℕ} (s : ℝ) (I : Set ℝ) (u : ℝ → L2 n) : Prop :=
  let γ : ℝ := 2 * ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s)
  let ρ : ℝ≥0∞ := ENNReal.ofReal (2 * n * ((n : ℝ) + 2 * s) / ((n : ℝ) ^ 2 + 4 * s ^ 2))
  ∃ hρ : Fact (1 ≤ ρ),
    letI := hρ
    ∀ a b : ℝ, Icc a b ⊆ I →
      ∃ v : ℝ → Lp ℂ ρ (volume : Measure (Space n)),
        (∀ᵐ t ∂(volume.restrict (Icc a b)), IsBesselLift s (u t) (v t)) ∧
        MemLp v (ENNReal.ofReal γ) (volume.restrict (Icc a b))

def IsSolution {n : ℕ} (s regularity : ℝ) (energyClass : Bool)
    (I : Set ℝ) (u : ℝ → L2 n) : Prop :=
  (∃ v : ℝ → L2 n, ContinuousOn v I ∧ ∀ t ∈ I, IsBesselLift regularity (u t) (v t)) ∧
  (∀ t ∈ I, IsRadial (u t)) ∧
  (∀ t ∈ I, ∀ φ : SchwartzMap (Space n) ℂ,
    HasDerivAt (fun r => pair (u r) φ)
      (-Complex.I * (fractionalPair s (u t) φ - nonlinearPair s (u t) φ)) t) ∧
  (energyClass = true → HasLocalStrichartz s I u)

def IsMaximalSolution {n : ℕ} (s regularity : ℝ) (energyClass : Bool)
    (backward forward : ℝ≥0∞) (u : ℝ → L2 n) : Prop :=
  0 < backward ∧ 0 < forward ∧ IsSolution s regularity energyClass (lifespan backward forward) u ∧
  ∀ (b' f' : ℝ≥0∞) (v : ℝ → L2 n), backward ≤ b' → forward ≤ f' →
    Set.EqOn u v (lifespan backward forward) → IsSolution s regularity energyClass (lifespan b' f') v →
    b' = backward ∧ f' = forward

def HasFiniteLifespan (backward forward : ℝ≥0∞) : Prop :=
  backward < ⊤ ∧ forward < ⊤

def SobolevDiverges {n : ℕ} (s : ℝ) (backward forward : ℝ≥0∞) (u : ℝ → L2 n) : Prop :=
  let I := lifespan backward forward
  ∃ v : ℝ → L2 n, (∀ t ∈ I, IsBesselLift s (u t) (v t)) ∧
    Tendsto (fun t => ‖v t‖) (𝓝[I] (-backward.toReal)) atTop ∧
    Tendsto (fun t => ‖v t‖) (𝓝[I] forward.toReal) atTop

def IsStationary {n : ℕ} (s ω : ℝ) (f : L2 n) : Prop :=
  (∃ v : L2 n, IsBesselLift s f v) ∧
  ∀ φ : SchwartzMap (Space n) ℂ, fractionalPair s f φ + (ω : ℂ) * pair f φ =
    nonlinearPair s f φ

def action {n : ℕ} (s ω : ℝ) (f : L2 n) : ℝ :=
  energy s f + ω / 2 * ‖f‖ ^ 2

def IsPositiveGroundState {n : ℕ} (s ω : ℝ) (f : L2 n) : Prop :=
  IsRadial f ∧ (∀ᵐ x : Space n ∂volume, (f x).im = 0 ∧ 0 < (f x).re) ∧
  IsStationary s ω f ∧
  ∀ g : L2 n, g ≠ 0 → IsStationary s ω g → action s ω f ≤ action s ω g

def energyThreshold (n : ℕ) : ℝ := n / (2 * (n : ℝ) - 1)

/-- Finite-time blow-up in the strong and energy classes, and strong
instability of the positive radial ground-state standing waves. -/
theorem main :
    (∀ (n : ℕ) (s : ℝ), 2 ≤ n → 1 / 2 < s → s < 1 →
      ∀ (b f : ℝ≥0∞) (u : ℝ → L2 n), IsMaximalSolution s (2 * s) false b f u →
        energy s (u 0) < 0 → HasFiniteLifespan b f) ∧
    (∀ (n : ℕ) (s : ℝ), 2 ≤ n → energyThreshold n ≤ s → s < 1 →
      ∀ (b f : ℝ≥0∞) (u : ℝ → L2 n), IsMaximalSolution s s true b f u →
        energy s (u 0) < 0 → HasFiniteLifespan b f ∧ SobolevDiverges s b f u) ∧
    (∀ (n : ℕ) (s ω : ℝ), 2 ≤ n → energyThreshold n ≤ s → s < 1 → 0 < ω →
      ∀ Q : L2 n, IsPositiveGroundState s ω Q → ∀ ε : ℝ, 0 < ε →
        ∃ (b f : ℝ≥0∞) (u : ℝ → L2 n) (v : L2 n),
          IsMaximalSolution s s true b f u ∧ IsBesselLift s (u 0 - Q) v ∧
            ‖v‖ < ε ∧ HasFiniteLifespan b f ∧ SobolevDiverges s b f u) := by
  sorry

end

end OMA.S_arxiv_2611_22003
