import Mathlib

namespace OMA.S_arxiv_2611_12862

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

abbrev Mode := Fin 3 → ℤ
abbrev Vector := Fin 3 → ℂ
abbrev Field := Mode → Vector
abbrev Path := ℝ → Field

def modeSquare (k : Mode) : ℕ :=
  ∑ i, (k i).natAbs ^ 2

def amplitudeSquare (v : Vector) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

def modeDot (k : Mode) (v : Vector) : ℂ :=
  ∑ i, (k i : ℂ) * v i

def modeCross (k : Mode) (v : Vector) : Vector :=
  ![(k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1,
    (k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2,
    (k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0]

def Admissible (u : Field) : Prop :=
  u 0 = 0 ∧ ∀ k : Mode, modeDot k (u k) = 0 ∧ u (-k) = fun i => star (u k i)

def spectralEnergy (weight : ℕ → ℝ) (u : Field) : ℝ≥0∞ :=
  ∑' k : {k : Mode // k ≠ 0},
    ENNReal.ofReal (weight (modeSquare k.val) * amplitudeSquare (u k.val))

def sobolevEnergy (s : ℝ) (u : Field) : ℝ≥0∞ :=
  spectralEnergy (fun j => (j : ℝ) ^ s) u

/-- The orthogonal Leray multiplier on the nonzero Fourier modes. -/
def leray (k : Mode) (v : Vector) : Vector :=
  fun i => v i - (k i : ℂ) * modeDot k v / modeSquare k

/-- The viscous, odd-viscous, projected quadratic and steady-force terms on one mode. -/
def modeRhs (ν α : ℝ) (f u : Field) (k : Mode) : Vector :=
  (-(ν : ℂ) * (modeSquare k : ℂ)) • u k -
  ((α : ℂ) * (k 2 : ℂ)) • modeCross k (u k) -
  Complex.I • leray k (∑' l : Mode, modeDot k (u l) • u (k - l)) + f k

def ContinuousSobolev (s : ℝ) (D : Set ℝ) (u : Path) : Prop :=
  ∀ t ∈ D, sobolevEnergy s (u t) < ⊤ ∧
    Tendsto (fun τ => sobolevEnergy s (u τ - u t)) (𝓝[D] t) (𝓝 0)

def HasStrongSolution (ν α : ℝ) (v f : Field) (u : Path) : Prop :=
  ContinuousSobolev 2 (Ici 0) u ∧
  (∀ t ≥ 0, Admissible (u t)) ∧ u 0 = v ∧
  (∀ T ≥ 0, (∫⁻ t in Icc 0 T, sobolevEnergy 3 (u t)) < ⊤) ∧
  ∀ t ≥ 0, ∀ k : Mode, k ≠ 0 →
    IntervalIntegrable (fun τ => modeRhs ν α f (u τ) k) volume 0 t ∧
    u t k = v k + ∫ τ in 0..t, modeRhs ν α f (u τ) k

def physicalField (u : Path) (tx : ℝ × (Fin 3 → ℝ)) : Vector :=
  ∑' k : Mode, Complex.exp
    (Complex.I * ∑ i, (k i : ℂ) * (tx.2 i : ℂ)) • u tx.1 k

def GlobalConclusion (ν α : ℝ) (v f : Field) (u : Path) : Prop :=
  HasStrongSolution ν α v f u ∧
    (∀ other : Path, HasStrongSolution ν α v f other → EqOn u other (Ici 0)) ∧
    (∃ C : ℝ≥0, ∀ t ≥ 0, sobolevEnergy 1 (u t) + sobolevEnergy 2 (u t) ≤ (C : ℝ≥0∞)) ∧
    (∀ h ≥ 0, ∃ C : ℝ≥0, ∀ t ≥ 0,
      (∫⁻ τ in Icc t (t + h), sobolevEnergy 3 (u τ)) ≤ (C : ℝ≥0∞)) ∧
    (f = 0 →
      (∀ s ≥ 2, sobolevEnergy s v < ⊤ →
        ContinuousSobolev s (Ici 0) u ∧
          ∀ T ≥ 0, (∫⁻ t in Icc 0 T, sobolevEnergy (s + 1) (u t)) < ⊤) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (physicalField u) (Ioi 0 ×ˢ Set.univ))

/-- A sufficient dimensionless threshold, uniform in both data and steady force. -/
def IsSufficient (M F R : ℝ≥0) : Prop :=
  ∀ (ν α : ℝ), 0 < ν → (R : ℝ) ≤ |α| / ν →
    ∀ v f : Field, Admissible v → Admissible f →
      sobolevEnergy 2 v ≤ ENNReal.ofReal (((M : ℝ) * ν) ^ 2) →
      sobolevEnergy 2 f ≤ ENNReal.ofReal (((F : ℝ) * ν ^ 2) ^ 2) →
      ∃ u : Path, GlobalConclusion ν α v f u

def UniformThreshold : Prop :=
  ∀ M F : ℝ≥0, ∃ R : ℝ≥0, IsSufficient M F R

def FixedForceBound : Prop :=
  ∀ (F : ℝ≥0) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ≥0, ∃ R : ℝ≥0,
      IsSufficient M F R ∧ (R : ℝ) ≤ C * (1 + (M : ℝ)) ^ ((9876 : ℝ) / 719 + ε)

def LargeForceBound : Prop :=
  ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 0 < R₀ ∧ ∀ M F : ℝ≥0,
    let X := Real.exp (Real.exp 1) + (M : ℝ)
    let R := X + (F : ℝ)
    let U := X ^ ((1719 : ℝ) / 719)
    max R₀ (X ^ (24 : ℕ)) ≤ R → ∃ threshold : ℝ≥0,
      IsSufficient M F threshold ∧
        (threshold : ℝ) ≤ C * U * R ^ (3 : ℕ) *
          Real.exp (C₀ * Real.log R / Real.log (Real.log R))

/-- Integer numerators of the first thirty-two metric weights in Section 19.1. -/
def metricNumerators : List ℕ :=
  [1000, 1569, 2042, 2462, 2847, 3205, 3543, 3864, 4171, 4467, 4752,
    5029, 5297, 5559, 5814, 6063, 6307, 6545, 6779, 7009, 7235, 7457,
    7676, 7891, 8103, 8313, 8519, 8723, 8924, 9123, 9319, 9514]

def metricWeight (j : ℕ) : ℝ :=
  if j ≤ 32 then (((metricNumerators[j - 1]?).getD 0 : ℕ) : ℝ) / 1000
  else (29 : ℝ) * j / 100 + (117 : ℝ) / 500

def scaledPath (ν s : ℝ) (u : Path) (τ : ℝ) : Field :=
  ((ν * s : ℝ) : ℂ)⁻¹ • u (τ / ν)

def weightedDissipation (w : Field) : ℝ≥0∞ :=
  spectralEnergy (fun j => j * metricWeight j) w

def UnforcedBall : Prop :=
  let s := (97 : ℝ) / 40
  ∀ (ν α : ℝ), 0 < ν → ∀ v : Field, Admissible v →
    sobolevEnergy 2 v ≤ ENNReal.ofReal ((ν * s) ^ 2) →
    ∃ u : Path, GlobalConclusion ν α v 0 u ∧
      (∀ τ ≥ 0, spectralEnergy metricWeight (scaledPath ν s u τ) ≤ 1) ∧
      (∫⁻ τ in Ici 0, weightedDissipation (scaledPath ν s u τ)) ≤ 100000

/-- The independent normalized caps, and the dissipation bound on unit windows. -/
def forcedRows : List (ℕ × ℕ × ℕ) :=
  [(419650, 419650, 850), (425500, 382950, 294), (434000, 347200, 468),
    (442000, 309400, 320), (458500, 229250, 808), (478500, 119625, 355),
    (489500, 48950, 124)]

def ForcedRectangles : Prop :=
  ∀ row ∈ forcedRows,
    let s := (row.1 : ℝ) / 208013
    let forceCap := (row.2.1 : ℝ) / 208013
    ∀ (ν α : ℝ), 0 < ν → ∀ v f : Field, Admissible v → Admissible f →
      sobolevEnergy 2 v ≤ ENNReal.ofReal ((ν * s) ^ 2) →
      sobolevEnergy 2 f ≤ ENNReal.ofReal ((ν ^ 2 * forceCap) ^ 2) →
      ∃ u : Path, GlobalConclusion ν α v f u ∧
        ∀ t ≥ 0, (∫⁻ τ in Icc t (t + 1), weightedDissipation (scaledPath ν s u τ)) ≤
          (row.2.2 : ℝ≥0∞)

/-- Theorems 1.1–1.3 on global regularity with odd viscosity on the cubic three-torus. -/
theorem main :
    UniformThreshold ∧ FixedForceBound ∧ LargeForceBound ∧ UnforcedBall ∧ ForcedRectangles := by
  sorry

end

end OMA.S_arxiv_2611_12862
