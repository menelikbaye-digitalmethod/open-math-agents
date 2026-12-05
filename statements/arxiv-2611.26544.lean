import Mathlib

namespace OMA.S_arxiv_2611_26544

open Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators ContDiff

abbrev Time := ℝ≥0
abbrev Coefficient := Time → ℝ → ℝ → ℝ
abbrev Field (Ω : Type) := Time → ℝ → Ω → ℝ

structure Rectangle where
  start : Time
  stop : Time
  left : ℝ
  right : ℝ

def Rectangle.domain (r : Rectangle) : Set (Time × ℝ) :=
  Set.Ioc r.start r.stop ×ˢ Set.Ioc r.left r.right

noncomputable def overlap (r s : Rectangle) : ℝ :=
  max 0 ((min r.stop s.stop : ℝ) - (max r.start s.start : ℝ)) *
    max 0 (min r.right s.right - max r.left s.left)

noncomputable def timeVolume : Measure Time :=
  Measure.map Real.toNNReal ((volume : Measure ℝ).restrict (Set.Ici 0))

/-- White noise on bounded rectangles, with intensity given by time and space Lebesgue measure. -/
def IsWhiteNoise {Ω : Type} [a : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration Time a) (W : Rectangle → Ω → ℝ) : Prop :=
  (∀ r, @Measurable Ω ℝ (F r.stop) inferInstance (W r)) ∧
  (∀ (n : ℕ) (r : Fin n → Rectangle) (c : Fin n → ℝ),
    (∫ sample, Complex.exp (Complex.I * ↑(∑ i, c i * W (r i) sample)) ∂μ) =
      Complex.exp ↑(-(∑ i, ∑ j, c i * c j * overlap (r i) (r j)) / 2)) ∧
  ∀ (t : Time) (n : ℕ) (r : Fin n → Rectangle),
    (∀ i, t ≤ (r i).start) →
      ProbabilityTheory.Indep (F t)
        (MeasurableSpace.comap (fun sample i => W (r i) sample) inferInstance) μ

def VanishesInProbability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => μ {sample | ε < X n sample}) atTop (𝓝 0)

noncomputable def energy {Ω : Type} (u : Field Ω) (sample : Ω) : ℝ≥0∞ :=
  ∫⁻ t, (∫⁻ x : ℝ, ENNReal.ofReal (u t x sample ^ 2)) ∂timeVolume

/-- The local Walsh integral as the limit of bounded predictable rectangle integrals. -/
def HasWalshIntegral {Ω : Type} [a : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration Time a) (W : Rectangle → Ω → ℝ) (g : Field Ω) (Y : Ω → ℝ) : Prop :=
  (∀ᵐ sample ∂μ, energy g sample < ⊤) ∧
  ∃ (n : ℕ → ℕ) (r : (m : ℕ) → Fin (n m) → Rectangle)
    (c : (m : ℕ) → Fin (n m) → Ω → ℝ),
    (∀ m i, @Measurable Ω ℝ (F (r m i).start) inferInstance (c m i) ∧
      ∃ B : ℝ, ∀ sample, |c m i sample| ≤ B) ∧
    VanishesInProbability μ (fun m sample => energy
      (fun t x w => (∑ i, (r m i).domain.indicator (fun _ => c m i w) (t, x)) -
        g t x w) sample) ∧
    VanishesInProbability μ (fun m sample =>
      ENNReal.ofReal |(∑ i, c m i sample * W (r m i) sample) - Y sample|)

def Tempered (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ ∀ α : ℝ, 0 < α → ∃ B : ℝ, ∀ x, Real.exp (-α * |x|) * |u x| ≤ B

def ContinuousTemperedPath (u : Time → ℝ → ℝ) : Prop :=
  (∀ t, Tempered (u t)) ∧
  ∀ (t : Time) (α ε : ℝ), 0 < α → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Time, dist s t < δ →
      ∀ x, Real.exp (-α * |x|) * |u s x - u t x| < ε

/-- Definition 1.1, in its spatial test-function formulation. -/
def Solves {Ω : Type} [a : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration Time a) (W : Rectangle → Ω → ℝ) (b σ : Coefficient)
    (u₀ : ℝ → ℝ) (u : Field Ω) : Prop :=
  @Measurable ((Time × Ω) × ℝ) ℝ (F.predictable.prod inferInstance) inferInstance
    (fun p => u p.1.1 p.2 p.1.2) ∧
  (∀ᵐ sample ∂μ, ContinuousTemperedPath (fun t x => u t x sample) ∧ ∀ x, u 0 x sample = u₀ x) ∧
  ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : Time,
    HasWalshIntegral μ F W
      (fun s x sample => (Set.Ioc 0 t).indicator (fun r => φ x * σ r x (u r x sample)) s)
      (fun sample => (∫ x : ℝ, u t x sample * φ x) - (∫ x : ℝ, u₀ x * φ x) -
        (∫ s in Set.Ioc 0 t, (∫ x : ℝ,
          (1 / 2 : ℝ) * u s x sample * (deriv (deriv φ) x) +
            b s x (u s x sample) * φ x) ∂timeVolume))

/-- The coefficient hypotheses at and above the critical exponent. -/
def CoefficientBounds (b σ : Coefficient) : Prop :=
  Measurable (fun p : Time × ℝ × ℝ => b p.1 p.2.1 p.2.2) ∧
  Measurable (fun p : Time × ℝ × ℝ => σ p.1 p.2.1 p.2.2) ∧
  ∃ γ : ℝ, 3 / 4 ≤ γ ∧ γ ≤ 1 ∧ ∀ T : Time,
    ∃ C L K A m : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ K ∧ 0 ≤ A ∧ 0 ≤ m ∧
      ∀ (t : Time), t ≤ T → ∀ x z w : ℝ,
        |b t x z| + |σ t x z| ≤ C * (1 + |z|) ∧
        |b t x z - b t x w| ≤ L * |z - w| ∧
        (|z - w| ≤ 1 →
          |σ t x z - σ t x w| ≤ K * Real.exp (A * |x|) *
            (1 + |z| + |w|) ^ m * |z - w| ^ γ)

/-- The natural noise filtration with null events and right limits. -/
abbrev noiseHistory {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Rectangle → Ω → ℝ) (t : Time) : MeasurableSpace Ω :=
  ⨅ s : {s : Time // t < s},
    (MeasurableSpace.generateFrom {a : Set Ω | μ a = 0}) ⊔
      ⨆ r : {r : Rectangle // r.stop ≤ s.val}, MeasurableSpace.comap (W r.val) inferInstance

theorem main :
    ∀ (Ω : Type) [a : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration Time a) [F.IsRightContinuous] (W : Rectangle → Ω → ℝ),
      (∀ s : Set Ω, μ s = 0 → @MeasurableSet Ω (F 0) s) → IsWhiteNoise μ F W →
      ∀ (b σ : Coefficient), CoefficientBounds b σ →
      ∀ u₀ : ℝ → ℝ, Tempered u₀ →
        (∃ u : Field Ω, Solves μ F W b σ u₀ u ∧
          ∀ t x, @Measurable Ω ℝ (noiseHistory μ W t) inferInstance (u t x)) ∧
        (∀ u v : Field Ω, Solves μ F W b σ u₀ u → Solves μ F W b σ u₀ v →
          ∀ᵐ sample ∂μ, ∀ t x, u t x sample = v t x sample) := by
  sorry

end OMA.S_arxiv_2611_26544
