import Mathlib

/-!
# Uniform sublinearity of subadditive functions on groups

Source: https://mathoverflow.net/questions/211438
Credit: @strickvl

The finitely generated groups in the question have the discrete measurable
structure. All increment laws on such a group are probability mass functions.
The first assertion covers all finitely generated groups. The second records
the negative answer when only finitely supported increment laws are tested.
-/

namespace OMA.S_mo_211438

open Filter MeasureTheory

def position {G : Type} [Group G] (ω : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => ω n * position ω n

def ZeroSpeed {G : Type} [Group G] (f : G → ℝ) (μ : PMF G) : Prop :=
  letI : MeasurableSpace G := ⊤
  ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ.toMeasure),
    Tendsto (fun n : ℕ => f (position ω n) / (n : ℝ)) atTop (nhds 0)

def Generates {G : Type} [Group G] (S : Finset G) : Prop :=
  (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

def UniformSublinear {G : Type} [Group G] (S : Finset G) (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ w : List G,
    N ≤ w.length → (∀ g ∈ w, g ∈ S) → f w.prod ≤ (w.length : ℝ) * ε

def Implication (finiteOnly : Bool) : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), Generates S →
    ∀ f : G → ℝ, (∀ g h : G, f (g*h) ≤ f g + f h) →
      (∀ μ : PMF G, (finiteOnly = true → μ.support.Finite) → ZeroSpeed f μ) →
      UniformSublinear S f

theorem main : Implication false ∧ ¬ Implication true := by
  sorry

end OMA.S_mo_211438
