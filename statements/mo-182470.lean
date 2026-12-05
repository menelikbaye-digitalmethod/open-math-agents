import Mathlib

/-!
# Question about a generalized Skorokhod topology

Source: https://mathoverflow.net/questions/182470

Let `D := D([0, 1], ℝ)` be the space of càdlàg functions on `[0, 1]`, `Λ` the class of strictly
increasing continuous bijections `[0, 1] → [0, 1]` fixing `0` and `1` (the standard Skorokhod
time-change class), and `Λ' = {λ ∈ Λ | λ(1/2) = 1/2}`. Defining the Skorokhod distance `ρ` and
the modified distances `ρ₁(f, g) = ρ(f, g) + |f(1/2) - g(1/2)|` and `ρ₂(f, g)` (over `Λ'`),
this formalizes the question of whether there exist constants `0 < c < C` such that
`c * ρ₂(f, g) ≤ ρ₁(f, g) ≤ C * ρ₂(f, g)` for all `f, g ∈ D`.
-/

namespace OMA.S_mo_182470

open Filter Set
open scoped Topology

def Cadlag (f : unitInterval → ℝ) : Prop :=
  (∀ t : unitInterval, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t : unitInterval, 0 < t → ∃ a : ℝ, Tendsto f (𝓝[<] t) (𝓝 a)

def IsTimeChange (l : unitInterval → unitInterval) : Prop :=
  StrictMono l ∧ Continuous l ∧ Function.Bijective l ∧ l 0 = 0 ∧ l 1 = 1

noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩

noncomputable def unifDist (a b : unitInterval → ℝ) : ℝ :=
  ⨆ t : unitInterval, |a t - b t|

noncomputable def unifIdDist (l : unitInterval → unitInterval) : ℝ :=
  ⨆ t : unitInterval, |(l t : ℝ) - (t : ℝ)|

noncomputable def rho (f g : unitInterval → ℝ) : ℝ :=
  ⨅ l : {l : unitInterval → unitInterval // IsTimeChange l},
    max (unifDist (f ∘ l.val) g) (unifIdDist l.val)

noncomputable def rho1 (f g : unitInterval → ℝ) : ℝ :=
  rho f g + |f half - g half|

noncomputable def rho2 (f g : unitInterval → ℝ) : ℝ :=
  ⨅ l : {l : unitInterval → unitInterval // IsTimeChange l ∧ l half = half},
    max (unifDist (f ∘ l.val) g) (unifIdDist l.val)

theorem main :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ f g : unitInterval → ℝ, Cadlag f → Cadlag g →
        c * rho2 f g ≤ rho1 f g ∧ rho1 f g ≤ C * rho2 f g := by
  sorry

end OMA.S_mo_182470
