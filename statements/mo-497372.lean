import Mathlib

/-!
# A uniform Poincaré inequality on shrinking level shells

Source: https://mathoverflow.net/questions/497372 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

The edited question singles out shells of one function near its strict maximum.
This asks whether the assumptions alone suffice, even with connected compactly
contained shells and noncritical boundary levels. The tests are continuously
differentiable on each shell, with the usual integrability assumptions. Partial
derivatives in product coordinates give the Euclidean squared gradient.
-/

namespace OMA.S_mo_497372
open Set MeasureTheory
open scoped ContDiff BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
def disk (n : ℕ) : Set (Vec n) := {z | ∑ i, (z i)^2 < 1}
def shell {n : ℕ} (ψ : Vec n → ℝ) (τ : ℝ) : Set (Vec n) :=
  {z | z ∈ disk n ∧ τ < ψ z ∧ ψ z < (τ+1)/2}
noncomputable def energy {n : ℕ} (u : Vec n → ℝ) (z : Vec n) : ℝ :=
  ∑ i, ((fderiv ℝ u z) (Pi.single i 1))^2
noncomputable def mean {n : ℕ} (A : Set (Vec n)) (u : Vec n → ℝ) : ℝ :=
  (∫ z in A, u z) / volume.real A

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ ψ : Vec n → ℝ, ψ 0 = 1 →
    ContinuousOn ψ (disk n) → ContDiffOn ℝ ∞ ψ (disk n \ {0}) →
    (∀ z ∈ disk n, z ≠ 0 → 0 < ψ z ∧ ψ z < 1) →
    (∀ τ ∈ Ioo (9/10 : ℝ) 1, IsConnected (shell ψ τ) ∧
      closure (shell ψ τ) ⊆ disk n ∧ ∀ z ∈ frontier (shell ψ τ), fderiv ℝ ψ z ≠ 0) →
    ∃ C > (0:ℝ), ∀ τ ∈ Ioo (9/10 : ℝ) 1, ∀ u : Vec n → ℝ,
      ContDiffOn ℝ 1 u (shell ψ τ) → IntegrableOn u (shell ψ τ) →
      IntegrableOn (fun z => (u z)^2) (shell ψ τ) → IntegrableOn (energy u) (shell ψ τ) →
      (∫ z in shell ψ τ, (u z - mean (shell ψ τ) u)^2) ≤
        C * (volume.real (shell ψ τ)) ^ (2/(n:ℝ)) * ∫ z in shell ψ τ, energy u z := by
  sorry

end OMA.S_mo_497372
