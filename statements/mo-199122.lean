import Mathlib

/-!
# The approximation property and quotients by amenable normal subgroups

Source: https://mathoverflow.net/questions/199122
Credit: @romechenko

Use the Bożejko–Fendler description of the completely bounded multiplier
unit ball by Schur multiplication on finite matrix corners. The predual
in Haagerup–Kraus, Definition 1.1
(https://doi.org/10.1090/S0002-9947-1994-1220905-3), is the norm closure
of finitely supported pairings. Tests can be written on the full function
space because linear functionals on the multiplier subspace admit
algebraic linear extensions. For a discrete group the approximating
functions can have finite support.

An affirmative answer to the first question implies a negative answer
to the special case, by the failure of AP for `SL(3, ℤ)`
(https://arxiv.org/abs/1004.2327).
-/

open scoped Matrix.Norms.L2Operator symmDiff

namespace OMA.S_mo_199122

def ContractiveSchurMultiplier {G : Type} [Group G] (f : G → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n ↪ G) (M : Matrix (Fin n) (Fin n) ℂ),
    ‖Matrix.of (fun i j => f (x i * (x j)⁻¹) * M i j)‖ ≤ ‖M‖

def IsPredualFunctional {G : Type} [Group G] (l : (G → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : G →₀ ℂ,
    ∀ f : G → ℂ, ContractiveSchurMultiplier f →
      ‖l f - a.sum (fun g c => c * f g)‖ ≤ ε

def HasApproximationProperty (G : Type) [Group G] : Prop :=
  ∀ (m : ℕ) (l : Fin m → ((G → ℂ) →ₗ[ℂ] ℂ)),
    (∀ i, IsPredualFunctional (l i)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ u : G →₀ ℂ, ∀ i, ‖l i ((u : G → ℂ) - 1)‖ < ε

def IsAmenable (G : Type) [Group G] : Prop := by
  classical
  exact ∀ (S : Finset G) (ε : ℝ), 0 < ε →
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ S, ((F.image (g * ·) ∆ F).card : ℝ) < ε * (F.card : ℝ)

theorem main :
    (∀ (G : Type) [Group G] [Countable G] (N : Subgroup G) [N.Normal],
      HasApproximationProperty G → IsAmenable N → HasApproximationProperty (G ⧸ N)) ∧
    (∀ (G : Type) [Group G] [Countable G]
      (φ : G →* Matrix.SpecialLinearGroup (Fin 3) ℤ),
      Function.Surjective φ → IsAmenable φ.ker → ¬ HasApproximationProperty G) := by
  sorry

end OMA.S_mo_199122
