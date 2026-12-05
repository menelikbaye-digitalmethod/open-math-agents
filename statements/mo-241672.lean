import Mathlib

/-!
# Integrality at infinity under level-preserving slash actions

Source: https://mathoverflow.net/questions/241672
Credit: @romechenko

Use Laurent expansions in the width-N parameter, since the forms may
have cusp poles. Algebraic integrality is the convention for the
q-expansion principle. The second clause records the different result
for rational integer coefficients, using translation at level three.
-/

open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups ModularForm

namespace OMA.S_mo_241672

def level (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ↑(CongruenceSubgroup.Gamma N)

def HasExpansion (N : ℕ) (f : UpperHalfPlane → ℂ) (a : ℤ → ℂ) : Prop :=
  ∃ (d : ℕ) (Y : ℝ), (∀ j : ℤ, j < -(d : ℤ) → a j = 0) ∧
    ∀ τ : UpperHalfPlane, Y < τ.im →
      HasSum (fun n : ℕ =>
        let j := (n : ℤ) - d
        a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) *
          (τ : ℂ) / (N : ℂ))) (f τ)

def WeaklyHolomorphic (N : ℕ) {k : ℤ} (f : SlashInvariantForm (level N) k) : Prop :=
  MDiff (f : UpperHalfPlane → ℂ) ∧
    ∀ γ : SL(2, ℤ), ∃ a : ℤ → ℂ,
      HasExpansion N ((f : UpperHalfPlane → ℂ) ∣[k] γ) a

def IntegerCoeffs (a : ℤ → ℂ) : Prop :=
  ∀ j : ℤ, ∃ c : ℤ, a j = (c : ℂ)

theorem main :
    (∀ (N : ℕ) (k : ℤ), 0 < N →
      ∀ (f : SlashInvariantForm (level N) k) (γ : SL(2, ℤ)),
        WeaklyHolomorphic N f → γ ∈ CongruenceSubgroup.Gamma0 N →
        ∀ a b : ℤ → ℂ, HasExpansion N f a →
          HasExpansion N ((f : UpperHalfPlane → ℂ) ∣[k] γ) b →
          (∀ j : ℤ, IsIntegral ℤ (a j)) → ∀ j : ℤ, IsIntegral ℤ (b j)) ∧
    (∃ (f : SlashInvariantForm (level 3) 0) (γ : SL(2, ℤ)) (a b : ℤ → ℂ),
      WeaklyHolomorphic 3 f ∧ γ ∈ CongruenceSubgroup.Gamma1 3 ∧
      HasExpansion 3 f a ∧ HasExpansion 3 ((f : UpperHalfPlane → ℂ) ∣[(0 : ℤ)] γ) b ∧
      IntegerCoeffs a ∧ ¬ IntegerCoeffs b) := by
  sorry

end OMA.S_mo_241672
