import Mathlib
/-! # Factorization through Hilbert Space
https://mathoverflow.net/questions/121791
-/
namespace OMA.S_mo_121791
universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
def Cotype (E : Type u) [NormedAddCommGroup E] (c : ℝ) : Prop := 0 ≤ c ∧ ∀ (n : ℕ) (v : Fin n → E), (∑ i, ‖v i‖^2) ≤ c^2 * ((∑ s : Fin n → Bool, ‖∑ i, (if s i then v i else -v i)‖^2) / 2^n)
def Approx (T : X →L[ℂ] Y) : Prop := T ∈ closure {U : X →L[ℂ] Y | FiniteDimensional ℂ U.toLinearMap.range}
def costs (T : X →L[ℂ] Y) : Set ℝ := {r | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (B : X →L[ℂ] H) (D : H →L[ℂ] Y), T = D.comp B ∧ r = ‖D‖ * ‖B‖}
def FactorTheorem : Prop := ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (k c : ℝ), Cotype (E →L[ℂ] ℂ) k → Cotype F c → ∀ T : E →L[ℂ] F, Approx T → (costs T).Nonempty ∧ sInf (costs T) ≤ (2*k*c)^((3:ℝ)/2) * ‖T‖
variable {A : Type u} [NonUnitalCStarAlgebra A]
def State (f : A →L[ℂ] ℂ) : Prop := ‖f‖ = 1 ∧ ∀ x : A, 0 ≤ (f (star x * x)).re ∧ (f (star x * x)).im = 0
noncomputable def weight (f g : A →L[ℂ] ℂ) (x : A) : ℝ := Real.sqrt ((f (star x * x)).re + (g (x * star x)).re)
theorem main : FactorTheorem.{u} → ∀ K : ℝ, (∀ (E : Type u) [NonUnitalCStarAlgebra E], Cotype (E →L[ℂ] ℂ) K) → ∀ [Nontrivial A] [CompleteSpace Y] (c : ℝ), Cotype Y c → (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B : A →L[ℂ] H), ∃ f g : A →L[ℂ] ℂ, State f ∧ State g ∧ ∀ x, ‖B x‖ ≤ ‖B‖ * weight f g x) → ∀ T : A →L[ℂ] Y, Approx T → (costs T).Nonempty ∧ ∃ f g : A →L[ℂ] ℂ, State f ∧ State g ∧ ∀ x, ‖T x‖ ≤ ((2*K*c)^((3:ℝ)/2) + 1) * ‖T‖ * weight f g x := by sorry
end OMA.S_mo_121791
