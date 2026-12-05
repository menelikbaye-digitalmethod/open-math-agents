import Mathlib

/-! Source: https://mathoverflow.net/questions/151603
Formalization credit: @brownjasonlee.
The first formula is the polynomial evaluated on the torus. The second
uses the principal complex power separately on each real difference.
The endpoint weight is arbitrary and includes the two Selberg powers.
We integrate on the unit cube throughout the second formula. -/
namespace OMA.S_mo_151603
open MeasureTheory Set
noncomputable section

def pairs {n : ℕ} (f : Fin n → Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, f i j

def countNeg {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) : ℕ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, if x i < x j then 1 else 0

def cube (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Icc (0:ℝ) 1))

def weight {n : ℕ} (w : ℝ → ℂ) (x : Fin n → ℝ) : ℂ := ∏ i, w (x i)

def absoluteBody {n : ℕ} (w : ℝ → ℂ) (s : ℂ) (x : Fin n → ℝ) : ℂ :=
  weight w x * pairs (fun i j => ((|x i-x j| : ℝ):ℂ)^s)

def signedBody {n : ℕ} (w : ℝ → ℂ) (s : ℂ) (x : Fin n → ℝ) : ℂ :=
  weight w x * pairs (fun i j => ((x i-x j : ℝ):ℂ)^s)

theorem main :
    (∀ (n g : ℕ) (z : Fin n → ℂ), (∀ i, ‖z i‖ = 1) →
      pairs (fun i j => (z i-z j)^(2*g)) =
        (-1:ℂ)^(n.choose 2*g) * (∏ i, z i)^((n-1)*g) *
        pairs (fun i j => (‖z i-z j‖:ℂ)^(2*g))) ∧
    (∀ (n : ℕ) (w : ℝ → ℂ) (s : ℂ),
      Integrable (signedBody (n:=n) w s) (cube n) →
      (∫ x, signedBody w s x ∂cube n) =
        ((∑ σ : Equiv.Perm (Fin n), Complex.exp (Real.pi * Complex.I * s) ^ countNeg σ) /
          n.factorial) * ∫ x, absoluteBody w s x ∂cube n) := by sorry
end
end OMA.S_mo_151603
