import Mathlib

/-!
# A corrected annihilator for a weighted one-row Schur series

Source: https://mathoverflow.net/questions/335398
Credit: @NOELOO6

In the power-sum convention, the complete symmetric functions have logarithmic
generating series with coefficient q_j/j. The formal parameter h is represented
in the fraction field of the complex power series. A separate variable x indexes
the series acted upon by h times the Euler derivative and the raising operator.
The printed operator fails already with zero exponent weights.
-/

namespace OMA.S_mo_335398
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def schurLog (q : ℕ → K) : PowerSeries K :=
  mk fun d => if d=0 then 0 else q d / (d : K)

def oneRow (q : ℕ → K) : PowerSeries K :=
  (PowerSeries.exp K).subst (schurLog q)

def wave (q W : ℕ → K) (h : K) : PowerSeries K :=
  mk fun n => W n * h⁻¹ ^ n * coeff n (oneRow q)

def raise (W : ℕ → K) (f : PowerSeries K) : PowerSeries K :=
  mk fun n => match n with
    | 0 => 0
    | d+1 => W (d+1) / W d * coeff d f

def raisedSum (q W : ℕ → K) (h : K) (f : PowerSeries K) : PowerSeries K :=
  mk fun n => ∑ j ∈ range n,
    (h * h⁻¹ ^ (j+1)) * q (j+1) * coeff n ((raise W)^[j+1] f)

def hEuler (h : K) (f : PowerSeries K) : PowerSeries K := C h * (X * derivative K f)

abbrev FormalField := FractionRing (PowerSeries ℂ)

instance formalCharZero : CharZero FormalField :=
  charZero_of_injective_ringHom (f := (algebraMap (PowerSeries ℂ) FormalField).comp (C (R:=ℂ)))
    ((IsFractionRing.injective (PowerSeries ℂ) FormalField).comp PowerSeries.C_injective)

def hvar : FormalField := algebraMap (PowerSeries ℂ) FormalField X

def liftParameter (a : ℂ) : FormalField :=
  algebraMap (PowerSeries ℂ) FormalField (C a)

def potential (w : ℕ → ℂ) (d : ℕ) : PowerSeries ℂ :=
  mk fun r => if r=0 then 0 else w r / ((r+1).factorial : ℂ) *
    (((d:ℂ)-1/2)^(r+1) - (-(1/2:ℂ))^(r+1))

def diagonal (w : ℕ → ℂ) (d : ℕ) : FormalField :=
  algebraMap (PowerSeries ℂ) FormalField ((PowerSeries.exp ℂ).subst (potential w d))

theorem main :
    (wave (fun j : ℕ => if j=1 then (1:ℚ) else 0) (fun _ => 1) 1 = PowerSeries.exp ℚ) ∧
    (hEuler (1:ℚ) (PowerSeries.exp ℚ) ≠ X*(X*PowerSeries.exp ℚ)) ∧
    (let p := fun j : ℕ => if j=2 then (1:ℚ) else 0
     let f := wave p (fun _ => 1) 2
     hEuler 2 f ≠ X*(X*f)) ∧
    hvar ≠ 0 ∧
    (∀ q w : ℕ → ℂ, let p := fun j => liftParameter (q j)
                     let W := diagonal w
                     hEuler hvar (wave p W hvar) = raisedSum p W hvar (wave p W hvar)) := by
  sorry

end
end OMA.S_mo_335398
