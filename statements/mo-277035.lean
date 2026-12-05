import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Conditional expected area for three uniform lengths in [1,n]

Source: https://mathoverflow.net/questions/277035, Jonathan Miller (CC BY-SA).
Formalization: @davidNbreslauer.

We take the lengths independently from the continuous uniform distribution,
as in the source discussion. At n=1 this is a point mass. A triple with a
failed triangle inequality contributes zero to the numerator: its Heron
radicand is nonpositive and Lean's real square root then vanishes.
-/

namespace OMA.S_mo_277035
noncomputable section

def heron (a b c : ℝ) : ℝ :=
  Real.sqrt ((a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c))/4

def triangleMass (n : ℝ) : ℝ :=
  ∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, ∫ c in (1:ℝ)..n,
    if a+b>c ∧ b+c>a ∧ c+a>b then (1:ℝ) else 0

/-- Normalizing constants of the underlying uniform distributions cancel. -/
def expected (n : ℝ) : ℝ :=
  if n = 1 then heron 1 1 1 else
    (∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, ∫ c in (1:ℝ)..n, heron a b c) / triangleMass n

def spanAt (n z s : ℝ) : ℝ := min z (min (s-2) (2*n-s))

def chordPrimitive (z k : ℝ) : ℝ :=
  k * Real.sqrt (z^2-k^2) + z^2 * Real.arcsin (k/z)

/-- Unnormalized area on the face where the third side is z. -/
def face (n z : ℝ) : ℝ :=
  (∫ s in (max z 2)..(2*n), Real.sqrt (s^2-z^2) * chordPrimitive z (spanAt n z s))/8

def massFormula (n : ℝ) : ℝ := (n-1)^3 - (max 0 (n-2))^3/2

def answer (n : ℝ) : ℝ :=
  if n = 1 then Real.sqrt 3/4 else 3*(n*face n n-face n 1)/(5*massFormula n)

end
end OMA.S_mo_277035

namespace OMA.S_mo_277035
/-- Two explicit univariate integrals evaluate the conditional mean for every n ≥ 1. -/
theorem main :
    ∀ n : ℝ, 1 ≤ n → expected n = answer n := by
  sorry
end OMA.S_mo_277035
