import Mathlib

/-!
# Divisibility of the binary integer stopped at its first occurrence of a word

Source: https://mathoverflow.net/questions/145887
Credit: @Brean0

Read independent fair tosses from left to right as binary digits, retaining the
terminating pattern and allowing leading zeros. A terminal word of length n is
a cylinder of probability 2⁻ⁿ. We sum these disjoint cylinder masses by length.

Every positive modulus is uniquely of the form 2^v * (h+1) with h+1 odd.
The determinant uses only h+1 residue states and the nonempty borders of the
pattern, including its full length. For the pattern 11 modulo 3 the formula
gives 10/17. The question's suggested uniform linear running time is a separate
algorithmic goal.
-/

namespace OMA.S_mo_145887

/-- Interpret the first toss as the most significant digit. -/
def binaryValue (xs : List Bool) : ℕ :=
  xs.foldl (fun a b => 2*a + if b then 1 else 0) 0

/-- A suffix test that also accounts for a pattern longer than the current prefix. -/
def endsWith (xs w : List Bool) : Bool :=
  decide (w.length ≤ xs.length ∧ xs.drop (xs.length-w.length) = w)

/-- The pattern ends here and does not end at any shorter prefix. -/
def firstHit (w xs : List Bool) : Bool :=
  endsWith xs w && ((List.range xs.length).all fun j => !(endsWith (xs.take j) w))

/-- Total fair-coin mass of terminal words of a specified length and divisible value. -/
noncomputable def firstHitMass (w : List Bool) (k n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : Fin n → Bool =>
    firstHit w (List.ofFn f) = true ∧ k ∣ binaryValue (List.ofFn f))).card : ℝ) / 2^n

/-- Nonempty prefixes that also occur as suffixes. -/
def borders (w : List Bool) : Finset ℕ :=
  (Finset.Icc 1 w.length).filter fun b => w.take b = w.drop (w.length-b)

/-- Undo the affine residue update for a border of length b. For odd h+1,
the integer (h+2)/2 represents the inverse of 2 modulo h+1. -/
def previousResidue (h : ℕ) (w : List Bool) (b : ℕ) (r : Fin (h+1)) : Fin (h+1) :=
  Fin.ofNat (h+1) (((h+2)/2)^b) * (r - Fin.ofNat (h+1) (binaryValue (w.take b)))

/-- The integer matrix formed by the three contributions from each border. -/
def borderMatrix (h : ℕ) (w : List Bool) : Matrix (Fin (h+1)) (Fin (h+1)) ℤ :=
  fun r j => (if r=j then 1 else 0) + ∑ b ∈ borders w,
    let t := previousResidue h w b r
    (if j=t then (2:ℤ)^b else 0) -
    (if j=2*t then (2:ℤ)^(b-1) else 0) -
    (if j=2*t+1 then (2:ℤ)^(b-1) else 0)

/-- The cofactor at residue zero divided by the full determinant.
The empty minor at modulus one has determinant one. -/
def oddProbability (h : ℕ) (w : List Bool) : ℚ :=
  let D := borderMatrix h w
  ((D.submatrix Fin.succ Fin.succ).det : ℚ) / D.det

/-- Put the odd-modulus rule together with the test on the final binary digits. -/
def probabilityRule (v h : ℕ) (w : List Bool) : ℚ :=
  if v ≤ w.length then
    if 2^v ∣ binaryValue w then oddProbability h w else 0
  else if binaryValue w = 0 then 1 / (2:ℚ)^w.length else 0

theorem main : ∀ (w : List Bool) (v h : ℕ), w ≠ [] → Odd (h+1) →
    (borderMatrix h w).det ≠ 0 ∧
    HasSum (firstHitMass w (2^v*(h+1))) (probabilityRule v h w : ℝ) := by
  sorry

end OMA.S_mo_145887
