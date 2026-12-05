import Mathlib

/-!
# Evaluation of the second Euler derivative of a Schur polynomial

Source: https://mathoverflow.net/questions/300511
Credit: @NOELOO6

The N=r+2 row lengths are weakly decreasing, with trailing zeros as needed.
The Schur polynomial is its ordinary tableau generating function in an
arbitrary alphabet: removing all letters equal to the largest label
leaves an interlacing shape, and the number of erased boxes is its exponent.
The multiplicities count chains of horizontal strips ending at a two-row
shape with the given row difference. The right side uses only additions,
multiplications and ordinary binomial coefficients on natural numbers.
-/

namespace OMA.S_mo_300511
open Finset
noncomputable section

abbrev Extensions {n : ℕ} (p : Fin (n+1) → ℕ) :=
  (i : Fin n) → Fin (p i.castSucc - p i.succ + 1)

def child {n : ℕ} (p : Fin (n+1) → ℕ) (c : Extensions p) (i : Fin n) :=
  p i.succ + (c i).val

def euler (f : ℝ → ℝ) (x : ℝ) := x * deriv f x

def tableauSchur {K : Type*} [CommSemiring K] :
    (n : ℕ) → (Fin n → K) → (Fin n → ℕ) → K
  | 0,_,_ => 1
  | n+1,x,p => ∑ c : Extensions p,
      tableauSchur n (fun i => x i.castSucc) (child p c) *
        x (Fin.last n) ^ ((∑ i, p i) - ∑ i, child p c i)

def letters {K : Type*} [One K] (x y : K) : (r : ℕ) → Fin (r+2) → K
  | 0 => ![x,y]
  | r+1 => Fin.snoc (letters x y r) 1

def multiplicity (d : ℕ) : (r : ℕ) → (Fin (r+2) → ℕ) → ℕ
  | 0,p => if p 0-p 1=d then 1 else 0
  | r+1,p => ∑ c : Extensions p, multiplicity d r (child p c)

theorem main : ∀ (r : ℕ) (p : Fin (r+2) → ℕ), Antitone p →
    euler (euler (fun x : ℝ => tableauSchur (r+2) (letters x x⁻¹ r) p)) 1 / 2 =
      ((∑ d ∈ range (p 0+1), multiplicity d r p * (d+2).choose 3 : ℕ):ℝ) := by
  sorry

end
end OMA.S_mo_300511
