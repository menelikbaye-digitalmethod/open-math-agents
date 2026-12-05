import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Mathlib.Data.Finset.Powerset

/-!
# Exact complete subset regression and the size of the output

Source: https://mathoverflow.net/questions/184712 (CC BY-SA).
Formalization: @davidNbreslauer.

We interpret efficient exact computation in the ordinary bit model, with
rational inputs and explicit reduced rational coefficients as the output.
The displayed full-rank design has 2m+1 rows for m predictors, with dyadic
entries having O(m) bits. Every supported least-squares solution is unique.
The bit length of a coordinate of the average exceeds every polynomial
along this family when subset size is an input parameter.
-/
namespace OMA.S_mo_184712


abbrev Row (N : ℕ) := Option (Fin N × Bool)

def diagEntry (i : ℕ) (k : Bool) : ℚ :=
  if k = false ∨ i % 2 = 1 then 1 / (2 : ℚ)^((i+1)/2) else 0

def design {N : ℕ} : Row N → Fin N → ℚ
  | none, _ => 1
  | some (j,k), i => if j=i then diagEntry i.val k else 0

def response {N : ℕ} : Row N → ℚ
  | none => 1
  | some _ => 0

def gram {N : ℕ} (i j : Fin N) : ℚ := ∑ r : Row N, design r i * design r j

def rhs {N : ℕ} (i : Fin N) : ℚ := ∑ r : Row N, design r i * response r

def mass {N : ℕ} (S : Finset (Fin N)) : ℚ := ∑ j ∈ S, (2 : ℚ)^j.val

def candidate {N : ℕ} (S : Finset (Fin N)) (i : Fin N) : ℚ :=
  if i ∈ S then (2 : ℚ)^i.val/(1+mass S) else 0

def NormalEq {N : ℕ} (S : Finset (Fin N)) (b : Fin N → ℚ) : Prop :=
  (∀ i ∉ S, b i=0) ∧ ∀ i ∈ S, ∑ j ∈ S, gram i j * b j = rhs i



def allOfSize (N k : ℕ) : Finset (Finset (Fin N)) := Finset.univ.powersetCard k

def coordinateAverage {N : ℕ} (k : ℕ) (j : Fin N) : ℚ :=
  (∑ S ∈ allOfSize N k, candidate S j) / ((allOfSize N k).card : ℚ)


theorem main :
    (∀ (m : ℕ) (S : Finset (Fin m)) (b : Fin m → ℚ), NormalEq S b ↔ b = candidate S) ∧
    ∀ C d N : ℕ, ∃ m ≥ N, ∃ k, 1 ≤ k ∧ k ≤ m+1 ∧
      C*(m+2)^d < Nat.log2 ((coordinateAverage k (Fin.last m)).den) + 1 := by
  sorry

end OMA.S_mo_184712
