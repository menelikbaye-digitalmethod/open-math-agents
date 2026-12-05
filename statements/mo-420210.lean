import Mathlib

/-!
# Preprocessed membership queries for a convex polytope

Source: https://mathoverflow.net/questions/420210
Credit: @romechenko

The closed halfspaces are given by affine forms. A preprocessed ternary
tree compares weighted signed evaluations at at most two input
hyperplanes per query. Equality has its own branch. The depth bound is
the affine version of the generalized comparison bound of Kane, Lovett
and Moran (ICALP 2018). Depth counts online comparisons.
-/

namespace OMA.S_mo_420210

open scoped BigOperators

structure AffineForm (d : ℕ) where
  normal : Fin d → ℝ
  constant : ℝ

def evaluate {d : ℕ} (A : AffineForm d) (x : Fin d → ℝ) : ℝ :=
  (∑ k, A.normal k * x k) + A.constant

inductive QueryTree (m : ℕ) where
  | leaf (answer : Bool)
  | compare (i j : Fin m) (a b : ℝ)
      (negative zero positive : QueryTree m)

def depth {m : ℕ} : QueryTree m → ℕ
  | .leaf _ => 0
  | .compare _ _ _ _ negative zero positive =>
      1 + max (depth negative) (max (depth zero) (depth positive))

noncomputable def run {d m : ℕ} (H : Fin m → AffineForm d) (x : Fin d → ℝ) :
    QueryTree m → Bool
  | .leaf answer => answer
  | .compare i j a b negative zero positive =>
      let z := a * evaluate (H i) x - b * evaluate (H j) x
      if z < 0 then run H x negative
      else if z = 0 then run H x zero
      else run H x positive

theorem main :
    ∃ C : ℕ, 0 < C ∧
      ∀ (d m : ℕ) (H : Fin m → AffineForm d),
        ∃ T : QueryTree m,
          depth T ≤ C * (d + 1) ^ 4 * (1 + Nat.log 2 (d + 2)) *
            (1 + Nat.log 2 (m + 1)) ∧
          ∀ x : Fin d → ℝ, run H x T = true ↔ ∀ i : Fin m, evaluate (H i) x ≤ 0 := by
  sorry

end OMA.S_mo_420210
