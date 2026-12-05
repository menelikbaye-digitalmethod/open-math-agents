import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Density of rational nilpotent Lie brackets

Source: https://mathoverflow.net/questions/480555, the fixed-basis
formulation from the question. Approximation is in every structure constant.
The nilpotence identity uses the (d+1)-st lower central term in dimension d.
Credit: @OriRune
-/

namespace OMA.S_mo_480555

open scoped BigOperators

abbrev Tensor (R : Type) (d : ℕ) := Fin d → Fin d → Fin d → R
abbrev Vector (d : ℕ) := Fin d → ℝ

def bracket {d : ℕ} (c : Tensor ℝ d) (x y : Vector d) : Vector d :=
  fun k => ∑ i : Fin d, ∑ j : Fin d, x i * y j * c i j k

/-- The left-nested bracket of m+1 inputs. -/
def commutator {d : ℕ} (c : Tensor ℝ d) :
    (m : ℕ) → (Fin (m + 1) → Vector d) → Vector d
  | 0, x => x 0
  | m + 1, x => bracket c
      (commutator c m (fun i => x i.castSucc)) (x (Fin.last (m + 1)))

def NilpotentLieBracket {d : ℕ} (c : Tensor ℝ d) : Prop :=
  (∀ x : Vector d, bracket c x x = 0) ∧
  (∀ x y z : Vector d,
    bracket c x (bracket c y z) + bracket c y (bracket c z x) +
      bracket c z (bracket c x y) = 0) ∧
  (∀ x : Fin (d + 1) → Vector d, commutator c d x = 0)

theorem main :
    ∀ (d : ℕ) (c : Tensor ℝ d), NilpotentLieBracket c →
      ∀ ε : ℝ, 0 < ε → ∃ q : Tensor ℚ d,
        NilpotentLieBracket (fun i j k => (q i j k : ℝ)) ∧
          ∀ i j k, |c i j k - (q i j k : ℝ)| < ε := by
  sorry

end OMA.S_mo_480555
