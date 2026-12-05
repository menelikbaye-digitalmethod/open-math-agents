import Mathlib

/-!
# Projecting the unit cube onto a special subspace

Source: https://mathoverflow.net/questions/61802

Credit: @max-otc

Claim (asked as a question, stated in the affirmative): for every real a > 1 there is a constant C such that for all n, every l in L, and every set of k coordinates of l, the sum of those coordinates has absolute value at most C * ‖l‖ * sqrt k / log log n.
Conventions: coordinates are indexed by Fin n → Bool, and the 2-vector (1,a) is bool-indexed as false ↦ 1, true ↦ a, while (a,-1) is false ↦ a, true ↦ -1. L is the real span of the n generators, and ‖l‖ is the Euclidean norm.
The range is n ≥ 3, because log log n is not positive for n = 2. Since C may depend on a, this loses nothing asymptotically.
k = card S ranges over 1 ≤ k ≤ 2^n, and the bound k ≤ 2^n is automatic.
-/

namespace OMA.S_mo_61802

/-- The vector (1,a) as a function on Bool. -/
def vecA (a : ℝ) (b : Bool) : ℝ := if b then a else 1

/-- The vector (a,-1) as a function on Bool. -/
def vecB (a : ℝ) (b : Bool) : ℝ := if b then -1 else a

/-- The generator with the factor (a,-1) in position j and (1,a) elsewhere. -/
def gen (a : ℝ) (n : ℕ) (j : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if i = j then vecB a (x i) else vecA a (x i)

/-- The subspace L spanned by the n generators. -/
def L (a : ℝ) (n : ℕ) : Submodule ℝ ((Fin n → Bool) → ℝ) :=
  Submodule.span ℝ (Set.range (gen a n))

theorem main : ∀ a : ℝ, 1 < a → ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    ∀ l ∈ L a n, ∀ S : Finset (Fin n → Bool), 1 ≤ S.card →
      |∑ x ∈ S, l x| ≤
        C * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) / Real.log (Real.log n) := by
  sorry

end OMA.S_mo_61802
