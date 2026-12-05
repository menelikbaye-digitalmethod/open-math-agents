import Mathlib

/-! MathOverflow 452796. Count distinct gcds around the cycle and return an
ordering attaining the maximum. The search can stop once every edge has a
different gcd. List permutations preserve repeated input entries. -/
namespace OMA.S_mo_452796

def score (p : List ℤ) : ℕ :=
  ((p.zipWith Int.gcd (p.drop 1 ++ p.take 1)).toFinset).card

def selectBest (bound : ℕ) (best : List ℤ) : List (List ℤ) → List ℤ
  | [] => best
  | q :: qs =>
    if bound ≤ score best then best
    else selectBest bound (if score best < score q then q else best) qs

def optimal (p : List ℤ) : List ℤ := selectBest p.length p p.permutations

theorem main : ∀ p : List ℤ, (optimal p).Perm p ∧
    ∀ q : List ℤ, q.Perm p → score q ≤ score (optimal p) := by sorry

end OMA.S_mo_452796
