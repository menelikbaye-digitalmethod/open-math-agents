import Mathlib

/-!
Split the supplied prime powers of N into two groups with products A and B.
Enumerate divisors of each group from exponent tuples, sorting the first list in
increasing order and the second in decreasing order. The scan returns the largest
product at most √N and its number of product comparisons. For divisor counts
u = τ(A), v = τ(B), sorting takes O(u log u + v log v) comparisons, the scan
at most u + v. A balanced split avoids enumerating τ(N) products. Divisor
complementation reverses order, so the two divisors bracketing √N with no
intervening divisor are the middle pair (coincident if N is a square).
Source: https://mathoverflow.net/questions/496652
-/

namespace OMA.S_mo_496652

def scan (limit : ℕ) : List ℕ → List ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | _ :: _, [] => (0, 0)
  | x :: xs, y :: ys =>
    if x*y ≤ limit then
      let r := scan limit xs (y :: ys)
      (max (x*y) r.1, r.2+1)
    else
      let r := scan limit (x :: xs) ys
      (r.1, r.2+1)
termination_by xs ys => xs.length + ys.length

theorem main : ∀ (A B : ℕ) (L R : List ℕ), 0 < A → 0 < B →
    L.Pairwise (· ≤ ·) → R.Pairwise (· ≥ ·) →
    (∀ u, u ∈ L ↔ u ∣ A) → (∀ v, v ∈ R ↔ v ∣ B) →
    let N := A*B
    let result := scan N.sqrt L R
    let lo := result.1
    let hi := N/lo
    lo ∣ N ∧ hi ∣ N ∧ lo*hi = N ∧ lo^2 ≤ N ∧ N ≤ hi^2 ∧
      (∀ d, d ∣ N → d ≤ lo ∨ hi ≤ d) ∧ result.2 ≤ L.length + R.length := by sorry

end OMA.S_mo_496652
