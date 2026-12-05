import Mathlib

/-!
# Counting positive representations by the sum of six pairwise products

Source: https://mathoverflow.net/questions/402230
Credit: @marcusbuffett

The first two coordinates of any positive representation are at most n. For each ordered pair (a,b), the inner count on the right only needs the divisors of n+a²+ab+b².
-/

namespace OMA.S_mo_402230

def form (a b c d : ℕ) := a*b + a*c + a*d + b*c + b*d + c*d

def shifted (n a b : ℕ) := n + a*a + a*b + b*b

def factors (n a b : ℕ) := (shifted n a b).divisors.filter
  (fun e => a+b < e ∧ a+b < shifted n a b / e)

theorem main : ∀ n : ℕ, 0 < n →
    (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      form a b c d = n → a ≤ n ∧ b ≤ n) ∧
    (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
      Nat.card {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ form a b p.1 p.2 = n}) =
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, (factors n a b).card := by sorry

end OMA.S_mo_402230
