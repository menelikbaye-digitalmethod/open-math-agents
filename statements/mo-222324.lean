import Mathlib
/-! # A problem on prime numbers
Source: https://mathoverflow.net/questions/222324

Exact average over four independent uniform choices from the integer interval.
-/
namespace OMA.S_mo_222324
open Finset
open scoped Classical
noncomputable def residues (p : ℤ) (t : ℝ) : Finset ℤ := (Icc 1 (p-1)).filter fun (r : ℤ) => (r:ℝ) < t
noncomputable def mass (L U p : ℤ) (t : ℝ) : ℚ := ∑ r ∈ residues p t, ((((U-r)/p - (L-1-r)/p : ℤ) : ℚ))
def good (p : ℤ) (t : ℝ) (x : ℤ) : Prop := 0 < x % p ∧ ((x % p : ℤ):ℝ) < t
theorem main : ∀ (n m : ℕ) (α β k l : ℝ), 1 < n → n < m → 1 < α → α < β → 2 < k → 2 < l →
 let L : ℤ := 2^n; let U : ℤ := 2^m; let I := Icc L U
 let P := (range (⌊(n:ℝ)^β⌋₊+1)).filter fun p => Nat.Prime p ∧ (n:ℝ)^α ≤ p ∧ (p:ℝ) ≤ (n:ℝ)^β
 let s := (n:ℝ)^(α/k); let t := (n:ℝ)^(α/l)
 let Q := (I ×ˢ I) ×ˢ (I ×ˢ I)
 (∑ q ∈ Q, ((P.filter fun (p : ℕ) => good p s q.1.1 ∧ good p s q.1.2 ∧ good p t q.2.1 ∧ good p t q.2.2).card : ℚ)) / (I.card:ℚ)^4 =
 ∑ p ∈ P, (mass L U p s / I.card)^2 * (mass L U p t / I.card)^2 := by sorry
end OMA.S_mo_222324
