import Mathlib
/-! # Combination of Generating Functions
Source: https://mathoverflow.net/questions/231719

After cancellation of the order-k zero, the denominator has coefficient
k!/(N^m (m+k)!) when N divides m, and zero otherwise (root-of-unity filter).
The recurrence below is coefficient division of this normalized denominator
into exp((z-1/N)x), with exponential coefficients H.
-/
namespace OMA.S_mo_231719
noncomputable def D (N k m : ℕ) : ℂ :=
  if N ∣ m then (k.factorial : ℂ) / ((N : ℂ)^m * ((m+k).factorial : ℂ)) else 0
noncomputable def H (N k n : ℕ) (z : ℂ) : ℂ :=
  (z - 1/(N : ℂ))^n - ∑ m : Fin n,
    (n.choose m.val : ℂ) * ((n-m.val).factorial : ℂ) * D N k (n-m.val) * H N k m.val z
termination_by n
  decreasing_by exact m.isLt

theorem main : ∀ N : ℕ, 2 ≤ N → ∀ i : ℕ, 0 < i →
  (∃ (f : ℕ → ℂ) (a b : ℕ → ℂ), ∀ n : ℕ, i ≤ n → ∀ z : ℂ,
    H N 0 (n-i) z = f n * ∑ j ∈ Finset.range (N-1), H N (j+1) n (a j*z+b j)) ∨
  (∃ (k : ℕ), k < N ∧ ∃ (f : ℕ → ℂ) (a b : ℕ → ℂ), ∀ n : ℕ, i ≤ n → ∀ z : ℂ,
    H N 0 (n-i) z = f n * ∑ j ∈ Finset.range (N-1), H N k n (a j*z+b j)) := by sorry
end OMA.S_mo_231719
