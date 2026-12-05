import Mathlib

/-! Benoit Cloitre's A066661, with the positive integers enumerated from
index one. The proposed scale is n log n. The leading constant is one. -/
namespace OMA.S_oeis_a066661
open Filter
open scoped Topology

def good (m : ℕ) : Prop :=
  0 < m ∧ ∃ k : ℕ, 1 < k ∧ ⌊(1+1/(m:ℝ))^k⌋ = (k:ℤ)

noncomputable def a (n : ℕ) : ℕ := Nat.nth good (n-1)

/-- The number of sequence terms strictly below M. -/
noncomputable def count (M : ℕ) : ℕ := by classical exact Nat.count good M

def Statement : Prop :=
  Set.Infinite {m | good m} ∧
  Tendsto (fun M : ℕ => (count M:ℝ)*Real.log M/M) atTop (𝓝 1) ∧
  Tendsto (fun n : ℕ => (a n:ℝ)/((n:ℝ)*Real.log n)) atTop (𝓝 1)

theorem main : Statement := by sorry
end OMA.S_oeis_a066661
