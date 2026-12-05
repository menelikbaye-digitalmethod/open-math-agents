import Mathlib
/-! # A194828: strict records of the least prime q in n = 2*p + q
Source: https://oeis.org/A194828

`recordTest` is an executable bounded membership test. Earlier numbers with no
representation are ignored: no assumption of Lemoine's conjecture is made.
-/
namespace OMA.S_oeis_a194828
 def Admissible (n q : ℕ) : Prop := Nat.Prime q ∧ ∃ p : ℕ, Nat.Prime p ∧ n = 2*p+q
 def Least (n q : ℕ) : Prop := Admissible n q ∧ ∀ r, Admissible n r → q ≤ r
 def Record (n : ℕ) : Prop := 5 < n ∧ n % 2 = 1 ∧ ∃ q, Least n q ∧ ∀ m, 5 < m → m < n → m % 2 = 1 → ∀ r, Least m r → r < q
 def candidate (n q : ℕ) : Prop := Nat.Prime q ∧ (n-q)%2 = 0 ∧ Nat.Prime ((n-q)/2)
 instance (n q : ℕ) : Decidable (candidate n q) := inferInstanceAs (Decidable (Nat.Prime q ∧ (n-q)%2 = 0 ∧ Nat.Prime ((n-q)/2)))
 def first (n q : ℕ) : Prop := candidate n q ∧ ∀ r ∈ Finset.range q, ¬ candidate n r
 instance (n q : ℕ) : Decidable (first n q) := inferInstanceAs (Decidable (candidate n q ∧ ∀ r ∈ Finset.range q, ¬ candidate n r))
 def recordTest (n : ℕ) : Bool := decide (5 < n ∧ n % 2 = 1 ∧ ∃ q ∈ Finset.range n, first n q ∧ ∀ m ∈ Finset.range n, 5 < m → m % 2 = 1 → ∀ r ∈ Finset.range m, first m r → r < q)
 theorem main : ∀ n, recordTest n = true ↔ Record n := by sorry
end OMA.S_oeis_a194828
