import Mathlib

namespace OMA.S_oeis_a309156

/-- Both rows strictly increase and partition the positive integers. -/
structure IsRow (c : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  b_zero : b 0=1
  partition_pos : ∀ m : ℕ, 0 < m → ((∃ i, a i = m) ↔ ¬ ∃ j, b j = m)
  equation_row : ∀ n, a n=b n+b (2*n)+c

/-- A constant-coefficient linear recurrence, allowing an arbitrary finite initial
segment. Real coefficients include nonmonic linear recurrences after normalization. -/
def Recurrent (a : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, 0<k ∧ ∃ r : Fin k → ℝ, ∃ N : ℕ, ∀ n, N≤n →
    (a (n+k):ℝ)=∑ j : Fin k, r j*(a (n+j.val):ℝ)

def Statement : Prop :=
  (∀ c a b, IsRow c a b → (Recurrent a ↔ c=1)) ∧
  (∀ a b, IsRow 1 a b → ∀ n, a n=4*n+3) ∧
  ∃ a b, IsRow 1 a b

theorem main : Statement := by sorry

end OMA.S_oeis_a309156
