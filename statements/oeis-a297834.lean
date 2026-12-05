import Mathlib

/-!
# Kimberling's complementary sequences with offset −4

Clark Kimberling's titles at https://oeis.org/A297834 and
https://oeis.org/A298109 give a(3)=10. The tabulated pair in both entries has
a(3)=8. Both pairs satisfy both conjectured bounds. The flag selects the
tabulated pair when true and the titular recurrence when false. The proof
also identifies the tabulated version with the sequence computed by the
published program and proves uniqueness of its output.
-/

namespace OMA.S_oeis_a297834

/-- In the tabulated pair, a(3) was computed using the provisional value b(2)=5.
In the titular recurrence the final complementary value is b(2)=6. -/
def addend (tab : Bool) (n : ℕ) : ℕ := if tab && n=1 then 0 else 2*n

structure Pair (tab : Bool) (a b : ℕ → ℕ) : Prop where
  a0 : a 0 = 1
  a1 : a 1 = 2
  b0 : b 0 = 3
  b1 : b 1 = 4
  monoA : StrictMono a
  monoB : StrictMono b
  partition : ∀ x : ℕ, 0 < x → (x ∈ Set.range b ↔ x ∉ Set.range a)
  recurrence : ∀ n : ℕ, a (n+2) + b n = 2*b (n+1) + addend tab n

/-- First complementary index following a(j) in the increasing merge. -/
def cutoff (a : ℕ → ℕ) (j : ℕ) : ℕ := a j - j - 1

/-- After iteration j of the published Mathematica program, including its three
provisional cells beyond the current interval. Before the first pass b(0)=3
and b(1)=4 are initialized; other cells have the unused default zero. -/
def buffer (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 3 else if k=1 then 4 else 0
  | j+1,k => if cutoff a (j+1) ≤ k ∧ k < cutoff a (j+2)+3 then j+1+k+2
      else buffer a j k

/-- The sequence obtained by the two nested loops, with memoization of a. -/
def Generated (a : ℕ → ℕ) : Prop := a 0=1 ∧ a 1=2 ∧ ∀ n : ℕ,
  a (n+2) + buffer a n n = 2*buffer a n (n+1) + 2*n

theorem main :
    (∀ tab : Bool, ∃ a b : ℕ → ℕ, Pair tab a b) ∧
    ∀ (tab : Bool) (a b : ℕ → ℕ), Pair tab a b →
    (a 3 = if tab then 8 else 10) ∧
    (tab = true → Generated a ∧ ∀ w, Generated w → w=a) ∧
    ∀ n : ℕ, 1 ≤ n →
    (-3 < (a n : ℝ) - (2+Real.sqrt 2)*n ∧ (a n : ℝ) - (2+Real.sqrt 2)*n ≤ 1) ∧
    (3/2 < (b n : ℝ) - Real.sqrt 2*n ∧ (b n : ℝ) - Real.sqrt 2*n < 4) := by
  sorry

end OMA.S_oeis_a297834
