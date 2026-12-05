import OMAStatements.S_oeis_a087790
import Mathlib

namespace OMA.R_oeis_a087790_R1

open OMA.S_oeis_a087790

/-- b satisfies the integer recursion m -> (4m+2)/3 (ceiling of 4m/3), with b n = 1 on multiples of 3. -/
def H1 : Prop :=
  (∀ n : ℕ, -1 ≤ b n) ∧ (∀ n : ℕ, 3 ∣ n → b n = 1) ∧
  (∀ n : ℕ, ¬ 3 ∣ n →
    b n = if b ((4 * n + 2) / 3) = -1 then -1 else 1 + b ((4 * n + 2) / 3))

/-- Any function obeying that recursion has partial sums 3n + O(sqrt n). -/
def H2 : Prop :=
  ∀ f : ℕ → ℤ, (∀ n : ℕ, -1 ≤ f n) → (∀ n : ℕ, 3 ∣ n → f n = 1) →
    (∀ n : ℕ, ¬ 3 ∣ n →
      f n = if f ((4 * n + 2) / 3) = -1 then -1 else 1 + f ((4 * n + 2) / 3)) →
    (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (f k : ℝ)) - 3 * (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087790.main := by
  intro h1 h2
  obtain ⟨p1, p2, p3⟩ := h1
  have key := h2 b p1 p2 p3
  have e : (fun n : ℕ => ((a n : ℝ) - 3 * (n : ℝ))) =
      (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (b k : ℝ)) - 3 * (n : ℝ)) := by
    funext n
    simp [a]
  rw [e]
  exact key

end OMA.R_oeis_a087790_R1
