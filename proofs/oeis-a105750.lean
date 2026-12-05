import OMAStatements.S_oeis_a105750

/-! Proof: track real and imaginary parts of the product; the recurrence is a polynomial identity. -/

namespace OMA.S_oeis_a105750

open Finset

/-- The full product. -/
def P (n : ℕ) : GaussianInt := ∏ k ∈ range (n + 1), (⟨1, k⟩ : GaussianInt)

theorem P_succ (n : ℕ) : P (n + 1) = P n * ⟨1, (n + 1 : ℕ)⟩ := by
  unfold P; rw [prod_range_succ]

theorem re_succ (n : ℕ) : (P (n + 1)).re = (P n).re - ((n : ℤ) + 1) * (P n).im := by
  rw [P_succ]; simp [Zsqrtd.re_mul]; ring

theorem im_succ (n : ℕ) : (P (n + 1)).im = (P n).im + ((n : ℤ) + 1) * (P n).re := by
  rw [P_succ]; simp [Zsqrtd.im_mul]; ring

theorem solution_main : ∀ n : ℕ,
    a (n + 3) - 3 * a (n + 2) + (((n : ℤ) + 3) ^ 2 - ((n : ℤ) + 3) + 3) * a (n + 1) +
      (-((n : ℤ) + 3) ^ 2 + 4 * ((n : ℤ) + 3) - 5) * a n = 0 := by
  intro n
  have ha : ∀ m, a m = (P m).re := fun m => rfl
  simp only [ha]
  rw [re_succ (n + 2), im_succ (n + 1), re_succ (n + 1), im_succ n, re_succ n]
  push_cast
  ring

end OMA.S_oeis_a105750

theorem OMA.solution : type_of% @OMA.S_oeis_a105750.main := OMA.S_oeis_a105750.solution_main
