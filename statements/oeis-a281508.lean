import Mathlib

/-!
# A281508: numbers requiring exactly 261 reverse-and-add steps.

Source: https://oeis.org/A281508
Credit: @Aryan-Poonacha

The last listed term is 1999291987030606810. At each step reverse the
base-ten digits and add. Test for a palindrome before taking the next step,
so the count is the first time a palindrome is reached.
-/

namespace OMA.S_oeis_a281508

def reverseDigits (n : ℕ) : ℕ :=
  let rec loop (fuel x acc : ℕ) : ℕ :=
    match fuel with
    | 0 => acc
    | f+1 => if x = 0 then acc else loop f (x/10) (10*acc+x%10)
  loop (n.log2+1) n 0

def reaches : ℕ → ℕ → Prop
  | 0, n => reverseDigits n = n
  | d+1, n => reverseDigits n ≠ n ∧ reaches d (n+reverseDigits n)

theorem main : ∀ n : ℕ, 1999291987030606810 < n → ¬ reaches 261 n := by
  sorry

end OMA.S_oeis_a281508
