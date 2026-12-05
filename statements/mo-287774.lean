import Mathlib

/-!
# Yes/no questions needed to locate a most frequent entry of an array

Source: https://mathoverflow.net/questions/287774
Credit: @t1c1

The question asks how many yes/no questions (logical combinations of equality tests allowed)
are needed to return a position of an array of length n that holds a most frequent value (any
of the ties). main gives the exact answer ceil(log2(n - 1)) for every n >= 2, which is 1 for
n = 3 and 2 for n = 4 as in the question. A question is any Boolean function of the equality
pattern of the array; the questions are fixed in advance, which for arbitrary questions is as
strong as an adaptive strategy of the same depth. Entries are natural numbers.
-/

namespace OMA.S_mo_287774

/-- The number of positions of the array `A` holding the same value as position `i`. -/
def freq {n : ℕ} (A : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => A k = A i)).card

/-- Position `i` holds a most frequent value of `A` (ties allowed). -/
def IsMode {n : ℕ} (A : Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ j, freq A j ≤ freq A i

/-- The equality pattern of `A`: which pairs of positions hold equal values. -/
def eqPattern {n : ℕ} (A : Fin n → ℕ) : Fin n → Fin n → Bool :=
  fun i j => decide (A i = A j)

/-- `q` yes/no questions suffice for arrays of length `n`: each question is an arbitrary
Boolean function of the equality pattern, and the `q` answers determine a position of the
array that holds a most frequent value. -/
def Solvable (n q : ℕ) : Prop :=
  ∃ (Q : Fin q → (Fin n → Fin n → Bool) → Bool) (g : (Fin q → Bool) → Fin n),
    ∀ A : Fin n → ℕ, IsMode A (g (fun t => Q t (eqPattern A)))

theorem main : ∀ n : ℕ, 2 ≤ n → IsLeast {q | Solvable n q} (Nat.clog 2 (n - 1)) := by
  sorry

end OMA.S_mo_287774

