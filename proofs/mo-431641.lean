import OMAStatements.S_mo_431641
import Mathlib

-- Problem: MO 431641, the recurrence A(n+1,k+1) = A(n,k+1) + A(n+1,k) + A(n,k) on the quarter plane.
-- Upstream: statements/mo-431641.lean (declaration OMA.S_mo_431641.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `value B` satisfies the recurrence because `walks (n+1) (k+1)` is the concatenation of the
three shifted walk lists, and extending a walk keeps its starting point; it agrees with `B` on the
axes. Hence every solution equals the walk sum of its own values (induction), and solutions are
determined by the whole boundary, not by `(A 0 0, A 1 0, A 0 1)`: changing the boundary value at
`(2,0)` changes `A 2 1`. -/

namespace MO431641Aux

open OMA.S_mo_431641

theorem value_zero (B : ℕ → ℕ → ℤ) (k : ℕ) : value B 0 k = B 0 k := by
  simp [value, walks]

theorem value_succ_zero (B : ℕ → ℕ → ℤ) (n : ℕ) : value B (n + 1) 0 = B (n + 1) 0 := by
  simp [value, walks]

theorem value_succ_succ (B : ℕ → ℕ → ℤ) (n k : ℕ) :
    value B (n + 1) (k + 1) = value B n (k + 1) + value B (n + 1) k + value B n k := by
  simp only [value]
  rw [walks]
  simp [List.map_append, List.sum_append, List.map_map, Function.comp_def, extend, add_assoc]

theorem part1 (A : ℕ → ℕ → ℤ) (hA : solves A) : ∀ n k, A n k = value A n k := by
  intro n
  induction n with
  | zero => intro k; exact (value_zero A k).symm
  | succ n ih =>
    intro k
    induction k with
    | zero => exact (value_succ_zero A n).symm
    | succ k ihk => rw [value_succ_succ, hA n k, ih (k + 1), ih k, ihk]

def bF (a b c : ℤ) (n k : ℕ) : ℤ :=
  if n = 0 ∧ k = 0 then a else if n = 1 ∧ k = 0 then b else if n = 0 ∧ k = 1 then c else 0

def bG (a b c : ℤ) (n k : ℕ) : ℤ :=
  if n = 2 ∧ k = 0 then 1 else bF a b c n k

theorem v10 (B : ℕ → ℕ → ℤ) : value B 1 0 = B 1 0 := value_succ_zero B 0
theorem v20 (B : ℕ → ℕ → ℤ) : value B 2 0 = B 2 0 := value_succ_zero B 1
theorem v11 (B : ℕ → ℕ → ℤ) : value B 1 1 = value B 0 1 + value B 1 0 + value B 0 0 :=
  value_succ_succ B 0 0
theorem v21 (B : ℕ → ℕ → ℤ) : value B 2 1 = value B 1 1 + value B 2 0 + value B 1 0 :=
  value_succ_succ B 1 0

theorem part2 (a b c : ℤ) : ∃ F G : ℕ → ℕ → ℤ, solves F ∧ solves G ∧
    initial F = (a, b, c) ∧ initial G = (a, b, c) ∧ F 2 1 ≠ G 2 1 := by
  refine ⟨value (bF a b c), value (bG a b c), fun n k => value_succ_succ _ n k,
    fun n k => value_succ_succ _ n k, ?_, ?_, ?_⟩
  · simp only [initial, value_zero, v10]
    simp [bF]
  · simp only [initial, value_zero, v10]
    simp [bG, bF]
  · rw [v21, v21, v11, v11, v20, v20, v10, v10, value_zero, value_zero, value_zero, value_zero]
    intro h
    simp [bG, bF] at h

theorem solve : (∀ A, solves A → ∀ n k, A n k = value A n k) ∧
    ∀ a b c : ℤ, ∃ F G, solves F ∧ solves G ∧
      initial F = (a,b,c) ∧ initial G = (a,b,c) ∧ F 2 1 ≠ G 2 1 :=
  ⟨part1, part2⟩

end MO431641Aux

theorem OMA.solution : type_of% @OMA.S_mo_431641.main := MO431641Aux.solve
