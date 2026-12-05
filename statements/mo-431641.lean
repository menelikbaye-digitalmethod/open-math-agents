import Mathlib

/-! Source: https://mathoverflow.net/questions/431641 -/

namespace OMA.S_mo_431641

inductive Step where
  | east | north | diagonal

abbrev Walk := (ℕ × ℕ) × List Step

def extend (d : Step) (w : Walk) : Walk := (w.1, d :: w.2)

/-- Paths starting on an axis and stopping there when read backwards.
The list of steps is stored in reverse order. -/
def walks : ℕ → ℕ → List Walk
  | 0, k => [((0,k),[])]
  | n+1, 0 => [((n+1,0),[])]
  | n+1, k+1 => (walks n (k+1)).map (extend .east) ++
      (walks (n+1) k).map (extend .north) ++ (walks n k).map (extend .diagonal)
termination_by n k => n+k

def value (boundary : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  ((walks n k).map (fun w => boundary w.1.1 w.1.2)).sum

def solves (A : ℕ → ℕ → ℤ) : Prop := ∀ n k,
  A (n+1) (k+1) = A n (k+1) + A (n+1) k + A n k

def initial (A : ℕ → ℕ → ℤ) := (A 0 0, A 1 0, A 0 1)

theorem main : (∀ A, solves A → ∀ n k, A n k = value A n k) ∧
    ∀ a b c : ℤ, ∃ F G, solves F ∧ solves G ∧
      initial F = (a,b,c) ∧ initial G = (a,b,c) ∧ F 2 1 ≠ G 2 1 := by sorry

end OMA.S_mo_431641
