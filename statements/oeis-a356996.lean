import Mathlib

namespace OMA.S_oeis_a356996

/- The nested-prefix definition and the two independent index sequences follow the formulation of A356989 by Squee451. -/
/-- `[a(0), a(1), ..., a(n)]` for the nested recurrence, with the placeholder `a(0) = 0`. -/
def nestedPrefix : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let xs := nestedPrefix n
    let f : ℕ → ℕ := fun k => xs.getD k 0
    xs ++ [if n = 0 then 1 else n + 1 - f^[3] (n + 1 - f^[4] n)]

/-- A356989 (1-indexed). -/
def base (n : ℕ) : ℕ := (nestedPrefix n).getD n 0

/-- A000930 (Narayana's cows sequence, offset 0). -/
def A000930 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => A000930 (n + 2) + A000930 n

/-- A179070 (offset 1; the value at 0 is a placeholder). -/
def A179070 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | n + 5 => A179070 (n + 4) + A179070 (n + 2)

/-- Bala's derived sequence on its domain n ≥ 3, with subtraction in the integers. -/
def derived (n : ℕ) : ℤ := (base n : ℤ) - base (base n) - base (n - base n)

/-- All binary words of length n. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (true :: ·) ++ (words n).map (false :: ·)

/-- Every length-three window avoids 000, 001 and 010. -/
def allowed : List Bool → Bool
  | x::y::z::w => (x || (y && z)) && allowed (y::z::w)
  | _ => true

def A164316 (n : ℕ) : ℕ := (words n).countP allowed

def rowStart (k : ℕ) := A000930 (k+6)+A000930 (k+2)+1

def strictPeak (n : ℕ) : Prop := 4 ≤ n ∧ derived (n-1)<derived n ∧ derived (n+1)<derived n

def Statement : Prop :=
  (∀ n : ℕ, 3 ≤ n → n < 8 → derived n=0) ∧
  (∀ k : ℕ, rowStart (k+1)=rowStart k+A164316 (k+2) ∧
    ∀ t < A164316 (k+2), derived (rowStart k+t) =
      ((if t < A000930 k then t+1 else 2*A000930 k-1-t : ℕ):ℤ)) ∧
  (∀ n, strictPeak n ↔ ∃ k : ℕ, n=A179070 (k+7) ∧ derived n=(A000930 k:ℤ)) ∧
  (∀ n : ℕ, 3 ≤ n → -1 ≤ derived (n+1)-derived n ∧ derived (n+1)-derived n ≤ 1)

theorem main : Statement := by sorry

end OMA.S_oeis_a356996
