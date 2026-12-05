import Mathlib

namespace OMA.S_oeis_a160648

/-- All partitions of n into weakly decreasing positive parts in [lo,k].
The two nonempty-range branches omit k, or prepend one k to the remaining partition. -/
def partitions (lo k n : ℕ) : List (List ℕ) :=
  if _h : 0<k ∧ lo ≤ k then
    partitions lo (k-1) n ++ if _hx : k ≤ n then
      (partitions lo k (n-k)).map (k :: ·) else []
  else if n=0 then [[]] else []
termination_by (n,k)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

def p (n : ℕ) : ℤ := (partitions 1 n n).length

/-- A160644 samples the coefficient of (1-x)^2 times the partition series at 2j.
At j=0 the zero-extension gives 1, fixing the boundary of the second difference. -/
def bisected (j : ℕ) : ℤ :=
  p (2*j) - (if 1 ≤ 2*j then 2*p (2*j-1) else 0) + (if 2 ≤ 2*j then p (2*j-2) else 0)

def original (n : ℕ) : ℤ := bisected (n+1)-2*bisected n+bisected (n-1)

def threeEqual : List ℕ → Bool
  | a::b::c::_ => (a==b) && (b==c)
  | _ => false

/-- A160648 counts the partition 2+2+2, and otherwise requires every part ≥3
and at least three equal largest parts. -/
def wanted (n : ℕ) : ℕ := ((partitions 3 n n).countP threeEqual) + (partitions 1 n n).count [2,2,2]

def Statement : Prop := ∀ n : ℕ, 1 ≤ n → original n=(wanted (2*n+2):ℤ)

theorem main : Statement := by sorry
end OMA.S_oeis_a160648
