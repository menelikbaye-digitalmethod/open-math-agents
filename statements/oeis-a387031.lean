import Mathlib

/-! # Charles L. Hohn’s triangular-lattice walks
Source: https://oeis.org/A387031, including its PARI enumeration of the fundamental sector.
-/

namespace OMA.S_oeis_a387031
abbrev Vec := ℤ × ℤ
/-- Unit directions are at 0 and 60 degrees. -/
def rot (v : Vec) : Vec := (-v.2,v.1+v.2)
def flip (v : Vec) : Vec := (v.2,v.1)
def normSq (v : Vec) : ℤ := v.1^2+v.1*v.2+v.2^2
/-- The six rotations and either ordering of the two oblique axes. -/
def Oriented (u v : Vec) : Prop :=
  ∃ i : Fin 6, v=(rot^[i.val]) u ∨ v=(rot^[i.val]) (flip u)
def Congruent (u v : Vec) : Prop := ∃ base : Vec, Oriented base u ∧ Oriented base v
def castVec (s : ℕ × ℕ) : Vec := ((s.1:ℤ),(s.2:ℤ))
/-- A diagonal in the positive fundamental sector, using the precise gcd
condition of Hohn's PARI program. The outer edge of the sector is included. -/
def Good (k : ℕ) (s : ℕ × ℕ) : Prop :=
  0<s.1 ∧ s.1≤ s.2 ∧ s.1^2+s.1*s.2+s.2^2=k^2 ∧ Nat.gcd (Nat.gcd s.1 s.2) k=1
def Step (k : ℕ) (v : Vec) : Prop := ∃ s, Good k s ∧ Oriented (castVec s) v
/-- A walk is its ordered list of displacement vectors starting at the origin. -/
def HasWalk (k : ℕ) : Prop := ∃ w : List Vec,
  w≠[] ∧ (∀ v∈w, Step k v) ∧ w.Pairwise (fun u v => ¬Congruent u v) ∧ w.sum=0
end OMA.S_oeis_a387031

namespace OMA.S_oeis_a387031
/-- Every length permitting a nonempty closed walk of pairwise noncongruent
primitive diagonals has at least four distinct prime factors, and each prime
factor is congruent to one modulo six. -/
theorem main : ∀ k : ℕ, HasWalk k →
    4 ≤ k.primeFactors.card ∧ ∀ p ∈ k.primeFactors, p%6=1 := by
  sorry
end OMA.S_oeis_a387031
