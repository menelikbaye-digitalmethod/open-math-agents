import Mathlib
namespace OMA.S_oeis_a123929
open Finset
structure Scan where
  atoms : Finset ℕ
  skips : Finset ℕ
  takeNext : Bool
deriving DecidableEq

def allowed (s : Scan) (n : ℕ) : Prop := 2 ≤ n ∧ ∀ q ∈ s.atoms, ¬ q ∣ n
instance (s : Scan) (n : ℕ) : Decidable (allowed s n) := inferInstanceAs (Decidable (2 ≤ n ∧ ∀q∈s.atoms,¬ q∣n))

def advance (s : Scan) (n : ℕ) : Scan :=
  if allowed s n then
    if s.takeNext then ⟨insert n s.atoms, s.skips, false⟩
    else ⟨s.atoms,insert n s.skips,true⟩
  else s

def scan : ℕ → Scan
  | 0 => ⟨∅,∅,false⟩
  | n+1 => advance (scan n) n

def Atom (n : ℕ) := n∈(scan (n+1)).atoms
instance (n : ℕ) : Decidable (Atom n) := inferInstanceAs (Decidable (n∈(scan (n+1)).atoms))
noncomputable def atom (n : ℕ) := Nat.nth Atom (n-1)
def Eligible (n : ℕ) := allowed (scan n) n

noncomputable def normalized (n : ℕ) : ℝ := (atom n : ℝ)/((n:ℝ)*Real.log n)

/-- A necessary consequence of Cloitre's estimate near 1.5: the one-based ratio
converges to a real constant strictly greater than 1. -/
def Statement : Prop := ∃ c : ℝ, 1 < c ∧ Filter.Tendsto normalized Filter.atTop (nhds c)

theorem main : Statement := by sorry

end OMA.S_oeis_a123929
