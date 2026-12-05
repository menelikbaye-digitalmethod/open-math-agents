import Mathlib

/-!
# Alternating words with exactly m circularly adjacent pairs

Source: https://mathoverflow.net/questions/182845 (Monte Carlo, 2014).
Strings have a distinguished first position. The last letter is adjacent
to the first. Since the alphabets are disjoint, an unordered adjacent
pair is recorded as (lowercase letter, uppercase letter) in either direction.
-/
namespace OMA.S_mo_182845
open Finset Matrix

abbrev Edge (r s : ℕ) := Fin r × Fin s
abbrev State (r s : ℕ) := Fin r × Finset (Edge r s)
abbrev Move (r s : ℕ) := Fin s × Fin r

/-- In first-appearance mode each alphabet is numbered from zero in order
of discovery. In named mode all letters are distinguished. -/
def legal {r s} (canonical : Bool) (u : State r s) (e : Move r s) : Bool :=
  !canonical || decide ((∀ j : Fin s, j<e.1 → j∈u.2.image Prod.snd) ∧
    (∀ i : Fin r, i<e.2 → i=u.1 ∨ i∈u.2.image Prod.fst))

def advance {r s} (u : State r s) (e : Move r s) : State r s :=
  (e.2,insert (u.1,e.1) (insert (e.2,e.1) u.2))

/-- A rooted word starts at a lowercase letter. Each step supplies an
uppercase letter and the following lowercase letter. Accepting runs must
return to the root on their final step, which closes the word. -/
def readWord {r s} (canonical : Bool) : (n : ℕ) → State r s → (Fin n → Move r s) → Option (State r s)
  | 0,u,_ => some u
  | n+1,u,w => if legal canonical u (w 0) then
      readWord canonical n (advance u (w 0)) (Fin.tail w) else none

def starts {r} (canonical : Bool) (a : Fin r) := !canonical || decide (a.val=0)
def finishes {r s} (m : ℕ) (a : Fin r) (u : State r s) := decide (u.1=a ∧ u.2.card=m)

/-- Count the actual rooted alternating words by reading each string. -/
def number (r s m : ℕ) (canonical : Bool) (n : ℕ) : ℕ :=
  ∑ a : Fin r, if starts canonical a then
    ∑ w : Fin n → Move r s, if (readWord canonical n (a,∅) w).any (finishes m a) then 1 else 0
    else 0

/-- A pair of moves with the same destination can arise from distinct
uppercase letters. The transfer entries retain this multiplicity. -/
def transfer (r s : ℕ) (canonical : Bool) : Matrix (State r s) (State r s) ℚ :=
  Matrix.of fun u v => ∑ e : Move r s, if legal canonical u e ∧ advance u e = v then 1 else 0

noncomputable def system (r s : ℕ) (canonical : Bool) :
    Matrix (State r s) (State r s) (PowerSeries ℚ) :=
  1 - (PowerSeries.X : PowerSeries ℚ) • (transfer r s canonical).map PowerSeries.C

/-- With named alphabets take the specified r and s. For arbitrary
alphabets up to separate relabeling take canonical=true and r=s=m:
a word using m different edges has at most m incident letters on either side.
The variable marks half the length, so a length-2n word contributes in degree n. -/
theorem main : ∀ (r s m : ℕ) (canonical : Bool),
    let K := system r s canonical
    PowerSeries.constantCoeff K.det = 1 ∧
    K.det * (PowerSeries.mk fun n => (number r s m canonical n : ℚ)) =
      ∑ a : Fin r, if starts canonical a then
        ∑ u : State r s, if finishes m a u then K.adjugate (a,∅) u else 0 else 0 := by
  sorry

end OMA.S_mo_182845
