import Mathlib

/-!
# Differences of units and odd primes in the primorial inverse limit

Source: https://mathoverflow.net/questions/477844
Credit: @marcusbuffett

Use the Chinese remainder coordinates for each squarefree primorial ring.
A finite stage has one coordinate for each prime up to a cutoff at least two,
and its units have all coordinates nonzero. The transition maps are
restrictions: a compatible family gives exactly one tuple over all primes.
The added odd primes are embedded by their simultaneous residues, and at
a finite stage only the primes at most its cutoff are added to the units.
-/

namespace OMA.S_mo_477844

abbrev PrimeIndex := {p : ℕ // p.Prime}
abbrev Cut (n : ℕ) := {p : PrimeIndex // p.val ≤ n + 2}
abbrev AllResidues := (p : PrimeIndex) → ZMod p.val
abbrev Stage (n : ℕ) := (p : Cut n) → ZMod p.val.val

def allowed : Set AllResidues :=
  {x | (∀ p, x p ≠ 0) ∨ ∃ q : PrimeIndex, q.val ≠ 2 ∧ ∀ p, x p = (q.val : ZMod p.val)}

def allowedAt (n : ℕ) : Set (Stage n) :=
  {x | (∀ p, x p ≠ 0) ∨ ∃ q : Cut n, q.val.val ≠ 2 ∧
    ∀ p, x p = (q.val.val : ZMod p.val.val)}

def restrict (n : ℕ) (x : AllResidues) : Stage n := fun p => x p.val

def Differences {R : Type} [Sub R] (S : Set R) : Set R :=
  {z | ∃ u ∈ S, ∃ v ∈ S, u - v = z}

theorem main : ∀ x : AllResidues,
    x ∈ Differences allowed ↔ ∀ n, restrict n x ∈ Differences (allowedAt n) := by sorry

end OMA.S_mo_477844
