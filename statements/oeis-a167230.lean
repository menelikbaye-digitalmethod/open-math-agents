import Mathlib

/-!
Gerald McGarvey's A167230 is exp(-1) times the matrix exponential of
Pascal's triangle reduced modulo two, A047999. Every finite binary width
gives a principal square section of the infinite lower triangle.
The first assertion identifies this section with the actual binomial
remainders, via the one-bits of its row and column. The second evaluates
every entry, including structural zeros, using Mathlib's Bell numbers.

David Callan, "Sierpinski's triangle and the Prouhet-Thue-Morse word"
(2006), Theorem 2 and Corollary 3, gives the entries of all positive
integer matrix powers. Combining these powers with Dobiński's formula
gives McGarvey's 2009 conjecture.
Sources: https://oeis.org/A167230, https://oeis.org/A047999,
https://oeis.org/A000110, https://arxiv.org/abs/math/0610932 .
-/

namespace OMA.S_oeis_a167230
open Finset
abbrev Bits (w : ℕ) := Fin w → Bool

def contained {w : ℕ} (r c : Bits w) : Prop := ∀ i, c i=true → r i=true
instance {w : ℕ} (r c : Bits w) : Decidable (contained r c) :=
  inferInstanceAs (Decidable (∀ i, c i=true → r i=true))

def bits (w n : ℕ) : Bits w := fun i ↦ decide (n/2^(i:ℕ)%2=1)
def diff {w : ℕ} (r c : Bits w) := (univ.filter fun i ↦ r i ≠ c i).card
def S (w : ℕ) : Matrix (Bits w) (Bits w) ℝ := fun r c ↦ if contained r c then 1 else 0

def Statement : Prop := (∀ w r c : ℕ, r<2^w → c<2^w →
  S w (bits w r) (bits w c)=((r.choose c % 2 : ℕ):ℝ)) ∧
  ∀ w : ℕ, ∀ r c : Bits w, Real.exp (-1) * NormedSpace.exp (S w) r c =
    if contained r c then ((diff r c).bell:ℝ) else 0

theorem main : Statement := by sorry
end OMA.S_oeis_a167230
