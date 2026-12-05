import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Infix

/-!
# Kimberling's fixed word and its occurrence positions
Source: https://oeis.org/A284386
Companion positions: https://oeis.org/A184482 and https://oeis.org/A184483
Credit: @NOELOO6

The iterates of the seed 1 are growing prefixes of the fixed word.
A witness to occurs b j p is an iterate whose p-th letter is b with
exactly j-1 earlier occurrences. Prefix counts and positions use the
one-based conventions of the original entry. The first conjunct gives
counterexamples to all three printed assertions. The remaining ones
use the occurrence positions in Kimberling's Mathematica code and the
larger slope from the linked complementary sequence.
-/
namespace OMA.S_oeis_a284386
open List
noncomputable section

def tile : Bool → List Bool
  | false => [true]
  | true => [true,true,false,true]

def morph (w : List Bool) := w.flatMap tile
def iter : ℕ → List Bool
  | 0 => [true]
  | k+1 => morph (iter k)

def prefixCount (b : Bool) (n : ℕ) := ((iter n).take n).count b
def occurs (b : Bool) (j p : ℕ) : Prop :=
  ∃ t a z, iter t = a ++ b :: z ∧ a.count b + 1 = j ∧ a.length + 1 = p

def s : ℝ := (Real.sqrt 13-1)/2
def r : ℝ := (5+Real.sqrt 13)/2

def printedR : ℝ := (5+Real.sqrt 3)/2

theorem main :
    (2 ≤ printedR-prefixCount false 1 ∧ 1 ≤ 3*s-prefixCount true 3 ∧ 1/printedR+1/s≠1) ∧
    1/r+1/s=1 ∧ (∀ b j, 1≤j → ∃! p, occurs b j p) ∧
    ∀ j u v : ℕ, occurs false j u → occurs true j v →
      0 < j*r-u ∧ j*r-u < 2 ∧ -1 < j*s-v ∧ j*s-v < 1 := by
  sorry

end
end OMA.S_oeis_a284386
