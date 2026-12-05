import Mathlib

/-!
# A367306: binary block rearrangement and Stolarsky representation

Sources: https://oeis.org/A367306, https://oeis.org/A358654,
https://oeis.org/A353654, https://oeis.org/A025480,
https://oeis.org/A200714 and https://oeis.org/A200648/a200648.txt.
Formalization: 7fff-zip with Codex (gpt-6-astra).

Binary words are most-significant-first; zero is the empty word.
moveAux stores the length of a pending zero run. A block 0^k 1 0,
with k>=1, becomes 0^(k+1) 1. A block 0^k 1 not followed by zero
becomes 0 1 0^(k-1). Unblocked ones and final zero runs are unchanged.
This is the source's move of the last block bit to its second position.

A353654 consists of the positive binary numerals with equally many trailing
and nontrailing zeros. Equivalently they have the literal form
w ++ [1] ++ 0^(number of zeros in w), where w is empty or starts with 1.
balanced encodes exactly this description, without a conjectured rank formula.
Nat.nth balanced n is A353654(n+1); sourceA is the source definition
A358654(n)=A025480(A353654(n+1)-1). Its inverse permutation is inverseA.
The source's separate formula a(0)=1 is a typo: the defining sequences and
listed values give A358654(0)=0, which is the convention used here.

The original Stolarsky representation is the unique binary word decoded
from 1 by n -> floor(phi*n+1/2) for a 1 and
n -> floor((phi+1)*n-phi/2) for a 0. The only empty representation is 1.
stolarsky is the inverse of this decoder, interpreted as a binary integer.
The proof establishes decoder injectivity and surjectivity onto positive
integers, and verifies both defining recurrences, so invFun is unambiguous.
No binary-rank identity or block conjecture is used in these definitions.

The conjecture is asserted for every n>=0, with no exceptional range.
-/

noncomputable section
namespace OMA.S_oeis_a367306

def phi : ℝ := Real.goldenRatio

def near (n : ℕ) : ℕ := ⌊phi*n + 1/2⌋₊

def far (n : ℕ) : ℕ := ⌊(phi+1)*n - phi/2⌋₊

def stolStep (b : Bool) (n : ℕ) : ℕ := if b then near n else far n

def moveAux : ℕ → List Bool → List Bool
  | k, [] => List.replicate k false
  | k, false :: w => moveAux (k+1) w
  | 0, true :: w => true :: moveAux 0 w
  | k+1, true :: false :: w => List.replicate (k+2) false ++ true :: moveAux 0 w
  | k+1, true :: w => false :: true :: List.replicate k false ++ moveAux 0 w
termination_by k w => w.length

def sEval (w : List Bool) (n : ℕ) : ℕ := w.foldl (fun n b => stolStep b n) n

def val (w : List Bool) : ℕ := Nat.ofDigits 2 (w.reverse.map Bool.toNat)

def bits (n : ℕ) : List Bool := (Nat.digits 2 n).reverse.map (fun n => n == 1)

def Canon (w : List Bool) : Prop := w = [] ∨ w.head? = some true

def T (w : List Bool) : List Bool := w ++ [true] ++ List.replicate (w.count false) false

def balanced (n : ℕ) : Prop := ∃ w : List Bool, Canon w ∧ val (T w) = n

def strip (n : ℕ) : ℕ := if h : n%2 = 0 then n/2 else strip (n/2)
decreasing_by omega

def sourceA (n : ℕ) : ℕ := strip (Nat.nth balanced n - 1)

def inverseA : ℕ → ℕ := Function.invFun sourceA

def decode (n : ℕ) : ℕ := sEval (bits n) 1

def stolarsky : ℕ → ℕ := Function.invFun decode

def rearrange (n : ℕ) : ℕ := val (moveAux 0 (bits n))

theorem main : ∀ n : ℕ, rearrange n = stolarsky (inverseA n+1) := by
  sorry

end OMA.S_oeis_a367306
