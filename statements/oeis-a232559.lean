import Mathlib

/-!
# Kurkov's composition conjecture for OEIS A232559

A positive integer is represented by its binary digits, most significant
first, with the leading one implicit. The empty word therefore denotes one.
Sources: https://oeis.org/A232559, https://oeis.org/A348366,
https://oeis.org/A059894, https://oeis.org/A072649, https://oeis.org/A130312.
-/

namespace OMA.S_oeis_a232559

/-- Descendants at exactly the given distance, in sibling order. In the
odd state the node has digits `w` and its only child is its double. In the
even state the node has digits `w ++ [false]`. Its children are its
successor (change that zero to one) and its double (append a zero).
This is Munafo's duplicate-free version of Kimberling's tree. -/
def level : ℕ → Bool → List Bool → List (List Bool)
  | 0, false, w => [w]
  | 0, true, w => [w ++ [false]]
  | k + 1, false, w => level k true w
  | k + 1, true, w => level k false (w ++ [true]) ++ level k true (w ++ [false])

/-- A072649: value d occurs F(d) times and first occurs at F(d+1). -/
def generation (n : ℕ) := n.greatestFib - 1

/-- Binary digits of the positive terms of A348366. Doubling and adding
the specified parity bit appends that bit. The term at index zero is
outside the domain of this binary-word representation and unused. -/
def digits348366 (n : ℕ) : List Bool :=
  if n ≤ 1 then [] else
    let d := generation n
    let p := n - Nat.fib d
    if _h : p < n then
      digits348366 p ++ [decide ((d - generation p) % 2 = 1)]
    else []
termination_by n
decreasing_by exact _h

/-- In breadth-first order, the nth word of A232559 is the reverse
complement of the digits after the leading one in A348366(n). -/
theorem main : ∀ n : ℕ, 0 < n →
    (level (generation n - 1) false [])[n - Nat.fib (generation n + 1)]? =
      some ((digits348366 n).reverse.map Bool.not) := by
  sorry

end OMA.S_oeis_a232559
