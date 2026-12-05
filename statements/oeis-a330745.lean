import Mathlib.Data.Nat.Prime.Basic

/-!
# A330745. Are the primorial deflations of A019505 a subsequence of A329902?

Source: https://oeis.org/A330745 and https://oeis.org/A329902.
Credit: @darad124.

Both entries define a deflation as the unique preimage under A108951.
Applying that common inverse encoding term by term preserves and reflects
subsequence, with the same index map. The inflated target is the increasing
list of all highly composite integers. Thus subsequence means exactly that
the inflated source is strictly increasing and every term sets a divisor
record. The index 0 below represents the first OEIS term.

A list gives the exponents on consecutive primes starting at 2. Allowing
zeros represents every positive integer. A divisor-count minimum has
nonincreasing positive exponents: moving a factor to a skipped smaller prime
or exchanging two inverted exponents decreases the integer at fixed count.
-/

namespace OMA.S_oeis_a330745

abbrev Entry := Nat × List Nat

def tau (es : List Nat) : Nat := (es.map (· + 1)).prod

/-- Generate successive primes; Bertrand's postulate guarantees a hit. -/
def primesFrom (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => p :: primesFrom (((List.range (p+1)).map (p+1+·) |>.find? Nat.Prime).getD (2*p+1)) n

def value (es : List Nat) : Nat :=
  (List.zipWith (fun (p e : Nat) => p^e) (primesFrom 2 es.length) es).prod

/-- Enumerate canonical products at most bound having exactly count divisors.
The next exponent e cannot exceed cap, and e+1 must divide count. -/
def shapes : List Nat → Nat → Nat → Nat → List Entry
  | [], _, _, count => if count == 1 then [(1, [])] else []
  | p :: ps, bound, cap, count =>
    if count == 1 then [(1, [])] else
    (List.range (min cap (min (Nat.log2 bound) (count-1)))).flatMap fun i =>
      let e := i+1
      let pow := p^e
      if count % (e+1) == 0 && pow ≤ bound then
        (shapes ps (bound / pow) e (count / (e+1))).map fun (v, es) => (pow*v, e :: es)
      else []

/-- Twice the old entry is a candidate, hence also a bound for the minimum.
Every additional prime contributes at least a factor of two to the divisor count. -/
def next (x : Entry) : Entry :=
  let es := match x.2 with
    | [] => [1]
    | e :: rest => (e+1) :: rest
  let bound := 2*x.1
  let count := tau es
  let xs := shapes (primesFrom 2 (Nat.log2 count)) bound (Nat.log2 bound) count
  xs.foldl (fun best v => if v.1 < best.1 then v else best) (bound, es)

def a : Nat → Entry
  | 0 => (1, [])
  | n+1 => next (a n)

/-- The increasing sequence of divisor records contains the inflated source in order. -/
theorem main : StrictMono (fun i => (a i).1) ∧
    ∀ (i : Nat) (es : List Nat), value es < (a i).1 → tau es < tau (a i).2 := by
  sorry

end OMA.S_oeis_a330745
