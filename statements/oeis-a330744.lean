import Mathlib.Data.Nat.Prime.Basic

/-!
# A330744. A subsequence question for primorial deflations

Source: https://oeis.org/A330744 and https://oeis.org/A330745.
Credit: @darad124. A canonical integer has nonincreasing positive exponents
on consecutive primes starting at 2. Every divisor-count minimum is
canonical: replacing a skipped prime by a smaller one or exchanging
inverted exponents lowers the value without changing the divisor count.
Thus canonical candidates suffice for both record and minimum searches.

For a signature [e₁,...,eₛ], primorial deflation has prime exponents
[e₁-e₂,...,eₛ₋₁-eₛ,eₛ]. Tail sums recover the entire signature, so testing
subsequence on the signatures is equivalent to testing the deflations.
-/

namespace OMA.S_oeis_a330744

abbrev Entry := Nat × List Nat

def tau (es : List Nat) : Nat := (es.map (· + 1)).prod

/-- Consecutive primes. Bertrand's postulate places the next one at most at 2p. -/
def primesFrom (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => p :: primesFrom (((List.range (p+1)).map (p+1+·) |>.find? Nat.Prime).getD (2*p+1)) n

/-- All canonical products up to the bound, with their exponent vectors. -/
def entries : List Nat → Nat → Nat → List Entry
  | [], _, _ => [(1, [])]
  | p :: ps, bound, cap =>
    (1, []) :: ((List.range (min cap (Nat.log2 bound))).flatMap fun i =>
      let e := i+1
      let pow := p^e
      if pow ≤ bound then
        (entries ps (bound / pow) e).map fun (v, es) => (pow*v, e :: es)
      else [])

def candidates (bound : Nat) : List Entry :=
  entries (primesFrom 2 (Nat.log2 bound)) bound (Nat.log2 bound)

private def mergeEntries : Nat → List Entry → List Entry → List Entry
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | fuel+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x :: mergeEntries fuel xs (y::ys)
    else y :: mergeEntries fuel (x::xs) ys

private def sortEntries : Nat → List Entry → List Entry
  | 0, xs => xs
  | fuel+1, xs =>
    if xs.length < 2 then xs else
      let mid := xs.length / 2
      mergeEntries xs.length (sortEntries fuel (xs.take mid)) (sortEntries fuel (xs.drop mid))

/-- Scan divisor-count records in increasing numerical order. Keep the
first and then each first later record divisible by the last kept value. -/
def leftPrefix (bound : Nat) : List (List Nat) := Id.run do
  let mut record := 0
  let mut previous := 1
  let mut acc := []
  let xs := candidates bound
  for (v, es) in sortEntries (xs.length.log2 + 1) xs do
    if record < tau es then
      record := tau es
      if v % previous == 0 then
        previous := v
        acc := es :: acc
  return acc.reverse

def doubleShape : List Nat → List Nat
  | [] => [1]
  | e :: es => (e+1) :: es

/-- Doubling supplies an upper bound for the next divisor-count minimum. -/
def next (x : Entry) : Entry :=
  let seed := (2*x.1, doubleShape x.2)
  (candidates seed.1).foldl (fun best v =>
    if v.1 < best.1 && tau v.2 == tau seed.2 then v else best) seed

def right : Nat → Entry
  | 0 => (1, [])
  | n+1 => next (right n)

/-- Every finite prefix embeds, in order, in the infinite second sequence.
For sequences indexed by naturals this is equivalent to subsequence. -/
theorem main : ∀ bound : Nat, ∃ len : Nat,
    (leftPrefix bound).Sublist ((List.range len).map fun i => (right i).2) := by
  sorry

end OMA.S_oeis_a330744
