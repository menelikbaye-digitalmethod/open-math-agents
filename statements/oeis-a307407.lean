import Mathlib

namespace OMA.S_oeis_a307407

/-- Row r corresponds to Fischer's i = r+1, with seed 6i−2. -/
def seed (r : ℕ) : ℕ := 6*r+4

/-- The partial Collatz inverse operation d. -/
def divide (x : ℕ) : Option ℕ := if x%3=1 then some ((x-1)/3) else none

/-- The word s = dm, repeated k times, read from left to right. -/
def squeezed : ℕ → Option ℕ → Option ℕ
  | 0, v => v
  | k+1, v => (squeezed k v).bind fun x => (divide x).map (2*·)

/-- The four cells after k squeezes have operation words
    mm s^k, dmm s^k, mm s^k d, dmm s^k d. -/
def candidate (r j : ℕ) : Option ℕ :=
  let x := seed r
  let start := if j%2=0 then some (4*x) else (divide x).map (4*·)
  let v := squeezed (j/4) start
  if j%4<2 then v else v.bind divide

/-- Prefix under the prose's first-undefined-word reading. -/
def wordPrefix (r j : ℕ) : Option ℕ :=
  if (List.range j).all (fun q => (candidate r q).isSome) then candidate r j else none

/-- After the initial mm cell, the two branches are recorded in pairs.
    A pair containing a multiple of 3 ends the displayed row and is itself printed. -/
def pairContinues (r k : ℕ) : Bool :=
  [2*k+1,2*k+2].all fun j => (candidate r j).any (fun x => x%3 != 0)

/-- Row convention of Fischer's displayed example, which omits the seed.
    Only pairs completed strictly before the requested pair are tested. -/
def printed (r j : ℕ) : Option ℕ :=
  if (List.range ((j-1)/2)).all (pairContinues r) then wordPrefix r j else none

/-- Fischer's conjecture that flattening the displayed finite rows permutes the positives. -/
theorem main : (∀ r j, printed r j ≠ some 0) ∧
    ∀ x : ℕ, 0<x → ∃! p : ℕ × ℕ, printed p.1 p.2 = some x := by sorry

end OMA.S_oeis_a307407
