import Mathlib.Init

/-!
# A231270. Rows with letter-disjoint American English number names

Source: https://oeis.org/A231270. Credit: @darad124.
Use American short-scale cardinal names without "and". For arbitrarily large
scale names use the Conway–Wechsler extension described in The Book of Numbers
(Conway and Guy) and https://kyodaisuu.github.io/illion/. Use the spelling
"quin" in compound scale names as in the cited table. Ignore spaces and hyphens. Scale index 1001 denotes 10^3003.
-/

namespace OMA.S_oeis_a231270

private def word (words : List String) (i : Nat) := words[i]?.getD (String.ofList [])

def small (n : Nat) : String :=
  word [(String.ofList []),(String.ofList ['o', 'n', 'e']),(String.ofList ['t', 'w', 'o']),(String.ofList ['t', 'h', 'r', 'e', 'e']),(String.ofList ['f', 'o', 'u', 'r']),(String.ofList ['f', 'i', 'v', 'e']),(String.ofList ['s', 'i', 'x']),(String.ofList ['s', 'e', 'v', 'e', 'n']),(String.ofList ['e', 'i', 'g', 'h', 't']),(String.ofList ['n', 'i', 'n', 'e']),(String.ofList ['t', 'e', 'n']),
        (String.ofList ['e', 'l', 'e', 'v', 'e', 'n']),(String.ofList ['t', 'w', 'e', 'l', 'v', 'e']),(String.ofList ['t', 'h', 'i', 'r', 't', 'e', 'e', 'n']),(String.ofList ['f', 'o', 'u', 'r', 't', 'e', 'e', 'n']),(String.ofList ['f', 'i', 'f', 't', 'e', 'e', 'n']),(String.ofList ['s', 'i', 'x', 't', 'e', 'e', 'n']),(String.ofList ['s', 'e', 'v', 'e', 'n', 't', 'e', 'e', 'n']),
        (String.ofList ['e', 'i', 'g', 'h', 't', 'e', 'e', 'n']),(String.ofList ['n', 'i', 'n', 'e', 't', 'e', 'e', 'n'])] n

def underHundred (n : Nat) : String :=
  if n < 20 then small n else
  word [(String.ofList []),(String.ofList []),(String.ofList ['t', 'w', 'e', 'n', 't', 'y']),(String.ofList ['t', 'h', 'i', 'r', 't', 'y']),(String.ofList ['f', 'o', 'r', 't', 'y']),(String.ofList ['f', 'i', 'f', 't', 'y']),(String.ofList ['s', 'i', 'x', 't', 'y']),(String.ofList ['s', 'e', 'v', 'e', 'n', 't', 'y']),(String.ofList ['e', 'i', 'g', 'h', 't', 'y']),(String.ofList ['n', 'i', 'n', 'e', 't', 'y'])]
    (n/10) ++ small (n%10)

def chunk (n : Nat) : String :=
  (if n < 100 then (String.ofList []) else small (n/100) ++ (String.ofList ['h', 'u', 'n', 'd', 'r', 'e', 'd'])) ++ underHundred (n%100)

/-- Stem of one group of a scale index, before the suffix "illi". -/
def stem (n : Nat) : String := Id.run do
  if n < 10 then
    return word [(String.ofList ['n']),(String.ofList ['m']),(String.ofList ['b']),(String.ofList ['t', 'r']),(String.ofList ['q', 'u', 'a', 'd', 'r']),(String.ofList ['q', 'u', 'i', 'n', 't']),(String.ofList ['s', 'e', 'x', 't']),(String.ofList ['s', 'e', 'p', 't']),(String.ofList ['o', 'c', 't']),(String.ofList ['n', 'o', 'n'])] n
  let u := n%10
  let t := n/10%10
  let h := n/100
  let flags := if t > 0 then
    word [(String.ofList []),(String.ofList ['N']),(String.ofList ['M', 'S']),(String.ofList ['N', 'S']),(String.ofList ['N', 'S']),(String.ofList ['N', 'S']),(String.ofList ['N']),(String.ofList ['N']),(String.ofList ['M', 'X']),(String.ofList [])] t
    else word [(String.ofList []),(String.ofList ['N', 'X']),(String.ofList ['N']),(String.ofList ['N', 'S']),(String.ofList ['N', 'S']),(String.ofList ['N', 'S']),(String.ofList ['N']),(String.ofList ['N']),(String.ofList ['M', 'X']),(String.ofList [])] h
  let unit := word [(String.ofList []),(String.ofList ['u', 'n']),(String.ofList ['d', 'u', 'o']),(String.ofList ['t', 'r', 'e']),(String.ofList ['q', 'u', 'a', 't', 't', 'u', 'o', 'r']),(String.ofList ['q', 'u', 'i', 'n']),(String.ofList ['s', 'e']),(String.ofList ['s', 'e', 'p', 't', 'e']),(String.ofList ['o', 'c', 't', 'o']),(String.ofList ['n', 'o', 'v', 'e'])] u
  let joiner := if u == 3 && (flags.contains 'S' || flags.contains 'X') then (String.ofList ['s'])
    else if u == 6 && flags.contains 'S' then (String.ofList ['s'])
    else if u == 6 && flags.contains 'X' then (String.ofList ['x'])
    else if (u == 7 || u == 9) && flags.contains 'M' then (String.ofList ['m'])
    else if (u == 7 || u == 9) && flags.contains 'N' then (String.ofList ['n']) else (String.ofList [])
  let tens := word [(String.ofList []),(String.ofList ['d', 'e', 'c', 'i']),(String.ofList ['v', 'i', 'g', 'i', 'n', 't', 'i']),(String.ofList ['t', 'r', 'i', 'g', 'i', 'n', 't', 'a']),(String.ofList ['q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't', 'a']),(String.ofList ['q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't', 'a']),
    (String.ofList ['s', 'e', 'x', 'a', 'g', 'i', 'n', 't', 'a']),(String.ofList ['s', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't', 'a']),(String.ofList ['o', 'c', 't', 'o', 'g', 'i', 'n', 't', 'a']),(String.ofList ['n', 'o', 'n', 'a', 'g', 'i', 'n', 't', 'a'])] t
  let hundreds := word [(String.ofList []),(String.ofList ['c', 'e', 'n', 't', 'i']),(String.ofList ['d', 'u', 'c', 'e', 'n', 't', 'i']),(String.ofList ['t', 'r', 'e', 'c', 'e', 'n', 't', 'i']),(String.ofList ['q', 'u', 'a', 'd', 'r', 'i', 'n', 'g', 'e', 'n', 't', 'i']),(String.ofList ['q', 'u', 'i', 'n', 'g', 'e', 'n', 't', 'i']),
    (String.ofList ['s', 'e', 's', 'c', 'e', 'n', 't', 'i']),(String.ofList ['s', 'e', 'p', 't', 'i', 'n', 'g', 'e', 'n', 't', 'i']),(String.ofList ['o', 'c', 't', 'i', 'n', 'g', 'e', 'n', 't', 'i']),(String.ofList ['n', 'o', 'n', 'g', 'e', 'n', 't', 'i'])] h
  return (unit ++ joiner ++ tens ++ hundreds).dropEnd 1 |>.toString

/-- Read the base-1000 groups of an -illion index from high to low. -/
def illion (n : Nat) : String :=
  if n < 1000 then stem n ++ (String.ofList ['i', 'l', 'l', 'i']) else illion (n/1000) ++ stem (n%1000) ++ (String.ofList ['i', 'l', 'l', 'i'])
termination_by n

def scale : Nat → String
  | 0 => (String.ofList [])
  | 1 => (String.ofList ['t', 'h', 'o', 'u', 's', 'a', 'n', 'd'])
  | i+2 => illion (i+1) ++ (String.ofList ['o', 'n'])

/-- Sparse base-1000 notation, with (place, nonzero coefficient) in
descending order. The empty list represents zero. -/
abbrev Numeral := List (Nat × Nat)

def valid (xs : Numeral) : Prop :=
  xs.Pairwise (fun a b => b.1 < a.1) ∧ ∀ a ∈ xs, 0 < a.2 ∧ a.2 < 1000

def value (xs : Numeral) : Nat := (xs.map fun (i,c) => c*1000^i).sum

def letters : Numeral → String
  | [] => (String.ofList ['z', 'e', 'r', 'o'])
  | x::xs => String.join ((x::xs).map fun (i,c) => chunk c ++ scale i)

def inRow (r x : Numeral) : Prop :=
  (letters r).toList.all (fun c => !(letters x).toList.contains c) = true

def lastRow := 6000000000000000000006006000006

theorem main : (∀ r x, valid r → valid x → value r = lastRow →
      (inRow r x ↔ value x = 3)) ∧
    (∀ r x, valid r → valid x → lastRow < value r → ¬ inRow r x) := by
  sorry

end OMA.S_oeis_a231270
