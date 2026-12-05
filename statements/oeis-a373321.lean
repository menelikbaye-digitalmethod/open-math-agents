import Mathlib

namespace OMA.S_oeis_a373321

/-- Encode an uppercase alphabetic word as the ranks of its letters. -/
def letters (s : String) : List ℕ :=
  s.toList.map fun c => min 26 (c.toNat - 64)

def unit (n : ℕ) : List ℕ :=
  [[], [21, 14], [4, 5, 21, 24], [20, 18, 15, 9, 19], [17, 21, 1, 20, 18, 5], [3, 9, 14, 17], [19, 9, 24], [19, 5, 16, 20],
    [8, 21, 9, 20], [14, 5, 21, 6], [4, 9, 24], [15, 14, 26, 5], [4, 15, 21, 26, 5], [20, 18, 5, 9, 26, 5], [17, 21, 1, 20, 15, 18, 26, 5], [17, 21, 9, 14, 26, 5],
    [19, 5, 9, 26, 5]].getD n []

def teen (n : ℕ) : List ℕ :=
  if n < 17 then unit n else [4, 9, 24] ++ unit (n - 10)

def twoDigits (n : ℕ) (plural : Bool) : List ℕ :=
  if n < 20 then teen n
  else if n < 70 then
    [[], [], [22, 9, 14, 7, 20], [20, 18, 5, 14, 20, 5], [17, 21, 1, 18, 1, 14, 20, 5], [3, 9, 14, 17, 21, 1, 14, 20, 5],
      [19, 15, 9, 24, 1, 14, 20, 5]].getD (n / 10) [] ++
      (if n % 10 = 1 then [5, 20] else []) ++ unit (n % 10)
  else if n < 80 then
    [19, 15, 9, 24, 1, 14, 20, 5] ++ (if n = 71 then [5, 20] else []) ++ teen (n - 60)
  else
    [17, 21, 1, 20, 18, 5, 22, 9, 14, 7, 20] ++ (if n = 80 && plural then [19] else []) ++
      teen (n - 80)

/-- French spelling of a group of at most three digits, without separators.
The plural endings are suppressed in a group modifying `mille`. -/
def threeDigits (n : ℕ) (plural : Bool) : List ℕ :=
  (if n < 100 then [] else
    (if n < 200 then [] else unit (n / 100)) ++ [3, 5, 14, 20] ++
      (if 200 ≤ n && n % 100 = 0 && plural then [19] else [])) ++
    twoDigits (n % 100) plural

def mille : List ℕ := [13, 9, 12, 12, 5]

/-- `scale k` is the singular French name for the kth power of one
thousand, e.g. MILLION or MILLIARD for k = 2 or 3. -/
def group (scale : ℕ → String) (n k : ℕ) : List ℕ :=
  if n = 0 then [] else
  match k with
  | 0 => threeDigits n true
  | 1 => (if n = 1 then [] else threeDigits n false) ++ mille
  | k + 2 => threeDigits n true ++ letters (scale (k + 2)) ++
      (if n = 1 then [] else [19])

def spelling (scale : ℕ → String) (n k : ℕ) : List ℕ :=
  if n = 0 then [] else
    spelling scale (n / 1000) (k + 1) ++ group scale (n % 1000) k
termination_by n

def listed : List ℕ :=
  [4,16,19,22,24,25,34,41,70,97,119,128,138,152,155,170,174,222,232,258,285,296]

/-- A full list of positive integers equal to the imbalance of some cut
in their French spelling. The bound on the length of higher scale names
allows the usual French long-scale names without fixing their spelling. -/
theorem main : ∀ (scale : ℕ → String), (∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) →
    ∀ n : ℕ, 0 < n →
      ((∃ i ≤ (spelling scale n 0).length,
        Nat.dist ((spelling scale n 0).take i).sum ((spelling scale n 0).drop i).sum = n)
      ↔ n ∈ listed) := by
  sorry

end OMA.S_oeis_a373321
