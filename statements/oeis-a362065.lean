import Mathlib

/-!
# A362065: Write the English name of a(n); sum the ranks of its letters in the alphabet; divide the sum by a(n); the result is an integer.

Source: https://oeis.org/A362065 (see also https://oeis.org/A226911 and https://oeis.org/A073327)

Formalizes the conjecture recorded in the COMMENT section of OEIS A362065 (Michael S. Branicky,
Apr 07 2023): Indices of zeros in A226911; and conjectured finite, full based on an observation
there. That is: the listed terms 1, 2, 4, 16, 134 are all the terms of the sequence.

Formalization notes.
* A073327(n) is the sum of the ranks (a = 1, ..., z = 26) of the letters of the U.S. English
  name of n, ignoring hyphens and spaces; U.S. English does not use the word and (101 is one
  hundred one). A226911(n) = A073327(n) mod n, and A362065 lists the n >= 1 with
  A226911(n) = 0, i.e. those n for which A073327(n) / n is an integer.
* The checker forbids string literals, so each word is written as a list of characters, and a
  name is a list of words (`name`); `letterSum n` is A073327(n). `letterValue c` is
  c.toNat - 96, which is the alphabet rank of a lowercase letter; only lowercase letters occur.
* Names below 1000: hundreds part (ones word followed by hundred), then the last two digits as
  one of one..nineteen, or a tens word twenty..ninety optionally followed by a ones word
  (twenty-one is the two words twenty, one: hyphens are ignored anyway).
* Names of n >= 1000 use the short scale: thousand = 1000^1, million = 1000^2, ...,
  vigintillion = 1000^21 = 10^63. With k = min(21, floor(log_1000 n)), the name of n is the
  name of floor(n / 1000^k), then the scale word for 1000^k, then the name of n mod 1000^k
  (omitted when it is 0). For n < 10^66 this is exactly the standard U.S. name (for example
  1234567 is one million two hundred thirty four thousand five hundred sixty seven). There is
  no standard name for n >= 10^66; there the definition continues with the usual informal
  convention (10^66 is one thousand vigintillion). A073327 and A226911 have no data that
  large; this definition reproduces all of their listed terms.
* The conjecture (finite, and the listed terms are all of them) is stated as the equality of
  the set of n >= 1 with A073327(n) mod n = 0 and the set {1, 2, 4, 16, 134}.
-/

namespace OMA.S_oeis_a362065

/-- The rank in the alphabet of a lowercase letter: a = 1, b = 2, ..., z = 26. -/
def letterValue (c : Char) : ℕ := c.toNat - 96

/-- one, two, ..., nineteen. -/
def onesWord : ℕ → List Char
  | 1 => ['o','n','e']
  | 2 => ['t','w','o']
  | 3 => ['t','h','r','e','e']
  | 4 => ['f','o','u','r']
  | 5 => ['f','i','v','e']
  | 6 => ['s','i','x']
  | 7 => ['s','e','v','e','n']
  | 8 => ['e','i','g','h','t']
  | 9 => ['n','i','n','e']
  | 10 => ['t','e','n']
  | 11 => ['e','l','e','v','e','n']
  | 12 => ['t','w','e','l','v','e']
  | 13 => ['t','h','i','r','t','e','e','n']
  | 14 => ['f','o','u','r','t','e','e','n']
  | 15 => ['f','i','f','t','e','e','n']
  | 16 => ['s','i','x','t','e','e','n']
  | 17 => ['s','e','v','e','n','t','e','e','n']
  | 18 => ['e','i','g','h','t','e','e','n']
  | 19 => ['n','i','n','e','t','e','e','n']
  | _ => []

/-- twenty, thirty, ..., ninety (argument 2..9). -/
def tensWord : ℕ → List Char
  | 2 => ['t','w','e','n','t','y']
  | 3 => ['t','h','i','r','t','y']
  | 4 => ['f','o','r','t','y']
  | 5 => ['f','i','f','t','y']
  | 6 => ['s','i','x','t','y']
  | 7 => ['s','e','v','e','n','t','y']
  | 8 => ['e','i','g','h','t','y']
  | 9 => ['n','i','n','e','t','y']
  | _ => []

def hundredWord : List Char := ['h','u','n','d','r','e','d']

def zeroWord : List Char := ['z','e','r','o']

/-- Short-scale names of 1000^k, k = 1..21: thousand, million, ..., vigintillion. -/
def scaleWord : ℕ → List Char
  | 1 => ['t','h','o','u','s','a','n','d']
  | 2 => ['m','i','l','l','i','o','n']
  | 3 => ['b','i','l','l','i','o','n']
  | 4 => ['t','r','i','l','l','i','o','n']
  | 5 => ['q','u','a','d','r','i','l','l','i','o','n']
  | 6 => ['q','u','i','n','t','i','l','l','i','o','n']
  | 7 => ['s','e','x','t','i','l','l','i','o','n']
  | 8 => ['s','e','p','t','i','l','l','i','o','n']
  | 9 => ['o','c','t','i','l','l','i','o','n']
  | 10 => ['n','o','n','i','l','l','i','o','n']
  | 11 => ['d','e','c','i','l','l','i','o','n']
  | 12 => ['u','n','d','e','c','i','l','l','i','o','n']
  | 13 => ['d','u','o','d','e','c','i','l','l','i','o','n']
  | 14 => ['t','r','e','d','e','c','i','l','l','i','o','n']
  | 15 => ['q','u','a','t','t','u','o','r','d','e','c','i','l','l','i','o','n']
  | 16 => ['q','u','i','n','d','e','c','i','l','l','i','o','n']
  | 17 => ['s','e','x','d','e','c','i','l','l','i','o','n']
  | 18 => ['s','e','p','t','e','n','d','e','c','i','l','l','i','o','n']
  | 19 => ['o','c','t','o','d','e','c','i','l','l','i','o','n']
  | 20 => ['n','o','v','e','m','d','e','c','i','l','l','i','o','n']
  | 21 => ['v','i','g','i','n','t','i','l','l','i','o','n']
  | _ => []

/-- The U.S. English name (list of words, no and) of 1 <= m <= 999. -/
def nameBelow1000 (m : ℕ) : List (List Char) :=
  (if m / 100 = 0 then [] else [onesWord (m / 100), hundredWord]) ++
    (if m % 100 = 0 then []
     else if m % 100 < 20 then [onesWord (m % 100)]
     else [tensWord (m % 100 / 10)] ++
       (if m % 10 = 0 then [] else [onesWord (m % 10)]))

/-- The index of the largest scale word used for n >= 1000. -/
def scaleIndex (n : ℕ) : ℕ := min 21 (Nat.log 1000 n)

/-- The U.S. English name of n, as a list of words. -/
def name (n : ℕ) : List (List Char) :=
  if h : n < 1000 then (if n = 0 then [zeroWord] else nameBelow1000 n)
  else
    name (n / 1000 ^ scaleIndex n) ++ [scaleWord (scaleIndex n)] ++
      (if n % 1000 ^ scaleIndex n = 0 then [] else name (n % 1000 ^ scaleIndex n))
termination_by n
decreasing_by
  all_goals
    have h1 : 1 ≤ Nat.log 1000 n :=
      Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
    have h2 : 1 ≤ scaleIndex n := by unfold scaleIndex; omega
    have h3 : 1000 ^ scaleIndex n ≤ n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
        (Nat.pow_log_le_self 1000 (by omega))
  · exact Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by norm_num))
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h3

/-- A073327(n): the sum of the ranks of the letters of the English name of n. -/
def letterSum (n : ℕ) : ℕ := ((name n).flatten.map letterValue).sum

/-- A362065 is finite and full: its terms are exactly 1, 2, 4, 16, 134. -/
theorem main : {n : ℕ | 1 ≤ n ∧ letterSum n % n = 0} = {1, 2, 4, 16, 134} := by
  sorry

end OMA.S_oeis_a362065
