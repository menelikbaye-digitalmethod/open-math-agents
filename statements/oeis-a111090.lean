import Mathlib

/-!
# OEIS A111090: successive generations of an alternating Kolakoski rule

Source: https://oeis.org/A111090
-- Credit: @max-otc

A111090 (offset 1) lists strings of 1s and 2s: 1, 2, 11, 21, 112, 2122, 1121122, ...
Each string is obtained from the previous one by the Kolakoski substitution (the previous
string is read as run lengths, with the digits of the runs alternating between 1 and 2),
with the extra rule: the first run uses digit 1 if the previous string begins with 2, and
digit 2 if the previous string begins with 1.

Claim (conjecture in the Formula section): `a(n)` is asymptotic to `c * (3/2)^n` for some `c`.

Conventions: each term is represented as the list of its digits. The asymptotic statement is read
as being about the length (number of digits) of `a(n)`, since the term itself, as a decimal
number, grows like `10^(length)`. `~` is `Asymptotics.IsEquivalent` along `Filter.atTop` for
real-valued functions of `n : ℕ`, and `c` is a positive real constant.
-/

namespace OMA.S_oeis_a111090

/-- Expand the list of run lengths, with run digits alternating starting from digit `d`
(`d ∈ {1, 2}`, and the next digit is `3 - d`). -/
def runs : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, x :: xs => List.replicate x d ++ runs (3 - d) xs

/-- One generation: start with digit 1 if the previous string begins with 2, else with 2. -/
def next (l : List ℕ) : List ℕ :=
  runs (if l.head? = some 2 then 1 else 2) l

/-- The generations, indexed from 0: `seq 0 = [1]`. -/
def seq : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (seq n)

/-- A111090(n) as a list of digits (offset 1). -/
def a (n : ℕ) : List ℕ := seq (n - 1)

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((a n).length : ℝ))
        (fun n : ℕ => c * (3 / 2 : ℝ) ^ n) := by
  sorry

end OMA.S_oeis_a111090
