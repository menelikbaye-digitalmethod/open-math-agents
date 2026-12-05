import Mathlib

/-!
# On the ratio of Gilbreath sequences

Source: https://mathoverflow.net/questions/184838
Credit: @zarnab222-dev

E_n is the set of sequences (d_1, ..., d_n) with d_1 = 1 and, for i > 1, d_i even with
0 < d_i <= i; row r + 1 of the difference triangle is |d^r_(i+1) - d^r_i|, and the sequence is
Gilbreath when the first entry of every row r <= n equals 1. The source states the remark
#E_(2n+1) = (n!)^2 and #E_(2n+2) = n! (n+1)!, and tabulates #G_n = 4, 11, 32, 124, 492, 2433,
12076, 72010 for n = 5, ..., 12. Stated here: the remark for every n, and the table restricted
to 5 <= n <= 10 (the entries for n = 11 to 18 are not stated).
E_n is enumerated as a list (each sequence once), row r + 1 is diffs applied r times, and
|a - b| on naturals is written (b - a) + (a - b) with truncated subtraction.
-/

namespace OMA.S_mo_184838

/-- The allowed values of `d_i`: `1` for `i = 1`, and `2, 4, ..., 2 * (i / 2)` for `i > 1`. -/
def choices (i : ℕ) : List ℕ :=
  if i = 1 then [1] else (List.range (i / 2)).map (fun j => 2 * (j + 1))

/-- The list of all sequences of `E_n`, each once, as lists `[d_1, ..., d_n]`. -/
def seqs : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap (fun d => (choices (n + 1)).map (fun x => d ++ [x]))

/-- One row of absolute consecutive differences. -/
def diffs : List ℕ → List ℕ
  | a :: b :: t => ((b - a) + (a - b)) :: diffs (b :: t)
  | _ => []

/-- Gilbreath: for every `r < n` the row `diffs^[r] d` (row `r + 1`) starts with `1`. -/
def IsGilbreath (d : List ℕ) : Prop :=
  ∀ r < d.length, (diffs^[r] d).head? = some 1

instance (d : List ℕ) : Decidable (IsGilbreath d) :=
  inferInstanceAs (Decidable (∀ r < d.length, (diffs^[r] d).head? = some 1))

theorem main :
    (∀ n : ℕ, (seqs (2 * n + 1)).length = (n.factorial) ^ 2 ∧
      (seqs (2 * n + 2)).length = n.factorial * (n + 1).factorial) ∧
    (List.range' 5 6).map (fun n => ((seqs n).filter (fun d => decide (IsGilbreath d))).length) =
      [4, 11, 32, 124, 492, 2433] := by
  sorry

end OMA.S_mo_184838
