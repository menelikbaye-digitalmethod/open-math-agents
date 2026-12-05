import Mathlib

/-!
# Distribution of peaks in permutations, after a sorting operation

Source: https://mathoverflow.net/questions/391547
Credit: @zarnab222-dev

The source states that it has been shown that the sum over pi in S_n of t^|PV(pi)| equals the
sum over pi in S_n of t^|PV(runsort(pi))|. This states that identity for n <= 7 only (a finite
range), in the equivalent coefficientwise form: for every k, as many permutations have k peak
values as have k peak values after runsort. A permutation of 1..n is a list in
List.permutations' [1, ..., n]. A run is a maximal block of consecutive entries in increasing
order; runsort lists the runs by increasing first entry and concatenates them. A peak value is an
entry larger than both of its neighbours; entries are distinct, so |PV| is the number of peaks.
The source example prints the runs of 45823617 as 458, 23, 6, 17; its own definition gives the
runs 458, 236, 17, and the definition is what is used here.
-/

namespace OMA.S_mo_391547

/-- The maximal increasing runs of consecutive entries of a list, in order. -/
def runs : List ℕ → List (List ℕ)
  | [] => []
  | a :: l =>
    match runs l with
    | [] => [[a]]
    | [] :: rs => [a] :: rs
    | (b :: r) :: rs => if a < b then (a :: b :: r) :: rs else [a] :: (b :: r) :: rs

/-- runsort: list the runs increasingly by their first entries, then concatenate. -/
def runsort (l : List ℕ) : List ℕ :=
  ((runs l).insertionSort (fun r s => r.headD 0 ≤ s.headD 0)).flatten

/-- The peak values: entries b with neighbours a, c such that a < b and c < b. -/
def peaks : List ℕ → List ℕ
  | a :: b :: c :: l => (if a < b ∧ c < b then [b] else []) ++ peaks (b :: c :: l)
  | _ => []

theorem main : ∀ n : ℕ, n ≤ 7 → ∀ k : ℕ,
    ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k)).length =
      ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length = k)).length := by
  sorry

end OMA.S_mo_391547
