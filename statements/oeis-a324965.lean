import Mathlib

/-!
# OEIS A324965: partial sums of the characteristic function of odd fibbinary numbers

Source: https://oeis.org/A324965
Credit: Sudharsan Rajendiran

A324965(n) is the partial sum `Sum_{k=0..n} A324964(k)`, where A324964(k) (which equals
A000139(k) mod 2) is the characteristic function of the odd fibbinary numbers: it is `1` iff the
binary expansion of `k` has no two adjacent 1's and ends in a `1`. The entry conjectures
`a(n) ≤ A324918(n)` for all `n ≥ 13`, where A324918(n) = `Sum_{k=1..n} A324917(k)` and
A324917(k) = A134664(k) mod 2, A134664(k) being the number of 3-stack-sortable permutations of
`k` letters.

Conventions: West's stack-sorting map `s` on lists of distinct numbers is defined recursively by
`s([]) = []` and `s(A ++ [m] ++ B) = s(A) ++ s(B) ++ [m]` when `m` is the maximum; we evaluate it
with a fuel argument (each recursive call is on a shorter list, so fuel = length suffices). A
permutation of `k` letters is a list that is a permutation of `[0, 1, ..., k-1]`, and it is
3-stack-sortable iff `s(s(s(L)))` is sorted, i.e. equals `[0, ..., k-1]`. The fibbinary condition
on `k` is `k AND (k / 2) = 0` (bitwise), and oddness is `k % 2 = 1`.
-/

namespace OMA.S_oeis_a324965

/-- Fuel-bounded West stack-sorting map. -/
def stackSortAux : ℕ → List ℕ → List ℕ
  | 0, L => L
  | fuel + 1, L =>
      match L.max? with
      | none => []
      | some m =>
          stackSortAux fuel (L.takeWhile (fun x => x != m)) ++
            stackSortAux fuel ((L.dropWhile (fun x => x != m)).drop 1) ++ [m]

/-- West's stack-sorting map. -/
def stackSort (L : List ℕ) : List ℕ := stackSortAux L.length L

/-- A134664(k): the number of 3-stack-sortable permutations of `k` letters. -/
def A134664 (k : ℕ) : ℕ :=
  ((List.range k).permutations.toFinset.filter
    (fun L => stackSort (stackSort (stackSort L)) = List.range k)).card

/-- A324918(n) = Sum_{k=1..n} (A134664(k) mod 2). -/
def A324918 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A134664 k % 2

/-- A324964(k): `1` if `k` is an odd fibbinary number, else `0`. -/
def A324964 (k : ℕ) : ℕ := if k % 2 = 1 ∧ k &&& (k / 2) = 0 then 1 else 0

/-- A324965(n) = Sum_{k=0..n} A324964(k). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), A324964 k

theorem main : ∀ n : ℕ, 13 ≤ n → a n ≤ A324918 n := by
  sorry

end OMA.S_oeis_a324965
