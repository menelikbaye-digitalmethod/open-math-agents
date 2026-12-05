import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Elegant algorithm for A140717

Source: https://mathoverflow.net/questions/477465
OEIS: https://oeis.org/A140717

Let `T(n, k)` be the number of Dyck paths `d` of semilength `n` such that
`(sum of peak heights of d) - (number of peaks of d) = k`, with row polynomial
`R(n, z) = ∑_{k=0}^{⌊n^2/4⌋} T(n, k) z^k`, and `S(n, z)` defined by
`∑_{n≥0} S(n, z) x^n = 1 / (1 - ∑_{n≥0} R(n, z) x^{n+1})`.

Starting from `ν = (1, ..., 1)` of length `n` and `t = ν`, for `i = 1, ..., n - 1`
and `j = i + 1, ..., n`, simultaneously update
`[ν_i, ν_j] := [ν_i + z^(j - i) ν_j, ν_i + ν_j]` (original) or
`[ν_i, ν_j] := [ν_i + z^(j - i) ν_j, z ν_i + ν_j]` (UPD1),
and after each `j`-loop set `t_{i+1} := ν_{i+1}`.
The conjectures state that after the transform, `t_i = S(i, z)` (original) and
`t_i = R(i, z)` (UPD1) for all `1 ≤ i ≤ n`.
-/

namespace OMA.S_mo_477465

open scoped BigOperators

/-- Traverses a list of `DyckStep`s starting from height `h`, returning
`(sum of peak heights, number of peaks)`, where each peak `U` immediately followed by `D`
has apex height `h + 1`. -/
def peakStatsAux : ℕ → List DyckStep → ℕ × ℕ
  | _, [] => (0, 0)
  | h, DyckStep.U :: DyckStep.D :: rest =>
      let r := peakStatsAux h rest
      (r.1 + (h + 1), r.2 + 1)
  | h, DyckStep.U :: rest => peakStatsAux (h + 1) rest
  | h, DyckStep.D :: rest => peakStatsAux (h - 1) rest

/-- The sum of the apex heights of all peaks (`U` immediately followed by `D`) in a Dyck path. -/
def sumPeakHeights (d : DyckWord) : ℕ :=
  (peakStatsAux 0 d.toList).1

/-- The number of peaks (`U` immediately followed by `D`) in a Dyck path. -/
def numPeaks (d : DyckWord) : ℕ :=
  (peakStatsAux 0 d.toList).2

/-- OEIS A140717: the number of Dyck paths `d` of semilength `n` such that
`sumPeakHeights d - numPeaks d = k`. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun d : { d : DyckWord // d.semilength = n } =>
    sumPeakHeights d.1 - numPeaks d.1 = k).card

/-- The `n`-th row polynomial `R(n, z) = ∑_{k=0}^{⌊n^2/4⌋} T(n, k) z^k` of A140717. -/
noncomputable def R (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n ^ 2 / 4 + 1), (T n k : ℤ) • Polynomial.X ^ k

/-- Polynomials `S(n, z)` satisfying
`∑_{n≥0} S(n, z) x^n = 1 / (1 - ∑_{n≥0} R(n, z) x^{n+1})`, i.e.,
`S(0, z) = 1` and `S(n + 1, z) = ∑_{m=0}^{n} R(m, z) S(n - m, z)`. -/
noncomputable def S : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => ∑ m ∈ Finset.range (n + 1), R m * S (n - m)
termination_by n => n
decreasing_by omega

/-- Simultaneous update `[ν_i, ν_j] := [A + z^(j - i) * B, c * A + B]` on 0-indexed list `v`. -/
noncomputable def stepPair (c : Polynomial ℤ) (v : List (Polynomial ℤ)) (i j : ℕ) :
    List (Polynomial ℤ) :=
  let a := v.getD i 0
  let b := v.getD j 0
  (v.set i (a + Polynomial.X ^ (j - i) * b)).set j (c * a + b)

/-- Inner `j`-loop for 0-indexed `i`, iterating `j = i + 1, ..., n - 1`. -/
noncomputable def innerLoop (c : Polynomial ℤ) (n i : ℕ) (v : List (Polynomial ℤ)) :
    List (Polynomial ℤ) :=
  (List.range' (i + 1) (n - (i + 1))).foldl (fun acc j => stepPair c acc i j) v

/-- Runs the MO 477465 transform on a length-`n` vector of `1`s with multiplier `c`,
updating `t_{i+1} := ν_{i+1}` after each inner `j`-loop, and returns the resulting vector `t`. -/
noncomputable def runAlgo (c : Polynomial ℤ) (n : ℕ) : List (Polynomial ℤ) :=
  let init := List.replicate n (1 : Polynomial ℤ)
  ((List.range (n - 1)).foldl
    (fun (st : List (Polynomial ℤ) × List (Polynomial ℤ)) i =>
      let v' := innerLoop c n i st.1
      let t' := st.2.set (i + 1) (v'.getD (i + 1) 0)
      (v', t'))
    (init, init)).2

/-- Vector `t` produced by the original MO 477465 algorithm (`[A + z^(j - i) B, A + B]`). -/
noncomputable def algoOrig (n : ℕ) : List (Polynomial ℤ) :=
  runAlgo 1 n

/-- Vector `t` produced by the UPD1 MO 477465 algorithm (`[A + z^(j - i) B, z A + B]`). -/
noncomputable def algoUpd1 (n : ℕ) : List (Polynomial ℤ) :=
  runAlgo Polynomial.X n

theorem main :
    ∀ (n idx : ℕ), idx < n →
      (algoOrig n).getD idx 0 = S (idx + 1) ∧
      (algoUpd1 n).getD idx 0 = R (idx + 1) := by
  sorry

end OMA.S_mo_477465
