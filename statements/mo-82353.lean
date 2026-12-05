import Mathlib

/-!
# Permutations, stopping times, Bessel functions, hook formula and Robinson-Schensted

Source: https://mathoverflow.net/questions/82353 (David Feldman).
Credit: @g-chauvel

For a permutation `π` of `{1, ..., n}`, let `P_π` be the insertion tableau of its
Robinson-Schensted pair, viewed as a function on `ℤ₊ × ℤ₊` (row `m`, column `n`, both counted
from `1`). Averaging `P_π` over all `n!` permutations and letting `n → ∞` defines `F(m, n)`.
The source asserts that this limit exists, and reports the values

* `F(1,1) = 1`,
* `F(1,2) = F(2,1) = e`,
* `F(2,2) = 1 + e² (I₀(2) - I₁(2)) ≈ 6.090678724` (Maple's `BesselI`, the modified Bessel
  function of the first kind),
* `F(1,3) = F(3,1) = F(2,2) - 1`, for which the author asks for an explanation.

These claims are stated together below. The remaining parts of the question (whether `F`
appears in the literature, and closed forms for general `m, n`) are requests, not claims, and
are not stated.

Conventions:
* `P_π` is built by Schensted row insertion of the word `π(1) π(2) ... π(n)`.
* Outside the shape of `P_π` the function is `0`, so a cell that is absent counts as `0` in
  the average. The source does not say this, but for fixed `(m, n)` the proportion of
  permutations whose shape misses the cell tends to `0`, and for `n = 1, ..., 10` this
  convention reproduces the source values numerically (`F(1,2) → 2.7183`, and `F(2,2)`,
  `F(1,3)` approach `6.09` and `5.09`).
* `I_ν(z) = ∑_{k ≥ 0} (z/2)^(2k+ν) / (k! (k+ν)!)` for natural `ν`.
-/

namespace OMA.S_mo_82353

open Filter Topology Real

/-- Schensted row insertion of `x` into a row `r` (an increasing list). If some entry of `r` is
larger than `x`, the first such entry `y` is replaced by `x` and `y` is bumped (`some y`).
Otherwise `x` is appended at the end of the row and nothing is bumped (`none`). -/
def rowInsert (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: r =>
    if x < y then (x :: r, some y)
    else
      let p := rowInsert x r
      (y :: p.1, p.2)

/-- Schensted insertion of `x` into a tableau, given as its list of rows, top row first:
insert `x` into the first row, and insert the bumped entry, if any, into the rows below. -/
def schenstedInsert (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | r :: t =>
    match rowInsert x r with
    | (r', none) => r' :: t
    | (r', some y) => r' :: schenstedInsert y t

/-- The insertion tableau of a word: insert its letters one by one, from left to right. -/
def insertionTableau (w : List ℕ) : List (List ℕ) :=
  w.foldl (fun T x => schenstedInsert x T) []

/-- The entry of a tableau in row `i` and column `j`, both counted from `1`; `0` outside the
shape. -/
def entry (T : List (List ℕ)) (i j : ℕ) : ℕ :=
  (T.getD (i - 1) []).getD (j - 1) 0

/-- The Robinson-Schensted insertion tableau `P_π` of a permutation `π` of `{1, ..., n}`,
here `Fin n` shifted by one: the insertion tableau of the word `π(1) π(2) ... π(n)`. -/
def tableauP (n : ℕ) (σ : Equiv.Perm (Fin n)) : List (List ℕ) :=
  insertionTableau (List.ofFn fun k : Fin n => (σ k : ℕ) + 1)

/-- The average of `P_π(i, j)` over all `n!` permutations `π` of `{1, ..., n}`. -/
noncomputable def avgP (n i j : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (entry (tableauP n σ) i j : ℝ)) / (n.factorial : ℝ)

/-- The modified Bessel function of the first kind of natural order `ν` (Maple's
`BesselI(ν, z)`), on the reals: `I_ν(z) = ∑_{k ≥ 0} (z/2)^(2k+ν) / (k! (k+ν)!)`. -/
noncomputable def besselI (ν : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (z / 2) ^ (2 * k + ν) / ((k.factorial : ℝ) * ((k + ν).factorial : ℝ))

/-- The limit `F(m, n)` of the average insertion tableau exists for every cell `(m, n)` of
`ℤ₊ × ℤ₊`, and `F(1,1) = 1`, `F(1,2) = F(2,1) = e`, `F(2,2) = 1 + e² (I₀(2) - I₁(2))`,
`F(1,3) = F(3,1) = F(2,2) - 1`. -/
theorem main :
    ∃ F : ℕ → ℕ → ℝ,
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Tendsto (fun N => avgP N m n) atTop (𝓝 (F m n))) ∧
      F 1 1 = 1 ∧ F 1 2 = exp 1 ∧ F 2 1 = exp 1 ∧
      F 2 2 = 1 + exp 2 * (besselI 0 2 - besselI 1 2) ∧
      F 1 3 = F 2 2 - 1 ∧ F 3 1 = F 2 2 - 1 := by
  sorry

end OMA.S_mo_82353
