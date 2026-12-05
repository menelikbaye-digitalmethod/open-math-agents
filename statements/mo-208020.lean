import Mathlib

/-!
# Many consecutive zero cyclic inner products are exponentially unlikely

Source: https://mathoverflow.net/questions/208020
Credit: Sudharsan Rajendiran

Let `v` be uniform in `{-1, 1}^n` and, independently, let `w` have independent entries with
`P(w_j = 1) = P(w_j = -1) = 1/4` and `P(w_j = 0) = 1/2`. Indexing from `0`, let
`C_i = ∑_{j=0}^{n-1} w_j v_{(i+j) mod n}` be the inner product of `w` with the `i`-th rotation
of `v`. The asker guesses that the first roughly `n / log_2 n` conditional probabilities
`P(C_i = 0 | C_j = 0 for all j < i)` are all of order `1/√n`, and asks (second question)
whether there is a constant `c ≥ 1` such that for all sufficiently large `n`,
`P(C_i = 0 for all i ≤ n / log_2 n) ≤ 2^(-n/c)`. We state this in the direction the asker's
guess supports (the question itself is posed as a question).

Conventions: `v` is encoded as `Fin n → Bool` (`true ↦ 1`, `false ↦ -1`) and `w` as
`Fin n → Fin 3` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`); the probability is the exact finite weighted sum
over all pairs `(v, w)`. The index `i` ranges over natural numbers with `i ≤ n / log_2 n`
(as real numbers). A Python brute force confirms `P(C_0 = 0) · √(π n) → 1` for these
definitions.
-/

namespace OMA.S_mo_208020

/-- The value `±1` of an entry of `v`. -/
def vval (b : Bool) : ℤ := if b then 1 else -1

/-- The value `0, 1, -1` of an entry of `w`. -/
def wval (t : Fin 3) : ℤ := if t = 0 then 0 else if t = 1 then 1 else -1

/-- Entry `j` of a vector of length `n`, as a function on `ℕ` (zero outside the range). -/
def entV {n : ℕ} (v : Fin n → Bool) (j : ℕ) : ℤ := if h : j < n then vval (v ⟨j, h⟩) else 0

/-- Entry `j` of `w`, as a function on `ℕ`. -/
def entW {n : ℕ} (w : Fin n → Fin 3) (j : ℕ) : ℤ := if h : j < n then wval (w ⟨j, h⟩) else 0

/-- `C_i = ∑_{j < n} w_j v_{(i+j) mod n}`. -/
def C {n : ℕ} (v : Fin n → Bool) (w : Fin n → Fin 3) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, entW w j * entV v ((i + j) % n)

/-- Probability weight of `w`: `1/2` per zero entry, `1/4` per nonzero entry. -/
noncomputable def weightW {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  ∏ j : Fin n, (if w j = 0 then (1 / 2 : ℝ) else 1 / 4)

open Classical in
/-- `P(C_i = 0 for all i ≤ n / log_2 n)`. -/
noncomputable def prob (n : ℕ) : ℝ :=
  ∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
    if ∀ i : ℕ, (i : ℝ) ≤ (n : ℝ) / Real.logb 2 n → C v w i = 0 then
      (1 / 2 : ℝ) ^ n * weightW w
    else 0

theorem main :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → prob n ≤ (2 : ℝ) ^ (-(n : ℝ) / c) := by
  sorry

end OMA.S_mo_208020
