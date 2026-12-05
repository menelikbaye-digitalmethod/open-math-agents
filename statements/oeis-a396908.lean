import Mathlib

/-!
# OEIS A396908: decimal places known from n terms of the continued fraction A390946

Source: https://oeis.org/A396908
Credit: Sudharsan Rajendiran

A390946 is the concatenation of the continued fraction expansions of the rationals
`prime(i)/prime(j)` for `i = 2, 3, 4, ...` and `j = 1, ..., i-1` (in this order; equivalently of
`prime(j)/prime(i)` with the integer part `0` omitted). Let `c(n) = [0; s_1, ..., s_n]` be the continued fraction built from the
first `n` terms `s_1, s_2, ...` of A390946. A396908(n) is the number of decimal places known after
`n` terms: the length of agreement of `c(n)` and the worst-case continuation
`[0; s_1, ..., s_n, 1]`. Jwalin Bhatt conjectured (Jul 2026) that `n / a(n)` tends to Lochs's
constant `6 ln 2 ln 10 / Pi^2` (A086819).

Conventions: continued fraction expansions of rationals are computed by the Euclidean algorithm
(`cfList p q`, with a fuel bound `q + 1`, which always suffices); this is the canonical expansion
(last term at least 2 unless it has a single term), as in the entry's program. The agreement
length is counted as in the entry's example, including the integer digit `0`: it is the least
`k ≥ 0` with `floor(10^k c(n)) ≠ floor(10^k c'(n))`, where `c'(n)` is the continued fraction with
the extra term `1` (for `n = 0` this gives `0`, as `c(0) = 0` and `c'(0) = 1`). The definition
reproduces all 69 listed terms. Here `prime(k) = Nat.nth Nat.Prime (k - 1)`.
-/

namespace OMA.S_oeis_a396908

/-- Continued fraction expansion of `p/q` by the Euclidean algorithm, with fuel `f`. -/
def cfAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, p, q => if q = 0 then [] else p / q :: cfAux f q (p % q)

/-- The continued fraction expansion of `p/q` (`q ≥ 1`). -/
def cfList (p q : ℕ) : List ℕ := cfAux (q + 1) p q

/-- The `k`-th prime, `prime(1) = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The rows of A390946 for `i = 2, ..., N + 1`. -/
noncomputable def block (N : ℕ) : List ℕ :=
  (List.range' 2 N).flatMap fun i =>
    (List.range' 1 (i - 1)).flatMap fun j => cfList (prime i) (prime j)

/-- The first `n` terms of A390946. -/
noncomputable def s (n : ℕ) : List ℕ := (block (n + 2)).take n

/-- The value of the finite continued fraction `[a_0; a_1, ..., a_m]`. -/
def ev : List ℕ → ℚ
  | [] => 0
  | [x] => x
  | x :: l => x + 1 / ev l

/-- A396908(n): the number of decimal places of `c(n)` that agree with the worst-case
continuation. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ⌊(10 : ℚ) ^ k * ev (0 :: s n)⌋ ≠ ⌊(10 : ℚ) ^ k * ev ((0 :: s n) ++ [1])⌋}

/-- Conjecture: `n / a(n)` tends to Lochs's constant `6 ln 2 ln 10 / Pi^2`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (a n : ℝ)) Filter.atTop
      (nhds (6 * Real.log 2 * Real.log 10 / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a396908
