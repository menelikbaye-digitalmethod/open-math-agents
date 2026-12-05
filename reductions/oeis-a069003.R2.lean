import OMAStatements.S_oeis_a069003

/-!
Reduction oeis-a069003.R2 of A069003: smallest `d` with `n^2 + d^2` prime.

The finite part `1 ≤ n ≤ 700` is proved here by explicit witnesses (a table of `d` values, each
primality checked by `norm_num`); the two hypotheses are the same two conjuncts for `n > 700`.
The first hypothesis (existence of some `d`) and the second (the `4*sqrt(n+1)` bound) are
independent: if no `d` existed then `a n = 0` would satisfy the bound vacuously.
-/

namespace OMA.R_oeis_a069003_R2

open OMA.S_oeis_a069003

/-- For every `n > 700` some `d` makes `n^2 + d^2` prime. -/
def H1 : Prop := ∀ n : ℕ, 700 < n → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

/-- For every `n > 700`, the least such `d` is at most `4*sqrt(n+1)`. -/
def H2 : Prop := ∀ n : ℕ, 700 < n → (a n : ℝ) ≤ 4 * Real.sqrt ((n + 1 : ℝ))

/-- `d^2 ≤ 16*(n+1)` implies `d ≤ 4*sqrt(n+1)`. -/
lemma bound_of_sq (d n : ℕ) (h : d ^ 2 ≤ 16 * (n + 1)) :
    (d : ℝ) ≤ 4 * Real.sqrt ((n + 1 : ℝ)) := by
  have h' : (d : ℝ) ^ 2 ≤ 16 * (((n : ℝ) + 1)) := by
    have : ((d ^ 2 : ℕ) : ℝ) ≤ ((16 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hs : Real.sqrt (16 * ((n : ℝ) + 1)) = 4 * Real.sqrt ((n : ℝ) + 1) := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [← hs]
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr h'

/-- The finite part: the statement for `1 ≤ n ≤ 700`, by explicit witnesses. -/
lemma finite (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 700) :
    (∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)) ∧ (a n : ℝ) ≤ 4 * Real.sqrt ((n + 1 : ℝ)) := by
  interval_cases n
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 1 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (1 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 1) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 2 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (2 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 2) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 3 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (3 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 3) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 4 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (4 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 4) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 5 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (5 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 5) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 6 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (6 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 6) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 7 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (7 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 7) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 8 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (8 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 8) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 9 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (9 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 9) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 10 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (10 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 10) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 11 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (11 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 11) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 12 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (12 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 12) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 13 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (13 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 13) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 14 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (14 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 14) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 15 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (15 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 15) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 16 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (16 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 16) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 17 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (17 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 17) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 18 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (18 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 18) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 19 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (19 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 19) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 20 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (20 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 20) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 21 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (21 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 21) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 22 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (22 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 22) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 23 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (23 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 23) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 24 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (24 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 24) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 25 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (25 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 25) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 26 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (26 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 26) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 27 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (27 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 27) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 28 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (28 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 28) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 29 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (29 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 29) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 30 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (30 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 30) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 31 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (31 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 31) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 32 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (32 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 32) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 33 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (33 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 33) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 34 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (34 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 34) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 35 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (35 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 35) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 36 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (36 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 36) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 37 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (37 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 37) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 38 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (38 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 38) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 39 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (39 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 39) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 40 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (40 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 40) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 41 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (41 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 41) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 42 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (42 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 42) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 43 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (43 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 43) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 44 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (44 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 44) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 45 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (45 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 45) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 46 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (46 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 46) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 47 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (47 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 47) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 48 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (48 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 48) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 49 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (49 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 49) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 50 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (50 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 50) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 51 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (51 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 51) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 52 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (52 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 52) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 53 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (53 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 53) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 54 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (54 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 54) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 55 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (55 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 55) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 56 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (56 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 56) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 57 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (57 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 57) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 58 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (58 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 58) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 59 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (59 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 59) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 60 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (60 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 60) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 61 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (61 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 61) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 62 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (62 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 62) (by norm_num))
  · refine ⟨⟨32, by norm_num⟩, ?_⟩
    have hle : a 63 ≤ 32 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (63 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 32) (n := 63) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 64 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (64 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 64) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 65 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (65 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 65) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 66 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (66 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 66) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 67 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (67 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 67) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 68 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (68 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 68) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 69 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (69 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 69) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 70 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (70 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 70) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 71 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (71 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 71) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 72 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (72 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 72) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 73 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (73 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 73) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 74 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (74 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 74) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 75 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (75 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 75) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 76 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (76 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 76) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 77 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (77 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 77) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 78 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (78 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 78) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 79 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (79 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 79) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 80 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (80 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 80) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 81 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (81 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 81) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 82 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (82 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 82) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 83 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (83 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 83) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 84 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (84 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 84) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 85 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (85 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 85) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 86 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (86 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 86) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 87 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (87 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 87) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 88 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (88 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 88) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 89 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (89 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 89) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 90 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (90 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 90) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 91 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (91 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 91) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 92 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (92 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 92) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 93 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (93 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 93) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 94 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (94 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 94) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 95 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (95 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 95) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 96 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (96 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 96) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 97 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (97 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 97) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 98 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (98 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 98) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 99 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (99 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 99) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 100 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (100 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 100) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 101 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (101 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 101) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 102 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (102 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 102) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 103 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (103 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 103) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 104 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (104 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 104) (by norm_num))
  · refine ⟨⟨26, by norm_num⟩, ?_⟩
    have hle : a 105 ≤ 26 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (105 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 26) (n := 105) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 106 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (106 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 106) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 107 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (107 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 107) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 108 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (108 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 108) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 109 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (109 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 109) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 110 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (110 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 110) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 111 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (111 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 111) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 112 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (112 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 112) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 113 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (113 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 113) (by norm_num))
  · refine ⟨⟨35, by norm_num⟩, ?_⟩
    have hle : a 114 ≤ 35 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (114 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 35) (n := 114) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 115 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (115 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 115) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 116 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (116 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 116) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 117 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (117 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 117) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 118 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (118 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 118) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 119 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (119 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 119) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 120 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (120 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 120) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 121 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (121 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 121) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 122 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (122 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 122) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 123 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (123 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 123) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 124 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (124 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 124) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 125 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (125 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 125) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 126 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (126 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 126) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 127 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (127 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 127) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 128 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (128 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 128) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 129 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (129 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 129) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 130 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (130 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 130) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 131 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (131 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 131) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 132 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (132 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 132) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 133 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (133 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 133) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 134 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (134 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 134) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 135 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (135 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 135) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 136 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (136 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 136) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 137 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (137 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 137) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 138 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (138 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 138) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 139 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (139 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 139) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 140 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (140 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 140) (by norm_num))
  · refine ⟨⟨40, by norm_num⟩, ?_⟩
    have hle : a 141 ≤ 40 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (141 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 40) (n := 141) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 142 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (142 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 142) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 143 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (143 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 143) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 144 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (144 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 144) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 145 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (145 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 145) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 146 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (146 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 146) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 147 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (147 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 147) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 148 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (148 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 148) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 149 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (149 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 149) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 150 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (150 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 150) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 151 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (151 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 151) (by norm_num))
  · refine ⟨⟨23, by norm_num⟩, ?_⟩
    have hle : a 152 ≤ 23 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (152 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 23) (n := 152) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 153 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (153 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 153) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 154 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (154 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 154) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 155 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (155 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 155) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 156 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (156 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 156) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 157 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (157 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 157) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 158 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (158 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 158) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 159 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (159 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 159) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 160 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (160 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 160) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 161 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (161 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 161) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 162 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (162 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 162) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 163 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (163 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 163) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 164 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (164 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 164) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 165 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (165 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 165) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 166 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (166 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 166) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 167 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (167 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 167) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 168 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (168 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 168) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 169 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (169 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 169) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 170 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (170 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 170) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 171 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (171 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 171) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 172 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (172 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 172) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 173 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (173 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 173) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 174 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (174 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 174) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 175 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (175 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 175) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 176 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (176 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 176) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 177 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (177 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 177) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 178 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (178 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 178) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 179 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (179 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 179) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 180 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (180 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 180) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 181 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (181 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 181) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 182 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (182 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 182) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 183 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (183 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 183) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 184 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (184 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 184) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 185 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (185 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 185) (by norm_num))
  · refine ⟨⟨25, by norm_num⟩, ?_⟩
    have hle : a 186 ≤ 25 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (186 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 25) (n := 186) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 187 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (187 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 187) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 188 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (188 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 188) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 189 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (189 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 189) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 190 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (190 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 190) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 191 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (191 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 191) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 192 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (192 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 192) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 193 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (193 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 193) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 194 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (194 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 194) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 195 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (195 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 195) (by norm_num))
  · refine ⟨⟨25, by norm_num⟩, ?_⟩
    have hle : a 196 ≤ 25 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (196 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 25) (n := 196) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 197 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (197 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 197) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 198 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (198 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 198) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 199 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (199 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 199) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 200 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (200 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 200) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 201 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (201 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 201) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 202 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (202 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 202) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 203 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (203 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 203) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 204 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (204 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 204) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 205 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (205 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 205) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 206 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (206 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 206) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 207 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (207 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 207) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 208 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (208 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 208) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 209 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (209 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 209) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 210 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (210 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 210) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 211 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (211 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 211) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 212 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (212 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 212) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 213 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (213 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 213) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 214 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (214 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 214) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 215 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (215 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 215) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 216 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (216 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 216) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 217 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (217 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 217) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 218 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (218 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 218) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 219 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (219 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 219) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 220 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (220 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 220) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 221 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (221 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 221) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 222 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (222 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 222) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 223 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (223 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 223) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 224 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (224 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 224) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 225 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (225 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 225) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 226 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (226 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 226) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 227 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (227 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 227) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 228 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (228 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 228) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 229 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (229 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 229) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 230 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (230 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 230) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 231 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (231 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 231) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 232 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (232 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 232) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 233 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (233 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 233) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 234 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (234 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 234) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 235 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (235 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 235) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 236 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (236 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 236) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 237 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (237 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 237) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 238 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (238 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 238) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 239 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (239 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 239) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 240 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (240 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 240) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 241 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (241 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 241) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 242 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (242 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 242) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 243 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (243 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 243) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 244 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (244 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 244) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 245 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (245 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 245) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 246 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (246 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 246) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 247 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (247 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 247) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 248 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (248 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 248) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 249 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (249 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 249) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 250 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (250 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 250) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 251 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (251 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 251) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 252 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (252 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 252) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 253 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (253 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 253) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 254 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (254 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 254) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 255 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (255 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 255) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 256 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (256 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 256) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 257 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (257 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 257) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 258 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (258 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 258) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 259 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (259 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 259) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 260 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (260 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 260) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 261 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (261 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 261) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 262 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (262 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 262) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 263 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (263 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 263) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 264 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (264 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 264) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 265 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (265 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 265) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 266 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (266 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 266) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 267 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (267 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 267) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 268 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (268 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 268) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 269 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (269 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 269) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 270 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (270 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 270) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 271 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (271 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 271) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 272 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (272 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 272) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 273 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (273 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 273) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 274 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (274 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 274) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 275 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (275 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 275) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 276 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (276 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 276) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 277 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (277 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 277) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 278 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (278 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 278) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 279 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (279 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 279) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 280 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (280 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 280) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 281 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (281 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 281) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 282 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (282 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 282) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 283 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (283 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 283) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 284 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (284 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 284) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 285 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (285 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 285) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 286 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (286 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 286) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 287 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (287 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 287) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 288 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (288 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 288) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 289 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (289 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 289) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 290 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (290 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 290) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 291 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (291 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 291) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 292 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (292 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 292) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 293 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (293 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 293) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 294 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (294 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 294) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 295 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (295 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 295) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 296 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (296 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 296) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 297 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (297 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 297) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 298 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (298 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 298) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 299 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (299 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 299) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 300 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (300 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 300) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 301 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (301 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 301) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 302 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (302 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 302) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 303 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (303 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 303) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 304 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (304 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 304) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 305 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (305 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 305) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 306 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (306 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 306) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 307 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (307 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 307) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 308 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (308 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 308) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 309 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (309 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 309) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 310 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (310 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 310) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 311 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (311 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 311) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 312 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (312 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 312) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 313 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (313 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 313) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 314 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (314 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 314) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 315 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (315 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 315) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 316 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (316 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 316) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 317 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (317 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 317) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 318 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (318 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 318) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 319 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (319 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 319) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 320 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (320 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 320) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 321 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (321 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 321) (by norm_num))
  · refine ⟨⟨25, by norm_num⟩, ?_⟩
    have hle : a 322 ≤ 25 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (322 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 25) (n := 322) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 323 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (323 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 323) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 324 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (324 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 324) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 325 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (325 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 325) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 326 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (326 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 326) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 327 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (327 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 327) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 328 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (328 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 328) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 329 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (329 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 329) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 330 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (330 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 330) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 331 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (331 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 331) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 332 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (332 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 332) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 333 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (333 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 333) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 334 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (334 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 334) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 335 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (335 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 335) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 336 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (336 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 336) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 337 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (337 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 337) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 338 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (338 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 338) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 339 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (339 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 339) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 340 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (340 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 340) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 341 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (341 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 341) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 342 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (342 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 342) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 343 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (343 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 343) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 344 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (344 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 344) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 345 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (345 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 345) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 346 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (346 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 346) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 347 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (347 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 347) (by norm_num))
  · refine ⟨⟨23, by norm_num⟩, ?_⟩
    have hle : a 348 ≤ 23 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (348 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 23) (n := 348) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 349 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (349 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 349) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 350 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (350 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 350) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 351 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (351 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 351) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 352 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (352 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 352) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 353 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (353 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 353) (by norm_num))
  · refine ⟨⟨25, by norm_num⟩, ?_⟩
    have hle : a 354 ≤ 25 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (354 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 25) (n := 354) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 355 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (355 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 355) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 356 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (356 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 356) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 357 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (357 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 357) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 358 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (358 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 358) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 359 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (359 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 359) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 360 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (360 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 360) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 361 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (361 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 361) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 362 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (362 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 362) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 363 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (363 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 363) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 364 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (364 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 364) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 365 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (365 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 365) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 366 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (366 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 366) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 367 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (367 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 367) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 368 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (368 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 368) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 369 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (369 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 369) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 370 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (370 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 370) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 371 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (371 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 371) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 372 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (372 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 372) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 373 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (373 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 373) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 374 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (374 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 374) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 375 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (375 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 375) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 376 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (376 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 376) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 377 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (377 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 377) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 378 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (378 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 378) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 379 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (379 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 379) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 380 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (380 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 380) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 381 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (381 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 381) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 382 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (382 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 382) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 383 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (383 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 383) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 384 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (384 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 384) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 385 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (385 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 385) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 386 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (386 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 386) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 387 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (387 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 387) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 388 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (388 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 388) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 389 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (389 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 389) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 390 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (390 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 390) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 391 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (391 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 391) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 392 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (392 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 392) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 393 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (393 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 393) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 394 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (394 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 394) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 395 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (395 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 395) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 396 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (396 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 396) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 397 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (397 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 397) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 398 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (398 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 398) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 399 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (399 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 399) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 400 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (400 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 400) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 401 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (401 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 401) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 402 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (402 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 402) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 403 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (403 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 403) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 404 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (404 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 404) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 405 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (405 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 405) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 406 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (406 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 406) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 407 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (407 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 407) (by norm_num))
  · refine ⟨⟨47, by norm_num⟩, ?_⟩
    have hle : a 408 ≤ 47 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (408 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 47) (n := 408) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 409 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (409 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 409) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 410 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (410 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 410) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 411 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (411 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 411) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 412 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (412 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 412) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 413 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (413 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 413) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 414 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (414 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 414) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 415 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (415 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 415) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 416 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (416 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 416) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 417 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (417 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 417) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 418 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (418 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 418) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 419 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (419 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 419) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 420 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (420 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 420) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 421 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (421 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 421) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 422 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (422 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 422) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 423 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (423 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 423) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 424 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (424 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 424) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 425 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (425 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 425) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 426 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (426 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 426) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 427 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (427 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 427) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 428 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (428 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 428) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 429 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (429 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 429) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 430 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (430 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 430) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 431 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (431 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 431) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 432 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (432 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 432) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 433 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (433 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 433) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 434 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (434 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 434) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 435 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (435 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 435) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 436 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (436 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 436) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 437 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (437 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 437) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 438 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (438 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 438) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 439 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (439 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 439) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 440 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (440 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 440) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 441 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (441 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 441) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 442 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (442 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 442) (by norm_num))
  · refine ⟨⟨28, by norm_num⟩, ?_⟩
    have hle : a 443 ≤ 28 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (443 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 28) (n := 443) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 444 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (444 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 444) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 445 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (445 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 445) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 446 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (446 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 446) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 447 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (447 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 447) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 448 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (448 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 448) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 449 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (449 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 449) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 450 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (450 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 450) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 451 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (451 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 451) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 452 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (452 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 452) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 453 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (453 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 453) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 454 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (454 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 454) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 455 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (455 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 455) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 456 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (456 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 456) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 457 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (457 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 457) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 458 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (458 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 458) (by norm_num))
  · refine ⟨⟨40, by norm_num⟩, ?_⟩
    have hle : a 459 ≤ 40 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (459 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 40) (n := 459) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 460 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (460 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 460) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 461 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (461 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 461) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 462 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (462 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 462) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 463 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (463 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 463) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 464 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (464 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 464) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 465 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (465 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 465) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 466 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (466 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 466) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 467 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (467 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 467) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 468 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (468 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 468) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 469 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (469 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 469) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 470 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (470 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 470) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 471 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (471 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 471) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 472 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (472 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 472) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 473 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (473 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 473) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 474 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (474 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 474) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 475 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (475 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 475) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 476 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (476 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 476) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 477 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (477 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 477) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 478 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (478 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 478) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 479 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (479 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 479) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 480 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (480 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 480) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 481 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (481 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 481) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 482 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (482 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 482) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 483 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (483 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 483) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 484 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (484 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 484) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 485 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (485 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 485) (by norm_num))
  · refine ⟨⟨31, by norm_num⟩, ?_⟩
    have hle : a 486 ≤ 31 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (486 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 31) (n := 486) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 487 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (487 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 487) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 488 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (488 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 488) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 489 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (489 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 489) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 490 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (490 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 490) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 491 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (491 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 491) (by norm_num))
  · refine ⟨⟨25, by norm_num⟩, ?_⟩
    have hle : a 492 ≤ 25 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (492 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 25) (n := 492) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 493 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (493 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 493) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 494 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (494 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 494) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 495 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (495 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 495) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 496 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (496 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 496) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 497 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (497 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 497) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 498 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (498 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 498) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 499 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (499 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 499) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 500 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (500 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 500) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 501 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (501 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 501) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 502 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (502 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 502) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 503 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (503 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 503) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 504 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (504 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 504) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 505 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (505 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 505) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 506 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (506 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 506) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 507 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (507 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 507) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 508 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (508 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 508) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 509 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (509 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 509) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 510 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (510 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 510) (by norm_num))
  · refine ⟨⟨24, by norm_num⟩, ?_⟩
    have hle : a 511 ≤ 24 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (511 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 24) (n := 511) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 512 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (512 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 512) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 513 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (513 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 513) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 514 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (514 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 514) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 515 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (515 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 515) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 516 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (516 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 516) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 517 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (517 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 517) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 518 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (518 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 518) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 519 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (519 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 519) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 520 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (520 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 520) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 521 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (521 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 521) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 522 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (522 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 522) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 523 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (523 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 523) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 524 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (524 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 524) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 525 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (525 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 525) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 526 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (526 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 526) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 527 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (527 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 527) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 528 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (528 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 528) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 529 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (529 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 529) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 530 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (530 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 530) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 531 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (531 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 531) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 532 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (532 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 532) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 533 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (533 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 533) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 534 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (534 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 534) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 535 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (535 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 535) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 536 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (536 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 536) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 537 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (537 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 537) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 538 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (538 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 538) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 539 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (539 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 539) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 540 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (540 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 540) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 541 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (541 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 541) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 542 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (542 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 542) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 543 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (543 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 543) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 544 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (544 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 544) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 545 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (545 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 545) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 546 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (546 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 546) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 547 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (547 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 547) (by norm_num))
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have hle : a 548 ≤ 17 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (548 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 17) (n := 548) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 549 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (549 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 549) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 550 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (550 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 550) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 551 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (551 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 551) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 552 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (552 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 552) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 553 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (553 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 553) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 554 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (554 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 554) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 555 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (555 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 555) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 556 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (556 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 556) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 557 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (557 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 557) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 558 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (558 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 558) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 559 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (559 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 559) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 560 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (560 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 560) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 561 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (561 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 561) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 562 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (562 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 562) (by norm_num))
  · refine ⟨⟨22, by norm_num⟩, ?_⟩
    have hle : a 563 ≤ 22 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (563 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 22) (n := 563) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 564 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (564 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 564) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 565 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (565 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 565) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 566 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (566 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 566) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 567 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (567 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 567) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 568 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (568 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 568) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 569 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (569 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 569) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 570 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (570 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 570) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 571 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (571 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 571) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 572 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (572 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 572) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 573 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (573 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 573) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 574 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (574 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 574) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 575 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (575 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 575) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 576 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (576 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 576) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 577 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (577 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 577) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 578 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (578 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 578) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 579 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (579 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 579) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 580 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (580 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 580) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 581 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (581 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 581) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 582 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (582 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 582) (by norm_num))
  · refine ⟨⟨30, by norm_num⟩, ?_⟩
    have hle : a 583 ≤ 30 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (583 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 30) (n := 583) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 584 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (584 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 584) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 585 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (585 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 585) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 586 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (586 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 586) (by norm_num))
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have hle : a 587 ≤ 18 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (587 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 18) (n := 587) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 588 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (588 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 588) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 589 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (589 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 589) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 590 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (590 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 590) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 591 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (591 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 591) (by norm_num))
  · refine ⟨⟨45, by norm_num⟩, ?_⟩
    have hle : a 592 ≤ 45 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (592 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 45) (n := 592) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 593 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (593 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 593) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 594 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (594 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 594) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 595 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (595 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 595) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 596 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (596 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 596) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 597 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (597 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 597) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 598 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (598 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 598) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 599 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (599 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 599) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 600 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (600 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 600) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 601 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (601 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 601) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 602 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (602 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 602) (by norm_num))
  · refine ⟨⟨28, by norm_num⟩, ?_⟩
    have hle : a 603 ≤ 28 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (603 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 28) (n := 603) (by norm_num))
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have hle : a 604 ≤ 11 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (604 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 11) (n := 604) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 605 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (605 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 605) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 606 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (606 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 606) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 607 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (607 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 607) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 608 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (608 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 608) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 609 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (609 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 609) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 610 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (610 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 610) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 611 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (611 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 611) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 612 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (612 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 612) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 613 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (613 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 613) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 614 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (614 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 614) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 615 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (615 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 615) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 616 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (616 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 616) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 617 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (617 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 617) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 618 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (618 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 618) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 619 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (619 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 619) (by norm_num))
  · refine ⟨⟨9, by norm_num⟩, ?_⟩
    have hle : a 620 ≤ 9 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (620 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 9) (n := 620) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 621 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (621 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 621) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 622 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (622 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 622) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 623 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (623 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 623) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 624 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (624 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 624) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 625 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (625 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 625) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 626 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (626 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 626) (by norm_num))
  · refine ⟨⟨32, by norm_num⟩, ?_⟩
    have hle : a 627 ≤ 32 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (627 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 32) (n := 627) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 628 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (628 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 628) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 629 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (629 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 629) (by norm_num))
  · refine ⟨⟨23, by norm_num⟩, ?_⟩
    have hle : a 630 ≤ 23 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (630 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 23) (n := 630) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 631 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (631 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 631) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 632 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (632 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 632) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 633 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (633 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 633) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 634 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (634 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 634) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 635 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (635 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 635) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 636 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (636 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 636) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 637 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (637 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 637) (by norm_num))
  · refine ⟨⟨23, by norm_num⟩, ?_⟩
    have hle : a 638 ≤ 23 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (638 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 23) (n := 638) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 639 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (639 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 639) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 640 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (640 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 640) (by norm_num))
  · refine ⟨⟨26, by norm_num⟩, ?_⟩
    have hle : a 641 ≤ 26 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (641 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 26) (n := 641) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 642 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (642 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 642) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 643 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (643 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 643) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 644 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (644 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 644) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 645 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (645 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 645) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 646 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (646 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 646) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 647 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (647 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 647) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 648 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (648 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 648) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 649 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (649 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 649) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 650 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (650 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 650) (by norm_num))
  · refine ⟨⟨50, by norm_num⟩, ?_⟩
    have hle : a 651 ≤ 50 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (651 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 50) (n := 651) (by norm_num))
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have hle : a 652 ≤ 13 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (652 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 13) (n := 652) (by norm_num))
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have hle : a 653 ≤ 12 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (653 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 12) (n := 653) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 654 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (654 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 654) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 655 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (655 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 655) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 656 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (656 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 656) (by norm_num))
  · refine ⟨⟨28, by norm_num⟩, ?_⟩
    have hle : a 657 ≤ 28 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (657 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 28) (n := 657) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 658 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (658 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 658) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 659 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (659 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 659) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 660 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (660 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 660) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 661 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (661 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 661) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 662 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (662 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 662) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 663 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (663 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 663) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 664 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (664 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 664) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 665 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (665 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 665) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 666 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (666 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 666) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 667 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (667 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 667) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 668 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (668 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 668) (by norm_num))
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have hle : a 669 ≤ 14 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (669 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 14) (n := 669) (by norm_num))
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have hle : a 670 ≤ 19 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (670 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 19) (n := 670) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 671 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (671 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 671) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 672 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (672 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 672) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 673 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (673 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 673) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 674 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (674 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 674) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 675 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (675 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 675) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 676 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (676 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 676) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 677 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (677 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 677) (by norm_num))
  · refine ⟨⟨37, by norm_num⟩, ?_⟩
    have hle : a 678 ≤ 37 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (678 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 37) (n := 678) (by norm_num))
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have hle : a 679 ≤ 16 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (679 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 16) (n := 679) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 680 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (680 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 680) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 681 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (681 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 681) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 682 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (682 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 682) (by norm_num))
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    have hle : a 683 ≤ 8 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (683 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 8) (n := 683) (by norm_num))
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    have hle : a 684 ≤ 5 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (684 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 5) (n := 684) (by norm_num))
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    have hle : a 685 ≤ 2 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (685 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 2) (n := 685) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 686 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (686 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 686) (by norm_num))
  · refine ⟨⟨20, by norm_num⟩, ?_⟩
    have hle : a 687 ≤ 20 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (687 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 20) (n := 687) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 688 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (688 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 688) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 689 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (689 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 689) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 690 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (690 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 690) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 691 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (691 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 691) (by norm_num))
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    have hle : a 692 ≤ 7 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (692 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 7) (n := 692) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 693 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (693 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 693) (by norm_num))
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have hle : a 694 ≤ 15 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (694 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 15) (n := 694) (by norm_num))
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    have hle : a 695 ≤ 6 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (695 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 6) (n := 695) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 696 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (696 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 696) (by norm_num))
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have hle : a 697 ≤ 10 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (697 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 10) (n := 697) (by norm_num))
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    have hle : a 698 ≤ 3 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (698 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 3) (n := 698) (by norm_num))
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    have hle : a 699 ≤ 4 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (699 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 4) (n := 699) (by norm_num))
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    have hle : a 700 ≤ 1 := Nat.sInf_le (s := {d : ℕ | Nat.Prime (700 ^ 2 + d ^ 2)}) (by norm_num)
    exact le_trans (by exact_mod_cast hle) (bound_of_sq (d := 1) (n := 700) (by norm_num))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069003.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 700
  · exact finite n hn hN
  · push_neg at hN
    exact ⟨h1 n hN, h2 n hN⟩

end OMA.R_oeis_a069003_R2
