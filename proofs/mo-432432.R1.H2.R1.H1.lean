import OMAReductions.R_mo_432432_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime witnesses for the first 500 Pell indices

For each of the two signed candidates, the table gives a prime divisor
that occurs to the first power. Zero marks a known parameter. The verifier
checks the 64 distinct primes once and advances the Pell coordinates once
per row. Its induction connects every row to the corresponding power.
-/

-- Credit: @csjune

namespace OMA.HexPellTable

/-- The 64 distinct witnesses are checked for primality once. -/
def primes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 47,
   59, 61, 67, 71, 79, 83, 97, 107, 127, 157, 167, 179,
   181, 193, 199, 227, 263, 277, 283, 337, 347, 349, 353, 359,
   373, 383, 467, 479, 607, 733, 769, 971, 1013, 1087, 1193, 1471,
   1531, 1931, 2221, 2521, 2539, 5039, 7537, 10891, 12289, 19249, 22783, 25261,
   32411, 160367, 1335791, 1987481]

theorem listed_prime : ∀ p ∈ primes, Nat.Prime p := by
  norm_num [primes, List.forall_mem_cons]

/-- Each witness is a prime to its first power, unless the parameter is
one of the three known values. -/
def witness (p : ℕ) (k : ℤ) : Bool :=
  decide (k = 0 ∨ k = 1 ∨ k = 8 ∨
    (p ∈ primes ∧ p ≠ 3 ∧ (p : ℤ) ∣ k ∧ ¬ (p : ℤ)^2 ∣ k))

/-- Advance the two Pell coordinates exactly once for each witness pair. -/
def scan (x y : ℤ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,q) :: tail =>
    let X := 2*x + 3*y
    let Y := x + 2*y
    witness p (x*Y) && witness q (-(X*y)) && scan X Y tail

def table : List (ℕ × ℕ) :=
  [
    (0,0), (0,7), (5,13), (7,5), (11,7), (5,7), (7,5), (7,31), (5,7), (11,5), (7,11), (5,23),
    (97,5), (41,337), (11,13), (7,11), (67,7), (5,7), (7,5), (7,79), (5,7), (13,5), (7,23), (5,31),
    (11,5), (181,7), (5,13), (13,5), (59,41), (11,7), (7,11), (7,127), (5,7), (13,5), (7,67), (5,11),
    (97,5), (2221,7), (5,157), (7,5), (31,7), (5,83), (193,5), (7,97), (11,7), (13,7), (7,47), (5,769),
    (41,5), (11,7), (5,11), (7,5), (97,7), (5,7), (7,5), (41,19), (5,13), (13,5), (7,59), (7,79),
    (79,7), (373,7), (5,13), (7,5), (11,7), (5,7), (7,5), (7,97), (5,7), (11,5), (283,11), (5,31),
    (31,5), (2221,7), (7,13), (7,11), (23,7), (5,7), (7,5), (7,1987481), (5,7), (13,5), (7,83), (5,97),
    (11,5), (181,7), (5,13), (7,5), (31,7), (11,7), (7,11), (7,41), (5,7), (13,5), (7,181), (5,11),
    (127,5), (41,337), (5,13), (7,5), (79,7), (5,7), (7,5), (7,31), (11,7), (13,7), (7,107), (5,97),
    (97,5), (19,7), (5,13), (13,5), (227,31), (5,7), (7,5), (7,11), (5,7), (37,5), (7,353), (7,31),
    (23,7), (733,7), (5,13), (7,5), (11,7), (5,11), (193,5), (7,2539), (5,7), (11,5), (7,11), (5,97),
    (41,5), (2521,7), (7,13), (7,11), (31,7), (5,7), (7,5), (11,79), (5,11), (13,5), (7,283), (5,23),
    (11,5), (181,7), (5,13), (7,5), (97,7), (11,7), (7,11), (7,31), (5,7), (13,5), (11,23), (5,11),
    (97,5), (7537,7), (5,13), (7,5), (41,7), (5,7), (7,5), (7,97), (19,7), (13,7), (7,167), (5,31),
    (31,5), (11,7), (5,11), (7,5), (97,7), (5,7), (7,5), (7,11), (5,7), (13,5), (7,179), (7,79),
    (79,7), (41,337), (5,13), (7,5), (11,7), (5,7), (7,5), (7,23), (5,7), (11,5), (7,11), (5,383),
    (1931,5), (971,7), (7,61), (41,11), (97,41), (5,7), (7,5), (7,31), (5,7), (13,5), (7,349), (5,41),
    (11,5), (181,7), (5,13), (7,5), (23,7), (11,23), (193,11), (7,97), (5,7), (13,5), (7,181), (5,11),
    (31,5), (373,7), (5,13), (7,5), (67,7), (5,7), (7,5), (31,127), (11,13), (13,7), (7,227), (5,97),
    (97,5), (11,7), (5,11), (7,5), (31,7), (5,7), (7,5), (7,11), (5,7), (13,5), (337,41), (7,479),
    (769,7), (23,7), (5,13), (7,5), (11,7), (5,7), (7,5), (7,607), (5,7), (11,5), (7,11), (5,97),
    (43,5), (277,7), (7,13), (7,11), (12289,7), (5,7), (7,5), (7,41), (5,7), (13,5), (7,263), (5,31),
    (11,5), (41,11), (5,13), (7,5), (97,7), (11,7), (7,11), (7,1087), (5,7), (157,5), (7,181), (5,19),
    (97,5), (1335791,7), (5,13), (11,5), (31,11), (5,7), (7,5), (7,97), (11,7), (13,7), (7,23), (5,71),
    (67,5), (11,7), (5,11), (7,5), (97,7), (5,193), (11,5), (7,11), (5,7), (13,5), (7,277), (7,47),
    (41,7), (2521,7), (5,13), (7,5), (11,7), (5,7), (7,5), (23,97), (5,13), (11,5), (7,11), (5,31),
    (31,5), (7537,7), (7,13), (7,11), (97,7), (5,7), (7,5), (7,23), (5,7), (13,5), (67,41), (5,67),
    (11,5), (181,7), (5,13), (7,5), (31,7), (13,7), (7,13), (7,97), (5,7), (13,5), (7,181), (5,11),
    (769,5), (1013,7), (5,13), (7,5), (23,7), (5,7), (7,5), (7,31), (11,7), (13,7), (7,347), (5,97),
    (97,5), (11,199), (5,11), (7,5), (127,7), (5,7), (7,5), (7,11), (5,7), (13,5), (7,359), (7,31),
    (31,7), (160367,7), (5,13), (13,5), (11,41), (5,7), (7,5), (7,1471), (5,7), (11,5), (7,11), (5,41),
    (97,5), (23,7), (7,13), (7,11), (31,7), (5,59), (193,5), (7,79), (5,7), (13,5), (7,383), (5,1531),
    (19,5), (181,7), (5,13), (7,5), (10891,7), (11,7), (7,11), (41,31), (5,13), (13,5), (7,181), (5,11),
    (97,5), (1193,7), (5,13), (7,5), (19249,7), (5,7), (7,5), (7,97), (11,7), (13,11), (23,41), (5,23),
    (31,5), (11,7), (5,11), (7,5), (41,7), (5,7), (7,5), (7,11), (5,7), (13,5), (7,23), (11,79),
    (79,11), (25261,7), (5,13), (7,5), (11,7), (5,7), (7,5), (7,41), (5,7), (11,5), (7,11), (5,769),
    (769,5), (41,337), (11,13), (7,11), (47,7), (5,7), (7,5), (7,31), (5,7), (13,5), (7,67), (5,97),
    (11,5), (181,7), (5,13), (13,5), (22783,31), (11,7), (7,11), (7,23), (5,7), (13,5), (7,181), (5,11),
    (31,5), (5039,7), (5,13), (7,5), (79,7), (5,193), (193,5), (7,32411), (11,7), (13,7), (7,467), (5,97),
    (41,5), (11,7), (5,11), (7,5), (23,7), (5,7), (7,5), (41,11), (5,13), (13,5), (7,479), (7,127),
    (127,7), (2221,7), (5,13), (7,5), (11,7), (5,7), (7,5), (7,31), (5,7), (11,5), (337,11), (5,97),
    (59,5), (349,7), (7,13), (7,17), (41,7), (5,7), (7,5), (7,79)
  ]

set_option maxRecDepth 8192 in
theorem length_check : table.length = 500 := by decide +kernel
set_option maxRecDepth 8192 in
theorem all_checked : scan 1 0 table = true := by decide +kernel

/-- A refuting prime or one of the three known parameters. -/
def explained (k : ℤ) : Prop :=
  k = 0 ∨ k = 1 ∨ k = 8 ∨
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p : ℤ) ∣ k ∧ ¬ (p : ℤ)^2 ∣ k

theorem explain {p : ℕ} {k : ℤ} (h : witness p k = true) : explained k := by
  unfold witness at h
  rcases of_decide_eq_true h with a | a | a | ⟨hp,h3,div,single⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr ⟨p, listed_prime p hp, h3, div, single⟩))

open Pell Pell.Solution₁

theorem scan_sound (a : Solution₁ 3) (hx : a.x = 2) (hy : a.y = 1)
    (rows : List (ℕ × ℕ)) (j m : ℕ) (hm : m < rows.length)
    (ok : scan (a^j).x (a^j).y rows = true) :
    explained ((a^(j+m)).x * (a^(j+m+1)).y) ∧
    explained (-((a^(j+m+1)).x * (a^(j+m)).y)) := by
  induction rows generalizing j m with
  | nil => simp at hm
  | cons first tail ih =>
    obtain ⟨p,q⟩ := first
    simp only [scan, Bool.and_eq_true] at ok
    have nextx : (a^(j+1)).x = 2*(a^j).x + 3*(a^j).y := by
      simp only [pow_succ, x_mul, hx, hy]; ring
    have nexty : (a^(j+1)).y = (a^j).x + 2*(a^j).y := by
      simp only [pow_succ, y_mul, hx, hy]; ring
    rw [← nextx, ← nexty] at ok
    cases m with
    | zero =>
      simpa only [Nat.add_zero] using And.intro (explain ok.1.1) (explain ok.1.2)
    | succ m =>
      have bound : m < tail.length := Nat.lt_of_succ_lt_succ hm
      have next := ih (j+1) m bound ok.2
      have add : j + (m+1) = j+1+m := by omega
      rw [add]
      exact next

theorem first_five_hundred (a : Pell.Solution₁ 3) (hx : a.x = 2) (hy : a.y = 1)
    (m : ℕ) (hm : m < 500) :
    explained ((a^m).x * (a^(m+1)).y) ∧ explained (-((a^(m+1)).x * (a^m).y)) := by
  have init : scan (a^0).x (a^0).y table = true := by simpa using all_checked
  have bound : m < table.length := length_check.symm ▸ hm
  simpa only [Nat.zero_add] using scan_sound a hx hy table 0 m bound init

/-- After the five hundred certified indices the smaller absolute value
exceeds 10^571, and both Pell coordinates are nondecreasing. -/
theorem tail_size (a : Solution₁ 3) (hx : a.x = 2) (hy : a.y = 1)
    (m : ℕ) (hm : 500 ≤ m) : (10 : ℤ)^571 < (a^(m+1)).x * (a^m).y := by
  have xp (i : ℕ) := x_pow_pos (a := a) (by omega) i
  have yp (i : ℕ) : 0 ≤ (a^i).y := by
    cases i with
    | zero => simp
    | succ i => exact (y_pow_succ_pos (a := a) (by omega) (by omega) i).le
  have mx : Monotone (fun i : ℕ => (a^i).x) := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [pow_succ, x_mul, hx, hy]
    linarith [yp i, xp i]
  have my : Monotone (fun i : ℕ => (a^i).y) := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [pow_succ, y_mul, hx, hy]
    linarith [yp i, xp i]
  have g : a = Solution₁.mk (d := 3) 2 1 (by decide) := Solution₁.ext hx hy
  have start : (10 : ℤ)^571 < (a^501).x * (a^500).y := by
    rw [g]
    set_option maxRecDepth 8192 in decide +kernel
  exact start.trans_le (mul_le_mul (mx (show 501 ≤ m+1 by omega)) (my hm) (yp 500) (xp _).le)

/-- The three exceptions exhaust all powerful-away-from-three candidates
of absolute value at most 10^571 in the square branch. -/
theorem bounded_classification {k : ℤ} {u : ℕ} (small : |k| ≤ 10^571)
    (square : 3*k^2 - 3*k + 1 = (u : ℤ)^2)
    (powerful : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ k → (p : ℤ)^2 ∣ k) :
    k = 0 ∨ k = 1 ∨ k = 8 := by
  let a := Solution₁.mk (d := 3) 2 1 (by decide)
  obtain ⟨m, branches⟩ := OMA.R_mo_432432_R1_H2_R1.parametrization a rfl rfl square
  have index : m < 500 := by
    by_contra h
    have low := tail_size a rfl rfl m (Nat.le_of_not_lt h)
    have det := OMA.R_mo_432432_R1_H2_R1.adjacent a rfl rfl m
    have pos := le_abs_self k
    have neg := le_abs_self (-k)
    rw [abs_neg] at neg
    rcases branches with eq | eq <;> omega
  obtain ⟨pos,neg⟩ := first_five_hundred a rfl rfl m index
  have result : explained k := by
    rcases branches with rfl | rfl
    · exact pos
    · exact neg
  rcases result with zero | one | eight | ⟨p,prime,other,div,once⟩
  · exact Or.inl zero
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr eight)
  · exact (once (powerful p prime other div)).elim

end OMA.HexPellTable

theorem OMA.solution : OMA.R_mo_432432_R1_H2_R1.H1 := by
  intro a hx hy m hm k branch zero one eight
  obtain ⟨pos,neg⟩ := OMA.HexPellTable.first_five_hundred a hx hy m hm
  have result : OMA.HexPellTable.explained k := by
    rcases branch with rfl | rfl
    · exact pos
    · exact neg
  exact ((result.resolve_left zero).resolve_left one).resolve_left eight
