import OMAStatements.S_oeis_a100380
import Mathlib.Tactic

/-!
# Reduction oeis-a100380.R1 of A100380

A100380 conjectures that every prime `q` is `± primePrimorial k ± primeAt n`.
This file

* proves the finite base case `q ≤ 127` completely, by computation: for each of
  the 31 primes `q ≤ 127` an explicit `k ≤ 3` and `n = Nat.count Nat.Prime p`
  with `p` prime are supplied (`primeAt n = p` is `Nat.nth_count`);
* removes that base case, leaving two hypotheses `H1`, `H2` which are the
  statement restricted to the primes `q > 127` in the two residue classes
  `q % 4 = 1` and `q % 4 ≠ 1`.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a100380_R1

open OMA.S_oeis_a100380

lemma nthPrime_eq {n p : ℕ} (hp : Nat.Prime p) (h : Nat.count Nat.Prime p = n) :
    Nat.nth Nat.Prime n = p := by
  rw [← h]; exact Nat.nth_count hp

lemma primeAt_eq_of_count {p : ℕ} (hp : Nat.Prime p) :
    primeAt (Nat.count Nat.Prime p) = p := by
  unfold primeAt; exact Nat.nth_count hp

lemma P0 : primePrimorial 0 = 1 := by simp [primePrimorial]

lemma P1 : primePrimorial 1 = 2 := by
  unfold primePrimorial
  rw [Finset.prod_range_one, Nat.nth_prime_zero_eq_two]

lemma P2 : primePrimorial 2 = 6 := by
  unfold primePrimorial
  rw [show (2:ℕ) = 1 + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_one,
    Nat.nth_prime_zero_eq_two, nthPrime_eq (n := 1) (p := 3) (by norm_num) (by decide)]
  norm_num

lemma P3 : primePrimorial 3 = 30 := by
  unfold primePrimorial
  rw [show (3:ℕ) = 2 + 1 from rfl, Finset.prod_range_succ,
    show (2:ℕ) = 1 + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_one,
    Nat.nth_prime_zero_eq_two, nthPrime_eq (n := 1) (p := 3) (by norm_num) (by decide),
    nthPrime_eq (n := 2) (p := 5) (by norm_num) (by decide)]
  norm_num

lemma step0 {q p : ℕ} (hp : Nat.Prime p) (hq : q = 1 + p) :
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  refine ⟨0, Nat.count Nat.Prime p, Or.inl ?_⟩
  rw [P0, primeAt_eq_of_count hp]
  subst hq; push_cast; ring

lemma step1 {q p : ℕ} (hp : Nat.Prime p) (hq : q = 2 + p) :
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  refine ⟨1, Nat.count Nat.Prime p, Or.inl ?_⟩
  rw [P1, primeAt_eq_of_count hp]
  subst hq; push_cast; ring

lemma step2 {q p : ℕ} (hp : Nat.Prime p) (hq : q = 6 + p) :
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  refine ⟨2, Nat.count Nat.Prime p, Or.inl ?_⟩
  rw [P2, primeAt_eq_of_count hp]
  subst hq; push_cast; ring

lemma step3 {q p : ℕ} (hp : Nat.Prime p) (hq : q = 30 + p) :
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  refine ⟨3, Nat.count Nat.Prime p, Or.inl ?_⟩
  rw [P3, primeAt_eq_of_count hp]
  subst hq; push_cast; ring

lemma stepm0 {q p : ℕ} (hp : Nat.Prime p) (hq : q = p - 1) :
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨0, Nat.count Nat.Prime p, Or.inr (Or.inr (Or.inl ?_))⟩
  rw [P0, primeAt_eq_of_count hp]
  subst hq; omega

/-- Finite base case: every prime `q ≤ 127` has a signed-primorial representation. -/
lemma base (q : ℕ) (hle : q ≤ 127) (hq : Nat.Prime q) :
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  have h2 : (∃ k n : ℕ,
      (2 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (2 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (2 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (2 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := stepm0 (p := 3) (by norm_num) (by norm_num)
  have h3 : (∃ k n : ℕ,
      (3 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (3 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (3 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (3 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step0 (p := 2) (by norm_num) (by norm_num)
  have h5 : (∃ k n : ℕ,
      (5 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (5 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (5 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (5 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step1 (p := 3) (by norm_num) (by norm_num)
  have h7 : (∃ k n : ℕ,
      (7 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (7 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (7 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (7 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step1 (p := 5) (by norm_num) (by norm_num)
  have h11 : (∃ k n : ℕ,
      (11 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (11 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (11 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (11 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 5) (by norm_num) (by norm_num)
  have h13 : (∃ k n : ℕ,
      (13 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (13 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (13 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (13 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 7) (by norm_num) (by norm_num)
  have h17 : (∃ k n : ℕ,
      (17 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (17 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (17 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (17 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 11) (by norm_num) (by norm_num)
  have h19 : (∃ k n : ℕ,
      (19 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (19 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (19 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (19 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 13) (by norm_num) (by norm_num)
  have h23 : (∃ k n : ℕ,
      (23 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (23 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (23 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (23 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 17) (by norm_num) (by norm_num)
  have h29 : (∃ k n : ℕ,
      (29 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (29 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (29 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (29 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 23) (by norm_num) (by norm_num)
  have h31 : (∃ k n : ℕ,
      (31 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (31 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (31 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (31 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step1 (p := 29) (by norm_num) (by norm_num)
  have h37 : (∃ k n : ℕ,
      (37 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (37 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (37 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (37 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 7) (by norm_num) (by norm_num)
  have h41 : (∃ k n : ℕ,
      (41 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (41 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (41 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (41 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 11) (by norm_num) (by norm_num)
  have h43 : (∃ k n : ℕ,
      (43 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (43 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (43 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (43 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 13) (by norm_num) (by norm_num)
  have h47 : (∃ k n : ℕ,
      (47 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (47 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (47 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (47 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 17) (by norm_num) (by norm_num)
  have h53 : (∃ k n : ℕ,
      (53 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (53 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (53 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (53 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 23) (by norm_num) (by norm_num)
  have h59 : (∃ k n : ℕ,
      (59 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (59 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (59 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (59 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 29) (by norm_num) (by norm_num)
  have h61 : (∃ k n : ℕ,
      (61 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (61 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (61 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (61 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 31) (by norm_num) (by norm_num)
  have h67 : (∃ k n : ℕ,
      (67 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (67 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (67 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (67 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 37) (by norm_num) (by norm_num)
  have h71 : (∃ k n : ℕ,
      (71 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (71 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (71 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (71 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 41) (by norm_num) (by norm_num)
  have h73 : (∃ k n : ℕ,
      (73 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (73 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (73 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (73 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 43) (by norm_num) (by norm_num)
  have h79 : (∃ k n : ℕ,
      (79 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (79 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (79 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (79 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 73) (by norm_num) (by norm_num)
  have h83 : (∃ k n : ℕ,
      (83 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (83 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (83 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (83 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 53) (by norm_num) (by norm_num)
  have h89 : (∃ k n : ℕ,
      (89 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (89 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (89 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (89 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 59) (by norm_num) (by norm_num)
  have h97 : (∃ k n : ℕ,
      (97 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (97 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (97 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (97 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 67) (by norm_num) (by norm_num)
  have h101 : (∃ k n : ℕ,
      (101 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (101 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (101 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (101 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 71) (by norm_num) (by norm_num)
  have h103 : (∃ k n : ℕ,
      (103 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (103 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (103 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (103 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 73) (by norm_num) (by norm_num)
  have h107 : (∃ k n : ℕ,
      (107 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (107 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (107 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (107 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step2 (p := 101) (by norm_num) (by norm_num)
  have h109 : (∃ k n : ℕ,
      (109 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (109 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (109 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (109 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 79) (by norm_num) (by norm_num)
  have h113 : (∃ k n : ℕ,
      (113 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (113 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (113 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (113 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 83) (by norm_num) (by norm_num)
  have h127 : (∃ k n : ℕ,
      (127 : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (127 : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (127 : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (127 : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)) := step3 (p := 97) (by norm_num) (by norm_num)
  have hall : ∀ i : Fin 128, Nat.Prime (i : ℕ) → (i : ℕ) ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List ℕ) := by decide
  have hmem : q ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List ℕ) := hall ⟨q, by omega⟩ hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

/-- Tail of the conjecture for primes `q > 127` with `q % 4 = 1`. -/
def H1 : Prop := ∀ q : ℕ, Nat.Prime q → 127 < q → q % 4 = 1 →
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)

/-- Tail of the conjecture for primes `q > 127` with `q % 4 ≠ 1`. -/
def H2 : Prop := ∀ q : ℕ, Nat.Prime q → 127 < q → q % 4 ≠ 1 →
    ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100380.main := by
  intro h1 h2 q hq
  by_cases hle : q ≤ 127
  · exact base q hle hq
  · by_cases hm : q % 4 = 1
    · exact h1 q hq (by omega) hm
    · exact h2 q hq (by omega) hm

end OMA.R_oeis_a100380_R1
