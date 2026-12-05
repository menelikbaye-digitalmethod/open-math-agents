import OMAReductions.R_oeis_a081391_R1
import Mathlib

/-!
The finite ranges are checked using the carry positions 1 through 12 at
the primes 2, 3, 5, 7, 11, 13, 19, and 23.
Two carries at each of two distinct primes give two squared prime factors.
-/

namespace OMA.R_oeis_a081391_R1

open OMA.S_oeis_a081391

/-- After the first successful test, a single further success suffices. -/
private def twoHits {α : Type} (test : α → Bool) : List α → Bool
  | [] => false
  | a :: rest => if test a then rest.any test else twoHits test rest

private theorem twoHits_sound {α : Type} {test : α → Bool} {xs : List α}
    (hn : xs.Nodup) (h : twoHits test xs = true) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ test a = true ∧ test b = true := by
  induction xs with
  | nil => simp [twoHits] at h
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hn
    by_cases hta : test a = true
    · simp only [twoHits, hta, if_true] at h
      obtain ⟨b, hb, htb⟩ := List.any_eq_true.mp h
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb,
        fun hab => ha (hab.symm ▸ hb), hta, htb⟩
    · simp only [twoHits, hta] at h
      obtain ⟨b, hb, c, hc, hbc, htb, htc⟩ := ih hrest h
      exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hbc, htb, htc⟩

private def carryAt (n p i : ℕ) : Bool := decide (p ^ i ≤ 2 * (n % p ^ i))

private def hasTwoCarries (n p : ℕ) : Bool := twoHits (carryAt n p) (List.range' 1 12)

private theorem square_of_hasTwoCarries {n p : ℕ} (hp : p.Prime)
    (h : hasTwoCarries n p = true) : p ^ 2 ∣ Nat.choose (2 * n) n := by
  obtain ⟨i, hi, j, hj, hij, ci, cj⟩ := twoHits_sound List.nodup_range' h
  have hi' : 0 < i := (List.mem_range'_1.mp hi).1
  have hj' : 0 < j := (List.mem_range'_1.mp hj).1
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact square_of_two_carries hp hi' hlt (of_decide_eq_true ci) (of_decide_eq_true cj)
  · exact square_of_two_carries hp hj' hlt (of_decide_eq_true cj) (of_decide_eq_true ci)

private def primes : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23]

private def check (n : ℕ) : Bool := twoHits (hasTwoCarries n) primes

private theorem check_sound {n : ℕ} (h : check n = true) : ¬IsTerm n := by
  have hn : primes.Nodup := by decide
  have hp : ∀ p ∈ primes, Nat.Prime p := by
    intro p hp
    simp [primes] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p, hpm, q, hqm, hpq, hc, hd⟩ := twoHits_sound hn h
  exact two_squares_exclude (hp p hpm) (hp q hqm) hpq
    (square_of_hasTwoCarries (hp p hpm) hc) (square_of_hasTwoCarries (hp q hqm) hd)

/-- Check the interval from `start` through `start + 2 ^ depth - 1`. -/
private def checkBlock (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => test start
  | depth + 1, start =>
      checkBlock test depth start && checkBlock test depth (start + 2 ^ depth)

private theorem checkBlock_sound {test : ℕ → Bool} {depth start x : ℕ}
    (h : checkBlock test depth start = true) (hlo : start ≤ x) (hhi : x < start + 2 ^ depth) :
    test x = true := by
  induction depth generalizing start with
  | zero =>
    have heq : x = start := by simp only [pow_zero] at hhi; omega
    simpa only [checkBlock, heq] using h
  | succ depth ih =>
    rw [checkBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hhi
    by_cases hmid : x < start + 2 ^ depth
    · exact ih h.1 hlo hmid
    · exact ih h.2 (by omega) (by omega)

private theorem small_check :
    checkBlock (fun n => if n < 2082 then check n else true) 11 787 = true := by
  decide +kernel

private theorem powers_check :
    checkBlock (fun e => if 10 ≤ e then check (2 ^ e) else true) 13 0 = true := by
  decide +kernel

end OMA.R_oeis_a081391_R1

open OMA.R_oeis_a081391_R1 in
theorem OMA.solution : OMA.R_oeis_a081391_R1.H3 := by
  intro n hn
  rcases hn with ⟨hlo, hhi⟩ | ⟨e, hlo, hhi, rfl⟩
  · apply check_sound
    simpa only [hhi, if_true] using
      checkBlock_sound small_check hlo (by omega : n < 787 + 2 ^ (11 : ℕ))
  · apply check_sound
    simpa only [hlo, if_true] using
      checkBlock_sound powers_check (Nat.zero_le e) hhi
