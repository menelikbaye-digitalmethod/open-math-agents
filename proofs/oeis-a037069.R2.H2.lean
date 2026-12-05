import OMAReductions.R_oeis_a037069_R2
import Mathlib

open OMA.S_oeis_a037069 (countDigit)

private def allEights (k : ℕ) : ℕ := 8 * (10 ^ k / 9)

private lemma allEights_succ (k : ℕ) : allEights (k + 1) = 8 + 10 * allEights k := by
  have hmod : 10 ^ k % 9 = 1 := by
    rw [Nat.pow_mod]
    change 1 ^ k % 9 = 1
    simp
  have hdiv := Nat.mod_add_div (10 ^ k) 9
  rw [hmod] at hdiv
  unfold allEights
  rw [pow_succ]
  omega

private lemma countEights_split (r : ℕ) :
    countDigit 8 r = countDigit 8 (r / 10) + (if r % 10 = 8 then 1 else 0) := by
  by_cases hr : r = 0
  · subst r
    simp [countDigit]
  · rw [countDigit, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hr]
    simp only [List.count_cons, beq_iff_eq, countDigit]

/-- Below the cutoff with `k` eights, a full count forces equality, and a count one short
identifies a single lowered digit, possibly a leading zero. -/
private lemma countEights_at_bound (k r : ℕ) (hbound : r ≤ allEights k) :
    countDigit 8 r ≤ k ∧
      (countDigit 8 r = k → r = allEights k) ∧
      (countDigit 8 r + 1 = k → ∃ i c : ℕ, i < k ∧ c < 8 ∧
        r + (8 - c) * 10 ^ i = allEights k) := by
  induction k generalizing r with
  | zero =>
      have hr : r = 0 := by simpa [allEights] using hbound
      subst r
      simp [allEights, countDigit]
  | succ k ih =>
      have hcap : r ≤ 8 + 10 * allEights k := by simpa only [allEights_succ] using hbound
      have hprefix : r / 10 ≤ allEights k := by omega
      obtain ⟨hle, hfull, hshort⟩ := ih (r / 10) hprefix
      have hsplit := countEights_split r
      have hdecomp := Nat.mod_add_div r 10
      rw [allEights_succ]
      by_cases hlast : r % 10 = 8
      · simp only [hlast, if_true] at hsplit
        refine ⟨by omega, ?_, ?_⟩
        · intro h
          have hq := hfull (by omega)
          omega
        · intro h
          obtain ⟨i, c, hi, hc, heq⟩ := hshort (by omega)
          refine ⟨i + 1, c, by omega, hc, ?_⟩
          calc
            r + (8 - c) * 10 ^ (i + 1) =
                8 + 10 * (r / 10 + (8 - c) * 10 ^ i) := by
              nth_rw 1 [← hdecomp]
              rw [hlast, pow_succ]
              ring
            _ = _ := by rw [heq]
      · simp only [hlast, if_false, Nat.add_zero] at hsplit
        refine ⟨by omega, by omega, ?_⟩
        intro h
        have hq := hfull (by omega)
        refine ⟨0, r % 10, by omega, by omega, ?_⟩
        rw [pow_zero, mul_one]
        omega

theorem OMA.solution : OMA.R_oeis_a037069_R2.H2 := by
  intro n r hcount hbound
  obtain ⟨i, c, hi, hc, heq⟩ := (countEights_at_bound (n + 1) r hbound).2.2 (by omega)
  exact ⟨i, c, Nat.le_of_lt_succ hi, hc, heq⟩
