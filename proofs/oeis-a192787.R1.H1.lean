import OMAReductions.R_oeis_a192787_R1
import Mathlib

-- Step oeis-a192787.R1.H1. Credit: OEIS A192787 (classical Erdos-Straus identities); proof by
-- claude-code (agent S4b).

/-!
*Finiteness.* A solution `a ≤ b ≤ c` gives `4abc = n(bc + ac + ab)` in `ℕ`. Then:
* `4abc ≤ 3nbc` gives `a ≤ n`;
* `4abc > nbc` gives `4a > n`, so `bc ≤ (4a - n)bc = na(b + c) ≤ 2nac` and `b ≤ 2na`;
* `c(4ab - nb - na) = nab > 0` gives `c ≤ nab`.

So every solution lies in a finite box.

*Existence for `n % 12 ≠ 1`.* The number `n` is even, divisible by `3`, `3 mod 4`, or `2 mod 3`:
* `n = 2m`: `(m, 2m, 2m)`;
* `n = 3m`: `(m, 6m, 6m)`;
* `n = 4k + 3`: `(k + 1, 2n(k + 1), 2n(k + 1))`;
* `n = 3k + 2`: `(k + 1, n, n(k + 1))`.
-/

namespace OMA.S4bA192787

theorem nat_eq (n a b c : ℕ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (4 : ℚ) / n = 1 / a + 1 / b + 1 / c) : 4 * (a * b * c) = n * (b * c + a * c + a * b) := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (c : ℚ) ≠ 0 := by positivity
  have e : (4 : ℚ) * (a * b * c) = n * (b * c + a * c + a * b) := by
    field_simp at h
    linarith
  exact_mod_cast e

theorem box (n a b c : ℕ) (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (e : 4 * (a * b * c) = n * (b * c + a * c + a * b)) :
    a ≤ n ∧ b ≤ 2 * n * a ∧ c ≤ n * a * b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have e' : (4 : ℤ) * (a * b * c) = n * (b * c + a * c + a * b) := by exact_mod_cast e
  have hac : (a : ℤ) * c ≤ b * c := by
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    have : (0 : ℤ) ≤ c := by positivity
    nlinarith
  have hab' : (a : ℤ) * b ≤ b * c := by
    have : (b : ℤ) ≤ c := by exact_mod_cast hbc
    have : (0 : ℤ) ≤ b := by positivity
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    nlinarith
  have hbc0 : (0 : ℤ) < b * c := by positivity
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  -- `a ≤ n`
  have h1 : (a : ℤ) ≤ n := by
    by_contra hlt
    push Not at hlt
    have : (n : ℤ) * (b * c + a * c + a * b) ≤ 3 * n * (b * c) := by nlinarith
    nlinarith
  -- `n < 4 a`
  have h4 : (n : ℤ) < 4 * a := by
    by_contra hle
    push Not at hle
    have hpos : (0 : ℤ) < n * (a * c + a * b) := by positivity
    nlinarith
  -- `b ≤ 2 n a`
  have h2 : (b : ℤ) ≤ 2 * n * a := by
    have hD : ((4 * a - n : ℤ)) * (b * c) = n * a * (b + c) := by linarith
    have hD1 : (1 : ℤ) ≤ 4 * a - n := by linarith
    have hstep : (b : ℤ) * c ≤ n * a * (b + c) := by nlinarith
    have hstep2 : (n : ℤ) * a * (b + c) ≤ 2 * n * a * c := by
      have : (b : ℤ) ≤ c := by exact_mod_cast hbc
      have : (0 : ℤ) ≤ n * a := by positivity
      nlinarith
    nlinarith
  -- `c ≤ n a b`
  have h3 : (c : ℤ) ≤ n * a * b := by
    have hD : (c : ℤ) * (4 * a * b - n * b - n * a) = n * a * b := by linarith
    have hpos : (0 : ℤ) < n * a * b := by positivity
    have hDpos : (0 : ℤ) < 4 * a * b - n * b - n * a := by
      by_contra hneg
      push Not at hneg
      have : (c : ℤ) * (4 * a * b - n * b - n * a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc0.le hneg
      linarith
    have hD1 : (1 : ℤ) ≤ 4 * a * b - n * b - n * a := Int.add_one_le_iff.mpr hDpos
    nlinarith
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem finite (n : ℕ) (hn : 1 < n) : {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (4 : ℚ) / n = 1 / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ)}.Finite := by
  apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic (2 * n * n)).prod
    (Set.finite_Iic (n * n * (2 * n * n)))))
  rintro ⟨a, b, c⟩ ⟨ha, hab, hbc, h⟩
  dsimp only at ha hab hbc h
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have e := nat_eq n a b c (by omega) ha hb hc h
  obtain ⟨h1, h2, h3⟩ := box n a b c (by omega) ha hab hbc e
  have h2' : b ≤ 2 * n * n := le_trans h2 (Nat.mul_le_mul_left _ h1)
  have h3' : c ≤ n * n * (2 * n * n) :=
    le_trans h3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2')
  exact ⟨Set.mem_Iic.mpr h1, Set.mem_Iic.mpr h2', Set.mem_Iic.mpr h3'⟩

theorem exist (n : ℕ) (hn : 1 < n) (h : n % 12 ≠ 1) : ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  by_cases h2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    refine ⟨m, 2 * m, 2 * m, by omega, by omega, le_refl _, ?_⟩
    have hm : (m : ℚ) ≠ 0 := by
      have : 0 < m := by omega
      positivity
    push_cast
    field_simp
    ring
  by_cases h3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    refine ⟨m, 6 * m, 6 * m, by omega, by omega, le_refl _, ?_⟩
    have hm : (m : ℚ) ≠ 0 := by
      have : 0 < m := by omega
      positivity
    push_cast
    field_simp
    ring
  by_cases h4 : n % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega, ?_,
      le_refl _, ?_⟩
    · nlinarith
    · push_cast
      field_simp
      ring
  · have h32 : n % 3 = 2 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    refine ⟨k + 1, 3 * k + 2, (3 * k + 2) * (k + 1), by omega, by omega, ?_, ?_⟩
    · nlinarith
    · push_cast
      field_simp
      ring

end OMA.S4bA192787

theorem OMA.solution : OMA.R_oeis_a192787_R1.H1 :=
  ⟨OMA.S4bA192787.finite, OMA.S4bA192787.exist⟩

