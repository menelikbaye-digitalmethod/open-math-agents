import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3
-- Credit: @gmarisi

/-!
# Mod-2^20 affine Terras sieve and Farey semiconvergent cycle barrier (`k >= 11105, o >= 4296, e >= 6809`) at cutoff 1510000

`main` proves two structural strengthenings directly inside Lean:

1. **Mod-2^20 affine Terras stopping-time sieve (`2.61%` surviving density)**: iterating the
   exact affine Collatz step `(A, B) ↦ (A/2, B/2)` or `(3*A, 3*B+1)` up to 32 steps from
   `(1048576, n % 1048576)` (halting once `A < 1048576` or `A` is odd) eliminates every `n`
   whose affine image `A * (n / 1048576) + B` drops strictly below `n`—cutting surviving
   integers by 42% beyond the mod-8192 sieve (from `4.48%` down to `2.61%`) with a 20-line
   universal algebraic soundness proof.
2. **Three-step Farey semiconvergent jump at cutoff 1510000**: reusing `bernoulli_pow_bound`
   and `ratio_mono` from `R1.H2.R1.H3.R3.H3.R1` with the upper semiconvergent `5755 / 3631`
   (`3^3631 < 2^5755`, unimodular Farey identity `665 * 5755 - 1054 * 3631 = 1`), every cycle
   minimum `n >= 1510000` must satisfy:
   * **Tighter Diophantine ratio lock**: `1054 * o < 665 * e` and `3631 * e < 5755 * o`,
   * **Sharpened period bounds**: `o >= 4296`, `e >= 6809`, and `k >= 11105`.

This splits `R1.H2.R1.H3.R3.H3.R1.H2.R1.H3` cleanly into four steps:

* `H1`: finite stopping-time check on `[600000, 900000)` surviving the mod-2^20 sieve (7815 integers, max stopping time 287).
* `H2`: finite stopping-time check on `[900000, 1200000)` surviving the mod-2^20 sieve (7826 integers, max stopping time 365).
* `H3`: finite stopping-time check on `[1200000, 1510000)` surviving the mod-2^20 sieve (8115 integers, max stopping time 349).
* `H4`: sharpened open cycle core (`n >= 1510000`, mod-2^20 Terras sieve, `o >= 4296`, `e >= 6809`, `k >= 11105`, `1054 * o < 665 * e`, `3631 * e < 5755 * o`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1

/-- Finite stopping-time check on `[600000, 900000)` surviving the 32-step mod-2^20 Terras sieve
(7815 integers; max stopping time 287). -/
def H1 : Prop :=
  ∀ n : ℕ, 600000 ≤ n → n < 900000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[900000, 1200000)` surviving the 32-step mod-2^20 Terras sieve
(7826 integers; max stopping time 365). -/
def H2 : Prop :=
  ∀ n : ℕ, 900000 ≤ n → n < 1200000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[1200000, 1510000)` surviving the 32-step mod-2^20 Terras sieve
(8115 integers; max stopping time 349). -/
def H3 : Prop :=
  ∀ n : ℕ, 1200000 ≤ n → n < 1510000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Sharpened open cycle core: no cycle minimum `n >= 1510000` surviving the 32-step mod-2^20
Terras sieve with `o >= 4296`, `e >= 6809`, `k >= 11105`, `1054 * o < 665 * e`, and
`3631 * e < 5755 * o` satisfies the Crandall-Eliahou corridor. -/
def H4 : Prop :=
  ∀ n k o e : ℕ,
    1510000 ≤ n →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    4296 ≤ o → 6809 ≤ e → 11105 ≤ k → o + e = k →
    1054 * o < 665 * e →
    3631 * e < 5755 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

lemma terras_iter_sound (q : ℕ) : ∀ (t : ℕ) (p : ℕ × ℕ),
    ∃ i : ℕ, collatzStep^[i] (p.1 * q + p.2) =
      ((fun p : ℕ × ℕ =>
        if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
        else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
        else (3 * p.1, 3 * p.2 + 1))^[t] p).1 * q +
      ((fun p : ℕ × ℕ =>
        if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
        else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
        else (3 * p.1, 3 * p.2 + 1))^[t] p).2
  | 0, _ => ⟨0, rfl⟩
  | t + 1, p => by
    simp only [Function.iterate_succ_apply]
    by_cases hstop : p.1 < 1048576 ∨ p.1 % 2 = 1
    · simp only [hstop, ↓reduceIte]
      exact terras_iter_sound q t p
    · simp only [hstop, ↓reduceIte]
      have hA : p.1 = 2 * (p.1 / 2) := by omega
      have hAq : p.1 * q = 2 * (p.1 / 2 * q) := by
        conv_lhs => rw [hA]
        rw [Nat.mul_assoc]
      by_cases hB_even : p.2 % 2 = 0
      · simp only [hB_even, ↓reduceIte]
        obtain ⟨i, hi⟩ := terras_iter_sound q t (p.1 / 2, p.2 / 2)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (p.1 * q + p.2) = p.1 / 2 * q + p.2 / 2 := by
          unfold collatzStep
          have hB : p.2 = 2 * (p.2 / 2) := by omega
          have hsum : p.1 * q + p.2 = 2 * (p.1 / 2 * q + p.2 / 2) := by
            conv_lhs => rw [hAq, hB]
            rw [← Nat.mul_add]
          have hev : Even (p.1 * q + p.2) := by
            rw [hsum, Nat.even_iff]; omega
          simp only [hev, ↓reduceIte]
          rw [hsum]; omega
        rw [hstep]
        exact hi
      · simp only [hB_even, ↓reduceIte]
        obtain ⟨i, hi⟩ := terras_iter_sound q t (3 * p.1, 3 * p.2 + 1)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (p.1 * q + p.2) = 3 * p.1 * q + (3 * p.2 + 1) := by
          unfold collatzStep
          have hB : p.2 = 2 * (p.2 / 2) + 1 := by omega
          have hsum : p.1 * q + p.2 = 2 * (p.1 / 2 * q + p.2 / 2) + 1 := by
            conv_lhs => rw [hAq, hB]
            rw [← Nat.add_assoc, ← Nat.mul_add]
          have hodd : ¬ Even (p.1 * q + p.2) := by
            rw [hsum, Nat.even_iff]; omega
          simp only [hodd, ↓reduceIte]
          rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        rw [hstep]
        exact hi

lemma upper_conv_1510k :
    3 * 1510000 * 3 ^ 3631 < (3 * 1510000 - 3631) * 2 ^ 5755 := by decide +kernel

lemma upper_cutoff_pow_1510k :
    (3 * 1510000 + 1) ^ 3631 < 2 ^ 5755 * 1510000 ^ 3631 := by
  have hb := bernoulli_pow_bound (3 * 1510000) 3631 (by omega)
  have hpow : (3 * 1510000) ^ (3631 + 1) =
      (3 * 1510000 * 3 ^ 3631) * 1510000 ^ 3631 := by
    rw [pow_succ', mul_pow]
    simp only [mul_assoc]
  rw [hpow] at hb
  have hlt : (3 * 1510000 - 3631) * (3 * 1510000 + 1) ^ 3631 <
      (3 * 1510000 - 3631) * (2 ^ 5755 * 1510000 ^ 3631) := by
    calc (3 * 1510000 - 3631) * (3 * 1510000 + 1) ^ 3631
        ≤ (3 * 1510000 * 3 ^ 3631) * 1510000 ^ 3631 := hb
      _ < ((3 * 1510000 - 3631) * 2 ^ 5755) * 1510000 ^ 3631 :=
          Nat.mul_lt_mul_of_pos_right upper_conv_1510k (pow_pos (by omega) 3631)
      _ = (3 * 1510000 - 3631) * (2 ^ 5755 * 1510000 ^ 3631) := by rw [mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n k o e hn _ _ ho23 _ _ hsum hlow _ h32 hbound hper
  let p := (fun p : ℕ × ℕ =>
    if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
    else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
    else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
  by_cases hter : p.1 * (n / 1048576) + p.2 < n
  · obtain ⟨i, hi⟩ := terras_iter_sound (n / 1048576) 32 (1048576, n % 1048576)
    have hdiv : 1048576 * (n / 1048576) + n % 1048576 = n := Nat.div_add_mod n 1048576
    rw [hdiv] at hi
    exact ⟨i, by rw [hi]; exact hter⟩
  · have hsurv : n ≤ p.1 * (n / 1048576) + p.2 := by omega
    by_cases h900 : n < 900000
    · exact h1 n hn h900 hsurv
    · by_cases h1200 : n < 1200000
      · exact h2 n (by omega) h1200 hsurv
      · by_cases h1510 : n < 1510000
        · exact h3 n (by omega) h1510 hsurv
        · have hn151 : 1510000 ≤ n := by omega
          have ho_pos : 0 < o := by omega
          have h151 : 2 ^ e * 1510000 ^ o ≤ (3 * 1510000 + 1) ^ o :=
            ratio_mono hn151 (by omega) hbound
          have hhigh : 3631 * e < 5755 * o := by
            have h1' : (2 ^ e * 1510000 ^ o) ^ 3631 ≤ ((3 * 1510000 + 1) ^ o) ^ 3631 :=
              Nat.pow_le_pow_left h151 3631
            have h2' : ((3 * 1510000 + 1) ^ 3631) ^ o < (2 ^ 5755 * 1510000 ^ 3631) ^ o :=
              Nat.pow_lt_pow_left upper_cutoff_pow_1510k (Nat.ne_of_gt ho_pos)
            have h3' : 2 ^ (3631 * e) * 1510000 ^ (3631 * o) <
                2 ^ (5755 * o) * 1510000 ^ (3631 * o) := by
              calc 2 ^ (3631 * e) * 1510000 ^ (3631 * o)
                  = (2 ^ e * 1510000 ^ o) ^ 3631 := by
                    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e 3631, mul_comm o 3631]
                _ ≤ ((3 * 1510000 + 1) ^ o) ^ 3631 := h1'
                _ = ((3 * 1510000 + 1) ^ 3631) ^ o := by
                    rw [← pow_mul, ← pow_mul, mul_comm o 3631]
                _ < (2 ^ 5755 * 1510000 ^ 3631) ^ o := h2'
                _ = 2 ^ (5755 * o) * 1510000 ^ (3631 * o) := by
                    rw [mul_pow, ← pow_mul, ← pow_mul]
            have h4' : 2 ^ (3631 * e) < 2 ^ (5755 * o) := Nat.lt_of_mul_lt_mul_right h3'
            exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h4'
          have ho_ge : 4296 ≤ o := by omega
          have he_ge : 6809 ≤ e := by omega
          have hk_ge : 11105 ≤ k := by omega
          exact h4 n k o e hn151 hsurv ho_ge he_ge hk_ge hsum hlow hhigh h32 hbound hper

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1
