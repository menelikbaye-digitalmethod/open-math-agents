import OMAReductions.R_OeisA212496_conjecture_2_R1
import Mathlib.Data.Nat.Prime.Basic

/-!
# Proof of `OeisA212496.conjecture_2.R1.H1`

Verifies `√n < OeisA212496.a n` for all `324 < n ≤ 500` via a verified table of
`Ω(k)` up to 500 and a single linear scan verifying `0 < a n ∧ n < (a n) ^ 2`.
-/

section

open scoped ArithmeticFunction.Omega

private def spf500 : List ℕ :=
  [0, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 19, 2, 3, 2, 23,
   2, 5, 2, 3, 2, 29, 2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 41, 2, 43, 2, 3, 2, 47,
   2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 59, 2, 61, 2, 3, 2, 5, 2, 67, 2, 3, 2, 71,
   2, 73, 2, 3, 2, 7, 2, 79, 2, 3, 2, 83, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5,
   2, 97, 2, 3, 2, 101, 2, 103, 2, 3, 2, 107, 2, 109, 2, 3, 2, 113, 2, 5, 2, 3,
   2, 7, 2, 11, 2, 3, 2, 5, 2, 127, 2, 3, 2, 131, 2, 7, 2, 3, 2, 137, 2, 139, 2,
   3, 2, 11, 2, 5, 2, 3, 2, 149, 2, 151, 2, 3, 2, 5, 2, 157, 2, 3, 2, 7, 2, 163,
   2, 3, 2, 167, 2, 13, 2, 3, 2, 173, 2, 5, 2, 3, 2, 179, 2, 181, 2, 3, 2, 5, 2,
   11, 2, 3, 2, 191, 2, 193, 2, 3, 2, 197, 2, 199, 2, 3, 2, 7, 2, 5, 2, 3, 2,
   11, 2, 211, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 223, 2, 3, 2, 227, 2, 229, 2,
   3, 2, 233, 2, 5, 2, 3, 2, 239, 2, 241, 2, 3, 2, 5, 2, 13, 2, 3, 2, 251, 2,
   11, 2, 3, 2, 257, 2, 7, 2, 3, 2, 263, 2, 5, 2, 3, 2, 269, 2, 271, 2, 3, 2, 5,
   2, 277, 2, 3, 2, 281, 2, 283, 2, 3, 2, 7, 2, 17, 2, 3, 2, 293, 2, 5, 2, 3, 2,
   13, 2, 7, 2, 3, 2, 5, 2, 307, 2, 3, 2, 311, 2, 313, 2, 3, 2, 317, 2, 11, 2,
   3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 331, 2, 3, 2, 5, 2, 337, 2, 3, 2, 11, 2, 7, 2,
   3, 2, 347, 2, 349, 2, 3, 2, 353, 2, 5, 2, 3, 2, 359, 2, 19, 2, 3, 2, 5, 2,
   367, 2, 3, 2, 7, 2, 373, 2, 3, 2, 13, 2, 379, 2, 3, 2, 383, 2, 5, 2, 3, 2,
   389, 2, 17, 2, 3, 2, 5, 2, 397, 2, 3, 2, 401, 2, 13, 2, 3, 2, 11, 2, 409, 2,
   3, 2, 7, 2, 5, 2, 3, 2, 419, 2, 421, 2, 3, 2, 5, 2, 7, 2, 3, 2, 431, 2, 433,
   2, 3, 2, 19, 2, 439, 2, 3, 2, 443, 2, 5, 2, 3, 2, 449, 2, 11, 2, 3, 2, 5, 2,
   457, 2, 3, 2, 461, 2, 463, 2, 3, 2, 467, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2,
   479, 2, 13, 2, 3, 2, 5, 2, 487, 2, 3, 2, 491, 2, 17, 2, 3, 2, 7, 2, 499, 2]

private def om500 : List ℕ :=
  [0, 0, 1, 1, 2, 1, 2, 1, 3, 2, 2, 1, 3, 1, 2, 2, 4, 1, 3, 1, 3, 2, 2, 1, 4, 2,
   2, 3, 3, 1, 3, 1, 5, 2, 2, 2, 4, 1, 2, 2, 4, 1, 3, 1, 3, 3, 2, 1, 5, 2, 3, 2,
   3, 1, 4, 2, 4, 2, 2, 1, 4, 1, 2, 3, 6, 2, 3, 1, 3, 2, 3, 1, 5, 1, 2, 3, 3, 2,
   3, 1, 5, 4, 2, 1, 4, 2, 2, 2, 4, 1, 4, 2, 3, 2, 2, 2, 6, 1, 3, 3, 4, 1, 3, 1,
   4, 3, 2, 1, 5, 1, 3, 2, 5, 1, 3, 2, 3, 3, 2, 2, 5, 2, 2, 2, 3, 3, 4, 1, 7, 2,
   3, 1, 4, 2, 2, 4, 4, 1, 3, 1, 4, 2, 2, 2, 6, 2, 2, 3, 3, 1, 4, 1, 4, 3, 3, 2,
   4, 1, 2, 2, 6, 2, 5, 1, 3, 3, 2, 1, 5, 2, 3, 3, 3, 1, 3, 3, 5, 2, 2, 1, 5, 1,
   3, 2, 4, 2, 3, 2, 3, 4, 3, 1, 7, 1, 2, 3, 4, 1, 4, 1, 5, 2, 2, 2, 4, 2, 2, 3,
   5, 2, 4, 1, 3, 2, 2, 2, 6, 2, 2, 2, 4, 2, 3, 1, 6, 4, 2, 1, 4, 1, 3, 3, 4, 1,
   4, 2, 3, 2, 3, 1, 6, 1, 3, 5, 3, 3, 3, 2, 4, 2, 4, 1, 5, 2, 2, 3, 8, 1, 3, 2,
   4, 3, 2, 1, 5, 2, 3, 2, 3, 1, 5, 1, 5, 3, 2, 3, 4, 1, 2, 3, 5, 1, 3, 1, 3, 3,
   3, 2, 7, 2, 3, 2, 3, 1, 4, 2, 4, 4, 2, 2, 5, 2, 2, 2, 5, 2, 4, 1, 4, 2, 3, 1,
   5, 1, 2, 4, 3, 1, 3, 2, 7, 2, 3, 2, 6, 3, 2, 2, 4, 2, 4, 1, 3, 3, 2, 2, 6, 1,
   3, 2, 4, 2, 4, 3, 4, 3, 2, 1, 4, 1, 4, 4, 6, 1, 3, 2, 3, 3, 2, 1, 6, 2, 2, 3,
   4, 2, 3, 1, 5, 3, 3, 2, 4, 1, 3, 4, 4, 2, 5, 1, 4, 2, 2, 1, 8, 3, 2, 3, 3, 1,
   4, 2, 5, 2, 2, 2, 5, 1, 2, 3, 6, 1, 3, 2, 3, 5, 3, 2, 5, 1, 3, 2, 3, 2, 4, 2,
   6, 2, 3, 1, 5, 1, 2, 3, 4, 3, 3, 2, 3, 3, 3, 1, 7, 1, 3, 3, 3, 2, 3, 1, 5, 4,
   3, 1, 4, 2, 2, 2, 7, 1, 5, 2, 3, 2, 2, 3, 5, 1, 2, 4, 4, 1, 4, 1, 5, 3, 2, 1,
   5, 2, 3, 2, 4, 2, 3, 3, 4, 3, 2, 1, 7, 2, 2, 3, 4, 2, 6, 1, 4, 2, 4, 1, 4, 2,
   3, 4, 5, 2, 3, 1, 5]

private def isPrimeLt529 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 23).all (fun d => decide (d < 2) || decide (n ≤ d) || decide (n % d ≠ 0))

private lemma prime_of_isPrimeLt529 (n : ℕ) (hn : n < 529) (hb : isPrimeLt529 n = true) :
    n.Prime := by
  simp only [isPrimeLt529, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨h2, hall⟩
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  set d := n.minFac
  have hd_ge2 : 2 ≤ d := (Nat.minFac_prime hn1).two_le
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  have hd_sq : d * d ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hd_lt23 : d < 23 := by nlinarith
  have hd_lt_n : d < n := by
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · exact absurd (heq ▸ Nat.minFac_prime hn1) hnp
    · exact hlt
  have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hall d hd_lt23 with (h | h) | h <;> omega

set_option maxRecDepth 8192 in
private lemma spf500_ok :
    ∀ i : Fin 499,
      let k := i.val + 2
      let p := spf500[k]!
      isPrimeLt529 p = true ∧ p < 529 ∧ k % p = 0 ∧ p ≤ k ∧ om500[k]! = 1 + om500[k / p]! := by
  decide +kernel

private lemma omega_eq_om500 (k : ℕ) (hk0 : 0 < k) (hk500 : k ≤ 500) :
    Ω k = om500[k]! := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : om500[1]! = 0 := by decide
      rw [h1]
      simp
    · have hk2 : 2 ≤ k := by omega
      have hok := spf500_ok ⟨k - 2, by omega⟩
      have hidx : k - 2 + 2 = k := by omega
      simp only [hidx] at hok
      rcases hok with ⟨hpb, hp529, hmod, hple, hom⟩
      set p := spf500[k]!
      have hp : p.Prime := prime_of_isPrimeLt529 p hp529 hpb
      have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hmod
      have hmul : p * (k / p) = k := Nat.mul_div_cancel' hdvd
      have hq_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk0 hdvd) hp.pos
      have hq_lt : k / p < k := by
        have := hp.two_le
        nlinarith
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime hp, ih (k / p) hq_lt hq_pos (by omega)]
      exact hom.symm

private def aFast : ℕ → ℤ
  | 0 => 0
  | k + 1 => aFast k + (if (k + 1 + om500[k + 1]!) % 2 = 0 then (1 : ℤ) else -1)

private lemma a_eq_aFast (n : ℕ) (hn : n ≤ 500) : OeisA212496.a n = aFast n := by
  induction n with
  | zero => simp [OeisA212496.a, aFast]
  | succ k ih =>
    unfold OeisA212496.a at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), aFast, ← ih (by omega),
      omega_eq_om500 (k + 1) (by omega) hn]

private def checkA2 : ℕ → ℤ → Bool
  | 0, _ => true
  | m + 1, acc =>
    let k := 500 - m
    let acc' := acc + (if (k + om500[k]!) % 2 = 0 then (1 : ℤ) else -1)
    (decide (k ≤ 324) || (decide (0 < acc') && decide ((k : ℤ) < acc' * acc'))) && checkA2 m acc'

set_option maxRecDepth 8192 in
private lemma checkA2_ok : checkA2 500 0 = true := by decide +kernel

private lemma checkA2_sound :
    ∀ m : ℕ, m ≤ 500 → checkA2 m (aFast (500 - m)) = true →
      ∀ n : ℕ, 500 - m < n → n ≤ 500 → 324 < n →
        0 < aFast n ∧ (n : ℤ) < aFast n * aFast n := by
  intro m
  induction m with
  | zero => intro _ _ n h1 h2; omega
  | succ m ih =>
    intro hm hchk n hn1 hn2 hn324
    simp only [checkA2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hstep : 500 - (m + 1) + 1 = 500 - m := by omega
    have hacc : aFast (500 - (m + 1)) + (if (500 - m + om500[500 - m]!) % 2 = 0 then (1 : ℤ) else -1) =
        aFast (500 - m) := by
      rw [← hstep]
      rfl
    rw [hacc] at hchk
    by_cases hnk : n = 500 - m
    · subst hnk
      rcases hchk.1 with hle | hok
      · omega
      · exact hok
    · exact ih (by omega) hchk.2 n (by omega) hn2 hn324

theorem OMA.solution : OMA.R_OeisA212496_conjecture_2_R1.H1 := by
  intro n hn324 hn500
  rw [a_eq_aFast n hn500]
  obtain ⟨hpos, hsq⟩ := checkA2_sound 500 (le_refl 500) checkA2_ok n (by omega) hn500 hn324
  have hposR : (0 : ℝ) < (aFast n : ℝ) := by exact_mod_cast hpos
  have hsqR : (n : ℝ) < (aFast n : ℝ) ^ 2 := by
    have : (n : ℝ) < (aFast n : ℝ) * (aFast n : ℝ) := by exact_mod_cast hsq
    simpa [sq] using this
  have h1 := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hsqR
  rwa [Real.sqrt_sq hposR.le] at h1

end
