import OMAReductions.R_OeisA212496_conjecture_5_R1
import Mathlib.Data.Nat.Prime.Basic

/-!
# Proof of `OeisA212496.conjecture_5.R1.H1`

Verifies `OeisA212496.b n < -1 / √n` for all `1 < n ≤ 80` via a verified table
of `Ω(k)` up to 80 and a scaled integer upper bound `100000 * b n ≤ bUp n < 0`
with `100000 ^ 2 < n * bUp n ^ 2`.
-/

section

open scoped ArithmeticFunction.Omega

private def spf80 : List ℕ :=
  [0, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 19, 2, 3, 2, 23,
   2, 5, 2, 3, 2, 29, 2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 41, 2, 43, 2, 3, 2, 47,
   2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 59, 2, 61, 2, 3, 2, 5, 2, 67, 2, 3, 2, 71,
   2, 73, 2, 3, 2, 7, 2, 79, 2]

private def om80 : List ℕ :=
  [0, 0, 1, 1, 2, 1, 2, 1, 3, 2, 2, 1, 3, 1, 2, 2, 4, 1, 3, 1, 3, 2, 2, 1, 4, 2,
   2, 3, 3, 1, 3, 1, 5, 2, 2, 2, 4, 1, 2, 2, 4, 1, 3, 1, 3, 3, 2, 1, 5, 2, 3, 2,
   3, 1, 4, 2, 4, 2, 2, 1, 4, 1, 2, 3, 6, 2, 3, 1, 3, 2, 3, 1, 5, 1, 2, 3, 3, 2,
   3, 1, 5]

private def isPrimeLt100 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 10).all (fun d => decide (d < 2) || decide (n ≤ d) || decide (n % d ≠ 0))

private lemma prime_of_isPrimeLt100 (n : ℕ) (hn : n < 100) (hb : isPrimeLt100 n = true) :
    n.Prime := by
  simp only [isPrimeLt100, Bool.and_eq_true, List.all_eq_true, List.mem_range,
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
  have hd_lt10 : d < 10 := by nlinarith
  have hd_lt_n : d < n := by
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · exact absurd (heq ▸ Nat.minFac_prime hn1) hnp
    · exact hlt
  have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hall d hd_lt10 with (h | h) | h <;> omega

set_option maxRecDepth 4096 in
private lemma spf80_ok :
    ∀ i : Fin 79,
      let k := i.val + 2
      let p := spf80[k]!
      isPrimeLt100 p = true ∧ p < 100 ∧ k % p = 0 ∧ p ≤ k ∧ om80[k]! = 1 + om80[k / p]! := by
  decide +kernel

private lemma omega_eq_om80 (k : ℕ) (hk0 : 0 < k) (hk80 : k ≤ 80) :
    Ω k = om80[k]! := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : om80[1]! = 0 := by decide
      rw [h1]
      simp
    · have hk2 : 2 ≤ k := by omega
      have hok := spf80_ok ⟨k - 2, by omega⟩
      have hidx : k - 2 + 2 = k := by omega
      simp only [hidx] at hok
      rcases hok with ⟨hpb, hp100, hmod, hple, hom⟩
      set p := spf80[k]!
      have hp : p.Prime := prime_of_isPrimeLt100 p hp100 hpb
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

private def scaleS : ℕ := 100000

private def bUp : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    bUp k + (if (k + 1 + om80[k + 1]!) % 2 = 0 then (((scaleS + k) / (k + 1) : ℕ) : ℤ)
      else -((scaleS / (k + 1) : ℕ) : ℤ))

private lemma scaleS_mul_b_le (n : ℕ) (hn : n ≤ 80) :
    (scaleS : ℚ) * OeisA212496.b n ≤ (bUp n : ℚ) := by
  induction n with
  | zero => simp [OeisA212496.b, bUp]
  | succ k ih =>
    unfold OeisA212496.b at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, bUp, Int.cast_add,
      omega_eq_om80 (k + 1) (by omega) hn]
    have hk_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    refine add_le_add (ih (by omega)) ?_
    split_ifs
    · rw [Int.cast_natCast, mul_one_div, div_le_iff₀ hk_pos]
      have hnat : scaleS ≤ ((scaleS + k) / (k + 1)) * (k + 1) := by
        have h1 := Nat.div_add_mod (scaleS + k) (k + 1)
        have h2 := Nat.mod_lt (scaleS + k) (Nat.succ_pos k)
        nlinarith
      exact_mod_cast hnat
    · rw [Int.cast_neg, Int.cast_natCast]
      have hnat : (scaleS / (k + 1)) * (k + 1) ≤ scaleS := by
        rw [mul_comm]; exact Nat.mul_div_le scaleS (k + 1)
      have hq : ((scaleS / (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ (scaleS : ℚ) := by
        exact_mod_cast hnat
      have hdiv : ((scaleS / (k + 1) : ℕ) : ℚ) ≤ (scaleS : ℚ) / ((k + 1 : ℕ) : ℚ) :=
        (le_div_iff₀ hk_pos).mpr hq
      have hlhs : (scaleS : ℚ) * ((-1 : ℚ) / ((k + 1 : ℕ) : ℚ)) = -((scaleS : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
        ring
      linarith

private def checkB5 : ℕ → ℤ → Bool
  | 0, _ => true
  | m + 1, acc =>
    let k := 80 - m
    let acc' := acc + (if (k + om80[k]!) % 2 = 0 then (((scaleS + (k - 1)) / k : ℕ) : ℤ)
      else -((scaleS / k : ℕ) : ℤ))
    (decide (k ≤ 1) || (decide (acc' < 0) && decide ((scaleS : ℤ) * scaleS < (k : ℤ) * (acc' * acc')))) &&
      checkB5 m acc'

set_option maxRecDepth 4096 in
private lemma checkB5_ok : checkB5 80 0 = true := by decide +kernel

private lemma checkB5_sound :
    ∀ m : ℕ, m ≤ 80 → checkB5 m (bUp (80 - m)) = true →
      ∀ n : ℕ, 80 - m < n → n ≤ 80 → 1 < n →
        bUp n < 0 ∧ (scaleS : ℤ) * scaleS < (n : ℤ) * (bUp n * bUp n) := by
  intro m
  induction m with
  | zero => intro _ _ n h1 h2; omega
  | succ m ih =>
    intro hm hchk n hn1 hn2 hn1'
    simp only [checkB5, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hstep : 80 - (m + 1) + 1 = 80 - m := by omega
    have hsub : 80 - m - 1 = 80 - (m + 1) := by omega
    have hacc : bUp (80 - (m + 1)) +
        (if (80 - m + om80[80 - m]!) % 2 = 0 then (((scaleS + (80 - m - 1)) / (80 - m) : ℕ) : ℤ)
          else -((scaleS / (80 - m) : ℕ) : ℤ)) =
        bUp (80 - m) := by
      rw [hsub, ← hstep]
      rfl
    rw [hacc] at hchk
    by_cases hnk : n = 80 - m
    · subst hnk
      rcases hchk.1 with hle | hok
      · omega
      · exact hok
    · exact ih (by omega) hchk.2 n (by omega) hn2 hn1'

theorem OMA.solution : OMA.R_OeisA212496_conjecture_5_R1.H1 := by
  intro n hn1 hn80
  obtain ⟨hneg, hsq⟩ := checkB5_sound 80 (le_refl 80) checkB5_ok n (by omega) hn80 hn1
  have hleR : (scaleS : ℝ) * (OeisA212496.b n : ℝ) ≤ (bUp n : ℝ) := by
    exact_mod_cast scaleS_mul_b_le n hn80
  have hnegR : (bUp n : ℝ) < 0 := by exact_mod_cast hneg
  have hsqR : (scaleS : ℝ) * (scaleS : ℝ) < (n : ℝ) * ((bUp n : ℝ) * (bUp n : ℝ)) := by
    exact_mod_cast hsq
  have hS_pos : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hprod_up : (scaleS : ℝ) < Real.sqrt (n : ℝ) * -(bUp n : ℝ) := by
    have h1 : (scaleS : ℝ) ^ 2 < (Real.sqrt (n : ℝ) * -(bUp n : ℝ)) ^ 2 := by
      nlinarith [hsq_n, hsqR]
    nlinarith [mul_pos hsqrt_pos (neg_pos.mpr hnegR)]
  have hprod : (scaleS : ℝ) < Real.sqrt (n : ℝ) * (-(scaleS : ℝ) * (OeisA212496.b n : ℝ)) := by
    nlinarith [hsqrt_pos, hleR]
  have hprod1 : 1 < Real.sqrt (n : ℝ) * -(OeisA212496.b n : ℝ) := by
    nlinarith [hS_pos]
  have hdiv : 1 / Real.sqrt (n : ℝ) < -(OeisA212496.b n : ℝ) := by
    rw [div_lt_iff₀ hsqrt_pos]
    linarith
  rw [neg_div]
  linarith

end
