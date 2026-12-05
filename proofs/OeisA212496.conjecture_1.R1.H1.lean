import OMAReductions.R_OeisA212496_conjecture_1_R1
import Mathlib.Data.Nat.Prime.Basic

/-!
# Proof of `OeisA212496.conjecture_1.R1.H1`

Verifies `0 < OeisA212496.a n` for all `4 < n ≤ 80` via a verified table of
`Ω(k)` (prime factors with multiplicity) and a single linear scan of partial sums.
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
      simp [om80]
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

private def aFast : ℕ → ℤ
  | 0 => 0
  | k + 1 => aFast k + (if (k + 1 + om80[k + 1]!) % 2 = 0 then (1 : ℤ) else -1)

private lemma a_eq_aFast (n : ℕ) (hn : n ≤ 80) : OeisA212496.a n = aFast n := by
  induction n with
  | zero => simp [OeisA212496.a, aFast]
  | succ k ih =>
    unfold OeisA212496.a at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), aFast, ← ih (by omega),
      omega_eq_om80 (k + 1) (by omega) hn]

private def checkA1 : ℕ → ℤ → Bool
  | 0, _ => true
  | m + 1, acc =>
    let k := 80 - m
    let acc' := acc + (if (k + om80[k]!) % 2 = 0 then (1 : ℤ) else -1)
    (decide (k ≤ 4) || decide (0 < acc')) && checkA1 m acc'

set_option maxRecDepth 4096 in
private lemma checkA1_ok : checkA1 80 0 = true := by decide +kernel

private lemma checkA1_sound :
    ∀ m : ℕ, m ≤ 80 → checkA1 m (aFast (80 - m)) = true →
      ∀ n : ℕ, 80 - m < n → n ≤ 80 → 4 < n → 0 < aFast n := by
  intro m
  induction m with
  | zero => intro _ _ n h1 h2; omega
  | succ m ih =>
    intro hm hchk n hn1 hn2 hn4
    simp only [checkA1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hstep : 80 - (m + 1) + 1 = 80 - m := by omega
    have hacc : aFast (80 - (m + 1)) + (if (80 - m + om80[80 - m]!) % 2 = 0 then (1 : ℤ) else -1) =
        aFast (80 - m) := by
      rw [← hstep]
      rfl
    rw [hacc] at hchk
    by_cases hnk : n = 80 - m
    · subst hnk
      rcases hchk.1 with hle | hpos
      · omega
      · exact hpos
    · exact ih (by omega) hchk.2 n (by omega) hn2 hn4

theorem OMA.solution : OMA.R_OeisA212496_conjecture_1_R1.H1 := by
  intro n hn4 hn80
  rw [a_eq_aFast n hn80]
  exact checkA1_sound 80 (le_refl 80) checkA1_ok n (by omega) hn80 hn4

end
