import OMAStatements.S_oeis_a092097
import Mathlib

namespace OMA.A092097Proof

open OMA.S_oeis_a092097

theorem cardFactors_three_pow : ∀ k : ℕ, ArithmeticFunction.cardFactors (3 ^ k) = k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ArithmeticFunction.cardFactors_mul (pow_ne_zero k (by decide)) (by decide),
      cardFactors_three_pow k, ArithmeticFunction.cardFactors_apply_prime (by decide)]

theorem cardFactors_two_mul {k : ℕ} (hk : k ≠ 0) :
    ArithmeticFunction.cardFactors (2 * k) = ArithmeticFunction.cardFactors k + 1 := by
  rw [ArithmeticFunction.cardFactors_mul two_ne_zero hk,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, add_comm]

theorem pow_three_le_of_odd :
    ∀ x : ℕ, x ≠ 0 → ¬ 2 ∣ x → 3 ^ ArithmeticFunction.cardFactors x ≤ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx0 hxodd
    rcases Nat.lt_trichotomy x 1 with hlt | rfl | hgt
    · omega
    · simp
    · let p := x.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ x := Nat.minFac_dvd x
      have hp3 : 3 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        by_contra! hlt3
        have hp_eq : p = 2 := by omega
        exact hxodd (hp_eq ▸ hpdvd)
      let q := x / p
      have hxpq : p * q = x := Nat.mul_div_cancel' hpdvd
      have hq0 : q ≠ 0 := by
        intro hq
        rw [hq, mul_zero] at hxpq
        omega
      have hq_lt : q < x := Nat.div_lt_self (by omega) hp.one_lt
      have hq_odd : ¬ 2 ∣ q := fun h => hxodd (hxpq ▸ dvd_mul_of_dvd_right h p)
      have ihq := ih q hq_lt hq0 hq_odd
      have hcf : ArithmeticFunction.cardFactors x = ArithmeticFunction.cardFactors q + 1 := by
        rw [← hxpq, ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
          ArithmeticFunction.cardFactors_apply_prime hp, add_comm]
      rw [hcf, pow_succ, mul_comm (3 ^ ArithmeticFunction.cardFactors q) 3]
      calc
        3 * 3 ^ ArithmeticFunction.cardFactors q ≤ p * q := Nat.mul_le_mul hp3 ihq
        _ = x := hxpq

theorem c_succ (m n : ℕ) :
    c (m + 1) n = c m n +
      ((Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2))).filter
        (fun x => ¬ 2 ∣ x ∧ ArithmeticFunction.cardFactors x + n = m + 1)).card := by
  rw [c, ← Finset.card_filter_add_card_filter_not
    (s := (Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2))).filter
      (fun x => ArithmeticFunction.cardFactors x + n = m + 1))
    (p := fun x => 2 ∣ x)]
  congr 1
  · rw [c]
    symm
    refine Finset.card_nbij' (fun k => 2 * k) (fun x => x / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      have hk0 : k ≠ 0 := by
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 two_pos
        omega
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right 2 k⟩
      · rw [pow_succ']; omega
      · rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by rw [pow_succ']]; omega
      · rw [cardFactors_two_mul hk0]; omega
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      rcases hx with ⟨⟨⟨hx1, hx2⟩, hcf⟩, ⟨k, rfl⟩⟩
      have hk0 : k ≠ 0 := by
        have h2m : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 two_pos
        omega
      have hdiv : 2 * k / 2 = k := Nat.mul_div_right k two_pos
      rw [hdiv]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [pow_succ'] at hx1; omega
      · rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by rw [pow_succ']] at hx2; omega
      · rw [cardFactors_two_mul hk0] at hcf; omega
    · intro k _
      exact Nat.mul_div_right k two_pos
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      exact Nat.mul_div_cancel' hx.2
  · congr 1
    ext x
    simp only [Finset.mem_filter]
    tauto

theorem main_proof :
    ∀ n M : ℕ, M = ⌊((n : ℝ) + 1) / (Real.logb 2 3 - 1)⌋₊ + n →
      (∀ m : ℕ, M ≤ m → c m n = c M n) ∧ c (M - 1) n ≠ c M n := by
  intro n M hM
  set r := ⌊((n : ℝ) + 1) / (Real.logb 2 3 - 1)⌋₊
  have hMrn : M = r + n := hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log two_pos (by norm_num)
  have hlog34 : Real.log 3 < 2 * Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) from (Real.log_pow 2 2).symm]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlogb_gt : 1 < Real.logb 2 3 := by
    rw [Real.logb, one_lt_div hlog2]
    exact hlog23
  have hlogb_lt : Real.logb 2 3 < 2 := by
    rw [Real.logb, div_lt_iff₀ hlog2]
    exact hlog34
  have hden_pos : 0 < Real.logb 2 3 - 1 := sub_pos.mpr hlogb_gt
  have hden_lt1 : Real.logb 2 3 - 1 < 1 := by linarith
  have hx_gt1 : 1 < ((n : ℝ) + 1) / (Real.logb 2 3 - 1) := by
    rw [one_lt_div hden_pos]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hr1 : 1 ≤ r := by
    by_contra! hr0
    have hr_eq : r = 0 := by omega
    have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) / (Real.logb 2 3 - 1))
    change ((n : ℝ) + 1) / (Real.logb 2 3 - 1) < (r : ℝ) + 1 at hlt
    rw [hr_eq, Nat.cast_zero, zero_add] at hlt
    linarith
  have hM1 : 1 ≤ M := by omega
  have hupper_pow : 2 ^ (M + 2) < 3 ^ (r + 1) := by
    have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) / (Real.logb 2 3 - 1))
    change ((n : ℝ) + 1) / (Real.logb 2 3 - 1) < (r : ℝ) + 1 at hlt
    rw [div_lt_iff₀ hden_pos] at hlt
    have hlt2 : ((n : ℝ) + 1) * Real.log 2 < ((r : ℝ) + 1) * (Real.log 3 - Real.log 2) := by
      have heq : Real.logb 2 3 - 1 = (Real.log 3 - Real.log 2) / Real.log 2 := by
        rw [Real.logb, div_sub_one hlog2.ne']
      rw [heq, mul_div_assoc'] at hlt
      exact (lt_div_iff₀ hlog2).mp hlt
    have hlt3 : ((M + 2 : ℕ) : ℝ) * Real.log 2 < ((r + 1 : ℕ) : ℝ) * Real.log 3 := by
      rw [hMrn]
      push_cast
      linarith
    rw [← Real.log_pow, ← Real.log_pow] at hlt3
    have hreal : ((2 : ℝ) ^ (M + 2)) < ((3 : ℝ) ^ (r + 1)) := by
      by_contra! hle
      exact absurd (Real.log_le_log (by positivity) hle) (not_le_of_gt hlt3)
    exact_mod_cast hreal
  have hlower_pow : 3 ^ r < 2 ^ (M + 1) := by
    have hle := Nat.floor_le (le_trans zero_le_one hx_gt1.le)
    change (r : ℝ) ≤ ((n : ℝ) + 1) / (Real.logb 2 3 - 1) at hle
    rw [le_div_iff₀ hden_pos] at hle
    have hle2 : (r : ℝ) * (Real.log 3 - Real.log 2) ≤ ((n : ℝ) + 1) * Real.log 2 := by
      have heq : Real.logb 2 3 - 1 = (Real.log 3 - Real.log 2) / Real.log 2 := by
        rw [Real.logb, div_sub_one hlog2.ne']
      rw [heq, mul_div_assoc'] at hle
      exact (div_le_iff₀ hlog2).mp hle
    have hle3 : (r : ℝ) * Real.log 3 ≤ ((M + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hMrn]
      push_cast
      linarith
    rw [← Real.log_pow, ← Real.log_pow] at hle3
    have hreal : ((3 : ℝ) ^ r) ≤ ((2 : ℝ) ^ (M + 1)) := by
      by_contra! hgt
      exact absurd (Real.log_lt_log (by positivity) hgt) (not_lt_of_ge hle3)
    have hnat : 3 ^ r ≤ 2 ^ (M + 1) := by exact_mod_cast hreal
    have hne : 3 ^ r ≠ 2 ^ (M + 1) := by
      intro heq
      have hodd : 3 ^ r % 2 = 1 := by
        induction r with
        | zero => simp
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      have heven : 2 ^ (M + 1) % 2 = 0 := by
        rw [pow_succ', Nat.mul_mod]
        simp
      omega
    omega
  have hmid_pow : 2 ^ M < 3 ^ r := by
    have h1 : 2 ^ (M + 2) = 4 * 2 ^ M := by rw [pow_succ, pow_succ]; ring
    have h2 : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
    omega
  constructor
  · intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = M + d := ⟨m - M, by omega⟩
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, c_succ, ih (by omega)]
      have hempty : ((Finset.Ico (2 ^ (M + d + 1)) (2 ^ (M + d + 2))).filter
          (fun x => ¬ 2 ∣ x ∧ ArithmeticFunction.cardFactors x + n = M + d + 1)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx
        rcases hx with ⟨⟨hx1, hx2⟩, hxodd, hcf⟩
        have hx0 : x ≠ 0 := by
          have : 1 ≤ 2 ^ (M + d + 1) := Nat.one_le_pow _ 2 two_pos
          omega
        have hpow := pow_three_le_of_odd x hx0 hxodd
        have hcfeq : ArithmeticFunction.cardFactors x = (r + 1) + d := by omega
        rw [hcfeq, pow_add] at hpow
        have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
        have hmul_lt : 2 ^ (M + 2) * 2 ^ d < 3 ^ (r + 1) * 3 ^ d :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hupper_pow (Nat.pow_pos two_pos))
            (Nat.mul_le_mul_left _ h23)
        rw [← pow_add, show M + 2 + d = M + d + 2 by omega] at hmul_lt
        omega
      rw [hempty, Finset.card_empty, add_zero]
  · have hstep := c_succ (M - 1) n
    rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega] at hstep
    have hmem : 3 ^ r ∈ (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun x => ¬ 2 ∣ x ∧ ArithmeticFunction.cardFactors x + n = M) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hmid_pow.le, hlower_pow⟩, ?_, ?_⟩
      · intro hdvd
        have hodd : 3 ^ r % 2 = 1 := by
          clear hlower_pow hmid_pow hupper_pow hM hMrn
          induction r with
          | zero => simp
          | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        omega
      · rw [cardFactors_three_pow]; omega
    have hpos : 0 < ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun x => ¬ 2 ∣ x ∧ ArithmeticFunction.cardFactors x + n = M)).card :=
      Finset.card_pos.mpr ⟨3 ^ r, hmem⟩
    omega

end OMA.A092097Proof

open OMA.S_oeis_a092097 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092097.main :=
  OMA.A092097Proof.main_proof
