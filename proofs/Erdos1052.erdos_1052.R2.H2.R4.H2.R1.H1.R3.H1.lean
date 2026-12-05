import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3
import Mathlib

/-!
Give each prime an integer weight by expanding the prime divisors of its
successor, except when the prime divides the fixed coefficient. A marked
test counts occurrences of one prime in the resulting product.
-/

namespace OMA.P_Erdos1052_stopped_forest

open scoped BigOperators

private theorem successor_factor_lt {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p ∈ (1 + q).primeFactors) : p < q := by
  by_cases hp2 : p = 2
  · omega
  · have hqOdd := hq.eq_two_or_odd.resolve_left (by omega)
    have hTwo : 2 ∣ 1 + q := by omega
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hDvd := Nat.dvd_of_mem_primeFactors hp
    have hProduct : p * 2 ∣ 1 + q :=
      Nat.Prime.dvd_mul_of_dvd_ne hp2 hPrime Nat.prime_two hDvd hTwo
    have hLe := Nat.le_of_dvd (show 0 < 1 + q by omega) hProduct
    omega

private noncomputable def primeWeight (c q : ℕ) : ℕ :=
  Nat.strongRecOn q fun n recur =>
    if h : n.Prime ∧ 3 ≤ n then
      if n ∣ c then n
      else n * ∏ p : (1 + n).primeFactors,
        recur p.1 (successor_factor_lt h.1 h.2 p.2) ^ (1 + n).factorization p.1
    else 1

private theorem primeWeight_eq (c q : ℕ) :
    primeWeight c q =
      if q.Prime ∧ 3 ≤ q then
        if q ∣ c then q
        else q * ∏ p : (1 + q).primeFactors, primeWeight c p.1 ^ (1 + q).factorization p.1
      else 1 := by
  unfold primeWeight
  rw [Nat.strongRecOn_eq]
  by_cases h : q.Prime ∧ 3 ≤ q
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

private theorem primeWeight_pos (c q : ℕ) : 0 < primeWeight c q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rw [primeWeight_eq]
    by_cases hq : q.Prime ∧ 3 ≤ q
    · rw [if_pos hq]
      by_cases hd : q ∣ c
      · rw [if_pos hd]
        exact hq.1.pos
      · rw [if_neg hd]
        apply Nat.mul_pos hq.1.pos
        exact Finset.prod_pos fun p _ =>
          pow_pos (ih p.1 (successor_factor_lt hq.1 hq.2 p.2)) _
    · rw [if_neg hq]
      exact Nat.one_pos

private def weighted (w : ℕ → ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p e => w p ^ e
  map_one' := by simp
  map_mul' := by
    intro a b
    change (if a * b = 0 then 0 else (a * b).factorization.prod (fun p e => w p ^ e)) =
      (if a = 0 then 0 else a.factorization.prod (fun p e => w p ^ e)) *
      (if b = 0 then 0 else b.factorization.prod (fun p e => w p ^ e))
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, Nat.factorization_mul ha hb]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem weighted_apply (w : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    weighted w n = ∏ p ∈ n.primeFactors, w p ^ n.factorization p := by
  change (if n = 0 then 0 else n.factorization.prod (fun p e => w p ^ e)) = _
  rw [if_neg hn, Nat.prod_factorization_eq_prod_primeFactors]

private theorem weighted_prime (w : ℕ → ℕ) {q : ℕ} (hq : q.Prime) :
    weighted w q = w q := by
  rw [weighted_apply w hq.ne_zero, hq.primeFactors, Finset.prod_singleton,
    hq.factorization_self, pow_one]

private noncomputable def forest (c : ℕ) : ℕ →* ℕ := weighted (primeWeight c)

private theorem forest_zero (c : ℕ) : forest c 0 = 0 := rfl

private theorem forest_two (c : ℕ) : forest c 2 = 1 := by
  unfold forest
  rw [weighted_prime _ Nat.prime_two, primeWeight_eq]
  simp

private theorem forest_pos (c n : ℕ) (hn : 0 < n) : 0 < forest c n := by
  unfold forest
  rw [weighted_apply _ hn.ne']
  exact Finset.prod_pos fun p _ => pow_pos (primeWeight_pos c p) _

private theorem forest_prime (c q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    forest c q = if q ∣ c then q else q * forest c (1 + q) := by
  unfold forest
  rw [weighted_prime _ hq, primeWeight_eq, if_pos ⟨hq, hq3⟩,
    weighted_apply _ (show 1 + q ≠ 0 by omega)]
  by_cases hd : q ∣ c
  · simp [hd]
  · simp only [if_neg hd]
    exact congrArg (fun product : ℕ => q * product)
      (Finset.prod_coe_sort (1 + q).primeFactors
        (fun p => primeWeight c p ^ (1 + q).factorization p))

private theorem forest_at_coefficient (c : ℕ) (hc : Odd c) : forest c c = c := by
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    omega
  unfold forest
  rw [weighted_apply _ hc0]
  calc
    _ = ∏ p ∈ c.primeFactors, p ^ c.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun h => hc.not_two_dvd_nat (h ▸ hdvd)
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      rw [primeWeight_eq, if_pos ⟨hpp, hp3⟩, if_pos hdvd]
    _ = c := (Nat.prod_primeFactors_pow_factorization hc0).symm

private def valuationMark (r : ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else 2 ^ n.factorization r
  map_one' := by simp
  map_mul' := by
    intro a b
    change (if a * b = 0 then 0 else 2 ^ (a * b).factorization r) =
      (if a = 0 then 0 else 2 ^ a.factorization r) *
      (if b = 0 then 0 else 2 ^ b.factorization r)
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, Nat.factorization_mul ha hb,
      Finsupp.add_apply, pow_add]

private theorem valuationMark_apply (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    valuationMark r n = 2 ^ n.factorization r := by
  change (if n = 0 then 0 else _) = _
  rw [if_neg hn]

private theorem valuationMark_prime (r q : ℕ) (hq : q.Prime) :
    valuationMark r q = if q = r then 2 else 1 := by
  rw [valuationMark_apply r hq.ne_zero, hq.factorization]
  by_cases h : q = r
  · simp [h]
  · simp [h, Ne.symm h]

private theorem positive_mark (c r n : ℕ) (hn : 0 < n) :
    0 < valuationMark r (forest c n) := by
  rw [valuationMark_apply r (forest_pos c n hn).ne']
  positivity

private theorem test_bound (c r q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    valuationMark r (forest c q) ≤
      (if q = r then 2 else 1) * valuationMark r (forest c (1 + q)) := by
  rw [forest_prime c q hq hq3]
  by_cases h : q ∣ c
  · rw [if_pos h, valuationMark_prime r q hq]
    exact Nat.le_mul_of_pos_right _ (positive_mark c r (1 + q) (by omega))
  · rw [if_neg h, map_mul, valuationMark_prime r q hq]

theorem forestBudget :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3.H1 := by
  intro c hc
  refine ⟨forest c, ⟨forest_zero c, forest_two c, forest_pos c, forest_prime c⟩, ?_⟩
  intro x hx test r
  have htest := test r ((valuationMark r).comp (forest c)) (by simp [forest_two])
    (positive_mark c r) (test_bound c r)
  change valuationMark r (forest c x) ≤ 2 * valuationMark r (forest c c) at htest
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    omega
  rw [forest_at_coefficient c hc, valuationMark_apply r (forest_pos c x hx).ne',
    valuationMark_apply r hc0, ← pow_succ'] at htest
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp htest |>.trans_eq (Nat.add_comm _ _)

end OMA.P_Erdos1052_stopped_forest

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3.H1 :=
  OMA.P_Erdos1052_stopped_forest.forestBudget
