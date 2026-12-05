import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R5
import Mathlib

-- Step Erdos1052.erdos_1052.R8.H2.R5.H1
-- Part 1: prod (1 + x_i) * (1 - sum x_i) <= 1; distinct primes q >= 5 give distinct j = q / 3 - 1 with
-- q >= 3 j + 4, so sum 1 / q^e <= 7/48 by telescoping and the product is at most 48 / 41 < 520 / 441.
-- Part 2: 1 + 1/7 <= (14/13)^3 and 1 + 1/p <= 14/13 for p >= 13. A budget of 15 allows at most 15
-- primes; the largest of c such primes is at least 6c + 7, so the product is at most
-- prod_(i < 15) (1 + 1/(6 i + 7)) < 7056 / 4225. Adapted from the merged proof of R1.H2.R7.H1.

namespace A9Erdos1052EulerBounds

open Finset

lemma prod_mul_one_sub_sum_le (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have hrest : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := prod_nonneg fun i hi => by linarith [hrest i hi]
    have hT : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hrest
    have h1 := ih hrest
    have h2 : 0 ≤ (∏ i ∈ s, (1 + x i)) * x a * (x a + ∑ i ∈ s, x i) :=
      mul_nonneg (mul_nonneg hP hxa) (add_nonneg hxa hT)
    have : (1 + x a) * (∏ i ∈ s, (1 + x i)) * (1 - (x a + ∑ i ∈ s, x i)) =
        (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) -
          (∏ i ∈ s, (1 + x i)) * x a * (x a + ∑ i ∈ s, x i) := by ring
    rw [this]
    linarith

lemma telescope (M : ℕ) :
    (∑ j ∈ range (M + 1), (1 : ℚ) / ((3 * j + 4 : ℕ) : ℚ) ^ 2) +
      1 / (3 * ((3 * M + 4 : ℕ) : ℚ)) ≤ 7 / 48 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ]
    have hA : (0 : ℚ) < ((3 * M + 4 : ℕ) : ℚ) := by positivity
    have key : (1 : ℚ) / ((3 * (M + 1) + 4 : ℕ) : ℚ) ^ 2 +
        1 / (3 * ((3 * (M + 1) + 4 : ℕ) : ℚ)) ≤ 1 / (3 * ((3 * M + 4 : ℕ) : ℚ)) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg ((M : ℚ))]
    linarith

lemma sum_range_le (N : ℕ) :
    ∑ j ∈ range N, (1 : ℚ) / ((3 * j + 4 : ℕ) : ℚ) ^ 2 ≤ 7 / 48 := by
  rcases N with _ | M
  · norm_num
  · have := telescope M
    have : (0 : ℚ) ≤ 1 / (3 * ((3 * M + 4 : ℕ) : ℚ)) := by positivity
    linarith

lemma part1 (R : Finset ℕ) (e : ℕ → ℕ) (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
  set x : ℕ → ℚ := fun q => 1 / ((q ^ e q : ℕ) : ℚ) with hxdef
  have hx0 : ∀ q ∈ R, 0 ≤ x q := fun q _ => by positivity
  -- each term is at most 1 / (3 j + 4)^2 with j = q / 3 - 1
  have hterm : ∀ q ∈ R, x q ≤ 1 / ((3 * (q / 3 - 1) + 4 : ℕ) : ℚ) ^ 2 := by
    intro q hq
    obtain ⟨hqp, hq5, he⟩ := hR q hq
    have hq3 : q % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hqp).mp h3 with h | h <;> omega
    have hle : (3 * (q / 3 - 1) + 4) ^ 2 ≤ q ^ e q := by
      calc (3 * (q / 3 - 1) + 4) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ q ^ e q := Nat.pow_le_pow_right (by omega) he
    simp only [hxdef]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hle
  have hinj : Set.InjOn (fun q => q / 3 - 1) (R : Set ℕ) := by
    intro q hq q' hq' h
    simp only at h
    obtain ⟨hp, h5, -⟩ := hR q hq
    obtain ⟨hp', h5', -⟩ := hR q' hq'
    have o1 : q % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have o2 : q' % 2 = 1 := Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega))
    have t1 : q % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have t2 : q' % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    omega
  have hsum : ∑ q ∈ R, x q ≤ 7 / 48 := by
    calc ∑ q ∈ R, x q ≤ ∑ q ∈ R, 1 / ((3 * (q / 3 - 1) + 4 : ℕ) : ℚ) ^ 2 := sum_le_sum hterm
      _ = ∑ j ∈ R.image (fun q => q / 3 - 1), 1 / ((3 * j + 4 : ℕ) : ℚ) ^ 2 :=
          by rw [Finset.sum_image hinj]
      _ ≤ ∑ j ∈ range ((R.image (fun q => q / 3 - 1)).sup id + 1),
            1 / ((3 * j + 4 : ℕ) : ℚ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
          · intro _ _ _; positivity
      _ ≤ 7 / 48 := sum_range_le _
  have hmain := prod_mul_one_sub_sum_le R x hx0
  have hP : 0 ≤ ∏ q ∈ R, (1 + x q) := prod_nonneg fun q hq => by linarith [hx0 q hq]
  have h41 : (∏ q ∈ R, (1 + x q)) * (41 / 48) ≤ 1 := by
    calc (∏ q ∈ R, (1 + x q)) * (41 / 48) ≤ (∏ q ∈ R, (1 + x q)) * (1 - ∑ q ∈ R, x q) :=
          mul_le_mul_of_nonneg_left (by linarith) hP
      _ ≤ 1 := hmain
  show ∏ q ∈ R, (1 + x q) ≤ 520 / 441
  linarith

/-- `F c = ∏_{i < c} (1 + 1/(6 i + 7))`. -/
def F (c : ℕ) : ℚ := ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ))

lemma prod_le_F (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ F S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [F]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, 7 ≤ p ∧ p % 6 = 1 := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨ha7, ha6⟩ := hS a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 7) / 6 := by
      have := card_le_card_of_injOn (fun p => (p - 7) / 6) (t := range ((a - 7) / 6))
        (fun p hp => by
          obtain ⟨h7, h6⟩ := hs p hp
          have := hlt p hp
          simp only [coe_range, Set.mem_Iio]
          omega)
        (fun p hp q hq h => by
          simp only at h
          obtain ⟨h7, h6⟩ := hs p hp
          obtain ⟨h7', h6'⟩ := hs q hq
          omega)
      simpa using this
    rw [prod_insert ha, card_insert_of_notMem ha, F, prod_range_succ, mul_comm]
    have hstep : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) := by
      have : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega)
      have : 1 / (a : ℚ) ≤ 1 / ((6 * s.card + 7 : ℕ) : ℚ) :=
        one_div_le_one_div_of_le (by positivity) this
      linarith
    have hP : 0 ≤ ∏ p ∈ s, (1 + 1 / (p : ℚ)) := prod_nonneg fun p _ => by positivity
    calc (∏ p ∈ s, (1 + 1 / (p : ℚ))) * (1 + 1 / (a : ℚ))
        ≤ F s.card * (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) :=
          mul_le_mul (ih hs) hstep (by positivity) (by unfold F; positivity)
      _ = (∏ i ∈ range s.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ))) *
            (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) := rfl

lemma F_mono : Monotone F := by
  apply monotone_nat_of_le_succ
  intro c
  rw [F, F, prod_range_succ]
  have hP : 0 ≤ ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) := prod_nonneg fun i _ => by positivity
  have : (1 : ℚ) ≤ 1 + 1 / ((6 * c + 7 : ℕ) : ℚ) := by
    have : (0 : ℚ) ≤ 1 / ((6 * c + 7 : ℕ) : ℚ) := by positivity
    linarith
  nlinarith

lemma one_le_v2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : 1 ≤ (1 + p).factorization 2 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2

lemma part2a (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun p _ => by positivity)
  intro p hp
  obtain ⟨hpp, h7, h6⟩ := hS p hp
  rcases (show p = 7 ∨ 13 ≤ p by omega) with rfl | h13
  · have : (1 + 7 : ℕ).factorization 2 = 3 := by
      rw [show (1 + 7 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    rw [this]
    norm_num
  · have hv := one_le_v2 p hpp h7
    have h1 : (1 : ℚ) + 1 / (p : ℚ) ≤ 14 / 13 := by
      have : (13 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h13
      have : 1 / (p : ℚ) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    exact h1.trans (le_self_pow₀ (by norm_num) (by omega))

lemma part2b (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1)
    (hb : ∑ p ∈ S, (1 + p).factorization 2 ≤ 15) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225 := by
  have hcard : S.card ≤ 15 := by
    have : S.card * 1 ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum S _ 1 fun p hp => one_le_v2 p (hS p hp).1 (hS p hp).2.1
    omega
  have h1 := prod_le_F S fun p hp => ⟨(hS p hp).2.1, (hS p hp).2.2⟩
  have h2 := F_mono hcard
  have h3 : F 15 < 7056 / 4225 := by norm_num [F, prod_range_succ]
  linarith

end A9Erdos1052EulerBounds

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R5.H1 :=
  ⟨A9Erdos1052EulerBounds.part1, fun S hS =>
    ⟨A9Erdos1052EulerBounds.part2a S hS, A9Erdos1052EulerBounds.part2b S hS⟩⟩
