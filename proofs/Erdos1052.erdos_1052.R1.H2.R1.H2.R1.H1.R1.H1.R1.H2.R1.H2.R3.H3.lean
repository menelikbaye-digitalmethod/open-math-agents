import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3: 7933 is prime and divides 2n = prod (1+p^e) (prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1), so it divides some 1+q^e; a fourth power is never -1 mod 7933 because 7932 = 4*1983 with 1983 odd (Fermat), so 4 does not divide e, and q is not 2 since 4 divides v2(n).

namespace OMA.P_Erdos1052_p7933

theorem prime7933 : Nat.Prime 7933 := by norm_num

theorem zero_ne_neg_one : (0 : ZMod 7933) ≠ -1 := by decide

theorem neg_one_ne_one : (-1 : ZMod 7933) ≠ 1 := by decide

theorem no_fourth_root (x : ZMod 7933) (h : x ^ 4 = -1) : False := by
  haveI : Fact (Nat.Prime 7933) := ⟨prime7933⟩
  have hx : x ≠ 0 := by
    intro h0
    rw [h0] at h
    have h1 : (0 : ZMod 7933) = -1 := by simpa using h
    exact zero_ne_neg_one h1
  have hf : x ^ (7933 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have h2 : x ^ (7933 - 1) = (x ^ 4) ^ 1983 := by
    rw [← pow_mul]
  rw [h2, h] at hf
  have h3 : ((-1 : ZMod 7933)) ^ 1983 = -1 := Odd.neg_one_pow (by decide)
  rw [h3] at hf
  exact neg_one_ne_one hf

theorem not_four_dvd (q e : ℕ) (h : 7933 ∣ 1 + q ^ e) : ¬ 4 ∣ e := by
  rintro ⟨k, rfl⟩
  have h' := (ZMod.natCast_eq_zero_iff (1 + q ^ (4 * k)) 7933).mpr h
  push_cast at h'
  apply no_fourth_root ((q : ZMod 7933) ^ k)
  rw [← pow_mul, mul_comm k 4]
  linear_combination h'

theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7933 ∣ n →
    4 ∣ padicValNat 2 n →
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 7933 ∣ 1 + q^n.factorization q ∧ ¬ 4 ∣ n.factorization q := by
  intro n hn h7 h4
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hd : 7933 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Dvd.dvd.mul_left h7 2
  obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.mp prime7933) _).mp hd
  refine ⟨q, hq, ?_, hqd, not_four_dvd q _ hqd⟩
  rintro rfl
  rw [Nat.factorization_def n Nat.prime_two] at hqd
  exact not_four_dvd 2 _ hqd h4

end OMA.P_Erdos1052_p7933

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H3 :=
  OMA.P_Erdos1052_p7933.step
