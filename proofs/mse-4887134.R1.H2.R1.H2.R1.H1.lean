import OMAReductions.R_mse_4887134_R1_H2_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
Let p be a proper prime divisor of N = 3 * 2^k + 1 (k even, k > 0) with 2^j | p - 1, j >= 2.
Since 3 * (2^(k/2))^2 = -1 mod p, the element (3 * 2^(k/2) - 1)/2 is a primitive cube root of
unity mod p, so p = 1 mod 3. Writing N = p * q, also q = 1 mod 3, q > 1 and (when j <= k)
2^j | q - 1, so p = 1 + 2^j * 3a and q = 1 + 2^j * 3b with a, b >= 1. Expanding gives
2^j (a + b) + 3 * 4^j * a * b = 2^k, which forces 2j < k, 2^j | a + b, and then
2^(k - 2j) >= 3 * 2^j - 2, i.e. 3j + 2 <= k. The case j > k is excluded by size.
-/

namespace OMA.MSE4887134Step

/-- Size bound: two cofactors `1 + 2^j * 3a` and `1 + 2^j * 3b` of `3 * 2^k + 1`
with `j ≥ 2` force `3j + 2 ≤ k`. -/
theorem key (j k a b : ℕ) (hj : 2 ≤ j) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : (1 + 2 ^ j * (3 * a)) * (1 + 2 ^ j * (3 * b)) = 3 * 2 ^ k + 1) : 3 * j + 2 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hA : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  set A := 2 ^ j with hAdef
  have h' : A * (a + b) + 3 * A * A * (a * b) = 2 ^ k := by
    have : 3 * (A * (a + b) + 3 * A * A * (a * b)) = 3 * 2 ^ k := by
      have e : (1 + A * (3 * a)) * (1 + A * (3 * b)) = 1 + 3 * (A * (a + b) + 3 * A * A * (a * b)) := by ring
      omega
    omega
  have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rcases Nat.lt_or_ge (2 * j) k with hk | hk
  · obtain ⟨e, rfl⟩ : ∃ e, k = 2 * j + e := ⟨k - 2 * j, by omega⟩
    have hpow : 2 ^ (2 * j + e) = A * (A * 2 ^ e) := by
      rw [pow_add, two_mul, pow_add]; ring
    rw [hpow] at h'
    have h2 : (a + b) + 3 * A * (a * b) = A * 2 ^ e := by
      have hA0 : 0 < A := by omega
      apply Nat.eq_of_mul_eq_mul_left hA0
      rw [← h']; ring
    have hdvd : A ∣ a + b := by
      have : A ∣ (a + b) + 3 * A * (a * b) := h2 ▸ dvd_mul_right A _
      exact (Nat.dvd_add_left (Dvd.intro_left _ (by ring : 3 * (a * b) * A = 3 * A * (a * b)))).mp this
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    have h3 : m + 3 * (a * b) = 2 ^ e := by
      have hA0 : 0 < A := by omega
      apply Nat.eq_of_mul_eq_mul_left hA0
      rw [← h2, hm]; ring
    have he : e ≤ j + 1 := by omega
    have hE : 2 ^ e ≤ 2 * A := by
      calc 2 ^ e ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) he
        _ = 2 * A := by rw [pow_succ]; ring
    have hprod : a + b ≤ a * b + 1 := by nlinarith
    have hAm : A ≤ A * m := by nlinarith
    omega
  · have hpow : 2 ^ k ≤ A * A := by
      calc 2 ^ k ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) hk
        _ = A * A := by rw [two_mul, pow_add]
    have : A * A ≤ A * A * (a * b) := Nat.le_mul_of_pos_right _ hab1
    nlinarith

/-- Every prime divisor of `3 * 4^t + 1` (`t ≥ 1`) is `1` modulo `3`: the element
`(3 * 2^t - 1) / 2` is a primitive cube root of unity modulo `p`. -/
theorem prime_mod_three (t p : ℕ) (ht : 1 ≤ t) (hp : p.Prime) (hd : p ∣ 3 * 4 ^ t + 1) :
    p % 3 = 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 3 * 4 ^ t := by
      exact Dvd.dvd.mul_left (dvd_pow (by norm_num : 2 ∣ 4) (by omega)) 3
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
  have hN : (3 : ZMod p) * ((2 : ZMod p) ^ t) ^ 2 + 1 = 0 := by
    have : ((3 * 4 ^ t + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    rw [← pow_mul, mul_comm t 2, pow_mul]
    norm_num
    exact this
  set x : ZMod p := (2 : ZMod p) ^ t
  set i : ZMod p := (2 : ZMod p)⁻¹
  have hi : 2 * i = 1 := mul_inv_cancel₀ h2
  set w : ZMod p := (3 * x - 1) * i
  have hw : w ^ 2 + w + 1 = 0 := by
    linear_combination 3 * i ^ 2 * hN + (-(3 * x + 1) * i - 1) * hi
  have hw3 : w ^ 3 = 1 := by
    linear_combination (w - 1) * hw
  have hw1 : w ≠ 1 := by
    intro h
    rw [h] at hw
    apply h3
    linear_combination hw
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have hord : orderOf w = 3 := orderOf_eq_prime hw3 hw1
  have hdvd := ZMod.orderOf_dvd_card_sub_one hw0
  rw [hord] at hdvd
  have := hp.two_le
  omega

end OMA.MSE4887134Step

theorem OMA.solution : OMA.R_mse_4887134_R1_H2_R1_H2_R1.H1 := by
  intro k j p hk hev hp hd hlt hj
  by_cases hj1 : j ≤ 1
  · exact Or.inl hj1
  right
  have hj2 : 2 ≤ j := by omega
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have ht : 1 ≤ t := by omega
  have h4 : (2 : ℕ) ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
  have hp3 : p % 3 = 1 := OMA.MSE4887134Step.prime_mod_three t p ht hp (h4 ▸ hd)
  have hp1 := hp.two_le
  obtain ⟨a0, ha0⟩ := hj
  have h3a : 3 ∣ a0 := by
    have h3 : 3 ∣ 2 ^ j * a0 := by rw [← ha0]; omega
    have hc : Nat.Coprime 3 (2 ^ j) := Nat.Coprime.pow_right j (by norm_num)
    exact hc.dvd_of_dvd_mul_left h3
  obtain ⟨a, rfl⟩ := h3a
  have hapos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at ha0; omega
    · exact h0
  have hpeq : p = 1 + 2 ^ j * (3 * a) := by omega
  rcases Nat.lt_or_ge (2 * t) j with hjk | hjk
  · exfalso
    have hpow : 2 ^ (2 * t) * 2 ≤ 2 ^ j := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hjk
    have : 2 ^ j * 3 ≤ 2 ^ j * (3 * a) := Nat.mul_le_mul_left _ (by omega)
    generalize 2 ^ j * (3 * a) = P at *
    generalize 2 ^ j = B at *
    generalize 2 ^ (2 * t) = C at *
    omega
  obtain ⟨q, hq⟩ := hd
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · simp at hq
    · simp at hq; omega
    · omega
  have hq3 : q % 3 = 1 := by
    have e1 : (3 * 2 ^ (2 * t) + 1) % 3 = 1 := by omega
    rw [hq, Nat.mul_mod, hp3] at e1
    omega
  have hqd : 2 ^ j ∣ q - 1 := by
    have e : q - 1 = 3 * 2 ^ (2 * t) - 2 ^ j * (3 * a) * q := by
      rw [hpeq] at hq
      have : (1 + 2 ^ j * (3 * a)) * q = q + 2 ^ j * (3 * a) * q := by ring
      omega
    rw [e]
    apply Nat.dvd_sub
    · exact Dvd.dvd.mul_left (pow_dvd_pow 2 hjk) 3
    · exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
  obtain ⟨b0, hb0⟩ := hqd
  have h3b : 3 ∣ b0 := by
    have h3 : 3 ∣ 2 ^ j * b0 := by rw [← hb0]; omega
    have hc : Nat.Coprime 3 (2 ^ j) := Nat.Coprime.pow_right j (by norm_num)
    exact hc.dvd_of_dvd_mul_left h3
  obtain ⟨b, rfl⟩ := h3b
  have hbpos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at hb0; omega
    · exact h0
  have hqeq : q = 1 + 2 ^ j * (3 * b) := by omega
  apply OMA.MSE4887134Step.key j (2 * t) a b hj2 hapos hbpos
  rw [← hpeq, ← hqeq, hq]
