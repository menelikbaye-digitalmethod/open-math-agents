import OMAReductions.R_mo_144208_R1_H4_R1
import Mathlib

/-!
Reduction of step mo-144208.R1.H4.R1.H2: for n ≡ 5 (mod 8), 0 < a, 4 ≤ b, ab < c ≤ ab + b - 2,
(1^a + ... + n^a)^b ≠ 1^c + ... + n^c.

H1 and H2 are the remaining hard cases; main proves the case 2 ≤ a and 2^(a + v_2(b) + 2) ∣ n + 3
(five_small_gen: modulo 2^(v_2(n+3) - 1) the power sum S_t(n) is ±(1 + 2^t·odd), and
v_2((1 + 2^a u)^b - 1) = a + v_2(b) for a ≥ 2 and u odd, so v_2(S_a^b - S_c) = a + v_2(b) exactly).

* H1: a = 1 (S_1(n) = n(n+1)/2).
* H2: 2 ≤ a and 2^(a + s + 2) does not divide n + 3, where b = 2^s q with q odd.

Tested ranges (same as the parent, exact search modulo 2^61 - 1, no solutions):
n ≤ 600, a ≤ 80, 3 ≤ b ≤ 50 and n ≤ 250, a ≤ 200, 3 ≤ b ≤ 100, all c in (ab, (a+1)b].
The lemma proved here was also checked numerically on 172,765 cases with no equality.
Lemmas from research legs by the same owner (branch oma/mo-144208.R1.H4-research, FiveSmallGen.lean).
-/

-- Reduction mo-144208.R1.H4.R1.H2.R1 of step mo-144208.R1.H4.R1.H2
-- Closes the small-a 2-adic range of n ≡ 5 (mod 8); a = 1 and the rest are H1, H2.

namespace OMA.R_mo_144208_R1_H4_R1_H2_R1

open Finset
open OMA.R_mo_144208_R1_H4_R1 (F1 P_succ icc_eq_P)


/-! ## n ≡ 5 (mod 8), a + v_2(b) ≤ v_2(n + 3) - 2 -/

lemma fsg_cls (i t m n : ℕ) (hn : n + 3 = 2 ^ (i + 3) * m) (ht : 0 < t) :
    ∃ r : ℤ, (∑ kk ∈ Finset.range (n + 1), (kk : ℤ) ^ t)
      = -((-1) ^ t * (1 + 2 ^ t * (1 - 2 ^ (i + 2) * (m : ℤ)) ^ t)) + 2 ^ (i + 2) * r := by
  obtain ⟨r1, h1⟩ := F1 i t m ht
  rw [← hn] at h1
  have e1 : (∑ kk ∈ Finset.range (n + 3 + 1), (kk : ℤ) ^ t) = (∑ kk ∈ Finset.range (n + 1), (kk : ℤ) ^ t) + ((n : ℤ) + 1) ^ t + ((n : ℤ) + 2) ^ t
      + ((n : ℤ) + 3) ^ t := by
    show (∑ kk ∈ Finset.range (n + 1 + 1 + 1 + 1), (kk : ℤ) ^ t) = _
    rw [P_succ, P_succ, P_succ]
    push_cast
    ring
  have hz : (n : ℤ) + 3 = 2 ^ (i + 3) * m := by exact_mod_cast hn
  have ea : (n : ℤ) + 1 = (-1) * 2 * (1 - 2 ^ (i + 2) * (m : ℤ)) := by
    linear_combination hz
  have eb : (n : ℤ) + 2 = 2 ^ (i + 3) * m - 1 := by linear_combination hz
  obtain ⟨r2, h2⟩ := sub_dvd_pow_sub_pow ((2 : ℤ) ^ (i + 3) * m - 1) (-1) t
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [ea, eb, hz, mul_pow, mul_pow] at e1
  refine ⟨r1 - 2 * m * r2 - 2 * m * ((2 : ℤ) ^ (i + 3) * m) ^ t', ?_⟩
  rw [pow_succ ((2 : ℤ) ^ (i + 3) * m)] at e1
  linear_combination (-1 : ℤ) * e1 + h1 - h2

lemma fsg_A (i t m n : ℕ) (hn : n + 3 = 2 ^ (i + 3) * m) (ht : 0 < t) (hti : t ≤ i + 1) :
    ∃ ε u : ℤ, (ε = 1 ∨ ε = -1) ∧ Odd u ∧ (∑ kk ∈ Finset.range (n + 1), (kk : ℤ) ^ t) = ε * (1 + 2 ^ t * u) := by
  obtain ⟨r, hr⟩ := fsg_cls i t m n hn ht
  obtain ⟨e, he⟩ : ∃ e, i + 2 = t + 1 + e := ⟨i + 1 - t, by omega⟩
  have hw : Odd ((1 - 2 ^ (i + 2) * (m : ℤ)) ^ t) :=
    Odd.pow ⟨-(2 ^ (i + 1) * (m : ℤ)), by ring⟩
  generalize (1 - 2 ^ (i + 2) * (m : ℤ)) ^ t = W at hr hw
  rw [he, pow_add, pow_succ] at hr
  rcases neg_one_pow_eq_or ℤ t with h | h <;> rw [h] at hr
  · refine ⟨-1, W - 2 * (2 ^ e * r), Or.inr rfl, hw.sub_even (even_two_mul _), ?_⟩
    linear_combination hr
  · refine ⟨1, W + 2 * (2 ^ e * r), Or.inl rfl, hw.add_even (even_two_mul _), ?_⟩
    linear_combination hr

lemma fsg_C (i t m n k : ℕ) (hn : n + 3 = 2 ^ (i + 3) * m) (hkt : k + 1 ≤ t)
    (hki : k + 1 ≤ i + 2) :
    ∃ ε z : ℤ, (ε = 1 ∨ ε = -1) ∧ (∑ kk ∈ Finset.range (n + 1), (kk : ℤ) ^ t) = ε * (1 + 2 ^ (k + 1) * z) := by
  obtain ⟨r, hr⟩ := fsg_cls i t m n hn (by omega)
  obtain ⟨e, he⟩ : ∃ e, i + 2 = k + 1 + e := ⟨i + 1 - k, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, t = k + 1 + f := ⟨t - (k + 1), by omega⟩
  generalize (1 - 2 ^ (i + 2) * (m : ℤ)) ^ t = W at hr
  rw [he] at hr
  rw [hf] at hr ⊢
  rcases neg_one_pow_eq_or ℤ (k + 1 + f) with h | h <;> rw [h] at hr <;>
    rw [pow_add (2 : ℤ) (k + 1) f, pow_add (2 : ℤ) (k + 1) e] at hr
  · refine ⟨-1, 2 ^ f * W - 2 ^ e * r, Or.inr rfl, ?_⟩
    linear_combination hr
  · refine ⟨1, 2 ^ f * W + 2 ^ e * r, Or.inl rfl, ?_⟩
    linear_combination hr

lemma fsg_odd_pow (x : ℤ) (hx : Even x) (k : ℕ) :
    ∃ G : ℤ, Odd G ∧ (1 + x) ^ (2 * k + 1) = 1 + x * G := by
  obtain ⟨y, rfl⟩ := hx
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨G, ⟨g, rfl⟩, hG⟩ := ih
    refine ⟨2 * g + 1 + 2 * (1 + y + (y + y) * (2 * g + 1) + 2 * y * y * (2 * g + 1)),
      ⟨g + 1 + y + (y + y) * (2 * g + 1) + 2 * y * y * (2 * g + 1), by ring⟩, ?_⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, hG]
    ring

lemma fsg_pow (a s : ℕ) (u q : ℤ) (ha : 2 ≤ a) (hu : Odd u) (hq : Odd q) (q' : ℕ)
    (hq' : (q' : ℤ) = q) :
    ∃ v : ℤ, Odd v ∧ (1 + 2 ^ a * u) ^ (2 ^ s * q') = 1 + 2 ^ (a + s) * v := by
  obtain ⟨k, hk⟩ : ∃ k, q' = 2 * k + 1 := by
    obtain ⟨j, hj⟩ := hq
    exact ⟨j.toNat, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  induction s with
  | zero =>
    obtain ⟨G, hG, h⟩ := fsg_odd_pow (2 ^ (a' + 2) * u) ⟨2 ^ (a' + 1) * u, by ring⟩ k
    refine ⟨u * G, hu.mul hG, ?_⟩
    rw [pow_zero, one_mul, hk, h]
    ring
  | succ s ih =>
    obtain ⟨v, ⟨g, rfl⟩, hv⟩ := ih
    refine ⟨2 * g + 1 + 2 * (2 ^ (a' + s) * (2 * g + 1) ^ 2),
      ⟨g + 2 ^ (a' + s) * (2 * g + 1) ^ 2, by ring⟩, ?_⟩
    rw [pow_succ (2 : ℕ) s, mul_comm (2 ^ s) 2, mul_assoc, pow_mul', hv]
    ring

lemma fsg_final (D u z e1 e2 : ℤ) (d : ℕ) (hD : D = 2 ^ (d + 2)) (hu : Odd u)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1)
    (h : e1 * (1 + D * u) = e2 * (1 + 2 * D * z)) : False := by
  have hD0 : D ≠ 0 := by rw [hD]; positivity
  obtain ⟨g, rfl⟩ := hu
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · have : D * (2 * g + 1 - 2 * z) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hD0 h0
    · omega
  · have key : (2 : ℤ) = 4 * (-(2 ^ d * (2 * g + 1)) - 2 * (2 ^ d * z)) := by
      rw [hD, pow_add] at h; linear_combination h
    generalize (-(2 ^ d * (2 * g + 1)) - 2 * (2 ^ d * z) : ℤ) = X at key
    omega
  · have key : (2 : ℤ) = 4 * (-(2 ^ d * (2 * g + 1)) - 2 * (2 ^ d * z)) := by
      rw [hD, pow_add] at h; linear_combination -h
    generalize (-(2 ^ d * (2 * g + 1)) - 2 * (2 ^ d * z) : ℤ) = X at key
    omega
  · have : D * (2 * g + 1 - 2 * z) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hD0 h0
    · omega

theorem five_small_gen (a b c i m n s q : ℕ) (hn : n + 3 = 2 ^ (i + 3) * m) (ha : 2 ≤ a)
    (hq : Odd q) (hb : b = 2 ^ s * q) (hai : a + s ≤ i + 1) (hac : a + s < c) :
    (∑ k ∈ Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro h
  have hz : ((∑ kk ∈ Finset.range (n + 1), (kk : ℤ) ^ a)) ^ b = (∑ kk ∈ Finset.range (n + 1), (kk : ℤ) ^ c) := by
    rw [← icc_eq_P _ _ (by omega), ← icc_eq_P _ _ (by omega)]
    exact_mod_cast h
  obtain ⟨e1, u, he1, hu, hA⟩ := fsg_A i a m n hn (by omega) (by omega)
  obtain ⟨e2, z, he2, hC⟩ := fsg_C i c m n (a + s) hn (by omega) (by omega)
  obtain ⟨v, hv, hpow⟩ := fsg_pow a s u q ha hu (by exact_mod_cast hq) q rfl
  rw [hA, hC, mul_pow, hb, hpow, pow_succ, mul_comm _ (2 : ℤ)] at hz
  have hs : e1 ^ (2 ^ s * q) = 1 ∨ e1 ^ (2 ^ s * q) = -1 := by
    rcases he1 with rfl | rfl
    · left; exact one_pow _
    · exact neg_one_pow_eq_or ℤ _
  exact fsg_final (2 ^ (a + s)) v z _ e2 (a + s - 2) (by congr 1; omega) hv hs he2
    (by linear_combination hz)

def H1 : Prop := ∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 5 → (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H2 : Prop := ∀ a b c n s q : ℕ, 2 ≤ a → Odd q → b = 2 ^ s * q → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 5 → ¬ 2 ^ (a + s + 2) ∣ n + 3 → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → OMA.R_mo_144208_R1_H4_R1.H2 := by
  intro h1 h2 a b c n ha hb hc hd hn
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · obtain rfl : a = 1 := by omega
    simpa using h1 b c n hb (by omega) (by omega) hn
  obtain ⟨s, q, hq, hbq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
  by_cases hdv : 2 ^ (a + s + 2) ∣ n + 3
  · obtain ⟨m, hm⟩ := hdv
    have hs : s < b := by
      have h0 : s < 2 ^ s := Nat.lt_two_pow_self
      have : 2 ^ s ≤ b := hbq ▸ Nat.le_mul_of_pos_right _ hq.pos
      omega
    have hab : a + b ≤ a * b := by nlinarith
    exact five_small_gen a b c (a + s - 1) m n s q (by rw [hm]; congr 2; omega) ha2 hq hbq
      (by omega) (by omega)
  · exact h2 a b c n s q ha2 hq hbq hb hc hd hn hdv

end OMA.R_mo_144208_R1_H4_R1_H2_R1
