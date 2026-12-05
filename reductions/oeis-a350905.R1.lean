import OMAStatements.S_oeis_a350905
import Mathlib

-- Reduction oeis-a350905.R1 of A350905/A350176: members of the intersection are prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A350905 to odd k with at most one factor 3
Credit: @loopstudioapp

Write t = 3^k. Even k fail the first divisibility by parity: then 4 divides
k(k-1)(k-2)/6 = C(k,3), while t is 1 mod 8, so C(t-3,2) = (t-3)(t-4)/2 is odd.
Odd multiples of 9 fail the second one by the 3-adic valuation: 3 divides C(k,3),
while (t-2)(t-3)(t-4) has exactly one factor 3, so C(t-2,3) is prime to 3.
The case k = 3 is prime. What is left: H1, odd k prime to 3, and H2, k = 3j
with j odd, prime to 3 and at least 2.
-/

namespace OMA.R_oeis_a350905_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ¬ 3 ∣ k →
    k.choose 3 ∣ Nat.choose (3 ^ k - 3) 2 →
    k.choose 3 ∣ Nat.choose (3 ^ k - 2) 3 → Nat.Prime k

def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → Odd j → ¬ 3 ∣ j →
    ¬ ((3 * j).choose 3 ∣ Nat.choose (3 ^ (3 * j) - 3) 2 ∧
      (3 * j).choose 3 ∣ Nat.choose (3 ^ (3 * j) - 2) 3)

lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero] at h
  rw [show (6 : ℕ) = (2 + 1) * ((1 + 1) * ((0 + 1) * 1)) by norm_num, ← h]
  ring

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- For even `k ≥ 4` the number `C(k,3)` is even. -/
lemma two_dvd_choose_of_even {k : ℕ} (hk : 4 ≤ k) (he : Even k) : 2 ∣ k.choose 3 := by
  obtain ⟨j, rfl⟩ := he
  have h6 := six_mul_choose_three (j + j)
  have e1 : j + j - 2 = 2 * (j - 1) := by omega
  have e2 : (j + j) * (j + j - 1) * (2 * (j - 1)) = 4 * ((j * (j - 1)) * (j + j - 1)) := by ring
  rw [e1, e2] at h6
  obtain ⟨y, hy⟩ := (Nat.even_mul_pred_self j).mul_right (j + j - 1)
  rw [hy] at h6
  omega

/-- For even `k ≥ 2` the number `C(3^k - 3, 2)` is odd. -/
lemma odd_choose_two_of_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    Odd (Nat.choose (3 ^ k - 3) 2) := by
  obtain ⟨j, rfl⟩ := he
  have ht : 3 ^ (j + j) = 9 ^ j := by rw [← two_mul, pow_mul]; norm_num
  have hmod : 9 ^ j % 8 = 1 := by rw [Nat.pow_mod]; norm_num
  have hge : 9 ≤ 9 ^ j := by
    calc 9 = 9 ^ 1 := by norm_num
      _ ≤ 9 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ht]
  obtain ⟨r, hr⟩ : ∃ r, 9 ^ j = 8 * r + 9 := ⟨(9 ^ j - 9) / 8, by omega⟩
  have h2 := two_mul_choose_two (9 ^ j - 3)
  rw [hr, show 8 * r + 9 - 3 = 8 * r + 6 by omega, show 8 * r + 6 - 1 = 8 * r + 5 by omega,
    show (8 * r + 6) * (8 * r + 5) = 2 * ((4 * r + 3) * (8 * r + 5)) by ring] at h2
  rw [hr, show 8 * r + 9 - 3 = 8 * r + 6 by omega]
  have hc : (8 * r + 6).choose 2 = (4 * r + 3) * (8 * r + 5) := by omega
  rw [hc]
  exact Nat.odd_mul.mpr ⟨⟨2 * r + 1, by ring⟩, ⟨4 * r + 2, by ring⟩⟩

/-- For odd `k` divisible by `9` the number `C(k,3)` is divisible by `3`. -/
lemma three_dvd_choose_of_nine_dvd {k : ℕ} (hk : 9 ≤ k) (ho : Odd k) (h9 : 9 ∣ k) :
    3 ∣ k.choose 3 := by
  obtain ⟨i, hi⟩ := h9
  obtain ⟨m, hm⟩ := ho
  have h6 := six_mul_choose_three k
  have e1 : k - 1 = 2 * m := by omega
  rw [e1] at h6
  have e2 : k * (2 * m) * (k - 2) = 18 * (i * m * (k - 2)) := by rw [hi]; ring
  rw [e2] at h6
  omega

/-- For `k ≥ 2` the number `C(3^k - 2, 3)` is prime to `3`. -/
lemma not_three_dvd_choose_three {k : ℕ} (hk : 2 ≤ k) :
    ¬ 3 ∣ Nat.choose (3 ^ k - 2) 3 := by
  have h9 : 9 ∣ 3 ^ k := by
    have := pow_dvd_pow 3 hk
    simpa using this
  obtain ⟨u, hu⟩ := h9
  have hu0 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu; exact absurd hu (by positivity)
    · exact h
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have h6 := six_mul_choose_three (3 ^ k - 2)
  rw [hu, show 9 * (v + 1) - 2 = 9 * v + 7 by omega, show 9 * v + 7 - 1 = 9 * v + 6 by omega,
    show 9 * v + 7 - 2 = 9 * v + 5 by omega,
    show (9 * v + 7) * (9 * v + 6) * (9 * v + 5) = 3 * ((9 * v + 7) * (3 * v + 2) * (9 * v + 5)) by ring]
    at h6
  rw [hu, show 9 * (v + 1) - 2 = 9 * v + 7 by omega]
  have hW : ((9 * v + 7) * (3 * v + 2) * (9 * v + 5)) % 3 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod (9 * v + 7)]
    have a1 : (9 * v + 7) % 3 = 1 := by omega
    have a2 : (3 * v + 2) % 3 = 2 := by omega
    have a3 : (9 * v + 5) % 3 = 2 := by omega
    rw [a1, a2, a3]
  intro h3
  obtain ⟨c, hc⟩ := h3
  rw [hc] at h6
  generalize (9 * v + 7) * (3 * v + 2) * (9 * v + 5) = W at h6 hW
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350905.main := by
  intro h1 h2 k hk hA hB
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    have hk4 : 4 ≤ k := by obtain ⟨j, rfl⟩ := he; omega
    have hodd := odd_choose_two_of_even (by omega) he
    have h2a := two_dvd_choose_of_even hk4 he
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2a.trans hA))
  · by_cases h3 : 3 ∣ k
    · obtain ⟨j, rfl⟩ := h3
      by_cases hj1 : j = 1
      · subst hj1; norm_num
      by_cases h3j : 3 ∣ j
      · exfalso
        obtain ⟨i, rfl⟩ := h3j
        have h9 : 9 ∣ 3 * (3 * i) := ⟨i, by ring⟩
        have hk9 : 9 ≤ 3 * (3 * i) := by omega
        exact not_three_dvd_choose_three (by omega)
          ((three_dvd_choose_of_nine_dvd hk9 ho h9).trans hB)
      · exfalso
        have hjo : Odd j := (Nat.odd_mul.mp ho).2
        exact h2 j (by omega) hjo h3j ⟨hA, hB⟩
    · exact h1 k hk ho h3 hA hB

end OMA.R_oeis_a350905_R1
