import OMAStatements.S_oeis_a014197
import Mathlib

-- Reduction oeis-a014197.R1 of A014197: no n >= 1 has exactly one m with phi(m) = n.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A014197 (Carmichael's totient conjecture) to 1806^2 dividing the preimage
Credit: @loopstudioapp

If the preimage set of n >= 1 under phi is a single x (then x > 0), then no y > 0 other than x has
phi(y) = phi(x). Carmichael's switches then force divisibility, using
phi(p c) = p phi(c) when p divides c and phi(p c) = (p - 1) phi(c) otherwise:
* x odd: phi(2x) = phi(x). So 2 | x. If x = 2c with c odd, phi(c) = phi(x). So 4 | x.
* x = 2c, 2 | c, 3 not dividing x: phi(3c) = phi(x). So 3 | x. If x = 3c, 3 not dividing c
  (and 2 | c): phi(2c) = phi(x). So 9 | x.
* x = 6c, 6 | c, 7 not dividing x: phi(7c) = phi(x). So 7 | x; then x = 7c, 7 not dividing c,
  6 | c gives phi(6c) = phi(x). So 49 | x.
* the same with 42 and 43 gives 43 | x and 43^2 | x.
Hence 1806^2 = (2 * 3 * 7 * 43)^2 divides x. H1 and H2 (the cases 8 | x and not)
state that such an x has a second preimage, the same split as oeis-a007374.R1.
-/

namespace OMA.R_oeis_a014197_R1

open OMA.S_oeis_a014197

def H1 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

lemma p7 : Nat.Prime 7 := by norm_num

lemma p43 : Nat.Prime 43 := by norm_num

lemma tot6 {c : ℕ} (h2 : 2 ∣ c) (h3 : 3 ∣ c) : Nat.totient (6 * c) = 6 * Nat.totient c := by
  rw [show 6 * c = 2 * (3 * c) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right h2 3),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
  ring

lemma tot42 {c : ℕ} (h2 : 2 ∣ c) (h3 : 3 ∣ c) (h7 : 7 ∣ c) :
    Nat.totient (42 * c) = 42 * Nat.totient c := by
  rw [show 42 * c = 6 * (7 * c) by ring,
    tot6 (dvd_mul_of_dvd_right h2 7) (dvd_mul_of_dvd_right h3 7),
    Nat.totient_mul_of_prime_of_dvd p7 h7]
  ring

lemma s1 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) : 2 ∣ x := by
  by_contra h
  have := U (2 * x) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]; simp)
  omega

lemma s2 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h1 : 2 ∣ x) : 4 ∣ x := by
  obtain ⟨c, rfl⟩ := h1
  by_contra h
  have hc : ¬ 2 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 2 hc)
  have := U c (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hc]; simp)
  omega

lemma s3 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h4 : 4 ∣ x) : 3 ∣ x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 2 * c := ⟨x / 2, by omega⟩
  have hc2 : 2 ∣ c := by omega
  by_contra h
  have hc3 : ¬ 3 ∣ c := fun hc => h (dvd_mul_of_dvd_right hc 2)
  have := U (3 * c) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc2])
  omega

lemma s4 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h4 : 4 ∣ x) (h3 : 3 ∣ x) : 9 ∣ x := by
  obtain ⟨c, rfl⟩ := h3
  have hc2 : 2 ∣ c := by omega
  by_contra h
  have hc3 : ¬ 3 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 3 hc)
  have := U (2 * c) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc2])
  omega

lemma s5 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) : 7 ∣ x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 6 * c := ⟨x / 6, by omega⟩
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  by_contra h
  have hc7 : ¬ 7 ∣ c := fun hc => h (dvd_mul_of_dvd_right hc 6)
  have := U (7 * c) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd p7 hc7, tot6 hc2 hc3])
  omega

lemma s6 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h7 : 7 ∣ x) :
    49 ∣ x := by
  obtain ⟨c, rfl⟩ := h7
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  by_contra h
  have hc7 : ¬ 7 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 7 hc)
  have := U (6 * c) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd p7 hc7, tot6 hc2 hc3])
  omega

lemma s7 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h49 : 49 ∣ x) :
    43 ∣ x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 42 * c := ⟨x / 42, by omega⟩
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  have hc7 : 7 ∣ c := by omega
  by_contra h
  have hc43 : ¬ 43 ∣ c := fun hc => h (dvd_mul_of_dvd_right hc 42)
  have := U (43 * c) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd p43 hc43, tot42 hc2 hc3 hc7])
  omega

lemma s8 {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h49 : 49 ∣ x)
    (h43 : 43 ∣ x) : 1849 ∣ x := by
  obtain ⟨c, rfl⟩ := h43
  have hc2 : 2 ∣ c := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 2 43))
    (dvd_trans (by norm_num : 2 ∣ 4) h4)
  have hc3 : 3 ∣ c := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 43))
    (dvd_trans (by norm_num : 3 ∣ 9) h9)
  have hc7 : 7 ∣ c := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 7 43))
    (dvd_trans (by norm_num : 7 ∣ 49) h49)
  by_contra h
  have hc43 : ¬ 43 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 43 hc)
  have := U (42 * c) (by omega) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd p43 hc43, tot42 hc2 hc3 hc7])
  omega

lemma chain {x : ℕ} (hx : 0 < x) (U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x) : 1806 ^ 2 ∣ x := by
  have d2 := s1 hx U
  have d4 := s2 hx U d2
  have d3 := s3 hx U d4
  have d9 := s4 hx U d4 d3
  have d7 := s5 hx U d4 d9
  have d49 := s6 hx U d4 d9 d7
  have d43 := s7 hx U d4 d9 d49
  have d1849 := s8 hx U d4 d9 d49 d43
  have a1 : 4 * 9 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 d9
  have a2 : 4 * 9 * 49 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a1 d49
  have a3 : 4 * 9 * 49 * 1849 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a2 d1849
  have e : (1806 : ℕ) ^ 2 = 4 * 9 * 49 * 1849 := by norm_num
  rw [e]
  exact a3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014197.main := by
  intro h1 h2 n hn hcard
  unfold a at hcard
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 hcard
  have hxφ : Nat.totient x = n := by
    have hxmem : x ∈ {m : ℕ | Nat.totient m = n} := by
      rw [hx]
      exact Set.mem_singleton x
    exact hxmem
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, Nat.totient_zero] at hxφ
      omega
    · exact h
  have U : ∀ y, 0 < y → Nat.totient y = Nat.totient x → y = x := by
    intro y _ h
    have hy' : y ∈ {m : ℕ | Nat.totient m = n} := h.trans hxφ
    rw [hx] at hy'
    exact hy'
  have hd := chain hx0 U
  by_cases h8 : 8 ∣ x
  · obtain ⟨y, hy, hne, hφ⟩ := h1 x hx0 hd h8
    exact hne (U y hy hφ)
  · obtain ⟨y, hy, hne, hφ⟩ := h2 x hx0 hd h8
    exact hne (U y hy hφ)

end OMA.R_oeis_a014197_R1
