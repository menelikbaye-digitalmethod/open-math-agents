import OMAStatements.S_oeis_a074987
import Mathlib

-- Reduction oeis-a074987.R1 of A074987: every n > 0 has m != n, m <= 2n, with phi(m) = phi(n).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A074987 to 1806^2 dividing n
Credit: @loopstudioapp

Carmichael's switches, each giving m with phi(m) = phi(n) and m <= 2n:
* n odd: m = 2n. n = 2c with c odd: m = c.
* 4 | n, 3 not dividing n: m = 3n/2. 3 | n, 9 not dividing n (n even): m = 2n/3.
* 36 | n, 7 not dividing n: m = 7n/6. 7 | n, 49 not dividing n: m = 6n/7.
* 4 * 9 * 49 | n, 43 not dividing n: m = 43n/42. 43 | n, 43^2 not dividing n: m = 42n/43.
These use phi(p c) = p phi(c) for p | c and phi(p c) = (p - 1) phi(c) otherwise.
What is left is 1806^2 | n, split by 8 | n into H1 and H2.
-/

namespace OMA.R_oeis_a074987_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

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

lemma c1 {x : ℕ} (hx : 0 < x) (h : ¬ 2 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x :=
  ⟨2 * x, by omega, le_rfl, by rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]; simp⟩

lemma c2 {x : ℕ} (hx : 0 < x) (h2 : 2 ∣ x) (h : ¬ 4 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ := h2
  have hc : ¬ 2 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 2 hc)
  exact ⟨c, by omega, by omega,
    by rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hc]; simp⟩

lemma c3 {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h : ¬ 3 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 2 * c := ⟨x / 2, by omega⟩
  have hc2 : 2 ∣ c := by omega
  have hc3 : ¬ 3 ∣ c := fun hc => h (dvd_mul_of_dvd_right hc 2)
  exact ⟨3 * c, by omega, by omega, by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc2]⟩

lemma c4 {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x) (h : ¬ 9 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ := h3
  have hc2 : 2 ∣ c := by omega
  have hc3 : ¬ 3 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 3 hc)
  exact ⟨2 * c, by omega, by omega, by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc2]⟩

lemma c5 {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h : ¬ 7 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 6 * c := ⟨x / 6, by omega⟩
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  have hc7 : ¬ 7 ∣ c := fun hc => h (dvd_mul_of_dvd_right hc 6)
  exact ⟨7 * c, by omega, by omega, by
    rw [Nat.totient_mul_of_prime_of_not_dvd p7 hc7, tot6 hc2 hc3]⟩

lemma c6 {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h7 : 7 ∣ x) (h : ¬ 49 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ := h7
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  have hc7 : ¬ 7 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 7 hc)
  exact ⟨6 * c, by omega, by omega, by
    rw [Nat.totient_mul_of_prime_of_not_dvd p7 hc7, tot6 hc2 hc3]⟩

lemma c7 {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h49 : 49 ∣ x) (h : ¬ 43 ∣ x) :
    ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 42 * c := ⟨x / 42, by omega⟩
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  have hc7 : 7 ∣ c := by omega
  have hc43 : ¬ 43 ∣ c := fun hc => h (dvd_mul_of_dvd_right hc 42)
  exact ⟨43 * c, by omega, by omega, by
    rw [Nat.totient_mul_of_prime_of_not_dvd p43 hc43, tot42 hc2 hc3 hc7]⟩

lemma c8 {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h9 : 9 ∣ x) (h49 : 49 ∣ x) (h43 : 43 ∣ x)
    (h : ¬ 1849 ∣ x) : ∃ m, m ≠ x ∧ m ≤ 2 * x ∧ Nat.totient m = Nat.totient x := by
  obtain ⟨c, rfl⟩ := h43
  have hc2 : 2 ∣ c := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 2 43))
    (dvd_trans (by norm_num : 2 ∣ 4) h4)
  have hc3 : 3 ∣ c := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 43))
    (dvd_trans (by norm_num : 3 ∣ 9) h9)
  have hc7 : 7 ∣ c := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 7 43))
    (dvd_trans (by norm_num : 7 ∣ 49) h49)
  have hc43 : ¬ 43 ∣ c := fun hc => h (by simpa using Nat.mul_dvd_mul_left 43 hc)
  exact ⟨42 * c, by omega, by omega, by
    rw [Nat.totient_mul_of_prime_of_not_dvd p43 hc43, tot42 hc2 hc3 hc7]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074987.main := by
  intro h1 h2 n hn
  by_cases d2 : 2 ∣ n
  swap
  · exact c1 hn d2
  by_cases d4 : 4 ∣ n
  swap
  · exact c2 hn d2 d4
  by_cases d3 : 3 ∣ n
  swap
  · exact c3 hn d4 d3
  by_cases d9 : 9 ∣ n
  swap
  · exact c4 hn d4 d3 d9
  by_cases d7 : 7 ∣ n
  swap
  · exact c5 hn d4 d9 d7
  by_cases d49 : 49 ∣ n
  swap
  · exact c6 hn d4 d9 d7 d49
  by_cases d43 : 43 ∣ n
  swap
  · exact c7 hn d4 d9 d49 d43
  by_cases d1849 : 1849 ∣ n
  swap
  · exact c8 hn d4 d9 d49 d43 d1849
  have a1 : 4 * 9 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 d9
  have a2 : 4 * 9 * 49 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a1 d49
  have a3 : 4 * 9 * 49 * 1849 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a2 d1849
  have e : (1806 : ℕ) ^ 2 = 4 * 9 * 49 * 1849 := by norm_num
  have hd : 1806 ^ 2 ∣ n := by rw [e]; exact a3
  by_cases h8 : 8 ∣ n
  · exact h1 n hn hd h8
  · exact h2 n hn hd h8

end OMA.R_oeis_a074987_R1
