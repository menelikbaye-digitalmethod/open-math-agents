import OMAReductions.R_oeis_a307792_R1_H1_R1
import Mathlib
/-! A digit `0` of `T = n(n+1)/2` makes the digit product `0`; a digit `4` or `8` makes it divisible
by `4`, while `4 ∤ n`. The digit at position `p` is fixed by `n mod 2·10^(p+1)`. -/
lemma OMA.A307792.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.A307792.core (n X p d : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hpos : 0 < X / 10 ^ p)
    (hd : X / 10 ^ p % 10 = d) (hdv : d = 0 ∨ d = 5)
    (h : (Nat.digits 10 X).prod = n) : False := by
  have hmem := OMA.A307792.digit p X hpos
  rw [hd] at hmem
  have hdvd : d ∣ (Nat.digits 10 X).prod := List.dvd_prod hmem
  rw [h] at hdvd
  rcases hdv with rfl | rfl
  · rw [zero_dvd_iff] at hdvd; omega
  · exact h4 hdvd

lemma OMA.A307792.facts (u v w : ℕ) :
    0 < 2^u * 3^v * 7^w ∧ ¬ 5 ∣ 2^u * 3^v * 7^w := by
  refine ⟨by positivity, fun h => ?_⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h | h
    · have := Nat.prime_five.dvd_of_dvd_pow h; omega
    · have := Nat.prime_five.dvd_of_dvd_pow h; omega
  · have := Nat.prime_five.dvd_of_dvd_pow h; omega


lemma OMA.A307792.c20_4 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 20 = 4)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 20 * q + 4 := ⟨n / 20, by omega⟩
  have e : n * (n + 1) = 20 * (20 * q * q + 9 * q) + 20 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 20 * q * q + 9 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 0 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c20_9 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 20 = 9)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 20 * q + 9 := ⟨n / 20, by omega⟩
  have e : n * (n + 1) = 20 * (20 * q * q + 19 * q) + 90 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 20 * q * q + 19 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 0 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c20_14 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 20 = 14)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 20 * q + 14 := ⟨n / 20, by omega⟩
  have e : n * (n + 1) = 20 * (20 * q * q + 29 * q) + 210 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 20 * q * q + 29 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 0 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c20_19 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 20 = 19)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 20 * q + 19 := ⟨n / 20, by omega⟩
  have e : n * (n + 1) = 20 * (20 * q * q + 39 * q) + 380 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 20 * q * q + 39 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 0 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H1 := by
  intro u v w n hr h
  obtain ⟨hn, h4⟩ := OMA.A307792.facts u v w
  exfalso
  have hc : n % 20 = 4 ∨ n % 20 = 9 ∨ n % 20 = 14 ∨ n % 20 = 19 := by omega
  rcases hc with hc | hc | hc | hc
  · exact OMA.A307792.c20_4 n hn h4 hc h
  · exact OMA.A307792.c20_9 n hn h4 hc h
  · exact OMA.A307792.c20_14 n hn h4 hc h
  · exact OMA.A307792.c20_19 n hn h4 hc h
