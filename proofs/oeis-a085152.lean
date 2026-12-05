import OMAStatements.S_oeis_a085152

/-!
Stormer's theorem for the primes 2, 3, 5: if n and n+1 are both 5-smooth then n <= 80.

Since n and n+1 are coprime, one of them is a power of a single prime q in {2, 3, 5} and the
other one is a product of powers of the two remaining primes. In each of the six resulting
equations q^e = u * v + 1 or q^e + 1 = u * v the exponents of u and v are bounded by a
congruence argument: a high power of u dividing q^e -+ 1 forces e into a residue class in which
q^e -+ 1 is divisible by a prime greater than 5.
-/

namespace OMA.A085152

/-- All prime factors are at most 5. -/
def Sm (X : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ X → p ≤ 5

theorem sm_form : ∀ X : ℕ, 0 < X → Sm X → ∃ a b c : ℕ, X = 2 ^ a * 3 ^ b * 5 ^ c := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro hpos hs
    by_cases h1 : X = 1
    · exact ⟨0, 0, 0, by simp [h1]⟩
    · have hp := Nat.minFac_prime h1
      have hd := Nat.minFac_dvd X
      have hle := hs _ hp hd
      generalize X.minFac = p at hp hd hle
      obtain ⟨m, hm⟩ := hd
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; omega
        · exact h
      have hp2 := hp.two_le
      have hlt : m < X := by rw [hm]; nlinarith
      have hsm : Sm m := fun q hq hqm => hs q hq (hm ▸ Dvd.dvd.mul_left hqm p)
      obtain ⟨a, b, c, hf⟩ := ih m hlt hmpos hsm
      interval_cases p
      · exact ⟨a + 1, b, c, by rw [hm, hf]; ring⟩
      · exact ⟨a, b + 1, c, by rw [hm, hf]; ring⟩
      · exact absurd hp (by norm_num)
      · exact ⟨a, b, c + 1, by rw [hm, hf]; ring⟩

theorem period (x K M e : ℕ) (h : x ^ K % M = 1 % M) : x ^ e % M = x ^ (e % K) % M := by
  have h1 : x ^ K ≡ 1 [MOD M] := h
  have h2 : (x ^ K) ^ (e / K) * x ^ (e % K) ≡ 1 ^ (e / K) * x ^ (e % K) [MOD M] :=
    (h1.pow _).mul_right _
  have h3 : x ^ e = (x ^ K) ^ (e / K) * x ^ (e % K) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h3]
  have h4 : (x ^ K) ^ (e / K) * x ^ (e % K) ≡ x ^ (e % K) [MOD M] := by simpa using h2
  exact h4

theorem l1 (a : ℕ) (h : 2 ^ a % 9 = 1) : 2 ^ a % 7 = 1 := by
  have h9 := period 2 6 9 a (by norm_num)
  have h7 := period 2 6 7 a (by norm_num)
  have hlt : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize a % 6 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l2 (a : ℕ) (h : 2 ^ a % 25 = 1) : 2 ^ a % 11 = 1 := by
  have h9 := period 2 20 25 a (by norm_num)
  have h7 := period 2 20 11 a (by norm_num)
  have hlt : a % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize a % 20 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l3 (a : ℕ) (h : 2 ^ a % 27 = 26) : 2 ^ a % 19 = 18 := by
  have h9 := period 2 18 27 a (by norm_num)
  have h7 := period 2 18 19 a (by norm_num)
  have hlt : a % 18 < 18 := Nat.mod_lt _ (by norm_num)
  generalize a % 18 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l4 (a : ℕ) (h : 2 ^ a % 25 = 24) : 2 ^ a % 41 = 40 := by
  have h9 := period 2 20 25 a (by norm_num)
  have h7 := period 2 20 41 a (by norm_num)
  have hlt : a % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize a % 20 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l5 (b : ℕ) (h : 3 ^ b % 32 = 1) : 3 ^ b % 41 = 1 := by
  have h9 := period 3 8 32 b (by norm_num)
  have h7 := period 3 8 41 b (by norm_num)
  have hlt : b % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize b % 8 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l6 (b : ℕ) (h : 3 ^ b % 25 = 1) : 3 ^ b % 11 = 1 := by
  have h9 := period 3 20 25 b (by norm_num)
  have h7 := period 3 20 11 b (by norm_num)
  have hlt : b % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize b % 20 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l7 (b : ℕ) : 3 ^ b % 8 ≠ 7 := by
  have h9 := period 3 2 8 b (by norm_num)
  have hlt : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize b % 2 = r at h9 hlt
  interval_cases r <;> norm_num at h9 <;> omega

theorem l8 (b : ℕ) (h : 3 ^ b % 25 = 24) : 3 ^ b % 1181 = 1180 := by
  have h9 := period 3 20 25 b (by norm_num)
  have h7 := period 3 20 1181 b (by norm_num)
  have hlt : b % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize b % 20 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l9 (c : ℕ) (h : 5 ^ c % 16 = 1) : 5 ^ c % 13 = 1 := by
  have h9 := period 5 4 16 c (by norm_num)
  have h7 := period 5 4 13 c (by norm_num)
  have hlt : c % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize c % 4 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l10 (c : ℕ) (h : 5 ^ c % 9 = 1) : 5 ^ c % 7 = 1 := by
  have h9 := period 5 6 9 c (by norm_num)
  have h7 := period 5 6 7 c (by norm_num)
  have hlt : c % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize c % 6 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem l11 (c : ℕ) : 5 ^ c % 4 = 1 := by
  have h9 := period 5 1 4 c (by norm_num)
  simpa [Nat.mod_one] using h9

theorem l12 (c : ℕ) (h : 5 ^ c % 9 = 8) : 5 ^ c % 7 = 6 := by
  have h9 := period 5 6 9 c (by norm_num)
  have h7 := period 5 6 7 c (by norm_num)
  have hlt : c % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize c % 6 = r at h9 h7 hlt
  interval_cases r <;> norm_num at h9 <;> norm_num at h7 <;> omega

theorem small (x y : ℕ) {u v e f : ℕ} (hu : 0 < u) (hv : 0 < v) (he : e ≤ x) (hf : f ≤ y) :
    u ^ e * v ^ f ≤ u ^ x * v ^ y :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hu he) (Nat.pow_le_pow_right hv hf)

/-- n = 3^b 5^c, n + 1 = 2^a. -/
theorem t2m (n a b c : ℕ) (hs : Sm n) (hn : n = 3 ^ b * 5 ^ c) (hn1 : n + 1 = 2 ^ a) :
    n ≤ 80 := by
  have hb : b ≤ 1 := by
    by_contra hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
    have hd : 9 ∣ n := ⟨3 ^ k * 5 ^ c, by rw [hn]; ring⟩
    have h := l1 a (by omega)
    have := hs 7 (by norm_num) (by omega)
    omega
  have hc : c ≤ 1 := by
    by_contra hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
    have hd : 25 ∣ n := ⟨3 ^ b * 5 ^ k, by rw [hn]; ring⟩
    have h := l2 a (by omega)
    have := hs 11 (by norm_num) (by omega)
    omega
  have := small 1 1 (by norm_num : 0 < 3) (by norm_num : 0 < 5) hb hc
  rw [hn]; omega

/-- n = 2^a, n + 1 = 3^b 5^c. -/
theorem t2p (n a b c : ℕ) (hs : Sm (n + 1)) (hn : n = 2 ^ a) (hn1 : n + 1 = 3 ^ b * 5 ^ c) :
    n ≤ 80 := by
  have hb : b ≤ 2 := by
    by_contra hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ b by omega)
    have hd : 27 ∣ n + 1 := ⟨3 ^ k * 5 ^ c, by rw [hn1]; ring⟩
    have h := l3 a (by omega)
    have := hs 19 (by norm_num) (by omega)
    omega
  have hc : c ≤ 1 := by
    by_contra hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
    have hd : 25 ∣ n + 1 := ⟨3 ^ b * 5 ^ k, by rw [hn1]; ring⟩
    have h := l4 a (by omega)
    have := hs 41 (by norm_num) (by omega)
    omega
  have := small 2 1 (by norm_num : 0 < 3) (by norm_num : 0 < 5) hb hc
  rw [← hn1] at this; omega

/-- n = 2^a 5^c, n + 1 = 3^b. -/
theorem t3m (n a b c : ℕ) (hs : Sm n) (hn : n = 2 ^ a * 5 ^ c) (hn1 : n + 1 = 3 ^ b) :
    n ≤ 80 := by
  have ha : a ≤ 4 := by
    by_contra ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ a by omega)
    have hd : 32 ∣ n := ⟨2 ^ k * 5 ^ c, by rw [hn]; ring⟩
    have h := l5 b (by omega)
    have := hs 41 (by norm_num) (by omega)
    omega
  have hc : c ≤ 1 := by
    by_contra hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
    have hd : 25 ∣ n := ⟨2 ^ a * 5 ^ k, by rw [hn]; ring⟩
    have h := l6 b (by omega)
    have := hs 11 (by norm_num) (by omega)
    omega
  have := small 4 1 (by norm_num : 0 < 2) (by norm_num : 0 < 5) ha hc
  rw [hn]; omega

/-- n = 3^b, n + 1 = 2^a 5^c. -/
theorem t3p (n a b c : ℕ) (hs : Sm (n + 1)) (hn : n = 3 ^ b) (hn1 : n + 1 = 2 ^ a * 5 ^ c) :
    n ≤ 80 := by
  have ha : a ≤ 2 := by
    by_contra ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a by omega)
    have hd : 8 ∣ n + 1 := ⟨2 ^ k * 5 ^ c, by rw [hn1]; ring⟩
    have h := l7 b
    omega
  have hc : c ≤ 1 := by
    by_contra hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
    have hd : 25 ∣ n + 1 := ⟨2 ^ a * 5 ^ k, by rw [hn1]; ring⟩
    have h := l8 b (by omega)
    have := hs 1181 (by norm_num) (by omega)
    omega
  have := small 2 1 (by norm_num : 0 < 2) (by norm_num : 0 < 5) ha hc
  rw [← hn1] at this; omega

/-- n = 2^a 3^b, n + 1 = 5^c. -/
theorem t5m (n a b c : ℕ) (hs : Sm n) (hn : n = 2 ^ a * 3 ^ b) (hn1 : n + 1 = 5 ^ c) :
    n ≤ 80 := by
  have ha : a ≤ 3 := by
    by_contra ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ a by omega)
    have hd : 16 ∣ n := ⟨2 ^ k * 3 ^ b, by rw [hn]; ring⟩
    have h := l9 c (by omega)
    have := hs 13 (by norm_num) (by omega)
    omega
  have hb : b ≤ 1 := by
    by_contra hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
    have hd : 9 ∣ n := ⟨2 ^ a * 3 ^ k, by rw [hn]; ring⟩
    have h := l10 c (by omega)
    have := hs 7 (by norm_num) (by omega)
    omega
  have := small 3 1 (by norm_num : 0 < 2) (by norm_num : 0 < 3) ha hb
  rw [hn]; omega

/-- n = 5^c, n + 1 = 2^a 3^b. -/
theorem t5p (n a b c : ℕ) (hs : Sm (n + 1)) (hn : n = 5 ^ c) (hn1 : n + 1 = 2 ^ a * 3 ^ b) :
    n ≤ 80 := by
  have ha : a ≤ 1 := by
    by_contra ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    have hd : 4 ∣ n + 1 := ⟨2 ^ k * 3 ^ b, by rw [hn1]; ring⟩
    have h := l11 c
    omega
  have hb : b ≤ 1 := by
    by_contra hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
    have hd : 9 ∣ n + 1 := ⟨2 ^ a * 3 ^ k, by rw [hn1]; ring⟩
    have h := l12 c (by omega)
    have := hs 7 (by norm_num) (by omega)
    omega
  have := small 1 1 (by norm_num : 0 < 2) (by norm_num : 0 < 3) ha hb
  rw [← hn1] at this; omega

theorem bound (n : ℕ) (hpos : 0 < n) (hs : Sm n) (hs1 : Sm (n + 1)) : n ≤ 80 := by
  obtain ⟨a, b, c, hn⟩ := sm_form n hpos hs
  obtain ⟨a', b', c', hn1⟩ := sm_form (n + 1) (by omega) hs1
  have h2 : a = 0 ∨ a' = 0 := by
    by_contra h0
    have h : ¬ a = 0 ∧ ¬ a' = 0 := by omega
    have d1 : 2 ∣ n := by
      rw [hn]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 h.1) _) _
    have d2 : 2 ∣ n + 1 := by
      rw [hn1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 h.2) _) _
    omega
  have h3 : b = 0 ∨ b' = 0 := by
    by_contra h0
    have h : ¬ b = 0 ∧ ¬ b' = 0 := by omega
    have d1 : 3 ∣ n := by
      rw [hn]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 h.1) _) _
    have d2 : 3 ∣ n + 1 := by
      rw [hn1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 h.2) _) _
    omega
  have h5 : c = 0 ∨ c' = 0 := by
    by_contra h0
    have h : ¬ c = 0 ∧ ¬ c' = 0 := by omega
    have d1 : 5 ∣ n := by
      rw [hn]; exact Dvd.dvd.mul_left (dvd_pow_self 5 h.1) _
    have d2 : 5 ∣ n + 1 := by
      rw [hn1]; exact Dvd.dvd.mul_left (dvd_pow_self 5 h.2) _
    omega
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rcases h5 with rfl | rfl <;>
    simp only [pow_zero, one_mul, mul_one] at hn hn1
  · omega
  · exact t5p n a' b' c hs1 hn hn1
  · exact t3p n a' b c' hs1 hn hn1
  · exact t2m n a' b c hs hn hn1
  · exact t2p n a b' c' hs1 hn hn1
  · exact t3m n a b' c hs hn hn1
  · exact t5m n a b c' hs hn hn1
  · omega

end OMA.A085152

theorem OMA.solution : type_of% @OMA.S_oeis_a085152.main := by
  apply Set.Finite.subset (Set.finite_Iic 80)
  rintro n ⟨hpos, hs, hs1⟩
  exact OMA.A085152.bound n hpos hs hs1
