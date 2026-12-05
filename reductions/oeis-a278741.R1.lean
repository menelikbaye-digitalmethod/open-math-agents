import OMAStatements.S_oeis_a278741

-- Reduction oeis-a278741.R1 of A278741: Odd numbers k such that tau(k-1) is a prime.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: if `p` is an odd prime with `tau (p - 1)` prime, then `p - 1 = 2 ^ a` with `a + 1`
prime (divisor count is multiplicative, so the odd part of `p - 1` is `1`). A prime of the form
`2 ^ n + 1` has `n` a power of two (`Nat.pow_of_pow_add_prime`); applying this to `p = 2 ^ a + 1`
and to `a + 1` gives `a = 1` or `a = 2 ^ 2 ^ i`,
`p = F (2 ^ i)`, `a + 1 = F i` and `sigma (p - 1) = 2 ^ (F i) - 1`, where `F i = 2 ^ 2 ^ i + 1`.
The cases `a = 1` and `i = 0, 1, 2` give the primes `3, 7, 31, 131071`. The cases `i = 3, 4` die
because `F 8` and `F 16` are composite, and `i = 5, ..., 19, 21, 22, 23` die because `F i` is
composite (explicit factors, checked by kernel computation).
Left over: H1 (compositeness of `F 20`, `F 24`, ..., `F 32`, known in the literature, no small
factor needed here) and H2 (the open range `i ≥ 33`).
-/

namespace OMA.R_oeis_a278741_R1

/-- The Fermat numbers `F 20`, `F 24`, `F 25`, ..., `F 32` are composite. -/
def H1 : Prop :=
  ∀ i : ℕ, 20 ≤ i → i ≤ 32 → i ≠ 21 → i ≠ 22 → i ≠ 23 → ¬ (2 ^ 2 ^ i + 1).Prime

/-- For `i ≥ 33`: if `F i` and `F (2 ^ i)` are both prime, then the Mersenne number
`2 ^ (F i) - 1` is prime. -/
def H2 : Prop :=
  ∀ i : ℕ, 33 ≤ i → (2 ^ 2 ^ i + 1).Prime → (2 ^ 2 ^ 2 ^ i + 1).Prime →
    (2 ^ (2 ^ 2 ^ i + 1) - 1).Prime

lemma not_prime_of_mod {N f : ℕ} (h : N % f = 0) (h1 : 2 ≤ f) (h2 : f < N) : ¬ N.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) h1 h2

lemma F8 : ¬ (2 ^ 2 ^ 2 ^ 3 + 1).Prime :=
  not_prime_of_mod (f := 1238926361552897) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F16 : ¬ (2 ^ 2 ^ 2 ^ 4 + 1).Prime :=
  not_prime_of_mod (f := 825753601) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F5 : ¬ (2 ^ 2 ^ 5 + 1).Prime :=
  not_prime_of_mod (f := 641) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F6 : ¬ (2 ^ 2 ^ 6 + 1).Prime :=
  not_prime_of_mod (f := 274177) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F7 : ¬ (2 ^ 2 ^ 7 + 1).Prime :=
  not_prime_of_mod (f := 59649589127497217) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F8' : ¬ (2 ^ 2 ^ 8 + 1).Prime :=
  not_prime_of_mod (f := 1238926361552897) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F9 : ¬ (2 ^ 2 ^ 9 + 1).Prime :=
  not_prime_of_mod (f := 2424833) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F10 : ¬ (2 ^ 2 ^ 10 + 1).Prime :=
  not_prime_of_mod (f := 45592577) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F11 : ¬ (2 ^ 2 ^ 11 + 1).Prime :=
  not_prime_of_mod (f := 319489) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F12 : ¬ (2 ^ 2 ^ 12 + 1).Prime :=
  not_prime_of_mod (f := 114689) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F13 : ¬ (2 ^ 2 ^ 13 + 1).Prime :=
  not_prime_of_mod (f := 2710954639361) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F14 : ¬ (2 ^ 2 ^ 14 + 1).Prime :=
  not_prime_of_mod (f := 116928085873074369829035993834596371340386703423373313)
    (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F15 : ¬ (2 ^ 2 ^ 15 + 1).Prime :=
  not_prime_of_mod (f := 1214251009) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F16' : ¬ (2 ^ 2 ^ 16 + 1).Prime :=
  not_prime_of_mod (f := 825753601) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F17 : ¬ (2 ^ 2 ^ 17 + 1).Prime :=
  not_prime_of_mod (f := 31065037602817) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F18 : ¬ (2 ^ 2 ^ 18 + 1).Prime :=
  not_prime_of_mod (f := 13631489) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F19 : ¬ (2 ^ 2 ^ 19 + 1).Prime :=
  not_prime_of_mod (f := 70525124609) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F21 : ¬ (2 ^ 2 ^ 21 + 1).Prime :=
  not_prime_of_mod (f := 4485296422913) (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F22 : ¬ (2 ^ 2 ^ 22 + 1).Prime :=
  not_prime_of_mod (f := 64658705994591851009055774868504577)
    (by decide +kernel) (by norm_num) (by decide +kernel)
lemma F23 : ¬ (2 ^ 2 ^ 23 + 1).Prime :=
  not_prime_of_mod (f := 167772161) (by decide +kernel) (by norm_num) (by decide +kernel)

/-- `tau (p - 1)` prime for an odd prime `p` forces `p - 1 = 2 ^ a` with `a + 1` prime. -/
lemma tau_struct {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (htau : (OMA.S_oeis_a278741.tau (p - 1)).Prime) : ∃ a, p - 1 = 2 ^ a ∧ (a + 1).Prime := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
  have hn : p - 1 ≠ 0 := by omega
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm0 : m ≠ 0 := by obtain ⟨s, hs⟩ := hm; omega
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hkm
    obtain ⟨r, hr⟩ := hodd
    obtain ⟨s, hs⟩ := hm
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k ((Nat.prime_two.coprime_iff_not_dvd).2
      (by obtain ⟨s, hs⟩ := hm; omega))
  have htm : OMA.S_oeis_a278741.tau (p - 1) = (k + 1) * m.divisors.card := by
    unfold OMA.S_oeis_a278741.tau
    rw [hkm, Nat.Coprime.card_divisors_mul hcop, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
  rw [htm, Nat.prime_mul_iff] at htau
  rcases htau with ⟨hk1, h⟩ | ⟨_, h⟩
  · have hm1 : m = 1 := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.2 hm0
      have h2 : m ∈ m.divisors := Nat.mem_divisors_self m hm0
      rw [hx, Finset.mem_singleton] at h1 h2
      omega
    exact ⟨k, by rw [hkm, hm1, mul_one], hk1⟩
  · omega

lemma sigma_two_pow (a : ℕ) : OMA.S_oeis_a278741.sigma (2 ^ a) = 2 ^ (a + 1) - 1 := by
  unfold OMA.S_oeis_a278741.sigma
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
  simp

lemma small (h1 : H1) (i : ℕ) (hi : i < 33) (hr : (2 ^ 2 ^ i + 1).Prime)
    (hp : (2 ^ 2 ^ 2 ^ i + 1).Prime) : (2 ^ (2 ^ 2 ^ i + 1) - 1).Prime := by
  interval_cases i
  · norm_num
  · norm_num
  · norm_num
  · exact absurd hp F8
  · exact absurd hp F16
  · exact absurd hr F5
  · exact absurd hr F6
  · exact absurd hr F7
  · exact absurd hr F8'
  · exact absurd hr F9
  · exact absurd hr F10
  · exact absurd hr F11
  · exact absurd hr F12
  · exact absurd hr F13
  · exact absurd hr F14
  · exact absurd hr F15
  · exact absurd hr F16'
  · exact absurd hr F17
  · exact absurd hr F18
  · exact absurd hr F19
  · exact absurd hr (h1 20 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hr F21
  · exact absurd hr F22
  · exact absurd hr F23
  all_goals exact absurd hr (h1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278741.main := by
  intro h1 h2 p hp hodd htau
  obtain ⟨a, ha, har⟩ := tau_struct hp hodd htau
  have hp' : (2 ^ a + 1).Prime := by
    have h2p := hp.two_le
    have hpa : p = 2 ^ a + 1 := by omega
    rwa [hpa] at hp
  rw [ha, sigma_two_pow]
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at har
  obtain ⟨j, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) ha0 hp'
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  obtain ⟨i, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hj.ne' har
  rcases lt_or_ge i 33 with hi | hi
  · exact small h1 i hi har hp'
  · exact h2 i hi har hp'

end OMA.R_oeis_a278741_R1
