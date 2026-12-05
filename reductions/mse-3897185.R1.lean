import OMAStatements.S_mse_3897185

-- Reduction mse-3897185.R1 of Is $X = (n-1)^n + n$ always composite for $n \geq 4 \in \Bbb Z$?
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `X n = (n - 1) ^ n + n`. Proved here (all for `n ≥ 4`, where `X n ≥ 85`):

* If `p` is an odd prime with `p ∣ n + 1` and `p - 1 ∣ n`, then `p ∣ X n`: modulo `p` we have
  `n ≡ -1`, so `X n ≡ (-2) ^ n - 1 ≡ 1 - 1 = 0` by Fermat. In particular `X n` is composite
  whenever `n + 1` is prime.
* For `q = 3, 5, 7, 11, 13`, `q ∣ X n` as soon as `n mod q (q - 1)` lies in an explicit list
  (Fermat in `ZMod q`, then a kernel check of each residue). For `q = 3` this is the whole class
  `n ≡ 2 (mod 3)`.

Since `p ≤ n + 1 < X n` and `q ≤ 13 < X n`, each of these divisors is proper. What is left is the
complement, split by `n mod 3` (the class `n ≡ 2` is fully proved):
H1 is the case `n ≡ 0 (mod 3)`, H2 the case `n ≡ 1 (mod 3)`. About half of all residues
modulo `60060` survive the small-prime sieve, and the condition on `n + 1` removes in addition
every `n` with `n + 1` prime.
-/

namespace OMA.R_mse_3897185_R1

/-- Case `n ≡ 0 (mod 3)`, after removing the residue classes handled by `5, 7, 11, 13` and every
`n` with an odd prime `p ∣ n + 1`, `p - 1 ∣ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 = 0 →
    n % 20 ∉ ({4, 13} : Finset ℕ) →
    n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →
    n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →
    n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ p - 1 ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Case `n ≡ 1 (mod 3)`, after removing the same classes as in `H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 = 1 →
    n % 20 ∉ ({4, 13} : Finset ℕ) →
    n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →
    n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →
    n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ p - 1 ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Fermat in `ZMod q`: exponents may be shifted by multiples of `q (q - 1)` (if positive). -/
lemma zmod_pow_eq (q : ℕ) [Fact q.Prime] (a : ZMod q) (m r : ℕ) (hr : 0 < r) :
    a ^ (q * (q - 1) * m + r) = a ^ r := by
  by_cases ha : a = 0
  · subst ha
    have h0 : 0 < q * (q - 1) * m + r := Nat.lt_of_lt_of_le hr (Nat.le_add_left r _)
    rw [zero_pow h0.ne', zero_pow hr.ne']
  · rw [pow_add, show q * (q - 1) * m = (q - 1) * (q * m) by ring, pow_mul,
      ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

/-- If `n mod q (q - 1) = r > 0` and `(r - 1) ^ r + r ≡ 0 (mod q)`, then `q ∣ X n`. -/
lemma dvd_of_res_one (q n r : ℕ) (hq : q.Prime) (hn : 1 ≤ n) (h : n % (q * (q - 1)) = r)
    (hr : 0 < r) (hc : ((r : ZMod q) - 1) ^ r + r = 0) : q ∣ (n - 1) ^ n + n := by
  have := Fact.mk hq
  have hdecomp : n = q * (q - 1) * (n / (q * (q - 1))) + r := by
    rw [← h]; exact (Nat.div_add_mod n _).symm
  rw [← CharP.cast_eq_zero_iff (ZMod q) q]
  have hcast : (n : ZMod q) = r := by
    rw [hdecomp]; simp
  have hn' : ((n - 1 : ℕ) : ZMod q) = (r : ZMod q) - 1 := by
    rw [Nat.cast_sub hn, hcast, Nat.cast_one]
  have hpow : ((r : ZMod q) - 1) ^ n = ((r : ZMod q) - 1) ^ r := by
    conv_lhs => rw [hdecomp]
    exact zmod_pow_eq q _ _ r hr
  rw [Nat.cast_add, Nat.cast_pow, hn', hcast, hpow]
  exact hc

/-- Residue-list version of `dvd_of_res_one`. -/
lemma dvd_of_res (q M n : ℕ) (hq : q.Prime) (hM : q * (q - 1) = M) (hn : 1 ≤ n)
    (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r ∧ ((r : ZMod q) - 1) ^ r + r = 0)
    (hmem : n % M ∈ S) : q ∣ (n - 1) ^ n + n := by
  subst hM
  obtain ⟨hr, hc⟩ := hS _ hmem
  exact dvd_of_res_one q n _ hq hn rfl hr hc

/-- An odd prime `p` with `p ∣ n + 1` and `p - 1 ∣ n` divides `X n`. -/
lemma dvd_of_succ (p n : ℕ) (hp : p.Prime) (hodd : Odd p) (hn : 1 ≤ n) (h1 : p ∣ n + 1)
    (h2 : p - 1 ∣ n) : p ∣ (n - 1) ^ n + n := by
  have := Fact.mk hp
  rw [← CharP.cast_eq_zero_iff (ZMod p) p]
  have hc : (n : ZMod p) = -1 := by
    have h0 : ((n + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).2 h1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2ne : (-2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := neg_eq_zero.mp h
      exact_mod_cast this
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    rcases (Nat.prime_two.eq_one_or_self_of_dvd p h') with h3 | h3
    · exact hp.one_lt.ne' h3
    · obtain ⟨t, ht⟩ := hodd
      omega
  obtain ⟨k, hk⟩ := h2
  have hb : ((n - 1 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hn, hc]; ring
  rw [Nat.cast_add, Nat.cast_pow, hb, hc, hk, pow_mul, ZMod.pow_card_sub_one_eq_one h2ne,
    one_pow]
  ring

lemma big (n : ℕ) (hn : 4 ≤ n) : 81 ≤ (n - 1) ^ n := by
  have h1 : 3 ^ n ≤ (n - 1) ^ n := Nat.pow_le_pow_left (by omega) n
  have h2 : 81 ≤ 3 ^ n :=
    calc (81 : ℕ) = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_3897185.main := by
  intro h1 h2 n hn hX
  have hb := big n hn
  have kill : ∀ q, 2 ≤ q → q < (n - 1) ^ n + n → q ∣ (n - 1) ^ n + n → False :=
    fun q hq2 hq h => Nat.not_prime_of_dvd_of_lt h hq2 hq hX
  by_cases h3 : n % 6 ∈ ({2, 5} : Finset ℕ)
  · exact kill 3 (by norm_num) (by omega)
      (dvd_of_res 3 6 n Nat.prime_three (by norm_num) (by omega) _ (by decide +kernel) h3)
  by_cases h5 : n % 20 ∈ ({4, 13} : Finset ℕ)
  · exact kill 5 (by norm_num) (by omega)
      (dvd_of_res 5 20 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h5)
  by_cases h7 : n % 42 ∈ ({5, 6, 17, 25, 26, 38} : Finset ℕ)
  · exact kill 7 (by norm_num) (by omega)
      (dvd_of_res 7 42 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h7)
  by_cases h11 : n % 110 ∈ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ)
  · exact kill 11 (by norm_num) (by omega)
      (dvd_of_res 11 110 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h11)
  by_cases h13 : n % 156 ∈ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ)
  · exact kill 13 (by norm_num) (by omega)
      (dvd_of_res 13 156 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h13)
  have hP : ∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ p - 1 ∣ n := by
    intro p hp hodd hd1 hd2
    have hle : p ≤ n + 1 := Nat.le_of_dvd (by omega) hd1
    exact kill p hp.two_le (by omega) (dvd_of_succ p n hp hodd (by omega) hd1 hd2)
  have h3' : n % 3 = 0 ∨ n % 3 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
    omega
  rcases h3' with h | h
  · exact h1 n hn h h5 h7 h11 h13 hP hX
  · exact h2 n hn h h5 h7 h11 h13 hP hX

end OMA.R_mse_3897185_R1
