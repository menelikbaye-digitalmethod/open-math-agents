import OMAStatements.S_oeis_a182750

-- Reduction oeis-a182750.R1 of A182750: a(n) = the largest multiple of n with n digits and exactly n divisors; a(n) = 0 if no such number exists.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: (1) transfer lemmas. For even n, a base B with n dividing B, exactly n/2
-- divisors and B * B at most 10^(n-1) gives a witness m = B * q, q a Bertrand prime in
-- (L, 2L] with L = 10^(n-1)/B. For n divisible by 3, a base B with n dividing B, exactly n/3
-- divisors and B^3 at most 10^(n-1) gives m = B * q^2, q a Bertrand prime in (s, 2s] with
-- s = sqrt(10^(n-1)/B). So the digit-count and prime-existence part of every case with n even
-- or 3 dividing n is settled. (2) the infinite families n = 2^a (a at least 3) and n = 3^a
-- (a at least 2) completely, with B = 2^(2^(a-1)-1) and B = 3^(3^(a-1)-1).
-- Left open: H1 and H2, existence of such a base B (statements about divisor counts only, no
-- digits and no primes), and H3, odd n not divisible by 3 (there m is a square whose exponents
-- are at least 4, so it needs a prime q with q^4 or a higher power in an interval of ratio 10,
-- beyond Bertrand).

namespace OMA.R_oeis_a182750_R1

/-- Even n, not a power of two: a base with n dividing it, exactly n/2 divisors, square at
most 10^(n-1). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ¬Squarefree n → n ≠ 4 → (¬ ∃ a : ℕ, n = 2 ^ a) →
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card * 2 = n ∧ B * B ≤ 10 ^ (n - 1)

/-- Odd n divisible by 3, not a power of three: a base with n dividing it, exactly n/3
divisors, cube at most 10^(n-1). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬Squarefree n → 3 ∣ n → (¬ ∃ a : ℕ, n = 3 ^ a) →
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card * 3 = n ∧ B * B * B ≤ 10 ^ (n - 1)

/-- The case of the conjecture with n odd and not divisible by 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬Squarefree n → ¬ 3 ∣ n →
    ∃ m : ℕ, n ∣ m ∧ (Nat.digits 10 m).length = n ∧ m.divisors.card = n

lemma len_digits {n m : ℕ} (hn : 0 < n) (h1 : 10 ^ (n - 1) ≤ m) (h2 : m < 10 ^ n) :
    (Nat.digits 10 m).length = n := by
  have a := (Nat.digits_length_le_iff (b := 10) (k := n) (by norm_num) m).2 h2
  have b := (Nat.lt_digits_length_iff (b := 10) (k := n - 1) (by norm_num) m).2 h1
  omega

lemma from_base {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (hdvd : n ∣ B)
    (hcard : B.divisors.card * 2 = n) (hsize : B * B ≤ 10 ^ (n - 1)) :
    ∃ m : ℕ, n ∣ m ∧ (Nat.digits 10 m).length = n ∧ m.divisors.card = n := by
  obtain ⟨L, hL⟩ : ∃ L, L = 10 ^ (n - 1) / B := ⟨_, rfl⟩
  have hBL : B ≤ L := by
    rw [hL]
    exact (Nat.le_div_iff_mul_le hB).2 hsize
  have hL0 : L ≠ 0 := by omega
  obtain ⟨q, hq, hLq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul L hL0
  have hnd : ¬ q ∣ B := fun h => by
    have := Nat.le_of_dvd hB h
    omega
  have hcop : B.Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hnd).symm
  refine ⟨B * q, dvd_mul_of_dvd_left hdvd q, ?_, ?_⟩
  · apply len_digits hn
    · have h1 : 10 ^ (n - 1) < B * (10 ^ (n - 1) / B + 1) := Nat.lt_mul_div_succ _ hB
      rw [← hL] at h1
      have h2 : B * (L + 1) ≤ B * q := Nat.mul_le_mul_left B hLq
      omega
    · have h1 : B * q ≤ B * (2 * L) := Nat.mul_le_mul_left B hq2
      have h2 : B * (10 ^ (n - 1) / B) ≤ 10 ^ (n - 1) := Nat.mul_div_le _ _
      rw [← hL] at h2
      have h3 : 10 ^ n = 10 * 10 ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h4 : 0 < 10 ^ (n - 1) := by positivity
      nlinarith
  · rw [Nat.Coprime.card_divisors_mul hcop, Nat.Prime.divisors hq,
      Finset.card_pair hq.one_lt.ne]
    exact hcard

lemma four_le_pow (k : ℕ) : k + 4 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma pow_two_case (a : ℕ) (hsq : ¬Squarefree (2 ^ a)) (h4 : 2 ^ a ≠ 4) :
    ∃ m : ℕ, 2 ^ a ∣ m ∧ (Nat.digits 10 m).length = 2 ^ a ∧ m.divisors.card = 2 ^ a := by
  match a with
  | 0 => simp at hsq
  | 1 => exact absurd Nat.squarefree_two (by simpa using hsq)
  | 2 => exact absurd rfl h4
  | k + 3 =>
    have hk := four_le_pow k
    have hpos : 0 < 2 ^ (k + 2) := by positivity
    have hn : 0 < 2 ^ (k + 3) := by positivity
    have hsplit : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
      rw [pow_succ]
      ring
    apply from_base (B := 2 ^ (2 ^ (k + 2) - 1)) hn (by positivity)
    · exact pow_dvd_pow 2 (by omega)
    · rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
      omega
    · rw [← pow_add]
      calc 2 ^ (2 ^ (k + 2) - 1 + (2 ^ (k + 2) - 1))
          ≤ 10 ^ (2 ^ (k + 2) - 1 + (2 ^ (k + 2) - 1)) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ ≤ 10 ^ (2 ^ (k + 3) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma from_base3 {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (hdvd : n ∣ B)
    (hcard : B.divisors.card * 3 = n) (hsize : B * B * B ≤ 10 ^ (n - 1)) :
    ∃ m : ℕ, n ∣ m ∧ (Nat.digits 10 m).length = n ∧ m.divisors.card = n := by
  obtain ⟨L, hL⟩ : ∃ L, L = 10 ^ (n - 1) / B := ⟨_, rfl⟩
  have hBL : B * B ≤ L := by
    rw [hL]
    exact (Nat.le_div_iff_mul_le hB).2 hsize
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt L := ⟨_, rfl⟩
  have hBs : B ≤ s := by
    rw [hs]
    exact Nat.le_sqrt.2 hBL
  have hs0 : s ≠ 0 := by omega
  obtain ⟨q, hq, hsq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul s hs0
  have hnd : ¬ q ∣ B := fun h => by
    have := Nat.le_of_dvd hB h
    omega
  have hcop : B.Coprime (q ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hnd).symm
  refine ⟨B * q ^ 2, dvd_mul_of_dvd_left hdvd _, ?_, ?_⟩
  · apply len_digits hn
    · have h1 : 10 ^ (n - 1) < B * (10 ^ (n - 1) / B + 1) := Nat.lt_mul_div_succ _ hB
      rw [← hL] at h1
      have h5 : L < (s + 1) * (s + 1) := by
        rw [hs]
        exact Nat.lt_succ_sqrt L
      have h6 : (s + 1) * (s + 1) ≤ q * q := Nat.mul_le_mul hsq hsq
      have h7 : L + 1 ≤ q ^ 2 := by
        rw [sq]
        omega
      have h2 : B * (L + 1) ≤ B * q ^ 2 := Nat.mul_le_mul_left B h7
      omega
    · have h5 : s * s ≤ L := by
        rw [hs]
        exact Nat.sqrt_le L
      have h6 : q ^ 2 ≤ 4 * L := by
        rw [sq]
        nlinarith
      have h1 : B * q ^ 2 ≤ B * (4 * L) := Nat.mul_le_mul_left B h6
      have h2 : B * (10 ^ (n - 1) / B) ≤ 10 ^ (n - 1) := Nat.mul_div_le _ _
      rw [← hL] at h2
      have h3 : 10 ^ n = 10 * 10 ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h4 : 0 < 10 ^ (n - 1) := by positivity
      nlinarith
  · rw [Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hq, Finset.card_map,
      Finset.card_range]
    omega

lemma three_le_pow (k : ℕ) : k + 3 ≤ 3 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma pow_three_case (a : ℕ) (hsq : ¬Squarefree (3 ^ a)) :
    ∃ m : ℕ, 3 ^ a ∣ m ∧ (Nat.digits 10 m).length = 3 ^ a ∧ m.divisors.card = 3 ^ a := by
  match a with
  | 0 => simp at hsq
  | 1 => exact absurd Nat.prime_three.prime.squarefree (by simpa using hsq)
  | k + 2 =>
    have hk := three_le_pow k
    have hn : 0 < 3 ^ (k + 2) := by positivity
    have hsplit : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by
      rw [pow_succ]
      ring
    apply from_base3 (B := 3 ^ (3 ^ (k + 1) - 1)) hn (by positivity)
    · exact pow_dvd_pow 3 (by omega)
    · rw [Nat.divisors_prime_pow Nat.prime_three, Finset.card_map, Finset.card_range]
      omega
    · rw [← pow_add, ← pow_add]
      calc 3 ^ (3 ^ (k + 1) - 1 + (3 ^ (k + 1) - 1) + (3 ^ (k + 1) - 1))
          ≤ 10 ^ (3 ^ (k + 1) - 1 + (3 ^ (k + 1) - 1) + (3 ^ (k + 1) - 1)) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ ≤ 10 ^ (3 ^ (k + 2) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a182750.main := by
  intro h1 h2 h3 n hn hsq h4
  rcases Nat.even_or_odd n with he | ho
  · by_cases hp : ∃ a : ℕ, n = 2 ^ a
    · obtain ⟨a, rfl⟩ := hp
      exact pow_two_case a hsq h4
    · obtain ⟨B, hB, hd, hc, hs⟩ := h1 n hn he hsq h4 hp
      exact from_base hn hB hd hc hs
  · by_cases h3n : 3 ∣ n
    · by_cases hp : ∃ a : ℕ, n = 3 ^ a
      · obtain ⟨a, rfl⟩ := hp
        exact pow_three_case a hsq
      · obtain ⟨B, hB, hd, hc, hs⟩ := h2 n hn ho hsq h3n hp
        exact from_base3 hn hB hd hc hs
    · exact h3 n hn ho hsq h3n

end OMA.R_oeis_a182750_R1
