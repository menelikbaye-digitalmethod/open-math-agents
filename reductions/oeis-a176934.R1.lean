import OMAStatements.S_oeis_a176934

-- Reduction oeis-a176934.R1 of A176934: primes of the form 7^m + 10^m.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves: if m = 2^a * b with b odd and b > 1, then 7^(2^a) + 10^(2^a) is a proper factor
-- of 7^m + 10^m (algebraic factorization), so only m = 0 and m = 2^a can give primes; the
-- cases m = 0, 1, 2, 4 give the primes 2, 17, 149, 12401.
-- H1: 7^(2^a) + 10^(2^a) is composite for 3 <= a <= 22 (known factors, see factordb/Keller).
-- H2: the same for a >= 23 (open).

namespace OMA.R_oeis_a176934_R1

def H1 : Prop := ∀ a : ℕ, 3 ≤ a → a ≤ 22 → ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime

def H2 : Prop := ∀ a : ℕ, 23 ≤ a → ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime

lemma odd_part (a b : ℕ) (hb : Odd b) (hb1 : 1 < b) :
    ¬ (7 ^ (2 ^ a * b) + 10 ^ (2 ^ a * b)).Prime := by
  intro hp
  have hd : 7 ^ (2 ^ a) + 10 ^ (2 ^ a) ∣ 7 ^ (2 ^ a * b) + 10 ^ (2 ^ a * b) := by
    rw [pow_mul, pow_mul]
    exact Odd.nat_add_dvd_pow_add_pow _ _ hb
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · have : 1 < 7 ^ (2 ^ a) := Nat.one_lt_pow (by positivity) (by norm_num)
    have : 0 < 10 ^ (2 ^ a) := by positivity
    omega
  · have h1 : 7 ^ (2 ^ a) < 7 ^ (2 ^ a * b) :=
      Nat.pow_lt_pow_right (by norm_num) (by
        have : 0 < 2 ^ a := by positivity
        nlinarith)
    have h2 : 10 ^ (2 ^ a) ≤ 10 ^ (2 ^ a * b) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176934.main := by
  intro h1 h2
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, m, rfl⟩
    by_cases hm : m = 0
    · subst hm; left; norm_num
    obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
    by_cases hb1 : b = 1
    · subst hb1
      simp only [mul_one] at hq ⊢
      by_cases ha : a ≤ 2
      · interval_cases a <;> norm_num
      · by_cases ha' : a ≤ 22
        · exact absurd hq (h1 a (by omega) ha')
        · exact absurd hq (h2 a (by omega))
    · have : 1 < b := by rcases hb with ⟨t, ht⟩; omega
      exact absurd hq (odd_part a b hb this)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 0, by norm_num⟩
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩

end OMA.R_oeis_a176934_R1
