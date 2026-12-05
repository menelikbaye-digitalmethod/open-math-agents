import OMAStatements.S_oeis_a222227

/-!
Reduction oeis-a222227.R1 (n and n + 16 prime with a power of two 2^k strictly between them;
conjectured finite).

For n > 100, 2^k = n + a with 0 < a < 16.  Even a makes n even.  For odd a, n = 2^k - a and
n + 16 = 2^k + (16 - a); since 2^12 = 1 mod 4095 = 3^2 * 5 * 7 * 13, the residue of k mod 12
decides whether 3, 5, 7 or 13 divides one of them (a covering argument):
  2^k = n + 1: survives only for k = 1, 5, 11 mod 12.
  2^k = n + 3: survives only for k = 2, 8, 10 mod 12.
  2^k = n + 5: excluded for every k.
  2^k = n + 7: survives only for k = 3, 7 mod 12.
  2^k = n + 9: survives only for k = 0 mod 12.
  2^k = n + 11: excluded for every k.
  2^k = n + 13: excluded for every k.
  2^k = n + 15: survives only for k = 4, 8 mod 12.

The surviving classes are left as 4 hypotheses, each saying that only finitely many k give
two primes.
-/

namespace OMA.R_oeis_a222227_R1

open OMA.S_oeis_a222227

/-- Finitely many `k` in the surviving classes for offsets 1, 15. -/
def H1 : Prop := {k : ℕ | ((k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 11) ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 15).Prime) ∨
    ((k % 12 = 4 ∨ k % 12 = 8) ∧ (2 ^ k - 15).Prime ∧ (2 ^ k + 1).Prime)}.Finite

/-- Finitely many `k` in the surviving classes for offsets 3. -/
def H2 : Prop := {k : ℕ | ((k % 12 = 2 ∨ k % 12 = 8 ∨ k % 12 = 10) ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime)}.Finite

/-- Finitely many `k` in the surviving classes for offsets 7. -/
def H3 : Prop := {k : ℕ | ((k % 12 = 3 ∨ k % 12 = 7) ∧ (2 ^ k - 7).Prime ∧ (2 ^ k + 9).Prime)}.Finite

/-- Finitely many `k` in the surviving classes for offsets 9. -/
def H4 : Prop := {k : ℕ | ((k % 12 = 0) ∧ (2 ^ k - 9).Prime ∧ (2 ^ k + 7).Prime)}.Finite

lemma pow_mod_4095 (k : ℕ) : 2 ^ k % 4095 = 2 ^ (k % 12) % 4095 := by
  have h0 : 2 ^ 12 ≡ 1 [MOD 4095] := by norm_num [Nat.ModEq]
  have h := (h0.pow (k / 12)).mul_right (2 ^ (k % 12))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) : ¬ q ∣ p := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a222227.main := by
  intro h1 h2 h3 h4
  refine ((((((Set.finite_le_nat 100).union (h1.image fun k => 2 ^ k - 1)).union (h1.image fun k => 2 ^ k - 15)).union (h2.image fun k => 2 ^ k - 3)).union (h3.image fun k => 2 ^ k - 7)).union (h4.image fun k => 2 ^ k - 9)).subset ?_
  intro n hn
  have hn' : n.Prime ∧ (n + 16).Prime ∧ ∃ k : ℕ, n < 2 ^ k ∧ 2 ^ k < n + 16 := hn
  obtain ⟨hp, hpg, k, hk1, hk2⟩ := hn'
  by_cases hs : n ≤ 100
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))
  push_neg at hs
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
    omega
  have hmod := pow_mod_4095 k
  have hr := Nat.mod_lt k (show 12 > 0 by norm_num)
  have d3 := not_dvd_prime hp Nat.prime_three (by omega)
  have e3 := not_dvd_prime hpg Nat.prime_three (by omega)
  have d5 := not_dvd_prime hp (show Nat.Prime 5 by norm_num) (by omega)
  have e5 := not_dvd_prime hpg (show Nat.Prime 5 by norm_num) (by omega)
  have d7 := not_dvd_prime hp (show Nat.Prime 7 by norm_num) (by omega)
  have e7 := not_dvd_prime hpg (show Nat.Prime 7 by norm_num) (by omega)
  have d13 := not_dvd_prime hp (show Nat.Prime 13 by norm_num) (by omega)
  have e13 := not_dvd_prime hpg (show Nat.Prime 13 by norm_num) (by omega)
  rcases (show 2 ^ k = n + 1 ∨ 2 ^ k = n + 2 ∨ 2 ^ k = n + 3 ∨ 2 ^ k = n + 4 ∨ 2 ^ k = n + 5 ∨ 2 ^ k = n + 6 ∨ 2 ^ k = n + 7 ∨ 2 ^ k = n + 8 ∨ 2 ^ k = n + 9 ∨ 2 ^ k = n + 10 ∨ 2 ^ k = n + 11 ∨ 2 ^ k = n + 12 ∨ 2 ^ k = n + 13 ∨ 2 ^ k = n + 14 ∨ 2 ^ k = n + 15 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨k, Or.inl ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 1 = n by omega]; exact hp,
        by rw [show 2 ^ k + 15 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 1 = n by omega⟩)))))
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 1, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inl (Or.inl (Or.inr (⟨k, ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 3 = n by omega]; exact hp,
        by rw [show 2 ^ k + 13 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 3 = n by omega⟩)))
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 2, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exfalso
    generalize k % 12 = r at hmod hr
    interval_cases r <;> norm_num at hmod <;> omega
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 3, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inl (Or.inr (⟨k, ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 7 = n by omega]; exact hp,
        by rw [show 2 ^ k + 9 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 7 = n by omega⟩))
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 4, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inr (⟨k, ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 9 = n by omega]; exact hp,
        by rw [show 2 ^ k + 7 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 9 = n by omega⟩)
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 5, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exfalso
    generalize k % 12 = r at hmod hr
    interval_cases r <;> norm_num at hmod <;> omega
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 6, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exfalso
    generalize k % 12 = r at hmod hr
    interval_cases r <;> norm_num at hmod <;> omega
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 7, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨k, Or.inr (⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 15 = n by omega]; exact hp,
        by rw [show 2 ^ k + 1 = n + 16 by omega]; exact hpg⟩), show 2 ^ k - 15 = n by omega⟩))))

end OMA.R_oeis_a222227_R1
