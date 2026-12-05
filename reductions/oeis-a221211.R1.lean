import OMAStatements.S_oeis_a221211

/-!
Reduction oeis-a221211.R1 of A221211 (n and n + 4 prime with a power of two strictly between;
conjectured finite, known terms 3, 7, 13, 127).

Write 2^k for the power of two, so 2^k = n + 1, n + 2 or n + 3.  For n > 100:
* 2^k = n + 2 makes n even, impossible.
* 2^k = n + 1: n = 2^k - 1 and n + 4 = 2^k + 3.  Since 2^12 = 1 mod 4095 = 3^2 * 5 * 7 * 13,
  the residue of k mod 12 decides divisibility by 3, 5 and 7: 3 divides 2^k - 1 for k even,
  5 divides 2^k + 3 for k = 1 mod 4, 7 divides 2^k - 1 for k = 0 mod 3 and 2^k + 3 for
  k = 2 mod 3.  Only k = 7 mod 12 survives (H1).
* 2^k = n + 3: n + 4 = 2^k + 1 is prime, so k is a power of two (Fermat), leaving H2.
-/

namespace OMA.R_oeis_a221211_R1

open OMA.S_oeis_a221211

/-- Finitely many `k = 7 (mod 12)` make both `2^k - 1` and `2^k + 3` prime. -/
def H1 : Prop := {k : ℕ | k % 12 = 7 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- Finitely many `m` make both `2^(2^m) - 3` and the Fermat number `2^(2^m) + 1` prime. -/
def H2 : Prop := {m : ℕ | (2 ^ 2 ^ m - 3).Prime ∧ (2 ^ 2 ^ m + 1).Prime}.Finite

lemma pow_mod_4095 (k : ℕ) : 2 ^ k % 4095 = 2 ^ (k % 12) % 4095 := by
  have h0 : 2 ^ 12 ≡ 1 [MOD 4095] := by norm_num [Nat.ModEq]
  have h := (h0.pow (k / 12)).mul_right (2 ^ (k % 12))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) : ¬ q ∣ p := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221211.main := by
  intro h1 h2
  refine (((Set.finite_le_nat 100).union (h1.image fun k => 2 ^ k - 1)).union
    (h2.image fun m => 2 ^ 2 ^ m - 3)).subset ?_
  intro n hn
  obtain ⟨hp, hp4, k, hk1, hk2⟩ := hn
  by_cases hs : n ≤ 100
  · exact Or.inl (Or.inl hs)
  push_neg at hs
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
    omega
  rcases (show 2 ^ k = n + 1 ∨ 2 ^ k = n + 2 ∨ 2 ^ k = n + 3 by omega) with h | h | h
  · refine Or.inl (Or.inr ⟨k, ⟨?_, ?_, ?_⟩, show 2 ^ k - 1 = n by omega⟩)
    · have hmod := pow_mod_4095 k
      have d3 := not_dvd_prime hp Nat.prime_three (by omega)
      have d5 := not_dvd_prime hp4 (show Nat.Prime 5 by norm_num) (by omega)
      have d7 := not_dvd_prime hp (show Nat.Prime 7 by norm_num) (by omega)
      have d7' := not_dvd_prime hp4 (show Nat.Prime 7 by norm_num) (by omega)
      have hr := Nat.mod_lt k (show 12 > 0 by norm_num)
      generalize k % 12 = r at hmod hr ⊢
      interval_cases r <;> norm_num at hmod <;> omega
    · rw [show 2 ^ k - 1 = n by omega]
      exact hp
    · rw [show 2 ^ k + 3 = n + 4 by omega]
      exact hp4
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 1, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (a := 2) (by norm_num) hk0
      (by rw [show 2 ^ k + 1 = n + 4 by omega]; exact hp4)
    refine Or.inr ⟨m, ⟨?_, ?_⟩, show 2 ^ 2 ^ m - 3 = n by omega⟩
    · rw [show 2 ^ 2 ^ m - 3 = n by omega]
      exact hp
    · rw [show 2 ^ 2 ^ m + 1 = n + 4 by omega]
      exact hp4

end OMA.R_oeis_a221211_R1
