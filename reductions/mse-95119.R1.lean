import OMAStatements.S_mse_95119

/-!
Reduction mse-95119.R1 (finitely many primes of the form `6^(2n) + 1 = 36^n + 1`).

If `n = 2^k * m` with `m` odd and `m > 1`, then `a + 1 ∣ a^m + 1` for `a = 36^(2^k)`, and
`1 < a + 1 < a^m + 1`, so `36^n + 1` is composite. Index `0` gives the prime `2`. Hence every
prime of this form is a generalized Fermat number `36^(2^k) + 1`, and the problem reduces to
the finiteness of those primes. The exponents `k` are split by parity into H1 and H2.
-/

namespace OMA.R_mse_95119_R1

/-- Finitely many primes `36^(2^k) + 1` with `k` even. -/
def H1 : Prop := {k : ℕ | (36 ^ 2 ^ (2 * k) + 1).Prime}.Finite

/-- Finitely many primes `36^(2^k) + 1` with `k` odd. -/
def H2 : Prop := {k : ℕ | (36 ^ 2 ^ (2 * k + 1) + 1).Prime}.Finite

theorem composite_of_odd (a m : ℕ) (ha : 2 ≤ a) (hm : Odd m) (hm1 : 1 < m) :
    ¬ (a ^ m + 1).Prime := by
  intro hp
  have hd : a + 1 ∣ a ^ m + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow a 1 hm
  have hlt : a + 1 < a ^ m + 1 := by
    have : a ^ 1 < a ^ m := Nat.pow_lt_pow_right (by omega) hm1
    simpa using this
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · omega

theorem only_fermat (n : ℕ) (hn : n ≠ 0) (hp : (6 ^ (2 * n) + 1).Prime) :
    ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  refine ⟨k, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; ring
  · exfalso
    have hm1' : 1 < m := by
      rcases hm with ⟨j, rfl⟩
      omega
    have e : 6 ^ (2 * (2 ^ k * m)) = (36 ^ 2 ^ k) ^ m := by
      rw [← pow_mul, show (36 : ℕ) = 6 ^ 2 by norm_num, ← pow_mul]
    rw [e] at hp
    have ha : 2 ≤ 36 ^ 2 ^ k := by
      calc 2 ≤ 36 := by norm_num
        _ = 36 ^ 1 := by ring
        _ ≤ 36 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    exact composite_of_odd _ m ha hm hm1' hp

theorem main : H1 → H2 → type_of% @OMA.S_mse_95119.main := by
  intro h1 h2
  have hsub : {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = 6 ^ (2 * n) + 1} ⊆
      insert 2 ((fun k => 36 ^ 2 ^ (2 * k) + 1) '' {k : ℕ | (36 ^ 2 ^ (2 * k) + 1).Prime} ∪
        (fun k => 36 ^ 2 ^ (2 * k + 1) + 1) '' {k : ℕ | (36 ^ 2 ^ (2 * k + 1) + 1).Prime}) := by
    rintro p ⟨hp, n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp
    · obtain ⟨k, rfl⟩ := only_fermat n hn hp
      have e : 6 ^ (2 * 2 ^ k) = 36 ^ 2 ^ k := by
        rw [show (36 : ℕ) = 6 ^ 2 by norm_num, ← pow_mul]
      rw [e] at hp ⊢
      right
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · left; exact ⟨j, hp, rfl⟩
      · right; exact ⟨j, hp, rfl⟩
  exact Set.Finite.subset (((h1.image _).union (h2.image _)).insert 2) hsub

end OMA.R_mse_95119_R1
