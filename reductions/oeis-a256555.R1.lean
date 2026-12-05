import OMAStatements.S_oeis_a256555

/-!
Reduction of OEIS A256555 (Zhi-Wei Sun's conjecture: for any m > 2, every positive
integer n is the sum of two distinct elements of S m = {floor(p/m) : p prime}) to:
- H1: the finite box 3 <= m <= 30, 1 <= n <= 100 (2800 pairs), and
- H2: a strengthened open tail (m > 30 or n > 100) where n != 1, n != 3, n not in S m,
  and (n = 2 or n - 1 not in S m).
Directly in main, Bertrand's postulate proves 1 in S m (giving n = 1 and n = 3 for all
m > 2 unconditionally) and eliminates every pair with a prime in [m*n, m*(n+1)) or, for
n >= 4, in the length-2m interval [m*(n-1), m*(n+1)).
-/
-- Credit: @gblacher2

open OMA.S_oeis_a256555

namespace OMA.R_oeis_a256555_R1

private lemma div_eq_of_bounds {p m q : ℕ} (hm : 0 < m) (hlo : q * m ≤ p) (hhi : p < (q + 1) * m) :
    p / m = q := by
  have h1 : q ≤ p / m := (Nat.le_div_iff_mul_le hm).mpr hlo
  have h2 : p / m < q + 1 := (Nat.div_lt_iff_lt_mul hm).mpr hhi
  omega

private lemma zero_mem_S {m : ℕ} (hm : 2 < m) : 0 ∈ S m :=
  ⟨2, Nat.prime_two, (Nat.div_eq_of_lt hm).symm⟩

private lemma one_mem_S {m : ℕ} (hm : 2 < m) : 1 ∈ S m := by
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_lt : p < 2 * m := by
    rcases Nat.eq_or_lt_of_le hp2m with rfl | hlt
    · exfalso
      have h2dvd : 2 ∣ 2 * m := dvd_mul_right 2 m
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega
    · exact hlt
  exact ⟨p, hp, (div_eq_of_bounds (by omega) (by omega) (by omega)).symm⟩

/-- The finite box 3 <= m <= 30 and 1 <= n <= 100. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 < m → m ≤ 30 → ∀ n : ℕ, 0 < n → n ≤ 100 →
    ∃ u v : ℕ, u ∈ S m ∧ v ∈ S m ∧ u ≠ v ∧ u + v = n

/-- The strengthened open tail outside the box 3 <= m <= 30, 1 <= n <= 100. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 < m → ∀ n : ℕ, 0 < n → (30 < m ∨ 100 < n) →
    n ≠ 1 → n ≠ 3 → n ∉ S m → (n = 2 ∨ n - 1 ∉ S m) →
    ∃ u v : ℕ, u ∈ S m ∧ v ∈ S m ∧ u ≠ v ∧ u + v = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256555.main := by
  intro h1 h2 m hm n hn
  rcases Nat.lt_or_ge 30 m with hm_gt | hm_le
  · -- Tail: m > 30
    have h0 : 0 ∈ S m := zero_mem_S hm
    have h1S : 1 ∈ S m := one_mem_S hm
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, 1, h0, h1S, by omega, by omega⟩
    · by_cases hn3 : n = 3
      · subst hn3
        obtain ⟨p, hp, h2m, hp4m⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * m) (by omega)
        have hp_lt : p < 4 * m := by
          rcases Nat.eq_or_lt_of_le (show p ≤ 4 * m by omega) with rfl | hlt
          · exfalso
            have h2dvd : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
            rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1' | h2' <;> omega
          · exact hlt
        rcases Nat.lt_or_ge p (3 * m) with hp3m | hp3m
        · have h2S : 2 ∈ S m := ⟨p, hp, (div_eq_of_bounds (by omega) (by omega) (by omega)).symm⟩
          exact ⟨1, 2, h1S, h2S, by omega, by omega⟩
        · have h3S : 3 ∈ S m := ⟨p, hp, (div_eq_of_bounds (by omega) (by omega) (by omega)).symm⟩
          exact ⟨0, 3, h0, h3S, by omega, by omega⟩
      · by_cases hmem : n ∈ S m
        · exact ⟨0, n, h0, hmem, by omega, by omega⟩
        · by_cases hn2 : n = 2
          · exact h2 m hm n hn (Or.inl hm_gt) hn1 hn3 hmem (Or.inl hn2)
          · by_cases hmem1 : n - 1 ∈ S m
            · exact ⟨1, n - 1, h1S, hmem1, by omega, by omega⟩
            · exact h2 m hm n hn (Or.inl hm_gt) hn1 hn3 hmem (Or.inr hmem1)
  · rcases Nat.lt_or_ge 100 n with hn_gt | hn_le
    · -- Tail: n > 100
      have h0 : 0 ∈ S m := zero_mem_S hm
      have h1S : 1 ∈ S m := one_mem_S hm
      by_cases hmem : n ∈ S m
      · exact ⟨0, n, h0, hmem, by omega, by omega⟩
      · by_cases hmem1 : n - 1 ∈ S m
        · exact ⟨1, n - 1, h1S, hmem1, by omega, by omega⟩
        · exact h2 m hm n hn (Or.inr hn_gt) (by omega) (by omega) hmem (Or.inr hmem1)
    · exact h1 m hm hm_le n hn hn_le

end OMA.R_oeis_a256555_R1
