import OMAStatements.S_oeis_a187714

/-!
Reduction oeis-a187714.R1 (the least Riesel number divisible by `3` is `7148695169714208807`).

This file proves that `N = 7148695169714208807` is an odd multiple of `3` and a Riesel number,
by a covering set: for each `k`, one of the primes
`5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 109, 151, 181, 241, 331` divides `N * 2^k - 1`.
Each prime `p` with `ord_p(2) = o` covers one class of `k` modulo `o`, and the classes cover all
residues modulo `360`. What is left is minimality, split by `m mod 4`.
-/

namespace OMA.R_oeis_a187714_R1

open OMA.S_oeis_a187714

/-- No multiple of `3` below `7148695169714208807` with `m ≡ 1 (mod 4)` is a Riesel number. -/
def H1 : Prop := ∀ m : ℕ, m < 7148695169714208807 → 3 ∣ m → m % 4 = 1 → ¬ IsRiesel m

/-- No multiple of `3` below `7148695169714208807` with `m ≡ 3 (mod 4)` is a Riesel number. -/
def H2 : Prop := ∀ m : ℕ, m < 7148695169714208807 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

theorem cover_step (p o r : ℕ) (hp : 1 < p) (hpN : p < 7148695169714208806) (ho : 2 ^ o % p = 1)
    (hr : 7148695169714208807 * 2 ^ r % p = 1) (k : ℕ) (hk : k % o = r) (hk1 : 1 ≤ k) :
    ¬ (7148695169714208807 * 2 ^ k - 1).Prime := by
  have hmod : 7148695169714208807 * 2 ^ k % p = 1 := by
    rw [← Nat.div_add_mod k o, hk, pow_add, pow_mul, ← mul_assoc, mul_comm _ ((2 ^ o) ^ (k / o)),
      mul_assoc, Nat.mul_mod, Nat.pow_mod, ho, one_pow, Nat.one_mod_eq_one.mpr (by omega), one_mul,
      Nat.mod_mod, hr]
  have hd : p ∣ 7148695169714208807 * 2 ^ k - 1 := by
    have := Nat.dvd_sub_mod (n := p) (7148695169714208807 * 2 ^ k)
    rwa [hmod] at this
  have hbig : 7148695169714208807 ≤ 7148695169714208807 * 2 ^ k :=
    Nat.le_mul_of_pos_right _ (by positivity)
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hd with h | h
  · omega
  · omega

theorem riesel : IsRiesel 7148695169714208807 := by
  refine ⟨⟨3574347584857104403, by norm_num⟩, fun k hk => ⟨?_, ?_⟩⟩
  · have : 7148695169714208807 ≤ 7148695169714208807 * 2 ^ k :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · have hc : k % 360 < 360 := Nat.mod_lt _ (by norm_num)
    generalize hcc : k % 360 = c at hc
    interval_cases c
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 61 60 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 109 36 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 61 60 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 37 36 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 37 36 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 61 60 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 37 36 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 109 36 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 61 60 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 109 36 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 61 60 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 37 36 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 73 9 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 37 36 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 61 60 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 31 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 37 36 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 17 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 19 18 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 331 30 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 11 10 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 41 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 241 24 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 109 36 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 151 15 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 13 12 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk
    · exact cover_step 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (by omega) hk

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187714.main := by
  intro h1 h2
  refine ⟨⟨by norm_num, riesel⟩, ?_⟩
  rintro m ⟨h3, hR⟩
  by_contra hlt'
  have hlt := Nat.lt_of_not_le hlt'
  have hodd : m % 2 = 1 := Nat.odd_iff.mp hR.1
  rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with h | h
  · exact h1 m hlt h3 h hR
  · exact h2 m hlt h3 h hR

end OMA.R_oeis_a187714_R1
