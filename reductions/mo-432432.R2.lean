import OMAStatements.S_mo_432432
import Mathlib

namespace OMA.R_mo_432432_R2

lemma eq_of_prime_dvd {p : ℕ} (hp : p.Prime) {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with h1 | h1
  · exact absurd h1 hp.ne_one
  · exact h1

/-- The hard positive tail: no `z > 24` has every prime dividing `z^3+1` dividing it squared. -/
def H1 : Prop :=
  ∀ z : ℤ, 24 < z →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 3 + 1 → (p : ℤ) ^ 2 ∣ z ^ 3 + 1) →
    z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23

/-- The hard negative tail: no `z < -24` has every prime dividing `z^3+1` dividing it squared. -/
def H2 : Prop :=
  ∀ z : ℤ, z < -24 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 3 + 1 → (p : ℤ) ^ 2 ∣ z ^ 3 + 1) →
    z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23

theorem main : H1 → H2 → type_of% @OMA.S_mo_432432.main := by
  intro h1 h2 z
  constructor
  · intro hz
    by_cases hle : z ≤ 24
    · by_cases hge : (-24 : ℤ) ≤ z
      · interval_cases z
        · have hh := hz 23 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 5 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 19 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 17 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 307 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 5 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 13 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 61 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 11 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 37 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 5 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 31 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · norm_num
        · norm_num
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · norm_num
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 5 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 43 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 19 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 37 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 5 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 211 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 17 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 19 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 5 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 2 (by norm_num) (by norm_num)
          norm_num at hh
        · have hh := hz 23 (by norm_num) (by norm_num)
          norm_num at hh
        · norm_num
        · have hh := hz 7 (by norm_num) (by norm_num)
          norm_num at hh
      · exact h2 z (by omega) hz
    · exact h1 z (by omega) hz
  · intro h p hp hd
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · have : p ∣ (1 : ℕ) := by exact_mod_cast show (p : ℤ) ∣ (0 : ℤ) ^ 3 + 1 by simpa using hd
      exact absurd (Nat.dvd_one.mp this) hp.ne_one
    · have h9 : p ∣ 9 := by exact_mod_cast show (p : ℤ) ∣ (2 : ℤ) ^ 3 + 1 by simpa using hd
      have hfac : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [hfac] at h9
      have hp3 : p = 3 := eq_of_prime_dvd hp (by norm_num) (hp.dvd_of_dvd_pow h9)
      subst hp3
      norm_num
    · have hN : p ∣ 12168 := by
        exact_mod_cast show (p : ℤ) ∣ (23 : ℤ) ^ 3 + 1 by simpa using hd
      have hfac : (12168 : ℕ) = 2 ^ 3 * (3 ^ 2 * 13 ^ 2) := by norm_num
      have hN' : p ∣ 2 ^ 3 * (3 ^ 2 * 13 ^ 2) := hfac ▸ hN
      rcases (Nat.Prime.dvd_mul hp).mp hN' with h | h
      · have hp2 : p = 2 := eq_of_prime_dvd hp (by norm_num) (hp.dvd_of_dvd_pow h)
        subst hp2
        norm_num
      · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
        · have hp3 : p = 3 := eq_of_prime_dvd hp (by norm_num) (hp.dvd_of_dvd_pow h')
          subst hp3
          norm_num
        · have hp13 : p = 13 := eq_of_prime_dvd hp (by norm_num) (hp.dvd_of_dvd_pow h')
          subst hp13
          norm_num

end OMA.R_mo_432432_R2
