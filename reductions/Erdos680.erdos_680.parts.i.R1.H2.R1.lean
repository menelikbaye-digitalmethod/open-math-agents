import OMAReductions.R_Erdos680_erdos_680_parts_i_R1

-- Reduction Erdos680.erdos_680.parts.i.R1.H2.R1 of Erdos680.erdos_680.parts.i.R1.H2

/-!
# Erdős 680 (i), branch `n ≡ 3 (mod 10)`: splitting modulo `30` after prime shifts

For `n ≥ 60` with `n ≡ 3 (mod 10)`, if any of `n + 4`, `n + 6`, or `n + 8` is prime, that shift
already gives a witness `k ∈ {4, 6, 8}` since `n + k > k^2 + 1`. Otherwise, splitting `n (mod 30)`
into `3` and `{13, 23}` reduces the target to two composite-shift hypotheses:

* `H1`: every large `n ≡ 3 (mod 30)` with `n + 4` and `n + 8` composite has a witness.
* `H2`: every large `n ≡ 13, 23 (mod 30)` with `n + 4`, `n + 6`, and `n + 8` composite has a witness.
-/

namespace OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1

open Filter

private lemma witness_of_prime_shift {n k : ℕ} (hk0 : k ≠ 0) (hlt : k ^ 2 + 1 < n + k)
    (hp : (n + k).Prime) : ∃ j ≠ 0, (n + j).minFac > j ^ 2 + 1 :=
  ⟨k, hk0, by rw [hp.minFac_eq]; exact hlt⟩

private lemma mod_ten_eq_three_cases {n : ℕ} (h : n % 10 = 3) :
    n % 30 = 3 ∨ n % 30 = 13 ∨ n % 30 = 23 := by
  omega

/-- Every large `n ≡ 3 (mod 30)` with `n + 4` and `n + 8` composite has a witness `k ≥ 1`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 30 = 3 → ¬ (n + 4).Prime → ¬ (n + 8).Prime →
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1

/-- Every large `n ≡ 13, 23 (mod 30)` with `n + 4`, `n + 6`, `n + 8` composite has a witness
`k ≥ 1`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, (n % 30 = 13 ∨ n % 30 = 23) → ¬ (n + 4).Prime → ¬ (n + 6).Prime →
    ¬ (n + 8).Prime → ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_i_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2, eventually_ge_atTop 60] with n hn1 hn2 hn60 h10
  by_cases hp4 : (n + 4).Prime
  · exact witness_of_prime_shift (k := 4) (by norm_num) (by omega) hp4
  by_cases hp6 : (n + 6).Prime
  · exact witness_of_prime_shift (k := 6) (by norm_num) (by omega) hp6
  by_cases hp8 : (n + 8).Prime
  · exact witness_of_prime_shift (k := 8) (by norm_num) (by omega) hp8
  rcases mod_ten_eq_three_cases h10 with h3 | h13_23
  · exact hn1 h3 hp4 hp8
  · exact hn2 h13_23 hp4 hp6 hp8

end OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1
