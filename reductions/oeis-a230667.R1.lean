import OMAStatements.S_oeis_a230667

/-!
# Base-2 Fermat pseudoprime mod-20 reduction for 6 consecutive odd terms (OEIS A230667)

Reduces `OMA.S_oeis_a230667.main` by:
1. Proving that any `Good x` with `5 < x` and `5 ∣ x` satisfies `x % 20 = 5` (since `ord_5(2) = 4`).
2. Eliminating `m % 5 = 0` unconditionally for all `m ≥ 17` (as `m` and `m + 10` cannot both be
   `≡ 5 (mod 20)`), and restricting `m % 20` to `{1, 3, 17, 19}`.
3. Exhaustively ruling out all `m ≤ 15` (`Odd m`).
4. Splitting `17 ≤ m` into `m % 20 ∈ {1, 19}` (`H1`) and `m % 20 ∈ {3, 17}` (`H2`).
-/

namespace OMA.R_oeis_a230667_R1

open OMA.S_oeis_a230667

private instance (m : ℕ) : Decidable (Good m) :=
  inferInstanceAs (Decidable (m.Prime ∨ (1 < m ∧ 2 ^ (m - 1) % m = 1)))

private lemma two_pow_mod_five_eq_one {a : ℕ} (ha : 2 ^ a % 5 = 1) : 4 ∣ a := by
  have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have hpow : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [hpow] at ha
  have hr : a % 4 < 4 := Nat.mod_lt a (by decide)
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h | h | h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · rw [h] at ha; norm_num at ha
  · rw [h] at ha; norm_num at ha
  · rw [h] at ha; norm_num at ha

private lemma good_five_mul {x : ℕ} (hx5 : 5 < x) (hdvd : 5 ∣ x) (hodd : Odd x) (hg : Good x) :
    x % 20 = 5 := by
  rcases hg with hp | ⟨_, hmod⟩
  · exfalso
    have h5 : 5 = x := (Nat.Prime.dvd_iff_eq hp (by decide)).mp hdvd |>.symm
    omega
  · have h5 : 2 ^ (x - 1) % 5 = 1 := by
      have := Nat.mod_mod_of_dvd (2 ^ (x - 1)) hdvd
      rw [hmod] at this
      simpa using this.symm
    have h4 : 4 ∣ x - 1 := two_pow_mod_five_eq_one h5
    obtain ⟨k, hk⟩ := hodd
    omega

/-- Residue classes `m % 20 ∈ {1, 19}` for `17 ≤ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 17 ≤ m → (m % 20 = 1 ∨ m % 20 = 19) → ¬ ∀ i : ℕ, i < 6 → Good (m + 2 * i)

/-- Residue classes `m % 20 ∈ {3, 17}` for `17 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 17 ≤ m → (m % 20 = 3 ∨ m % 20 = 17) → ¬ ∀ i : ℕ, i < 6 → Good (m + 2 * i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230667.main := by
  intro h1 h2
  rintro ⟨m, hm_odd, hm_good⟩
  by_cases hm15 : m ≤ 15
  · have hfin : ∀ k : ℕ, k ≤ 15 → Odd k → ¬ ∀ i : ℕ, i < 6 → Good (k + 2 * i) := by decide
    exact hfin m hm15 hm_odd hm_good
  · have hm17 : 17 ≤ m := by
      obtain ⟨k, rfl⟩ := hm_odd
      omega
    have hm5 : m % 5 ≠ 0 := by
      intro h0
      have h5_0 : 5 ∣ m := Nat.dvd_of_mod_eq_zero h0
      have h5_10 : 5 ∣ m + 10 := by omega
      have hg0 : m % 20 = 5 := good_five_mul (by omega) h5_0 hm_odd (hm_good 0 (by decide))
      have hg10 : (m + 10) % 20 = 5 :=
        good_five_mul (by omega) h5_10 (by obtain ⟨k, rfl⟩ := hm_odd; exact ⟨k + 5, by ring⟩)
          (hm_good 5 (by decide))
      omega
    obtain ⟨k, hk⟩ := hm_odd
    have hm10 : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by omega
    rcases hm10 with h | h | h | h
    · have hg4 : (m + 4) % 20 = 5 :=
        good_five_mul (by omega) (by omega) ⟨k + 2, by omega⟩ (hm_good 2 (by decide))
      exact h1 m hm17 (Or.inl (by omega)) hm_good
    · have hg2 : (m + 2) % 20 = 5 :=
        good_five_mul (by omega) (by omega) ⟨k + 1, by omega⟩ (hm_good 1 (by decide))
      exact h2 m hm17 (Or.inl (by omega)) hm_good
    · have hg8 : (m + 8) % 20 = 5 :=
        good_five_mul (by omega) (by omega) ⟨k + 4, by omega⟩ (hm_good 4 (by decide))
      exact h2 m hm17 (Or.inr (by omega)) hm_good
    · have hg6 : (m + 6) % 20 = 5 :=
        good_five_mul (by omega) (by omega) ⟨k + 3, by omega⟩ (hm_good 3 (by decide))
      exact h1 m hm17 (Or.inr (by omega)) hm_good

end OMA.R_oeis_a230667_R1
