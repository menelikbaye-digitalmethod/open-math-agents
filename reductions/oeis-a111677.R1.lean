import OMAStatements.S_oeis_a111677

/-!
# Reduction of A111677 (concatenations `k ‖ (2n - 1)` that are prime)

If `n ≡ 3 (mod 5)` then `5 ∣ 2n - 1`, and since `5 ∣ 10^L` for the digit length `L ≥ 1` of
`2n - 1`, every concatenation `k * 10^L + (2n - 1)` is a multiple of `5` larger than `5`,
so `a(n) = 0`. The converse (some concatenation is prime when `n ≢ 3 (mod 5)`) is split
into the residue classes `n ≡ 0, 1` and `n ≡ 2, 4 (mod 5)`.
-/

namespace OMA.R_oeis_a111677_R1

open OMA.S_oeis_a111677

/-- For `n ≡ 0, 1 (mod 5)` some `k ‖ (2n - 1)` with `1 ≤ k < 2n - 1` is prime. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 5 = 0 ∨ n % 5 = 1) →
    ∃ k : ℕ, 1 ≤ k ∧ k < 2 * n - 1 ∧ (concat k (2 * n - 1)).Prime

/-- For `n ≡ 2, 4 (mod 5)` some `k ‖ (2n - 1)` with `1 ≤ k < 2n - 1` is prime. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 5 = 2 ∨ n % 5 = 4) →
    ∃ k : ℕ, 1 ≤ k ∧ k < 2 * n - 1 ∧ (concat k (2 * n - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111677.main := by
  intro h1 h2 n hn
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    by_contra h3
    have key : ∃ k : ℕ, 1 ≤ k ∧ k < 2 * n - 1 ∧ (concat k (2 * n - 1)).Prime := by
      rcases (by omega : (n % 5 = 0 ∨ n % 5 = 1) ∨ (n % 5 = 2 ∨ n % 5 = 4)) with hc | hc
      · exact h1 n hn hc
      · exact h2 n hn hc
    obtain ⟨k, hk1, hk2, hp⟩ := key
    exact h (Finset.mem_Ico.mpr ⟨hk1, hk2⟩) hp
  · intro h3 k hk hp
    have hm5 : 5 ∣ 2 * n - 1 := by omega
    have hL : (Nat.digits 10 (2 * n - 1)).length ≠ 0 := by
      rw [Ne, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]; omega
    have h10 : 5 ∣ 10 ^ (Nat.digits 10 (2 * n - 1)).length :=
      dvd_pow (by norm_num : 5 ∣ 10) hL
    have h5 : 5 ∣ concat k (2 * n - 1) := by
      unfold concat
      exact dvd_add (Dvd.dvd.mul_left h10 k) hm5
    have hge : 10 ≤ concat k (2 * n - 1) := by
      unfold concat
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have : 10 ≤ 10 ^ (Nat.digits 10 (2 * n - 1)).length :=
        Nat.le_self_pow hL 10
      nlinarith
    rcases hp.eq_one_or_self_of_dvd 5 h5 with h | h
    · omega
    · omega

end OMA.R_oeis_a111677_R1
