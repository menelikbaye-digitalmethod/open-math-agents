import OMAReductions.R_oeis_a361831_R1
import Mathlib

/-!
# Final-digit boundary for A361831

Credit: @wesleyfei1.

The digit sum bounds give the smallest possible integer ending in a digit
at most seven. At minimal width, digit sums congruent to eight have no
non-nine candidate, and those congruent to seven have only the explicit
frontier 10^(d+1)-3. The only remaining final-eight candidates are twice
a power of three.
-/

namespace OMA.R_oeis_a361831_R1_H1_R1

open OMA.S_oeis_a361831

lemma digit_sum_step {m : ℕ} (hm : m ≠ 0) :
    (Nat.digits 10 m).sum = m % 10 + (Nat.digits 10 (m / 10)).sum := by
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm, List.sum_cons]

lemma prefix_bound (d r m : ℕ) (hr : r ≤ 9) (hm : m < (r + 1) * 10 ^ d) :
    (Nat.digits 10 m).sum ≤ 9 * d + r ∧
      ((Nat.digits 10 m).sum = 9 * d + r → m + 1 = (r + 1) * 10 ^ d) := by
  induction d generalizing m with
  | zero =>
      simp only [pow_zero, mul_one, mul_zero, zero_add] at hm ⊢
      by_cases hz : m = 0
      · subst m
        simp
        omega
      · rw [Nat.digits_of_lt 10 m hz (by omega)]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        omega
  | succ d ih =>
      have hpow : (r + 1) * 10 ^ (d + 1) = (r + 1) * 10 ^ d * 10 := by ring
      have hmod := Nat.mod_add_div m 10
      have hlow := Nat.mod_lt m (by decide : 0 < 10)
      have hquot : m / 10 < (r + 1) * 10 ^ d := by omega
      obtain ⟨hb, he⟩ := ih (m / 10) hquot
      by_cases hz : m = 0
      · subst m
        simp
        omega
      rw [digit_sum_step hz]
      refine ⟨by omega, fun h => ?_⟩
      have hq := he (by omega)
      omega

lemma prefix_lower (d r m : ℕ) (hr : r ≤ 9) (hs : 9 * d + r ≤ (Nat.digits 10 m).sum) :
    (r + 1) * 10 ^ d ≤ m + 1 := by
  by_contra! hlt
  have hb := prefix_bound d r m hr (by omega)
  have := hb.2 (by omega)
  omega

/-- Lowest possible integer of the given digit sum whose final digit is at most 7. -/
theorem last_at_most_seven (d r m : ℕ) (hr : r ≤ 9) (hm : m ≠ 0)
    (hs : (Nat.digits 10 m).sum = 9 * d + r + 7) (he : m % 10 ≤ 7) :
    10 * ((r + 1) * 10 ^ d - 1) + 7 ≤ m := by
  have hstep := digit_sum_step hm
  have hdecomp := Nat.mod_add_div m 10
  have hpos : 0 < (r + 1) * 10 ^ d := by positivity
  have hq := prefix_lower d r (m / 10) hr (by omega)
  by_cases h : m / 10 < (r + 1) * 10 ^ d
  · have hb := (prefix_bound d r (m / 10) hr h).1
    omega
  · omega

theorem ending_eight_requires_nine (m i p : ℕ) (hp : p.Prime)
    (hm : m = 3 ^ i * p) (hs : 25 < (Nat.digits 10 m).sum) (he : m % 10 = 8) :
    p = 2 ∧ 9 ∣ (Nat.digits 10 m).sum := by
  have h2 : 2 ∣ m := by omega
  rw [hm] at h2
  have h2p : 2 ∣ p := (Nat.prime_two.dvd_mul.mp h2).resolve_left fun h =>
    (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  subst p
  refine ⟨rfl, ?_⟩
  have hi : 2 ≤ i := by
    by_contra! h
    have hsmall : m < 100 := by interval_cases i <;> norm_num at hm <;> omega
    have hbound := (prefix_bound 2 0 m (by decide) (by simpa using hsmall)).1
    omega
  have h9 : 9 ∣ m := by
    rw [hm]
    exact dvd_mul_of_dvd_left (show (3 : ℕ) ^ 2 ∣ 3 ^ i from pow_dvd_pow 3 hi) _
  rw [Nat.dvd_iff_mod_eq_zero] at h9 ⊢
  have hmod := Nat.modEq_nine_digits_sum m
  change m % 9 = (Nat.digits 10 m).sum % 9 at hmod
  exact hmod.symm.trans h9

/-- In the two hardest near-full digit classes, at minimal width there is
at most one non-9 candidate. For residue eight there is none. -/
theorem minimal_width_frontier (d r m i p : ℕ) (hr : r = 7 ∨ r = 8) (hp : p.Prime)
    (hm : m = 3 ^ i * p) (hn : 25 < 9 * d + r)
    (hs : (Nat.digits 10 m).sum = 9 * d + r) (hlen : m < 10 ^ (d + 1)) :
    m % 10 = 9 ∨ (r = 7 ∧ m = 10 ^ (d + 1) - 3) := by
  by_cases he : m % 10 = 9
  · exact Or.inl he
  have h8 : m % 10 ≠ 8 := by
    intro he8
    have h9 := (ending_eight_requires_nine m i p hp hm (by omega) he8).2
    rw [hs] at h9
    omega
  have h7 : m % 10 ≤ 7 := by omega
  have hm0 : m ≠ 0 := by rw [hm]; exact Nat.mul_ne_zero (by positivity) hp.ne_zero
  have hpow : 0 < (10 : ℕ) ^ d := by positivity
  rw [pow_succ] at hlen ⊢
  rcases hr with rfl | rfl
  · have hl := last_at_most_seven d 0 m (by decide) hm0 (by omega) h7
    simp only [zero_add, one_mul] at hl
    exact Or.inr ⟨rfl, by omega⟩
  · have hl := last_at_most_seven d 1 m (by decide) hm0 (by omega) h7
    have hpow' : 2 ≤ (10 : ℕ) ^ d := by
      have hd : d ≠ 0 := by omega
      have := Nat.one_lt_pow hd (by decide : 1 < 10)
      omega
    omega

/-- The sole minimal-width boundary in the class seven modulo nine. -/
def H1 : Prop := ∀ d : ℕ, 25 < 9 * d + 7 →
  ¬ IsFirst (9 * d + 7) (10 ^ (d + 1) - 3)

/-- Longer-width candidates in the two near-full residue classes. -/
def H2 : Prop := ∀ n m : ℕ, 25 < n → (n % 9 = 7 ∨ n % 9 = 8) →
  10 ^ (n / 9 + 1) ≤ m → m % 10 ≤ 7 → ¬ IsFirst n m

/-- Candidates above the exact numerical cutoff in the other residues. -/
def H3 : Prop := ∀ n m : ℕ, 25 < n → n % 9 ≤ 6 →
  10 * ((((n - 7) % 9) + 1) * 10 ^ ((n - 7) / 9) - 1) + 7 ≤ m →
  m % 10 ≤ 7 → ¬ IsFirst n m

/-- An even term ending eight must have this prime-power form. -/
def H4 : Prop := ∀ i n : ℕ, 25 < n → 9 ∣ n → (3 ^ i * 2) % 10 = 8 →
  ¬ IsFirst n (3 ^ i * 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a361831_R1.H1 := by
  intro h1 h2 h3 h4 n m hn hm
  by_contra h9
  obtain ⟨i, p, hp, heq⟩ := hm.1
  have hs := hm.2.1
  have h8 : m % 10 ≠ 8 := by
    intro he8
    obtain ⟨hp2, hn9⟩ := ending_eight_requires_nine m i p hp heq (by omega) he8
    rw [hs] at hn9
    subst p
    exact h4 i n hn hn9 (heq ▸ he8) (heq ▸ hm)
  have h7 : m % 10 ≤ 7 := by omega
  by_cases hr : n % 9 = 7 ∨ n % 9 = 8
  · by_cases hlen : m < 10 ^ (n / 9 + 1)
    · have hd : 9 * (n / 9) + n % 9 = n := by omega
      rcases minimal_width_frontier (n / 9) (n % 9) m i p hr hp heq
        (by omega) (by omega) hlen with he | ⟨hr7, he⟩
      · exact h9 he
      · have hn7 : 9 * (n / 9) + 7 = n := by omega
        exact h1 (n / 9) (by omega) (by simpa only [hn7, ← he] using hm)
    · exact h2 n m hn hr (by omega) h7 hm
  · have hm0 : m ≠ 0 := by rw [heq]; exact Nat.mul_ne_zero (by positivity) hp.ne_zero
    have hbound := last_at_most_seven ((n - 7) / 9) ((n - 7) % 9) m (by omega)
      hm0 (by omega) h7
    exact h3 n m hn (by omega) hbound h7 hm

end OMA.R_oeis_a361831_R1_H1_R1
