import OMAStatements.S_oeis_a382055
import Mathlib

/-!
Reduction oeis-a382055.R1 of A382055: for n ≥ 3, no m ≥ 1 has m(m+1) with base-n digits
1, ..., n-2 (each once) exactly when n ≡ 3 (mod 4).

Proved here: the direction n ≡ 3 (mod 4) → no such m. Write n = 4t+3. The digit sum is
(n-2)(n-1)/2 = (4t+1)(2t+1), which is odd, and m(m+1) is congruent to its base-n digit sum
modulo n-1 = 4t+2, hence modulo 2. But m(m+1) is even, a contradiction.

Left open (H1, H2, H3, one per residue class 0, 1, 2 mod 4): the existence direction, that for every n ≥ 3 with n ≢ 3 (mod 4) some m ≥ 1 is good.
-/

namespace OMA.R_oeis_a382055_R1

open OMA.S_oeis_a382055

/-- Existence for n ≡ 0 (mod 4). -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n % 4 = 0 → ∃ m : ℕ, 1 ≤ m ∧ OMA.S_oeis_a382055.Good n m

/-- Existence for n ≡ 1 (mod 4). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n % 4 = 1 → ∃ m : ℕ, 1 ≤ m ∧ OMA.S_oeis_a382055.Good n m

/-- Existence for n ≡ 2 (mod 4). -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → n % 4 = 2 → ∃ m : ℕ, 1 ≤ m ∧ OMA.S_oeis_a382055.Good n m

lemma sum_range'_two (k : ℕ) : 2 * (List.range' 1 k).sum = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range'_concat, List.sum_append]
    simp only [List.sum_cons, List.sum_nil]
    nlinarith [ih]

lemma no_good (n : ℕ) (hn : n % 4 = 3) (m : ℕ) : ¬ Good n m := by
  intro h
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 3 := ⟨n / 4, by omega⟩
  have hsum := h.sum_eq
  have hb : (4 * t + 3) % (4 * t + 3 - 1) = 1 := by
    rw [show 4 * t + 3 - 1 = 4 * t + 2 by omega,
      show 4 * t + 3 = (4 * t + 2) + 1 by ring, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hmod := Nat.modEq_digits_sum (4 * t + 3 - 1) (4 * t + 3) hb (m * (m + 1))
  rw [hsum, show 4 * t + 3 - 1 = 4 * t + 2 by omega,
    show 4 * t + 3 - 2 = 4 * t + 1 by omega] at hmod
  have h2 := Nat.ModEq.of_dvd (⟨2 * t + 1, by ring⟩ : 2 ∣ 4 * t + 2) hmod
  have hS := sum_range'_two (4 * t + 1)
  have hS' : (List.range' 1 (4 * t + 1)).sum = (4 * t + 1) * (2 * t + 1) := by nlinarith
  rw [hS'] at h2
  have hodd : Odd ((4 * t + 1) * (2 * t + 1)) :=
    Nat.odd_mul.mpr ⟨⟨2 * t, by ring⟩, ⟨t, by ring⟩⟩
  obtain ⟨e, he⟩ := Nat.even_mul_succ_self m
  obtain ⟨s, hs⟩ := hodd
  unfold Nat.ModEq at h2
  rw [he, hs] at h2
  omega


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a382055.main := by
  intro h1 h2 h3 n hn
  constructor
  · intro hno
    by_contra hne
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
    rcases this with h | h | h
    · exact hno (h1 n hn h)
    · exact hno (h2 n hn h)
    · exact hno (h3 n hn h)
  · rintro h4 ⟨m, _, hg⟩
    exact no_good n h4 m hg

end OMA.R_oeis_a382055_R1
