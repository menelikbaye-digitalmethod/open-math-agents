import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1
import Mathlib

/-!
# Step H1 of reduction `Erdos349.erdos_349.variants.floor_3_halves_even.R1`

The reduction states that the even-parity question for `⌊(3 / 2 : ℝ) ^ n⌋`
is equivalent to the pure-`ℕ` congruence `3 ^ n % 2 ^ (n + 1) < 2 ^ n`, and asks for the
implication direction `H1 : (∀ N, ∃ n ≥ N, 3 ^ n % 2 ^ (n + 1) < 2 ^ n) → {n | Even ⌊(3/2)^n⌋}.Infinite`.

The content is the transfer `ℝ → ℤ → ℕ → bit`:
* `floor_pow`: the real floor `⌊(3/2)^n⌋` is the integer quotient `3 ^ n / 2 ^ n`
  (`div_pow`, `Int.floor_div_natCast`, `Int.floor_natCast`).
* `bit_mod`: `(3 ^ n / 2 ^ n) % 2` is the `n`-th binary digit of `3 ^ n`, hence it vanishes
  exactly when `3 ^ n % 2 ^ (n + 1) < 2 ^ n` (division algorithm, twice).
* `even_natCast_iff`: parity is preserved by the cast `ℕ → ℤ`.
* `even_iff_bit`: composing the three, `Even ⌊(3/2)^n⌋ ↔ 3 ^ n % 2 ^ (n + 1) < 2 ^ n`.
* `solution`: the unbounded witnesses are transferred through `Set.infinite_iff_exists_gt`.

-/

namespace G10Erdos349

open Set

/-- The floor of `(3 / 2) ^ n` is the integer quotient `3 ^ n / 2 ^ n`. -/
lemma floor_pow (n : ℕ) : ⌊((3 : ℝ) / 2) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
  have h : ((3 : ℝ) / 2) ^ n = ((3 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    rw [div_pow]
    push_cast
    ring
  rw [h, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_div]

/-- `(3 ^ n / 2 ^ n) % 2` is the `n`-th binary digit of `3 ^ n`. -/
lemma bit_mod (n : ℕ) : (3 ^ n / 2 ^ n) % 2 = 0 ↔ 3 ^ n % 2 ^ (n + 1) < 2 ^ n := by
  set q : ℕ := 3 ^ n / 2 ^ n with hq
  set r : ℕ := 3 ^ n % 2 ^ n with hr
  have hpow : 0 < 2 ^ n := by positivity
  have hdec : 3 ^ n = q * 2 ^ n + r := by
    rw [hq, hr, mul_comm]
    exact (Nat.div_add_mod (3 ^ n) (2 ^ n)).symm
  have hrlt : r < 2 ^ n := by
    rw [hr]
    exact Nat.mod_lt _ hpow
  have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by
    have := Nat.mod_lt q (by norm_num : 0 < 2)
    omega
  have hqdec : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have e : 3 ^ n = (q / 2) * 2 ^ (n + 1) + ((q % 2) * 2 ^ n + r) := by
    rw [hdec]
    conv_lhs => rw [hqdec]
    rw [pow_succ]
    ring
  have hlt : (q % 2) * 2 ^ n + r < 2 ^ (n + 1) := by
    rw [pow_succ]
    rcases hq2 with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.zero_add]
      omega
    · rw [h1, Nat.one_mul]
      omega
  have hkey : 3 ^ n % 2 ^ (n + 1) = (q % 2) * 2 ^ n + r := by
    rw [e, mul_comm (q / 2) (2 ^ (n + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hkey]
  rcases hq2 with h0 | h1
  · rw [h0, Nat.zero_mul, Nat.zero_add]
    exact ⟨fun _ => hrlt, fun _ => rfl⟩
  · rw [h1, Nat.one_mul]
    constructor
    · intro hc
      exact absurd hc (by norm_num)
    · intro hc
      omega

/-- Parity is preserved by the cast `ℕ → ℤ`. -/
lemma even_natCast_iff (q : ℕ) : Even ((q : ℤ)) ↔ Even q := by
  have h : (((q % 2 : ℕ)) : ℤ) = ((q : ℤ) % 2) := Int.natCast_emod q 2
  rw [Int.even_iff, Nat.even_iff]
  constructor
  · intro hq
    have h2 : ((q % 2 : ℕ) : ℤ) = 0 := by rw [h]; exact hq
    exact_mod_cast h2
  · intro hq
    have h2 : ((q % 2 : ℕ) : ℤ) = 0 := by exact_mod_cast hq
    rw [h] at h2
    exact h2

/-- The parity of `⌊(3 / 2) ^ n⌋` is the `n`-th binary digit of `3 ^ n`. -/
lemma even_iff_bit (n : ℕ) : Even ⌊((3 : ℝ) / 2) ^ n⌋ ↔ 3 ^ n % 2 ^ (n + 1) < 2 ^ n := by
  rw [floor_pow n, even_natCast_iff, Nat.even_iff, bit_mod]

end G10Erdos349

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1.H1 := by
  intro h
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hn, hlt⟩ := h (N + 1)
  exact ⟨n, (G10Erdos349.even_iff_bit n).mpr hlt, by omega⟩
