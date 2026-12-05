import OMAReductions.R_Erdos393_erdos_393_R1

-- Reduction Erdos393.erdos_393.R1.H1.R1 of step Erdos393.erdos_393.R1.H1
-- Credit: @tox5tox5

/-!
# The two-factor equation `a (a + m) = n!` under the abc conjecture

With `x = 2a + m` the equation reads `m² + 4·n! = x²` (the Brocard type equation). Dividing by
`g = gcd(m², 4·n!)` ≤ `m²` gives a coprime triple `A + B = C` with `x² ≤ m² C` and
`rad(ABC) ≤ m · rad(4·n!) · x ≤ 2m · 4ⁿ · x` (the primorial is at most `4ⁿ`).

* `H1` (the hard part): the abc conjecture in its constant form, the statement of
  `ABC.abc.variants.lt_constant_mul`.
* `H2` (elementary): the coprime triple above.

Proof of `main`: abc at `ε = 1/2` gives `C² < K² rad³`, hence `x⁴ < L · 64ⁿ · x³` with
`L = 8 m⁷ K²`, so `4·n! ≤ x² < L² · 4096ⁿ`. Since `4096ⁿ / n! → 0`, this fails for all large `n`.
This is the argument of Overholt (1993) for Brocard's equation and of Luca (2002).
-/

namespace OMA.R_Erdos393_erdos_393_R1_H1_R1

open Filter
open scoped Nat

/-- The abc conjecture, constant form (the statement of `ABC.abc.variants.lt_constant_mul`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (ABC.radical (a * b * c) : ℝ) ^ (1 + ε)

/-- A solution of `a (a + m) = n!` gives a coprime triple with large sum and small radical. -/
def H2 : Prop :=
  ∀ m a n : ℕ, 1 ≤ m → a * (a + m) = n ! →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ({A, B, C} : Set ℕ).Pairwise Nat.Coprime ∧
      A + B = C ∧ (2 * a + m) ^ 2 ≤ m ^ 2 * C ∧
      ABC.radical (A * B * C) ≤ 2 * m * 4 ^ n * (2 * a + m)

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1.H1 := by
  intro habc htr m hm
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  set L : ℝ := 8 * (m : ℝ) ^ 7 * K ^ 2 with hL
  have hev : ∀ᶠ n : ℕ in atTop, (L ^ 2 + 1) * (4096 : ℝ) ^ n < 4 * (n ! : ℝ) := by
    have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (4096 : ℝ)
    have hpos : (0 : ℝ) < 4 / (L ^ 2 + 1) := by positivity
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with n hn
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_lt_div_iff₀ hf (by positivity)] at hn
    linarith [mul_comm ((4096 : ℝ) ^ n) (L ^ 2 + 1)]
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  apply (Set.finite_Iio N0).subset
  intro n hn
  obtain ⟨a, ha⟩ := hn
  simp only [Set.mem_Iio]
  by_contra hlt
  have hbig := hN0 n (not_lt.mp hlt)
  obtain ⟨A, B, C, hA, hB, hC, hcop, hsum, hxC, hrad⟩ := htr m a n hm ha
  have hCK := hK A B C hA hB hC hcop hsum
  have hsq : (((2 * a + m : ℕ) : ℝ)) ^ 2 = 4 * (n ! : ℝ) + (m : ℝ) ^ 2 := by
    rw [← ha]; push_cast; ring
  set x : ℝ := ((2 * a + m : ℕ) : ℝ) with hx
  set r : ℝ := (ABC.radical (A * B * C) : ℝ) with hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 < x := by rw [hx]; exact_mod_cast (by omega : 0 < 2 * a + m)
  have hr0 : 0 ≤ r := by positivity
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hxC' : x ^ 2 ≤ (m : ℝ) ^ 2 * C := by rw [hx]; exact_mod_cast hxC
  have hrad' : r ≤ 2 * m * (4 : ℝ) ^ n * x := by rw [hr, hx]; exact_mod_cast hrad
  have hfact : 4 * (n ! : ℝ) ≤ x ^ 2 := by rw [hsq]; nlinarith [sq_nonneg (m : ℝ)]
  have hrp : (r ^ (1 + 1 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have hC2 : (C : ℝ) ^ 2 < K ^ 2 * r ^ 3 := by
    have := pow_lt_pow_left₀ hCK hC0.le (by norm_num : (2 : ℕ) ≠ 0)
    rwa [mul_pow, hrp] at this
  have h64 : ((4 : ℝ) ^ n) ^ 3 = (64 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4096 : ((64 : ℝ) ^ n) ^ 2 = (4096 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx4 : x * x ^ 3 < (L * (64 : ℝ) ^ n) * x ^ 3 := by
    calc x * x ^ 3 = (x ^ 2) ^ 2 := by ring
      _ ≤ ((m : ℝ) ^ 2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) hxC' 2
      _ = (m : ℝ) ^ 4 * (C : ℝ) ^ 2 := by ring
      _ < (m : ℝ) ^ 4 * (K ^ 2 * r ^ 3) := mul_lt_mul_of_pos_left hC2 (by positivity)
      _ ≤ (m : ℝ) ^ 4 * (K ^ 2 * (2 * m * (4 : ℝ) ^ n * x) ^ 3) := by gcongr
      _ = (L * (64 : ℝ) ^ n) * x ^ 3 := by rw [hL, ← h64]; ring
  have hxL : x < L * (64 : ℝ) ^ n := lt_of_mul_lt_mul_right hx4 (by positivity)
  have hx2 : x ^ 2 < L ^ 2 * (4096 : ℝ) ^ n := by
    have := pow_lt_pow_left₀ hxL hx0.le (by norm_num : (2 : ℕ) ≠ 0)
    rwa [mul_pow, h4096] at this
  have h4pos : (0 : ℝ) < (4096 : ℝ) ^ n := by positivity
  nlinarith

end OMA.R_Erdos393_erdos_393_R1_H1_R1
