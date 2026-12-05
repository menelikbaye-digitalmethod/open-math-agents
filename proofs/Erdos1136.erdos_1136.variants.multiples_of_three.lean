import FormalConjectures.ErdosProblems.«1136»

/-! Multiplication by three identifies the multiples below `n` with the natural numbers
below `⌈n / 3⌉`. Dividing their count by `n` gives the density in the limit. -/

open Set

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  constructor
  · intro a ha b hb k h
    exact absurd (Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_add ha hb)) (by decide)
  have multiples (n : ℕ) : (3 * ·) '' Iio ⌈(n : ℝ) / 3⌉₊ = {m : ℕ | 3 ∣ m} ∩ Iio n := by
    ext m
    simp [Nat.lt_ceil, lt_div_iff₀, dvd_def]
    norm_cast
    grind
  simpa [HasDensity, partialDensity, ← multiples, ncard_image_of_injective _
    (mul_right_injective₀ (by decide : (3 : ℕ) ≠ 0)), div_eq_inv_mul, Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (a := (1 / 3 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
