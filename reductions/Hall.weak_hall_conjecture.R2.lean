import FormalConjectures.Wikipedia.Hall

-- Reduction Hall.weak_hall_conjecture.R2 of Hall's conjecture — weak hall conjecture
-- Credit: @tox5tox5

/-!
# The weak Hall conjecture from the abc conjecture

For `x, y ∈ ℤ` with `y² ≠ x³` put `k = y² - x³`. We show `|k| > C |x|^(1/2 - ε)`.

* If `|x|³ ≤ |k|` (this covers `x ≤ 0` and `y = 0`), the bound is trivial for `C < 1`.
* Otherwise `x > 0`, `y ≠ 0` and `y² < 2 x³`. Divide `x³`, `y²` and `|k|` by `g = gcd (x³, y²)`:
  this gives a coprime triple `a + b = c` with `x³ ≤ g c`, and since `a ∣ x³` and `b ∣ y²` (or the other
  way round), `g · rad (a b c) ≤ x · |y| · |k|`. abc with exponent `q = 1 + ε'` gives
  `x³ ≤ g c < g K rad^q ≤ K (g rad)^q ≤ K (x |y| |k|)^q`. Squaring and `y² ≤ 2 x³`:
  `x⁶ < K² (2 x⁵ k²)^q`. If `|k| ≤ C x^(1/2 - ε)`, the right side is at most
  `K² (2C²)^q x^((6 - 2ε) q) ≤ K² · 2C² · x⁶` once `(6 - 2ε)(1 + ε') ≤ 6`, which holds for
  `ε' = min ε 1 / 3`. With `C = 1 / (2 (|K| + 1))` this is less than `x⁶`: contradiction.

* `H1` (the hard part): the abc conjecture in its constant form. This is the statement of
  `ABC.abc.variants.lt_constant_mul`, with the radical written out as the product of the prime
  factors.
* `H2` (elementary): the gcd step above, the coprime triple attached to `(x, y)`.

Remark. `R1` of this problem reduces it to the original Hall conjecture with exponent `1/2`, which is
believed to be false (Danilov's and Elkies' examples push the constant down; the conjectured truth
is only the weak form). This reduction instead hangs the weak form on abc.
-/

namespace OMA.R_Hall_weak_hall_conjecture_R2

/-- The abc conjecture, constant form (the statement of `ABC.abc.variants.lt_constant_mul`, with
the radical written out). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

/-- Dividing `x³`, `y²` and `|y² - x³|` by `g = gcd (x³, y²)` gives a coprime triple `a + b = c`
with `x³ ≤ g c` and `g · rad (a b c) ≤ x y |y² - x³|`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → y ^ 2 ≠ x ^ 3 →
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ x ^ 3 ≤ g * c ∧
      g * ∏ p ∈ (a * b * c).primeFactors, p ≤ x * y * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs

/-- The trivial range: `|x|³ ≤ |k|`. -/
lemma trivial_case {C e x k : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (he : e ≤ 3)
    (hx : x = 0 ∨ 1 ≤ |x|) (hk1 : 1 ≤ |k|) (hk : |x| ^ 3 ≤ |k|) : C * |x| ^ e < |k| := by
  rcases hx with rfl | hx
  · rw [abs_zero]
    have h1 : (0 : ℝ) ^ e ≤ 1 := Real.zero_rpow_le_one e
    have h0 : 0 ≤ (0 : ℝ) ^ e := Real.rpow_nonneg le_rfl e
    nlinarith
  · have h1 : |x| ^ e ≤ |x| ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
    rw [Real.rpow_natCast] at h1
    have hpos : 0 < |x| ^ e := Real.rpow_pos_of_pos (by linarith) e
    nlinarith

/-- The analytic core: abc for the triple, `y² ≤ 2 x³` and `(5 + 2e) q ≤ 6` force
`|k| > C x^e`. -/
lemma core {K q e C X Y k g c R : ℝ} (hX : 1 ≤ X) (hY : 0 ≤ Y) (hk : 0 ≤ k) (hg : 1 ≤ g)
    (hR : 0 ≤ R) (hq : 1 ≤ q) (habc : c < K * R ^ q) (hXc : X ^ 3 ≤ g * c)
    (hgR : g * R ≤ X * Y * k) (hY2 : Y ^ 2 ≤ 2 * X ^ 3) (hexp : (5 + 2 * e) * q ≤ 6)
    (hC : C = 1 / (2 * (|K| + 1))) : C * X ^ e < k := by
  by_contra hle
  push Not at hle
  have hX0 : 0 < X := by linarith
  have hg0 : 0 < g := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hX3 : 0 < X ^ 3 := by positivity
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hRq : 0 ≤ R ^ q := Real.rpow_nonneg hR q
  have hK : 0 < K := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hRq]
  have hgq : g ≤ g ^ q := by
    have := Real.rpow_le_rpow_of_exponent_le hg hq
    rwa [Real.rpow_one] at this
  have hP : 0 ≤ X * Y * k := by positivity
  have s1 : X ^ 3 < K * (X * Y * k) ^ q := by
    calc X ^ 3 ≤ g * c := hXc
      _ < g * (K * R ^ q) := mul_lt_mul_of_pos_left habc hg0
      _ = K * (g * R ^ q) := by ring
      _ ≤ K * (g ^ q * R ^ q) := by gcongr
      _ = K * (g * R) ^ q := by rw [Real.mul_rpow hg0.le hR]
      _ ≤ K * (X * Y * k) ^ q := by gcongr
  have s2 : X ^ 6 < K ^ 2 * ((X * Y * k) ^ 2) ^ q := by
    have h := pow_lt_pow_left₀ s1 hX3.le two_ne_zero
    have e1 : ((X * Y * k) ^ q) ^ 2 = ((X * Y * k) ^ 2) ^ q := by
      rw [← Real.rpow_mul_natCast hP, ← Real.rpow_natCast_mul hP]
      congr 1
      ring
    calc X ^ 6 = (X ^ 3) ^ 2 := by ring
      _ < (K * (X * Y * k) ^ q) ^ 2 := h
      _ = K ^ 2 * ((X * Y * k) ^ 2) ^ q := by rw [mul_pow, e1]
  have hXe0 : 0 ≤ X ^ e := Real.rpow_nonneg hX0.le e
  have hk2 : k ^ 2 ≤ (C * X ^ e) ^ 2 := pow_le_pow_left₀ hk hle 2
  have hpow : X ^ (5 + 2 * e) = X ^ 5 * (X ^ e) ^ 2 := by
    have h52 : (5 + 2 * e : ℝ) = ((5 : ℕ) : ℝ) + e * ((2 : ℕ) : ℝ) := by push_cast; ring
    rw [h52, Real.rpow_add hX0, Real.rpow_natCast, Real.rpow_mul_natCast hX0.le]
  have s3 : (X * Y * k) ^ 2 ≤ 2 * C ^ 2 * X ^ (5 + 2 * e) := by
    calc (X * Y * k) ^ 2 = X ^ 2 * Y ^ 2 * k ^ 2 := by ring
      _ ≤ X ^ 2 * (2 * X ^ 3) * (C * X ^ e) ^ 2 := by gcongr
      _ = 2 * C ^ 2 * (X ^ 5 * (X ^ e) ^ 2) := by ring
      _ = 2 * C ^ 2 * X ^ (5 + 2 * e) := by rw [hpow]
  have hA : 0 < |K| + 1 := by positivity
  have hC0 : 0 < C := by rw [hC]; positivity
  have hC' : C * (|K| + 1) = 1 / 2 := by
    rw [hC, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
    ring
  have hb0 : 0 < 2 * C ^ 2 := by positivity
  have hb1 : 2 * C ^ 2 ≤ 1 := by
    have hCle : C ≤ 1 / 2 := by nlinarith [abs_nonneg K]
    nlinarith
  have f1 : (2 * C ^ 2) ^ q ≤ 2 * C ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hq
    rwa [Real.rpow_one] at this
  have f2 : X ^ ((5 + 2 * e) * q) ≤ X ^ 6 := by
    have := Real.rpow_le_rpow_of_exponent_le hX hexp
    have e6 : X ^ (6 : ℝ) = X ^ 6 := by exact_mod_cast Real.rpow_natCast X 6
    rwa [e6] at this
  have s4 : ((X * Y * k) ^ 2) ^ q ≤ 2 * C ^ 2 * X ^ 6 := by
    calc ((X * Y * k) ^ 2) ^ q ≤ (2 * C ^ 2 * X ^ (5 + 2 * e)) ^ q :=
          Real.rpow_le_rpow (by positivity) s3 hq0
      _ = (2 * C ^ 2) ^ q * X ^ ((5 + 2 * e) * q) := by
          rw [Real.mul_rpow hb0.le (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le]
      _ ≤ 2 * C ^ 2 * X ^ 6 :=
          mul_le_mul f1 f2 (Real.rpow_nonneg hX0.le _) hb0.le
  have hX6 : 0 < X ^ 6 := by positivity
  have hK2 : K ^ 2 ≤ (|K| + 1) ^ 2 := by
    rw [← sq_abs K]
    nlinarith [abs_nonneg K]
  have hKC : K ^ 2 * (2 * C ^ 2) < 1 := by
    calc K ^ 2 * (2 * C ^ 2) ≤ (|K| + 1) ^ 2 * (2 * C ^ 2) := by gcongr
      _ = 2 * (C * (|K| + 1)) ^ 2 := by ring
      _ = 1 / 2 := by rw [hC']; norm_num
      _ < 1 := by norm_num
  have s5 : X ^ 6 < K ^ 2 * (2 * C ^ 2) * X ^ 6 := by
    calc X ^ 6 < K ^ 2 * ((X * Y * k) ^ 2) ^ q := s2
      _ ≤ K ^ 2 * (2 * C ^ 2 * X ^ 6) := by gcongr
      _ = K ^ 2 * (2 * C ^ 2) * X ^ 6 := by ring
  have := mul_lt_mul_of_pos_right hKC hX6
  linarith

theorem main : H1 → H2 → type_of% @Hall.weak_hall_conjecture := by
  intro habc htri ε hε
  set m : ℝ := min ε 1 with hm
  have hm0 : 0 < m := lt_min hε one_pos
  have hmε : m ≤ ε := min_le_left _ _
  obtain ⟨K, hK⟩ := habc (m / 3) (by positivity)
  set C : ℝ := 1 / (2 * (|K| + 1)) with hC
  have hC0 : 0 < C := by positivity
  have hC1 : C < 1 := by
    rw [hC, div_lt_one (by positivity)]
    linarith [abs_nonneg K]
  unfold Hall.HallConjectureExp Hall.HallIneq
  refine ⟨C, hC0, fun x y hxy => ?_⟩
  have hk1 : 1 ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    have h : y ^ 2 - x ^ 3 ≠ 0 := sub_ne_zero.mpr hxy
    have := Int.one_le_abs h
    exact_mod_cast this
  have hxr : (x : ℝ) = 0 ∨ 1 ≤ |(x : ℝ)| := by
    rcases eq_or_ne x 0 with h | h
    · left
      simp [h]
    · right
      have := Int.one_le_abs h
      exact_mod_cast this
  have key : C * |(x : ℝ)| ^ (2⁻¹ - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    by_cases htriv : |(x : ℝ)| ^ 3 ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|
    · exact trivial_case hC0 hC1 (by linarith) hxr hk1 htriv
    push Not at htriv
    have hxpos : 0 < x := by
      by_contra h
      push Not at h
      have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast h
      have h3 : (x : ℝ) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx'
      have hy2 : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
      have : |(x : ℝ)| ^ 3 ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
        rw [abs_of_nonpos hx']
        calc (-(x : ℝ)) ^ 3 = -(x : ℝ) ^ 3 := by ring
          _ ≤ (y : ℝ) ^ 2 - (x : ℝ) ^ 3 := by linarith
          _ ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := le_abs_self _
      linarith
    have hy0 : y ≠ 0 := by
      rintro rfl
      have : |((0 : ℤ) : ℝ) ^ 2 - (x : ℝ) ^ 3| = |(x : ℝ)| ^ 3 := by simp [abs_pow]
      linarith
    obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hxpos.le
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X)] at htriv ⊢
    have hX0 : 0 < X := by exact_mod_cast hxpos
    have hY0 : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
    have hyy : ((y.natAbs : ℕ) : ℝ) ^ 2 = (y : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have hXY : y.natAbs ^ 2 ≠ X ^ 3 := by
      intro h
      apply hxy
      have h' : ((y.natAbs ^ 2 : ℕ) : ℤ) = ((X ^ 3 : ℕ) : ℤ) := by rw [h]
      push_cast at h'
      rwa [sq_abs] at h'
    obtain ⟨a, b, c, g, ha, hb, hc, hg, hcop, hsum, hXc, hgR⟩ := htri X y.natAbs hX0 hY0 hXY
    have hab := hK a b c ha hb hc hcop hsum
    have hkabs : ((((y.natAbs : ℤ) ^ 2 - (X : ℤ) ^ 3).natAbs : ℕ) : ℝ) =
        |(y : ℝ) ^ 2 - (X : ℝ) ^ 3| := by
      rw [Int.natAbs_sq, Nat.cast_natAbs]
      push_cast
      rfl
    have hgR' : (g : ℝ) * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ≤
        X * (y.natAbs : ℝ) * |(y : ℝ) ^ 2 - (X : ℝ) ^ 3| := by
      rw [← hkabs]
      exact_mod_cast hgR
    have hY2 : ((y.natAbs : ℕ) : ℝ) ^ 2 ≤ 2 * (X : ℝ) ^ 3 := by
      rw [hyy]
      linarith [le_abs_self ((y : ℝ) ^ 2 - (X : ℝ) ^ 3)]
    have hexp : (5 + 2 * (2⁻¹ - ε)) * (1 + m / 3) ≤ 6 := by
      nlinarith [mul_nonneg hε.le hm0.le]
    exact core (by exact_mod_cast hX0) (Nat.cast_nonneg _) (abs_nonneg _)
      (by exact_mod_cast hg) (Nat.cast_nonneg _) (by linarith) hab (by exact_mod_cast hXc)
      hgR' hY2 hexp hC
  rw [gt_iff_lt]
  exact_mod_cast key

end OMA.R_Hall_weak_hall_conjecture_R2
