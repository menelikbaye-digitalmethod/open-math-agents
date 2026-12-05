import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8

/-!
The quadratic case via Pell’s equation. Clear denominators to write
`θ = a * ξ + m` with `a > 0`, `m` integral, and `θ²` a nonsquare integer.
Applying Pell to `θ² * p^(2*k)` gives a good integer approximation at a
denominator divisible by `p^k`. The p-adic factor then tends to zero.
-/

open Polynomial

theorem OMA.solution : type_of% @Bugeaud08.problem_10_8.variants.quadratic := by
  intro ξ p hp hξ
  have := Fact.mk hp
  have hr : Irrational ξ := by
    rintro ⟨r, rfl⟩
    rw [← eq_ratCast (algebraMap ℚ ℝ), minpoly.eq_X_sub_C] at hξ
    simp at hξ
  obtain ⟨a, m, D, ha, hs⟩ : ∃ (a : ℕ) (m D : ℤ), 0 < a ∧ ((a : ℝ) * ξ + m)^2 = D := by
    have hi : IsIntegral ℚ ξ := by_contra fun h => by simp [minpoly.eq_zero h] at hξ
    have h₂ : (minpoly ℚ ξ).coeff 2 = 1 := by
      simpa [leadingCoeff, hξ] using (minpoly.monic hi).leadingCoeff
    let b := (minpoly ℚ ξ).coeff 1
    let c := (minpoly ℚ ξ).coeff 0
    have hq : ξ ^ 2 + (b : ℝ) * ξ + c = 0 := by
      have e := minpoly.aeval ℚ ξ
      simp [aeval_eq_sum_range, hξ, Finset.sum_range_succ, h₂, Algebra.smul_def, eq_ratCast] at e
      linear_combination e
    let d := b.den * c.den
    have := b.pos
    have := c.pos
    let B : ℤ := b.num * c.den
    let C : ℤ := c.num * b.den
    refine ⟨2 * d, B, B^2 - 4 * d * C, by positivity, ?_⟩
    rw [Rat.cast_def b, Rat.cast_def c] at hq
    field_simp at hq
    dsimp [B, C, d]
    push_cast
    linear_combination 4 * (b.den : ℝ) * (c.den : ℝ) * hq
  set θ := (a : ℝ) * ξ + m with hθ
  have ht : Irrational θ := (hr.natCast_mul ha.ne').add_intCast m
  have ht₀ : 0 < |θ| := abs_pos.2 ht.ne_zero
  have := hp.pos
  have hpN (q : ℕ) := Rat.cast_nonneg (K := ℝ).2 (padicNorm.nonneg (q : ℚ) (p := p))
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, 1, le_rfl, rfl⟩ ?_ fun ε hε => ?_
  · rintro _ ⟨q, -, rfl⟩
    exact mul_nonneg (mul_nonneg (by positivity) (hpN q)) (distToNearestInt_nonneg _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((a : ℝ) / (|θ| * ε))
    (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
  -- Absorb the desired power of p into the Pell discriminant.
  let E := D * ((p : ℤ)^k)^2
  have hE : (E : ℝ) = (θ * p ^ k)^2 := by push_cast [E]; rw [mul_pow, hs]
  have hi : Irrational (θ * (p : ℝ)^k) := by
    simpa using ht.mul_natCast (pow_ne_zero k hp.ne_zero)
  have hEp : 0 < (E : ℝ) := hE ▸ sq_pos_of_ne_zero hi.ne_zero
  have hns : ¬IsSquare E := by
    rw [← irrational_sqrt_intCast_iff_of_nonneg (by exact_mod_cast hEp.le), hE, Real.sqrt_sq_eq_abs]
    rcases abs_choice (θ * p ^ k) with e | e <;> rw [e]
    exacts [hi, hi.neg]
  obtain ⟨x, y, h, hy⟩ := Pell.exists_of_not_isSquare (by exact_mod_cast hEp) hns
  let N := p ^ k * y.natAbs
  have hN : 0 < N := Nat.mul_pos (pow_pos hp.pos _) (Int.natAbs_pos.mpr hy)
  have H : (x : ℝ)^2 - (θ * N)^2 = 1 := by
    have e : (x : ℝ)^2 - E * (y : ℝ)^2 = 1 := by exact_mod_cast h
    simpa [N, Nat.cast_natAbs, Int.cast_abs, ← mul_assoc, mul_pow, hE] using e
  set u := θ * (N : ℝ)
  have hu : |u| = |θ| * N := by simp [u, abs_mul]
  have ⟨n, hne⟩ : ∃ n : ℤ, |u - n| ≤ 1 / (|θ| * N) := by
    rw [← hu]
    -- Match the sign of u so the other Pell factor is at least |u|.
    let n := if 0 ≤ u * (x : ℝ) then x else -x
    have ⟨h₁, h₂⟩ : ((n : ℝ) - u) * (n + u) = 1 ∧ 0 ≤ u * n := by
      dsimp [n]
      split <;> push_cast <;> constructor <;> nlinarith
    refine ⟨n, (le_div_iff₀ (by rw [hu]; positivity)).2 ?_⟩
    rw [abs_sub_comm]
    calc
      _ ≤ |(n : ℝ) - u| * |(n : ℝ) + u| :=
        mul_le_mul_of_nonneg_left (sq_le_sq.mp (by nlinarith [sq_nonneg (n : ℝ)])) (abs_nonneg _)
      _ = 1 := by rw [← abs_mul, h₁, abs_one]
  let q := a * N
  refine ⟨_, ⟨q, Nat.mul_pos ha hN, rfl⟩, ?_⟩
  have hd : ↑(p^k) ∣ (q : ℤ) := by
    exact_mod_cast (show p ^ k ∣ q from (dvd_mul_right (p^k) _).mul_left a)
  have hpad := Rat.cast_le (K := ℝ).2 (padicNorm.dvd_iff_norm_le.1 hd)
  simp [zpow_neg] at hpad
  have hdist : distToNearestInt (q * ξ) ≤ 1 / (|θ| * N) := by
    refine (round_le _ (n - m * N)).trans (le_of_eq ?_ |>.trans hne)
    congr 1
    simp [u, q, hθ]
    ring
  have := hpN q
  calc
    _ ≤ (q : ℝ) * ((p : ℝ) ^ k)⁻¹ * (1 / (|θ| * N)) := by
      gcongr
      exact distToNearestInt_nonneg _
    _ = (a : ℝ) / (|θ| * (p : ℝ)^k) := by dsimp [q]; push_cast; field_simp
    _ < ε := by
      rw [div_lt_iff₀ (by positivity)] at hk ⊢
      nlinarith
