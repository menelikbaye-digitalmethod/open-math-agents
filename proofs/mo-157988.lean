import OMAStatements.S_mo_157988
import Mathlib

/-!
# The statement is false

A differentiable function on `[0, 1]` whose midpoint-rule error is not `o(1/n)`.

On each block `[2^-(k+1), 2^-k]` put `f x = 4^-k * sin (π * 8^(k+1) * x)^2`. This `f` is
differentiable on `[0, 1]`: the pieces vanish to second order where they meet, and
`0 ≤ f x ≤ 4 x^2` gives the derivative `0` at the origin. For `n = 8^(k+1)` every midpoint lying
in the block `k` sits at a maximum of `f`, the rule is exact on `[2^-k, 1]`, and
`n * (midpoint sum / n - ∫ f) ≥ 2/3` (the exact value is `12/7`), so the limit is not `0`.
-/

open Filter Finset
open scoped Topology

namespace MO157988

/-- On the block `(2^-(k+1), 2^-k]` the function is `4^-k * sin (π * 8^(k+1) * x)^2`. -/
noncomputable def g (k : ℕ) (x : ℝ) : ℝ :=
  ((2:ℝ) ^ (2 * k))⁻¹ * Real.sin (Real.pi * 2 ^ (3 * k + 3) * x) ^ 2

noncomputable def f (x : ℝ) : ℝ := g (Nat.log 2 ⌊x⁻¹⌋₊) x

theorem g_nonneg (k : ℕ) (x : ℝ) : 0 ≤ g k x := by
  unfold g; positivity

theorem f_nonneg (x : ℝ) : 0 ≤ f x := g_nonneg _ _

theorem g_le (k : ℕ) (x : ℝ) : g k x ≤ ((2:ℝ) ^ (2 * k))⁻¹ := by
  unfold g
  have h1 : Real.sin (Real.pi * 2 ^ (3 * k + 3) * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h2 : (0:ℝ) ≤ ((2:ℝ) ^ (2 * k))⁻¹ := by positivity
  calc ((2:ℝ) ^ (2 * k))⁻¹ * Real.sin (Real.pi * 2 ^ (3 * k + 3) * x) ^ 2
      ≤ ((2:ℝ) ^ (2 * k))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = ((2:ℝ) ^ (2 * k))⁻¹ := mul_one _

theorem g_int (k : ℕ) (x : ℝ) (m : ℕ) (h : (2:ℝ) ^ (3 * k + 3) * x = m) : g k x = 0 := by
  unfold g
  rw [mul_assoc, h, mul_comm Real.pi, Real.sin_nat_mul_pi]
  simp

theorem g_diff (k : ℕ) : Differentiable ℝ (g k) := by
  have : g k = fun x => ((2:ℝ) ^ (2 * k))⁻¹ * Real.sin (Real.pi * 2 ^ (3 * k + 3) * x) ^ 2 := rfl
  rw [this]
  fun_prop

theorem blk (j : ℕ) (x : ℝ) (h1 : ((2:ℝ) ^ (j + 1))⁻¹ < x) (h2 : x ≤ ((2:ℝ) ^ j)⁻¹) :
    Nat.log 2 ⌊x⁻¹⌋₊ = j := by
  have hx : 0 < x := lt_trans (by positivity) h1
  have h3 : (2:ℝ) ^ j ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hx]; exact h2
  have h4 : x⁻¹ < (2:ℝ) ^ (j + 1) := by
    rw [inv_lt_comm₀ hx (by positivity)]; exact h1
  have h5 : 2 ^ j ≤ ⌊x⁻¹⌋₊ := Nat.le_floor (by push_cast; exact h3)
  have h6 : ⌊x⁻¹⌋₊ < 2 ^ (j + 1) :=
    (Nat.floor_lt (inv_nonneg.mpr hx.le)).mpr (by push_cast; exact h4)
  rw [Nat.log_eq_iff]
  · exact ⟨h5, h6⟩
  · right
    refine ⟨by norm_num, ?_⟩
    have h7 : 0 < 2 ^ j := by positivity
    exact (lt_of_lt_of_le h7 h5).ne'

theorem pw1 (j : ℕ) : (2:ℝ) ^ (3 * j + 3) * ((2:ℝ) ^ (j + 1))⁻¹ = ((2 ^ (2 * j + 2) : ℕ) : ℝ) := by
  push_cast; field_simp; ring

theorem pw2 (j : ℕ) : (2:ℝ) ^ (3 * j + 3) * ((2:ℝ) ^ j)⁻¹ = ((2 ^ (2 * j + 3) : ℕ) : ℝ) := by
  push_cast; field_simp; ring

theorem pw3 (j : ℕ) : (2:ℝ) ^ (3 * (j + 1) + 3) * ((2:ℝ) ^ (j + 1))⁻¹ = ((2 ^ (2 * j + 5) : ℕ) : ℝ) := by
  push_cast; field_simp; ring

theorem inv_step (j : ℕ) : ((2:ℝ) ^ (j + 1))⁻¹ < ((2:ℝ) ^ j)⁻¹ := by
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem f_eq (j : ℕ) (x : ℝ) (h1 : ((2:ℝ) ^ (j + 1))⁻¹ ≤ x) (h2 : x ≤ ((2:ℝ) ^ j)⁻¹) :
    f x = g j x := by
  rcases h1.lt_or_eq with h | h
  · unfold f; rw [blk j x h h2]
  · have hb : Nat.log 2 ⌊x⁻¹⌋₊ = j + 1 := by
      apply blk (j + 1) x
      · rw [← h]; exact inv_step (j + 1)
      · exact h.ge
    unfold f; rw [hb]
    have e1 : g (j + 1) x = 0 := g_int (j + 1) x _ (by rw [← h]; exact pw3 j)
    have e2 : g j x = 0 := g_int j x _ (by rw [← h]; exact pw1 j)
    rw [e1, e2]

theorem exists_block (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ j : ℕ, ((2:ℝ) ^ (j + 1))⁻¹ < x ∧ x ≤ ((2:ℝ) ^ j)⁻¹ := by
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one hx0 hx1
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  refine ⟨j, ?_, ?_⟩
  · rw [← inv_pow]; simpa using hj1
  · rw [← inv_pow]; simpa using hj2

theorem f_le_sq (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : f x ≤ 4 * x ^ 2 := by
  obtain ⟨j, hj1, hj2⟩ := exists_block x hx0 hx1
  rw [f_eq j x hj1.le hj2]
  have h3 := g_le j x
  have h4 : ((2:ℝ) ^ (2 * j))⁻¹ = 4 * (((2:ℝ) ^ (j + 1))⁻¹) ^ 2 := by field_simp; ring
  have h5 : (((2:ℝ) ^ (j + 1))⁻¹) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hj1.le 2
  linarith

theorem f_zero : f 0 = 0 := by
  unfold f
  exact g_int _ 0 0 (by simp)

theorem hasDeriv_zero : HasDerivWithinAt f 0 (Set.Icc 0 1) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun x => f x) =O[𝓝[Set.Icc 0 1] 0] (fun x : ℝ => ‖x - 0‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg x), sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_pow, abs_abs, sq_abs]
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, f_zero]; norm_num
    · exact f_le_sq x h hx.2
  have h2 : (fun x : ℝ => ‖x - 0‖ ^ 2) =o[𝓝[Set.Icc 0 1] 0] (fun x => x - 0) :=
    (Asymptotics.isLittleO_pow_sub_sub (0:ℝ) (by norm_num)).mono nhdsWithin_le_nhds
  simpa [f_zero] using h1.trans_isLittleO h2

theorem g_deriv_zero (i : ℕ) (x0 : ℝ) (h : g i x0 = 0) : HasDerivAt (g i) 0 x0 := by
  have hmin : IsLocalMin (g i) x0 :=
    Filter.Eventually.of_forall (fun x => by rw [h]; exact g_nonneg i x)
  have h1 := (g_diff i x0).hasDerivAt
  rwa [hmin.deriv_eq_zero] at h1

theorem f_diff : DifferentiableOn ℝ f (Set.Icc 0 1) := by
  intro x0 hx0
  rcases hx0.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact hasDeriv_zero.differentiableWithinAt
  obtain ⟨j, hj1, hj2⟩ := exists_block x0 h0 hx0.2
  have hblock : DifferentiableWithinAt ℝ f (Set.Icc ((2:ℝ) ^ (j + 1))⁻¹ ((2:ℝ) ^ j)⁻¹) x0 :=
    (g_diff j x0).differentiableWithinAt.congr (fun x hx => f_eq j x hx.1 hx.2)
      (f_eq j x0 hj1.le hj2)
  rcases hj2.lt_or_eq with h | h
  · exact (hblock.differentiableAt (Icc_mem_nhds hj1 h)).differentiableWithinAt
  · cases j with
    | zero =>
      apply hblock.mono_of_mem_nhdsWithin
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioi ((2:ℝ) ^ (0 + 1))⁻¹, isOpen_Ioi, hj1, ?_⟩
      intro x hx
      exact ⟨hx.1.le, by simpa using hx.2.2⟩
    | succ i =>
      have hz1 : g (i + 1) x0 = 0 := g_int (i + 1) x0 _ (by rw [h]; exact pw2 (i + 1))
      have hz0 : g i x0 = 0 := g_int i x0 _ (by rw [h]; exact pw1 i)
      have hL : HasDerivWithinAt f 0
          (Set.Icc ((2:ℝ) ^ (i + 1 + 1))⁻¹ ((2:ℝ) ^ (i + 1))⁻¹) x0 :=
        (g_deriv_zero (i + 1) x0 hz1).hasDerivWithinAt.congr
          (fun x hx => f_eq (i + 1) x hx.1 hx.2) (f_eq (i + 1) x0 hj1.le hj2)
      have hR : HasDerivWithinAt f 0 (Set.Icc ((2:ℝ) ^ (i + 1))⁻¹ ((2:ℝ) ^ i)⁻¹) x0 :=
        (g_deriv_zero i x0 hz0).hasDerivWithinAt.congr
          (fun x hx => f_eq i x hx.1 hx.2) (f_eq i x0 h.ge (by rw [h]; exact (inv_step i).le))
      have hU := hL.union hR
      rw [Set.Icc_union_Icc_eq_Icc (inv_step (i + 1)).le (inv_step i).le] at hU
      exact (hU.hasDerivAt (Icc_mem_nhds hj1 (by rw [h]; exact inv_step i))).differentiableAt.differentiableWithinAt

theorem f_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ((f_diff.continuousOn).mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

theorem inv_le_one_pow (j : ℕ) : ((2:ℝ) ^ j)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem int_block (j : ℕ) :
    ∫ x in ((2:ℝ) ^ (j + 1))⁻¹..((2:ℝ) ^ j)⁻¹, f x = ((2:ℝ) ^ (3 * j + 2))⁻¹ := by
  have hle : ((2:ℝ) ^ (j + 1))⁻¹ ≤ ((2:ℝ) ^ j)⁻¹ := (inv_step j).le
  rw [intervalIntegral.integral_congr (g := g j)
    (fun x hx => by rw [Set.uIcc_of_le hle] at hx; exact f_eq j x hx.1 hx.2)]
  unfold g
  rw [intervalIntegral.integral_const_mul]
  have hc : Real.pi * 2 ^ (3 * j + 3) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hc, integral_sin_sq]
  have s1 : Real.sin (Real.pi * 2 ^ (3 * j + 3) * ((2:ℝ) ^ (j + 1))⁻¹) = 0 := by
    rw [mul_assoc, pw1, mul_comm, Real.sin_nat_mul_pi]
  have s2 : Real.sin (Real.pi * 2 ^ (3 * j + 3) * ((2:ℝ) ^ j)⁻¹) = 0 := by
    rw [mul_assoc, pw2, mul_comm, Real.sin_nat_mul_pi]
  rw [s1, s2]
  simp only [smul_eq_mul, zero_mul, sub_zero, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem int_tail (k : ℕ) :
    ∫ x in (0:ℝ)..((2:ℝ) ^ (k + 1))⁻¹, f x ≤ 4 / 3 * (((2:ℝ) ^ (k + 1))⁻¹) ^ 3 := by
  have ha0 : (0:ℝ) ≤ ((2:ℝ) ^ (k + 1))⁻¹ := by positivity
  have ha1 : ((2:ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_pow (k + 1)
  have h1 : ∫ x in (0:ℝ)..((2:ℝ) ^ (k + 1))⁻¹, f x
      ≤ ∫ x in (0:ℝ)..((2:ℝ) ^ (k + 1))⁻¹, 4 * x ^ 2 := by
    apply intervalIntegral.integral_mono_on ha0 (f_int 0 _ le_rfl ha0 ha1)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, f_zero]; norm_num
    · exact f_le_sq x h (hx.2.trans ha1)
  have h2 : ∫ x in (0:ℝ)..((2:ℝ) ^ (k + 1))⁻¹, 4 * x ^ 2
      = 4 / 3 * (((2:ℝ) ^ (k + 1))⁻¹) ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  linarith

theorem pair_sum (s : ℕ → ℝ) (L : ℕ) (h : ∀ i, s (i + L) = 1 - s i) (m B : ℕ) :
    ∑ t ∈ range (2 * L * m), s (B + t) = L * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * L * (m + 1) = 2 * L * m + (L + L) := by ring
    rw [e, Finset.sum_range_add, ih, Finset.sum_range_add]
    have hh : ∀ x, s (B + (2 * L * m + (L + x))) = 1 - s (B + (2 * L * m + x)) := by
      intro x
      rw [← h]; congr 1; ring
    simp only [hh]
    rw [← Finset.sum_add_distrib]
    simp
    ring

/-- Value of `f` at a midpoint of the grid of size `2^(3j+3d+3)` lying in the block `j`. -/
theorem mid_val (j d i : ℕ) (h1 : 2 ^ (2 * j + 2 + 3 * d) ≤ i) (h2 : i < 2 ^ (2 * j + 3 + 3 * d)) :
    f (((i:ℝ) + 1 / 2) / 2 ^ (3 * j + 3 * d + 3))
      = ((2:ℝ) ^ (2 * j))⁻¹ * Real.sin (Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * d)) ^ 2 := by
  have c1 : ((2:ℝ) ^ (2 * j + 2 + 3 * d)) ≤ i := by exact_mod_cast h1
  have c2 : (i:ℝ) + 1 ≤ ((2:ℝ) ^ (2 * j + 3 + 3 * d)) := by exact_mod_cast h2
  have e1 : ((2:ℝ) ^ (j + 1))⁻¹ * 2 ^ (3 * j + 3 * d + 3) = 2 ^ (2 * j + 2 + 3 * d) := by
    field_simp; ring
  have e2 : ((2:ℝ) ^ j)⁻¹ * 2 ^ (3 * j + 3 * d + 3) = 2 ^ (2 * j + 3 + 3 * d) := by
    field_simp; ring
  have hlo : ((2:ℝ) ^ (j + 1))⁻¹ ≤ ((i:ℝ) + 1 / 2) / 2 ^ (3 * j + 3 * d + 3) := by
    rw [le_div_iff₀ (by positivity), e1]; linarith
  have hhi : ((i:ℝ) + 1 / 2) / 2 ^ (3 * j + 3 * d + 3) ≤ ((2:ℝ) ^ j)⁻¹ := by
    rw [div_le_iff₀ (by positivity), e2]; linarith
  rw [f_eq j _ hlo hhi]
  unfold g
  congr 3
  field_simp
  ring

theorem sin_half (i : ℕ) : Real.sin (Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * 0)) ^ 2 = 1 := by
  have e : Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * 0) = (i:ℝ) * Real.pi + Real.pi / 2 := by
    norm_num; ring
  rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The block `k` of the grid of size `2^(3k+3)`: every midpoint value is `4^-k`. -/
theorem block_top (k : ℕ) :
    ∑ i ∈ Ico ((2:ℕ) ^ (2 * k + 2)) ((2:ℕ) ^ (2 * k + 3)), f (((i:ℝ) + 1 / 2) / 2 ^ (3 * k + 3)) = 4 := by
  have h : ∀ i ∈ Ico ((2:ℕ) ^ (2 * k + 2)) ((2:ℕ) ^ (2 * k + 3)),
      f (((i:ℝ) + 1 / 2) / 2 ^ (3 * k + 3)) = ((2:ℝ) ^ (2 * k))⁻¹ := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have := mid_val k 0 i (by simpa using hi.1) (by simpa using hi.2)
    rw [sin_half, mul_one] at this
    simpa using this
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico]
  have e : 2 ^ (2 * k + 3) - 2 ^ (2 * k + 2) = 2 ^ (2 * k + 2) := by
    have : 2 ^ (2 * k + 3) = 2 * 2 ^ (2 * k + 2) := by ring
    omega
  rw [e, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- A lower block (`d = e + 1 ≥ 1`): the midpoint values pair up to `4^-j` each. -/
theorem block_low (j e : ℕ) :
    ∑ i ∈ Ico ((2:ℕ) ^ (2 * j + 2 + 3 * (e + 1))) ((2:ℕ) ^ (2 * j + 3 + 3 * (e + 1))),
      f (((i:ℝ) + 1 / 2) / 2 ^ (3 * j + 3 * (e + 1) + 3)) = 2 ^ (3 * e + 4) := by
  have h : ∀ i ∈ Ico ((2:ℕ) ^ (2 * j + 2 + 3 * (e + 1))) ((2:ℕ) ^ (2 * j + 3 + 3 * (e + 1))),
      f (((i:ℝ) + 1 / 2) / 2 ^ (3 * j + 3 * (e + 1) + 3))
        = ((2:ℝ) ^ (2 * j))⁻¹ * Real.sin (Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * (e + 1))) ^ 2 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact mid_val j (e + 1) i hi.1 hi.2
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have hs : ∀ i : ℕ,
      Real.sin (Real.pi * (((i + 2 ^ (3 * e + 2) : ℕ) : ℝ) + 1 / 2) / 2 ^ (3 * (e + 1))) ^ 2
        = 1 - Real.sin (Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * (e + 1))) ^ 2 := by
    intro i
    have e1 : Real.pi * (((i + 2 ^ (3 * e + 2) : ℕ) : ℝ) + 1 / 2) / 2 ^ (3 * (e + 1))
        = Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * (e + 1)) + Real.pi / 2 := by
      push_cast; field_simp; ring
    rw [e1, Real.sin_add_pi_div_two, Real.cos_sq']
  have hcount : 2 ^ (2 * j + 3 + 3 * (e + 1)) - 2 ^ (2 * j + 2 + 3 * (e + 1))
      = 2 * 2 ^ (3 * e + 2) * 2 ^ (2 * j + 2) := by
    have a1 : 2 ^ (2 * j + 3 + 3 * (e + 1)) = 2 * 2 ^ (2 * j + 2 + 3 * (e + 1)) := by ring
    have a2 : 2 * 2 ^ (3 * e + 2) * 2 ^ (2 * j + 2) = 2 ^ (2 * j + 2 + 3 * (e + 1)) := by ring
    omega
  rw [hcount]
  have hp := pair_sum (fun i : ℕ => Real.sin (Real.pi * ((i:ℝ) + 1 / 2) / 2 ^ (3 * (e + 1))) ^ 2)
    (2 ^ (3 * e + 2)) hs (2 ^ (2 * j + 2)) (2 ^ (2 * j + 2 + 3 * (e + 1)))
  rw [hp]
  push_cast
  field_simp
  ring

/-- The midpoint rule of size `2^(3j+3e+3)` is exact on `[2^-j, 1]`. -/
theorem upper_blocks (j : ℕ) : ∀ e : ℕ,
    ∑ i ∈ Ico ((2:ℕ) ^ (2 * j + 3 * e + 3)) ((2:ℕ) ^ (3 * j + 3 * e + 3)),
        f (((i:ℝ) + 1 / 2) / 2 ^ (3 * j + 3 * e + 3))
      = 2 ^ (3 * j + 3 * e + 3) * ∫ x in ((2:ℝ) ^ j)⁻¹..1, f x := by
  induction j with
  | zero => intro e; simp
  | succ j ih =>
    intro e
    have ih2 := ih (e + 1)
    have x1 : 3 * (j + 1) + 3 * e + 3 = 3 * j + 3 * (e + 1) + 3 := by ring
    have x2 : 2 * (j + 1) + 3 * e + 3 = 2 * j + 2 + 3 * (e + 1) := by ring
    have x3 : 2 * j + 3 * (e + 1) + 3 = 2 * j + 3 + 3 * (e + 1) := by ring
    rw [x1, x2]
    rw [x3] at ih2
    rw [← Finset.sum_Ico_consecutive _
      (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ (2 * j + 2 + 3 * (e + 1)) ≤ 2 ^ (2 * j + 3 + 3 * (e + 1)))
      (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ (2 * j + 3 + 3 * (e + 1)) ≤ 2 ^ (3 * j + 3 * (e + 1) + 3)),
      ih2, block_low]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f_int ((2:ℝ) ^ (j + 1))⁻¹ ((2:ℝ) ^ j)⁻¹ (by positivity) (inv_step j).le (inv_le_one_pow j))
      (f_int ((2:ℝ) ^ j)⁻¹ 1 (by positivity) (inv_le_one_pow j) le_rfl)
    rw [← hadd, int_block, mul_add]
    field_simp
    ring

/-- Along `n = 8^(k+1)` the scaled midpoint error stays at least `2/3`. -/
theorem key (k : ℕ) :
    (2:ℝ) / 3 ≤ ((2 ^ (3 * k + 3) : ℕ) : ℝ) *
      ((∑ i ∈ range (2 ^ (3 * k + 3)), f (((i : ℝ) + 1 / 2) / ((2 ^ (3 * k + 3) : ℕ) : ℝ)))
          / ((2 ^ (3 * k + 3) : ℕ) : ℝ) - ∫ x in (0 : ℝ)..1, f x) := by
  push_cast
  have hN : (0:ℝ) < 2 ^ (3 * k + 3) := by positivity
  rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  have hsum : (4:ℝ) + 2 ^ (3 * k + 3) * ∫ x in ((2:ℝ) ^ k)⁻¹..1, f x
      ≤ ∑ i ∈ range (2 ^ (3 * k + 3)), f (((i : ℝ) + 1 / 2) / 2 ^ (3 * k + 3)) := by
    rw [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (2 ^ (2 * k + 2)))
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (2 * k + 2) ≤ 2 ^ (3 * k + 3)),
      ← Finset.sum_Ico_consecutive _
        (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (2 * k + 2) ≤ 2 ^ (2 * k + 3))
        (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (2 * k + 3) ≤ 2 ^ (3 * k + 3)),
      block_top]
    have hu := upper_blocks k 0
    simp only [Nat.mul_zero, Nat.add_zero] at hu
    rw [hu]
    have h0 : 0 ≤ ∑ i ∈ Ico 0 ((2:ℕ) ^ (2 * k + 2)), f (((i : ℝ) + 1 / 2) / 2 ^ (3 * k + 3)) :=
      Finset.sum_nonneg (fun i _ => f_nonneg _)
    linarith
  have hint : (2:ℝ) ^ (3 * k + 3) * ∫ x in (0 : ℝ)..1, f x
      ≤ 4 / 3 + 2 + 2 ^ (3 * k + 3) * ∫ x in ((2:ℝ) ^ k)⁻¹..1, f x := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (f_int 0 ((2:ℝ) ^ (k + 1))⁻¹ le_rfl (by positivity) (inv_le_one_pow (k + 1)))
      (f_int ((2:ℝ) ^ (k + 1))⁻¹ 1 (by positivity) (inv_le_one_pow (k + 1)) le_rfl)
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (f_int ((2:ℝ) ^ (k + 1))⁻¹ ((2:ℝ) ^ k)⁻¹ (by positivity) (inv_step k).le (inv_le_one_pow k))
      (f_int ((2:ℝ) ^ k)⁻¹ 1 (by positivity) (inv_le_one_pow k) le_rfl)
    rw [← a1, ← a2, int_block, mul_add, mul_add]
    have t1 := mul_le_mul_of_nonneg_left (int_tail k) hN.le
    have t2 : (2:ℝ) ^ (3 * k + 3) * (4 / 3 * (((2:ℝ) ^ (k + 1))⁻¹) ^ 3) = 4 / 3 := by
      field_simp; ring
    have t3 : (2:ℝ) ^ (3 * k + 3) * ((2:ℝ) ^ (3 * k + 2))⁻¹ = 2 := by
      field_simp; ring
    rw [t2] at t1
    rw [t3]
    linarith
  linarith

end MO157988

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157988.main) := by
  intro H
  have h := H MO157988.f MO157988.f_diff
  have hφ : Tendsto (fun k : ℕ => 2 ^ (3 * k + 3)) atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_) tendsto_id
    show k ≤ 2 ^ (3 * k + 3)
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 := h.comp hφ
  have h3 := ge_of_tendsto' h2 (fun k => MO157988.key k)
  norm_num at h3
