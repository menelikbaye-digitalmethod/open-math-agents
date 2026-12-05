import OMAStatements.S_mo_212843
import Mathlib

/-!
Proof outline. On `[-a, a]`, `f(x) = ∑ₖ cₖ (a² - x²)^(k+1)` with
`cₖ = (-1)^k (b/2)^(2k+1) / (k! (k+1)!)`. Since `f` is even, its Fourier transform is
`∫ f(x) cos(xy) dx`. Multiply by the cosine series (Cauchy product), integrate term by term
(dominated convergence), and use the moments
`∫_{-a}^{a} (a² - x²)^n x^(2j) dx = 2^(2n+1) n! (n+j)! (2j)! a^(2n+2j+1) / (j! (2n+2j+1)!)`
(by induction on `n`). The antidiagonal sums equal the terms of
`4 b ∑ₘ (-1)^m (m+1) a^(2m+3) (b² + y²)^m / (2m+3)!`, which is the series for the right side
once `Γ(k + 5/2)` is written with factorials.
-/

open Real MeasureTheory Finset

namespace OMA.Helpers_mo_212843

theorem gamma_half (k : ℕ) :
    Real.Gamma (k + 5 / 2) = √π * ((2 * k + 3).factorial : ℝ) /
      (2 ^ (2 * k + 3) * ((k + 1).factorial : ℝ)) := by
  induction k with
  | zero =>
    have h1 : Real.Gamma (1 / 2 + 1) = 1 / 2 * √π := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have h2 : Real.Gamma (1 / 2 + 1 + 1) = (1 / 2 + 1) * (1 / 2 * √π) := by
      rw [Real.Gamma_add_one (by norm_num), h1]
    have : ((0 : ℕ) : ℝ) + 5 / 2 = 1 / 2 + 1 + 1 := by norm_num
    rw [this, h2]
    simp [Nat.factorial]
    ring
  | succ k ih =>
    have : ((k + 1 : ℕ) : ℝ) + 5 / 2 = (k + 5 / 2) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity), ih]
    have f1 : ((2 * (k + 1) + 3).factorial : ℝ) =
        (2 * k + 5) * (2 * k + 4) * ((2 * k + 3).factorial : ℝ) := by
      have : 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 := by ring
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have f2 : ((k + 1 + 1).factorial : ℝ) = (k + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    rw [f1, f2]
    field_simp
    ring

theorem moment (a : ℝ) (n j : ℕ) :
    (∫ x in -a..a, (a ^ 2 - x ^ 2) ^ n * x ^ (2 * j)) =
      2 ^ (2 * n + 1) * (n.factorial : ℝ) * ((n + j).factorial : ℝ) * ((2 * j).factorial : ℝ) *
        a ^ (2 * n + 2 * j + 1) / ((j.factorial : ℝ) * ((2 * n + 2 * j + 1).factorial : ℝ)) := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, one_mul, integral_pow]
    have : (-a) ^ (2 * j + 1) = - a ^ (2 * j + 1) := by
      rw [neg_pow, pow_succ, pow_mul]; simp
    rw [this]
    have e : 2 * 0 + 2 * j + 1 = 2 * j + 1 := by ring
    rw [e, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  | succ n ih =>
    have hsplit : ∀ x : ℝ, (a ^ 2 - x ^ 2) ^ (n + 1) * x ^ (2 * j) =
        a ^ 2 * ((a ^ 2 - x ^ 2) ^ n * x ^ (2 * j)) - (a ^ 2 - x ^ 2) ^ n * x ^ (2 * (j + 1)) := by
      intro x; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, ih, ih]
    · have e1 : 2 * (n + 1) + 2 * j + 1 = (2 * n + 2 * j + 1) + 1 + 1 := by ring
      have e2 : 2 * n + 2 * (j + 1) + 1 = (2 * n + 2 * j + 1) + 1 + 1 := by ring
      have e3 : n + 1 + j = (n + j) + 1 := by ring
      have e4 : n + (j + 1) = (n + j) + 1 := by ring
      have e5 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      rw [e1, e2, e3, e4, e5]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem rhs (a b y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    OMA.S_mo_212843.fhat 1 a b y = ∑' m : ℕ, 4 * (-1) ^ m * ((m : ℝ) + 1) * a ^ (2 * m + 3) * b *
      (b ^ 2 + y ^ 2) ^ m / ((2 * m + 3).factorial : ℝ) := by
  unfold OMA.S_mo_212843.fhat OMA.S_mo_212843.besselJ
  have hs2 : 0 < b ^ 2 + y ^ 2 := by positivity
  set s2 := b ^ 2 + y ^ 2 with hs2def
  have ht : √s2 ^ 2 = s2 := Real.sq_sqrt hs2.le
  have hpre : √(2 * π * a) * a ^ (1 : ℝ) * b ^ (1 : ℝ) * s2 ^ (-1 / 2 - 1 / 4 : ℝ) *
      (a * √s2 / 2) ^ ((1 : ℝ) + 1 / 2) = √π * a ^ 3 * b / 2 := by
    have e1 : (a * √s2 / 2) ^ ((1 : ℝ) + 1 / 2) = (a / 2) ^ ((1 : ℝ) + 1 / 2) * s2 ^ (3 / 4 : ℝ) := by
      rw [show a * √s2 / 2 = a / 2 * √s2 by ring, Real.mul_rpow (by positivity) (by positivity),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hs2.le]
      norm_num
    have e2 : s2 ^ (-1 / 2 - 1 / 4 : ℝ) * s2 ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hs2]; norm_num
    have e3 : (a / 2) ^ ((1 : ℝ) + 1 / 2) = a / 2 * √(a / 2) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
    have e4 : √(2 * π * a) * √(a / 2) = √π * a := by
      rw [← Real.sqrt_mul (by positivity), show 2 * π * a * (a / 2) = π * a ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
    rw [e1, Real.rpow_one, Real.rpow_one]
    calc √(2 * π * a) * a * b * s2 ^ (-1 / 2 - 1 / 4 : ℝ) * ((a / 2) ^ ((1 : ℝ) + 1 / 2) * s2 ^ (3 / 4 : ℝ))
        = (√(2 * π * a) * √(a / 2)) * a * b * (a / 2) *
            (s2 ^ (-1 / 2 - 1 / 4 : ℝ) * s2 ^ (3 / 4 : ℝ)) := by rw [e3]; ring
      _ = √π * a ^ 3 * b / 2 := by rw [e4, e2]; ring
  rw [show ∀ X Y : ℝ, √(2 * π * a) * a ^ (1 : ℝ) * b ^ (1 : ℝ) * s2 ^ (-1 / 2 - 1 / 4 : ℝ) *
      (X * Y) = (√(2 * π * a) * a ^ (1 : ℝ) * b ^ (1 : ℝ) * s2 ^ (-1 / 2 - 1 / 4 : ℝ) * X) * Y
      from fun X Y => by ring, hpre, ← tsum_mul_left]
  congr 1
  funext k
  rw [show (k : ℝ) + (1 + 1 / 2) + 1 = k + 5 / 2 by ring, gamma_half,
    show (a * √s2 / 2) ^ (2 * k) = (a ^ 2 * s2 / 4) ^ k by
      rw [pow_mul]; congr 1; rw [div_pow, mul_pow, ht]; ring]
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have f2 : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [f2]
  field_simp
  rw [div_pow, mul_pow, pow_add, pow_add, pow_mul, pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num]
  field_simp

noncomputable def cA (b : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * ((b / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))

noncomputable def A (a b x : ℝ) (k : ℕ) : ℝ := cA b k * (a ^ 2 - x ^ 2) ^ (k + 1)

noncomputable def B (y x : ℝ) (j : ℕ) : ℝ := (-1) ^ j * (x * y) ^ (2 * j) / ((2 * j).factorial : ℝ)

noncomputable def α (a b : ℝ) (k : ℕ) : ℝ :=
  (b / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * (a ^ 2) ^ (k + 1)

noncomputable def β (a y : ℝ) (j : ℕ) : ℝ := (a * |y|) ^ (2 * j) / ((2 * j).factorial : ℝ)

theorem fexp (a b x : ℝ) (hb : 0 < b) (hx : x ^ 2 ≤ a ^ 2) :
    OMA.S_mo_212843.f 1 a b x = ∑' k : ℕ, A a b x k := by
  unfold OMA.S_mo_212843.f
  rcases hx.lt_or_eq with hlt | heq
  · rw [if_pos hlt]
    unfold OMA.S_mo_212843.besselJ
    have hw : 0 ≤ a ^ 2 - x ^ 2 := by linarith
    have hu : √(a ^ 2 - x ^ 2) ^ 2 = a ^ 2 - x ^ 2 := Real.sq_sqrt hw
    rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, ← Real.sqrt_eq_rpow, Real.rpow_one, ← tsum_mul_left,
      ← tsum_mul_left]
    congr 1
    funext k
    unfold A cA
    rw [show (k : ℝ) + 1 + 1 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
    have key : a ^ 2 - x ^ 2 = √(a ^ 2 - x ^ 2) ^ 2 := hu.symm
    generalize √(a ^ 2 - x ^ 2) = u at key ⊢
    rw [key]
    ring
  · rw [if_neg (by rw [heq]; exact lt_irrefl _)]
    have : ∀ k : ℕ, A a b x k = 0 := by
      intro k; unfold A; rw [heq]; simp
    simp [this]

theorem abs_cA (b : ℝ) (hb : 0 < b) (k : ℕ) :
    |cA b k| = (b / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
  unfold cA
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]

theorem A_bound (a b x : ℝ) (hb : 0 < b) (hx : x ^ 2 ≤ a ^ 2) (k : ℕ) :
    |A a b x k| ≤ α a b k := by
  unfold A α
  rw [abs_mul, abs_cA b hb, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a ^ 2 - x ^ 2)]
  gcongr
  linarith [sq_nonneg x]

theorem α_summable (a b : ℝ) (hb : 0 < b) : Summable (α a b) := by
  have hs := (Real.summable_pow_div_factorial ((b / 2) ^ 2 * a ^ 2)).mul_left ((b / 2) * a ^ 2)
  refine Summable.of_nonneg_of_le (fun k => by unfold α; positivity) (fun k => ?_) hs
  unfold α
  have h1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_mul_eq_mul_div, mul_div_assoc']
  rw [div_le_div_iff₀ (by positivity) hk]
  have e : (b / 2) ^ (2 * k + 1) * (a ^ 2) ^ (k + 1) = (b / 2) * a ^ 2 * ((b / 2) ^ 2 * a ^ 2) ^ k := by
    generalize b / 2 = c; ring
  rw [e]
  have hp : 0 ≤ (b / 2) * a ^ 2 * ((b / 2) ^ 2 * a ^ 2) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hp hk.le)]

theorem B_bound (a y x : ℝ) (hx : |x| ≤ a) (j : ℕ) : |B y x j| ≤ β a y j := by
  unfold B β
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * j).factorial : ℝ)), abs_mul]
  gcongr

theorem β_summable (a y : ℝ) : Summable (β a y) := (Real.hasSum_cosh (a * |y|)).summable

theorem term_int (a b y : ℝ) (k j : ℕ) :
    (∫ x in -a..a, A a b x k * B y x j) = cA b k * ((-1) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ)) *
      (2 ^ (2 * (k + 1) + 1) * ((k + 1).factorial : ℝ) * ((k + 1 + j).factorial : ℝ) *
        ((2 * j).factorial : ℝ) * a ^ (2 * (k + 1) + 2 * j + 1) /
          ((j.factorial : ℝ) * ((2 * (k + 1) + 2 * j + 1).factorial : ℝ))) := by
  rw [← moment, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  unfold A B
  rw [mul_pow]
  ring

theorem antidiag_sum (a b y : ℝ) (m : ℕ) :
    (∑ p ∈ antidiagonal m, ∫ x in -a..a, A a b x p.1 * B y x p.2) =
      4 * (-1) ^ m * ((m : ℝ) + 1) * a ^ (2 * m + 3) * b *
        (b ^ 2 + y ^ 2) ^ m / ((2 * m + 3).factorial : ℝ) := by
  rw [(Commute.all (b ^ 2) (y ^ 2)).add_pow', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  obtain ⟨k, j⟩ := p
  simp only at hp ⊢
  subst hp
  rw [term_int]
  unfold cA
  have hc : (((k + j).choose k : ℕ) : ℝ) = ((k + j).factorial : ℝ) /
      ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [eq_div_iff (by positivity), Nat.choose_symm_add]
    have := Nat.add_choose_mul_factorial_mul_factorial k j
    rw [← this]; push_cast; ring
  rw [nsmul_eq_mul, hc]
  have e1 : 2 * (k + 1) + 2 * j + 1 = 2 * (k + j) + 3 := by ring
  have e2 : ((k + 1 + j).factorial : ℝ) = ((k + j : ℕ) + 1) * ((k + j).factorial : ℝ) := by
    rw [show k + 1 + j = (k + j) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have e3 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [e1, e2, e3]
  have : (0 : ℝ) < ((2 * (k + j) + 3).factorial : ℝ) := by positivity
  have : (0 : ℝ) < ((2 * j).factorial : ℝ) := by positivity
  have : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have : (0 : ℝ) < ((k + j).factorial : ℝ) := by positivity
  rw [div_pow]
  field_simp
  push_cast
  ring

end OMA.Helpers_mo_212843

open OMA.Helpers_mo_212843 in
theorem OMA.solution : type_of% @OMA.S_mo_212843.main := by
  intro a b ha hb y
  set g : ℝ → ℝ := fun x => ∑' k, A a b x k with hg
  have hIcc : ∀ x ∈ Set.Icc (-a) a, x ^ 2 ≤ a ^ 2 := fun x hx => by
    nlinarith [hx.1, hx.2]
  have hIcc' : ∀ x ∈ Set.Icc (-a) a, |x| ≤ a := fun x hx => abs_le.mpr hx
  have hfg : ∀ x ∈ Set.Icc (-a) a, OMA.S_mo_212843.f 1 a b x = g x :=
    fun x hx => fexp a b x hb (hIcc x hx)
  have hαnn : ∀ k, 0 ≤ α a b k := fun k => by unfold α; positivity
  have hβnn : ∀ j, 0 ≤ β a y j := fun j => by unfold β; positivity
  have hAsum : ∀ x ∈ Set.Icc (-a) a, Summable (fun k => ‖A a b x k‖) := fun x hx =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => A_bound a b x hb (hIcc x hx) k)
      (α_summable a b hb)
  have hBsum : ∀ x ∈ Set.Icc (-a) a, Summable (fun j => ‖B y x j‖) := fun x hx =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => B_bound a y x (hIcc' x hx) j)
      (β_summable a y)
  have hgc : ContinuousOn g (Set.Icc (-a) a) :=
    continuousOn_tsum (fun k => (by unfold A; fun_prop : Continuous (fun x => A a b x k)).continuousOn)
      (α_summable a b hb) (fun k x hx => A_bound a b x hb (hIcc x hx) k)
  have hgeven : ∀ x, g (-x) = g x := by intro x; simp only [hg, A, neg_sq]
  have huIcc : Set.uIcc (-a) a = Set.Icc (-a) a := Set.uIcc_of_le (by linarith)
  -- Step 1: restrict to the interval and replace f by g
  have h1 : (∫ x : ℝ, (OMA.S_mo_212843.f 1 a b x : ℂ) * Complex.exp (-(x * y * Complex.I))) =
      ∫ x in -a..a, (g x : ℂ) * Complex.exp (-(x * y * Complex.I)) := by
    calc (∫ x : ℝ, (OMA.S_mo_212843.f 1 a b x : ℂ) * Complex.exp (-(x * y * Complex.I)))
        = ∫ x in Set.Ioc (-a) a, (OMA.S_mo_212843.f 1 a b x : ℂ) *
            Complex.exp (-(x * y * Complex.I)) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
          have : ¬ x ^ 2 < a ^ 2 := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with h | h <;> nlinarith
          simp [OMA.S_mo_212843.f, this]
      _ = ∫ x in Set.Ioc (-a) a, (g x : ℂ) * Complex.exp (-(x * y * Complex.I)) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
          rw [hfg x (Set.Ioc_subset_Icc_self hx)]
      _ = ∫ x in -a..a, (g x : ℂ) * Complex.exp (-(x * y * Complex.I)) :=
          (intervalIntegral.integral_of_le (by linarith)).symm
  -- Step 2: symmetrize to the cosine
  have hgcC : ContinuousOn (fun x => (g x : ℂ)) (Set.uIcc (-a) a) := by
    rw [huIcc]; exact Complex.continuous_ofReal.comp_continuousOn hgc
  have hint1 : IntervalIntegrable (fun x : ℝ => (g x : ℂ) * Complex.exp (-(x * y * Complex.I)))
      volume (-a) a :=
    (hgcC.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x : ℝ => (g x : ℂ) * Complex.exp (x * y * Complex.I))
      volume (-a) a :=
    (hgcC.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  have h2 : (∫ x in -a..a, (g x : ℂ) * Complex.exp (-(x * y * Complex.I))) =
      ∫ x in -a..a, (g x : ℂ) * Complex.exp (x * y * Complex.I) := by
    have := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      (fun x : ℝ => (g x : ℂ) * Complex.exp (-(x * y * Complex.I)))
    rw [neg_neg] at this
    rw [← this]
    congr 1
    funext x
    rw [hgeven]
    push_cast
    ring_nf
  have h3 : (∫ x in -a..a, (g x : ℂ) * Complex.exp (-(x * y * Complex.I))) =
      ((∫ x in -a..a, g x * Real.cos (x * y) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have e : ∀ x : ℝ, (((g x * Real.cos (x * y)) : ℝ) : ℂ) =
        ((g x : ℂ) * Complex.exp (x * y * Complex.I) +
          (g x : ℂ) * Complex.exp (-(x * y * Complex.I))) / 2 := by
      intro x
      push_cast
      rw [Complex.cos, show -(↑x * ↑y * Complex.I) = -(↑x * ↑y) * Complex.I by ring]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint2 hint1, ← h2]
    ring
  -- Step 3: termwise integration
  have h4 : HasSum (fun m => ∑ p ∈ antidiagonal m, ∫ x in -a..a, A a b x p.1 * B y x p.2)
      (∫ x in -a..a, g x * Real.cos (x * y)) := by
    have hdc := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := -a) (b := a) (f := fun x => g x * Real.cos (x * y))
      (F := fun m x => ∑ p ∈ antidiagonal m, A a b x p.1 * B y x p.2)
      (fun m _ => ∑ p ∈ antidiagonal m, α a b p.1 * β a y p.2)
      (fun m => (by unfold A B; fun_prop : Continuous
        (fun x => ∑ p ∈ antidiagonal m, A a b x p.1 * B y x p.2)).aestronglyMeasurable)
      ?_ ?_ intervalIntegrable_const ?_
    · refine hdc.congr_fun fun m => ?_
      rw [intervalIntegral.integral_finset_sum]
      intro p _
      exact Continuous.intervalIntegrable (by unfold A B; fun_prop) _ _
    · intro m
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hx' : x ∈ Set.Icc (-a) a := by rw [← huIcc]; exact Set.uIoc_subset_uIcc hx
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (A_bound a b x hb (hIcc x hx') _) (B_bound a y x (hIcc' x hx') _)
        (norm_nonneg _) (hαnn _)
    · refine Filter.Eventually.of_forall fun x _ => ?_
      have hαs : Summable (fun k => ‖α a b k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => le_of_eq (Real.norm_of_nonneg (hαnn k))) (α_summable a b hb)
      have hβs : Summable (fun k => ‖β a y k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => le_of_eq (Real.norm_of_nonneg (hβnn k))) (β_summable a y)
      exact summable_sum_mul_antidiagonal_of_summable_norm' hαs (α_summable a b hb) hβs
        (β_summable a y)
    · refine Filter.Eventually.of_forall fun x hx => ?_
      have hx' : x ∈ Set.Icc (-a) a := by rw [← huIcc]; exact Set.uIoc_subset_uIcc hx
      have hcos : Real.cos (x * y) = ∑' j, B y x j := (Real.hasSum_cos (x * y)).tsum_eq.symm
      rw [hcos, hg, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hAsum x hx')
        (hBsum x hx')]
      exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (hAsum x hx')
        (hBsum x hx')).of_norm.hasSum
  have h5 : HasSum (fun m : ℕ => 4 * (-1) ^ m * ((m : ℝ) + 1) * a ^ (2 * m + 3) * b *
      (b ^ 2 + y ^ 2) ^ m / ((2 * m + 3).factorial : ℝ))
      (∫ x in -a..a, g x * Real.cos (x * y)) := by
    simpa only [antidiag_sum] using h4
  rw [h1, h3, rhs a b y ha hb, h5.tsum_eq]
