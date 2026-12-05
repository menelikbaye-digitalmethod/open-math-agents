import OMAStatements.S_mo_392519
import Mathlib

-- Construction: with S = sqrt (x^2 + 1/(n+1)), t = x2 - S x1, A = (1 + S'^2)^(-1/2) and
-- C = -A^4 S'^2 S'' / 2, the function A t exp (C t) works; the derivatives on the graph are explicit.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_392519
open OMA.S_mo_392519
open Filter Topology
open scoped ContDiff

/-- The normalising factor `(1 + S'^2)^(-1/2)`. -/
noncomputable def A (S : ℝ → ℝ) (x : ℝ) : ℝ := (√(1 + deriv S x ^ 2))⁻¹

/-- The second-order correction `-A^4 S'^2 S'' / 2`. -/
noncomputable def C (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(A S x) ^ 4 * deriv S x ^ 2 * deriv (deriv S) x / 2

/-- The function `A t exp (C t)` with `t = x2 - S x1`; its zero set is the graph of `S`. -/
noncomputable def F (S : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  A S p.1 * (p.2 - S p.1) * Real.exp (C S p.1 * (p.2 - S p.1))

/-- The first partial derivative of `F`, in closed form. -/
noncomputable def G1 (S : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (C S x * (y - S x)) * (deriv (A S) x * (y - S x) - A S x * deriv S x +
    A S x * (y - S x) * (deriv (C S) x * (y - S x) - C S x * deriv S x))

/-- The second partial derivative of `F`, in closed form. -/
noncomputable def G2 (S : ℝ → ℝ) (x y : ℝ) : ℝ :=
  A S x * Real.exp (C S x * (y - S x)) * (1 + C S x * (y - S x))

/-- The approximating profiles `sqrt (x^2 + 1/(n+1))`. -/
noncomputable def Sn (n : ℕ) (x : ℝ) : ℝ := √(x ^ 2 + 1 / ((n : ℝ) + 1))

variable {S : ℝ → ℝ}

lemma A_pos (x : ℝ) : 0 < A S x := by
  unfold A
  have : 0 < 1 + deriv S x ^ 2 := by positivity
  positivity

lemma A_sq (x : ℝ) : A S x ^ 2 * (1 + deriv S x ^ 2) = 1 := by
  have hq : 0 < 1 + deriv S x ^ 2 := by positivity
  unfold A
  rw [inv_pow, Real.sq_sqrt hq.le]
  field_simp

lemma cd1 (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (deriv S) := (contDiff_infty_iff_deriv.mp hS).2

lemma cd2 (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (deriv (deriv S)) :=
  (contDiff_infty_iff_deriv.mp (cd1 hS)).2

lemma cdA (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (A S) := by
  have h1 := cd1 hS
  have h2 : ContDiff ℝ ∞ (fun x => 1 + deriv S x ^ 2) := by fun_prop
  have h3 : ContDiff ℝ ∞ (fun x => √(1 + deriv S x ^ 2)) :=
    h2.sqrt (fun x => by
      show 1 + deriv S x ^ 2 ≠ 0
      positivity)
  exact h3.inv (fun x => by
    show √(1 + deriv S x ^ 2) ≠ 0
    have : 0 < 1 + deriv S x ^ 2 := by positivity
    positivity)

lemma cdC (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (C S) := by
  have h1 := cd1 hS
  have h2 := cd2 hS
  have hA := cdA hS
  unfold C
  fun_prop

lemma hasDerivAt_A (hS : ContDiff ℝ ∞ S) (x : ℝ) :
    HasDerivAt (A S) (-(A S x) ^ 3 * deriv S x * deriv (deriv S) x) x := by
  have d1S : Differentiable ℝ (deriv S) := (contDiff_infty_iff_deriv.mp (cd1 hS)).1
  have hq : 0 < 1 + deriv S x ^ 2 := by positivity
  have hr : 0 < √(1 + deriv S x ^ 2) := Real.sqrt_pos.mpr hq
  have h : HasDerivAt (A S) _ x :=
    ((((d1S x).hasDerivAt.pow 2).const_add 1).sqrt hq.ne').inv hr.ne'
  refine h.congr_deriv ?_
  unfold A
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma hasDerivAt_snd (x y : ℝ) : HasDerivAt (fun s => F S (x, s)) (G2 S x y) y := by
  have hu : HasDerivAt (fun s : ℝ => s - S x) 1 y := (hasDerivAt_id' y).sub_const _
  have he := (hu.const_mul (C S x)).exp
  have h : HasDerivAt (fun s => F S (x, s)) _ y := (hu.const_mul (A S x)).mul he
  refine h.congr_deriv ?_
  unfold G2
  ring

lemma hasDerivAt_fst (hS : ContDiff ℝ ∞ S) (x y : ℝ) :
    HasDerivAt (fun s => F S (s, y)) (G1 S x y) x := by
  have dS : Differentiable ℝ S := (contDiff_infty_iff_deriv.mp hS).1
  have dA : Differentiable ℝ (A S) := (contDiff_infty_iff_deriv.mp (cdA hS)).1
  have dC : Differentiable ℝ (C S) := (contDiff_infty_iff_deriv.mp (cdC hS)).1
  have hu : HasDerivAt (fun s => y - S s) (-deriv S x) x := (dS x).hasDerivAt.const_sub y
  have he := ((dC x).hasDerivAt.mul hu).exp
  have h : HasDerivAt (fun s => F S (s, y)) _ x := ((dA x).hasDerivAt.mul hu).mul he
  refine h.congr_deriv ?_
  unfold G1
  simp only [Pi.mul_apply]
  ring

lemma d2F : d2 (F S) = fun p => G2 S p.1 p.2 := by
  funext p
  exact (hasDerivAt_snd p.1 p.2).deriv

lemma d1F (hS : ContDiff ℝ ∞ S) : d1 (F S) = fun p => G1 S p.1 p.2 := by
  funext p
  exact (hasDerivAt_fst hS p.1 p.2).deriv

lemma v1 (hS : ContDiff ℝ ∞ S) (x : ℝ) : d1 (F S) (x, S x) = -(A S x * deriv S x) := by
  rw [d1F hS]
  simp [G1]

lemma v2 (x : ℝ) : d2 (F S) (x, S x) = A S x := by
  rw [d2F]
  simp [G2]

lemma d22 (x : ℝ) : d2 (d2 (F S)) (x, S x) = 2 * A S x * C S x := by
  rw [d2F]
  have hu : HasDerivAt (fun s : ℝ => s - S x) 1 (S x) := (hasDerivAt_id' _).sub_const _
  have he := (hu.const_mul (C S x)).exp
  have h1 := (hu.const_mul (C S x)).const_add 1
  have h := (he.const_mul (A S x)).mul h1
  show deriv (fun s => G2 S x s) (S x) = _
  unfold G2
  exact h.deriv.trans (by simp; ring)

lemma d12 (hS : ContDiff ℝ ∞ S) (x : ℝ) :
    d1 (d2 (F S)) (x, S x) = deriv (A S) x - 2 * A S x * C S x * deriv S x := by
  rw [d2F]
  have dS : Differentiable ℝ S := (contDiff_infty_iff_deriv.mp hS).1
  have dA : Differentiable ℝ (A S) := (contDiff_infty_iff_deriv.mp (cdA hS)).1
  have dC : Differentiable ℝ (C S) := (contDiff_infty_iff_deriv.mp (cdC hS)).1
  have hu : HasDerivAt (fun s => S x - S s) (-deriv S x) x := (dS x).hasDerivAt.const_sub (S x)
  have hw := (dC x).hasDerivAt.mul hu
  have he := hw.exp
  have h1 := hw.const_add 1
  have h := ((dA x).hasDerivAt.mul he).mul h1
  show deriv (fun s => G2 S s (S x)) x = _
  unfold G2
  exact h.deriv.trans (by simp; ring)

lemma d21 (hS : ContDiff ℝ ∞ S) (x : ℝ) :
    d2 (d1 (F S)) (x, S x) = deriv (A S) x - 2 * A S x * C S x * deriv S x := by
  rw [d1F hS]
  have hu : HasDerivAt (fun s : ℝ => s - S x) 1 (S x) := (hasDerivAt_id' _).sub_const _
  have he := (hu.const_mul (C S x)).exp
  have hP := ((hu.const_mul (deriv (A S) x)).sub_const (A S x * deriv S x)).add
    ((hu.const_mul (A S x)).mul ((hu.const_mul (deriv (C S) x)).sub_const (C S x * deriv S x)))
  have h := he.mul hP
  show deriv (fun s => G1 S x s) (S x) = _
  unfold G1
  exact h.deriv.trans (by simp; ring)

lemma d11 (hS : ContDiff ℝ ∞ S) (x : ℝ) :
    d1 (d1 (F S)) (x, S x) = 2 * A S x * C S x * deriv S x ^ 2 - 2 * deriv (A S) x * deriv S x
      - A S x * deriv (deriv S) x := by
  rw [d1F hS]
  have dS : Differentiable ℝ S := (contDiff_infty_iff_deriv.mp hS).1
  have dS1 : Differentiable ℝ (deriv S) := (contDiff_infty_iff_deriv.mp (cd1 hS)).1
  have dA : Differentiable ℝ (A S) := (contDiff_infty_iff_deriv.mp (cdA hS)).1
  have dA1 : Differentiable ℝ (deriv (A S)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (cdA hS)).2).1
  have dC : Differentiable ℝ (C S) := (contDiff_infty_iff_deriv.mp (cdC hS)).1
  have dC1 : Differentiable ℝ (deriv (C S)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (cdC hS)).2).1
  have hu : HasDerivAt (fun s => S x - S s) (-deriv S x) x := (dS x).hasDerivAt.const_sub (S x)
  have he := ((dC x).hasDerivAt.mul hu).exp
  have hP := (((dA1 x).hasDerivAt.mul hu).sub ((dA x).hasDerivAt.mul (dS1 x).hasDerivAt)).add
    (((dA x).hasDerivAt.mul hu).mul
      (((dC1 x).hasDerivAt.mul hu).sub ((dC x).hasDerivAt.mul (dS1 x).hasDerivAt)))
  have h := he.mul hP
  show deriv (fun s => G1 S s (S x)) x = _
  unfold G1
  exact h.deriv.trans (by simp; ring)

/-- The general construction: for every smooth `S`, `F S` is smooth, vanishes exactly on the
graph of `S`, and satisfies both conditions there. -/
theorem key (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (F S) ∧ (∀ p, F S p = 0 ↔ p.2 = S p.1) ∧
    (∀ p, F S p = 0 → d1 (F S) p ^ 2 + d2 (F S) p ^ 2 = 1) ∧
    (∀ p, F S p = 0 →
      d1 (d1 (F S)) p * d1 (F S) p + d2 (d1 (F S)) p * d2 (F S) p = 0 ∧
      d1 (d2 (F S)) p * d1 (F S) p + d2 (d2 (F S)) p * d2 (F S) p = 0) := by
  have hA := cdA hS
  have hC := cdC hS
  have hz : ∀ p, F S p = 0 ↔ p.2 = S p.1 := by
    intro p
    have := A_pos (S := S) p.1
    simp [F, this.ne', Real.exp_ne_zero, sub_eq_zero]
  refine ⟨?_, hz, ?_, ?_⟩
  · unfold F
    fun_prop
  · rintro ⟨x, y⟩ hp
    have hy : y = S x := (hz _).mp hp
    subst hy
    rw [v1 hS, v2]
    linear_combination A_sq (S := S) x
  · rintro ⟨x, y⟩ hp
    have hy : y = S x := (hz _).mp hp
    subst hy
    rw [d11 hS, d21 hS, d12 hS, d22, v1 hS, v2, (hasDerivAt_A hS x).deriv]
    have hsq := A_sq (S := S) x
    unfold C
    constructor
    · linear_combination (A S x ^ 2 * deriv S x * deriv (deriv S) x *
        (A S x ^ 2 * deriv S x ^ 2 - 1)) * hsq
    · linear_combination (-(A S x ^ 4 * deriv S x ^ 2 * deriv (deriv S) x)) * hsq

lemma cdSn (n : ℕ) : ContDiff ℝ ∞ (Sn n) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => x ^ 2 + 1 / ((n : ℝ) + 1)) := by fun_prop
  exact h.sqrt (fun x => by
    show x ^ 2 + 1 / ((n : ℝ) + 1) ≠ 0
    positivity)

lemma sqrt_bound (x e : ℝ) (he : 0 < e) : abs (√(x ^ 2 + e) - |x|) ≤ √e := by
  have h1 : |x| ≤ √(x ^ 2 + e) := Real.abs_le_sqrt (by linarith)
  have h2 : √(x ^ 2 + e) ≤ |x| + √e := by
    calc √(x ^ 2 + e) ≤ √((|x| + √e) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [abs_nonneg x, Real.sqrt_nonneg e, Real.sq_sqrt he.le, sq_abs x]
      _ = |x| + √e := Real.sqrt_sq (by positivity)
  rw [abs_le]
  constructor <;> linarith [Real.sqrt_nonneg e]

theorem solution : ∃ f : ℕ → ℝ × ℝ → ℝ,
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
    Tendsto (fun n => Metric.hausdorffEDist (f n ⁻¹' {0}) {p : ℝ × ℝ | p.2 = |p.1|}) atTop (𝓝 0) ∧
    (∀ n p, f n p = 0 → d1 (f n) p ^ 2 + d2 (f n) p ^ 2 = 1) ∧
    (∀ n p, f n p = 0 →
      d1 (d1 (f n)) p * d1 (f n) p + d2 (d1 (f n)) p * d2 (f n) p = 0 ∧
      d1 (d2 (f n)) p * d1 (f n) p + d2 (d2 (f n)) p * d2 (f n) p = 0) := by
  refine ⟨fun n => F (Sn n), fun n => (key (cdSn n)).1, ?_, fun n => (key (cdSn n)).2.2.1,
    fun n => (key (cdSn n)).2.2.2⟩
  have hb : ∀ n : ℕ, Metric.hausdorffEDist (F (Sn n) ⁻¹' {0}) {p : ℝ × ℝ | p.2 = |p.1|} ≤
      ENNReal.ofReal (√(1 / ((n : ℝ) + 1))) := by
    intro n
    have he : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hz := (key (cdSn n)).2.1
    apply Metric.hausdorffEDist_le_of_mem_edist
    · intro p hp
      have hp' : p.2 = Sn n p.1 := (hz p).mp hp
      refine ⟨(p.1, |p.1|), rfl, ?_⟩
      rw [edist_le_ofReal (Real.sqrt_nonneg _), Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp',
        sub_self, abs_zero]
      exact max_le (Real.sqrt_nonneg _) (sqrt_bound _ _ he)
    · intro p hp
      have hp : p.2 = |p.1| := hp
      refine ⟨(p.1, Sn n p.1), (hz _).mpr rfl, ?_⟩
      rw [edist_le_ofReal (Real.sqrt_nonneg _), Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp,
        sub_self, abs_zero, abs_sub_comm]
      exact max_le (Real.sqrt_nonneg _) (sqrt_bound _ _ he)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (√(1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.sqrt
    rw [Real.sqrt_zero] at h0
    simpa using ENNReal.tendsto_ofReal h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => zero_le) hb

end OMA.P_mo_392519

theorem OMA.solution : type_of% @OMA.S_mo_392519.main := OMA.P_mo_392519.solution
