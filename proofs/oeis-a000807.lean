import OMAStatements.S_oeis_a000807

/-!
# A000807: the modified Bessel series

With `t = exp x`, `exp (exp x + exp (-x) - 2) = exp (-2) * exp t * exp (1 / t)`, and multiplying the
two exponential series gives `exp (-2) * ∑ exp ((a - b) x) / (a! b!)` over pairs `(a, b)`. On
`|x| < 1` the derivatives of the terms have a summable bound, so the series can be differentiated
term by term: the `2n`-th derivative at `0` is `exp (-2) * ∑ (a - b)^(2n) / (a! b!)`. For `n > 0`
the diagonal `a = b` contributes nothing, the pairs `a > b` and `a < b` contribute the same amount,
and writing `a = m + k + 1`, `b = m` and summing over `m` gives `(k + 1)^(2n) I_(k+1)(2)`.
-/

namespace A000807Proof

open OMA.S_oeis_a000807

/-- The weight `1 / (a! b!)` of the pair `(a, b)`. -/
noncomputable def w (p : ℕ × ℕ) : ℝ :=
  1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))

/-- The frequency `a - b` of the pair `(a, b)`. -/
noncomputable def j (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) - (p.2 : ℝ)

/-- The `(a, b)` term of the series for the `m`-th derivative of the e.g.f. -/
noncomputable def term (m : ℕ) (p : ℕ × ℕ) (x : ℝ) : ℝ :=
  Real.exp (-2) * w p * (j p ^ m * Real.exp (j p * x))

/-- A summable bound for the terms on `|x| ≤ 1`. -/
noncomputable def u (m : ℕ) (p : ℕ × ℕ) : ℝ :=
  Real.exp (-2) * (m.factorial : ℝ) *
    ((Real.exp 2 ^ p.1 / (p.1.factorial : ℝ)) * (Real.exp 2 ^ p.2 / (p.2.factorial : ℝ)))

/-- The e.g.f. of A000807. -/
noncomputable def f : ℝ → ℝ := fun x : ℝ => Real.exp (Real.exp x + Real.exp (-x) - 2)

theorem w_pos (p : ℕ × ℕ) : 0 < w p := by
  unfold w
  have h1 : (0 : ℝ) < p.1.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < p.2.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

theorem abs_j_le (p : ℕ × ℕ) : |j p| ≤ (p.1 : ℝ) + p.2 := by
  unfold j
  have h1 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem summable_u (m : ℕ) : Summable (u m) := by
  unfold u
  apply Summable.mul_left
  exact Summable.mul_of_nonneg (Real.summable_pow_div_factorial _)
    (Real.summable_pow_div_factorial _)
    (fun i => div_nonneg (pow_nonneg (Real.exp_pos 2).le i) (Nat.cast_nonneg _))
    (fun i => div_nonneg (pow_nonneg (Real.exp_pos 2).le i) (Nat.cast_nonneg _))

theorem term_bound (m : ℕ) (p : ℕ × ℕ) (x : ℝ) (hx : |x| ≤ 1) : ‖term m p x‖ ≤ u m p := by
  have hw := w_pos p
  have hj := abs_j_le p
  set A : ℝ := (p.1 : ℝ) + p.2 with hA
  have hA0 : 0 ≤ A := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : |j p ^ m| ≤ A ^ m := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hj m
  have h2 : Real.exp (j p * x) ≤ Real.exp A := by
    apply Real.exp_le_exp.mpr
    calc j p * x ≤ |j p * x| := le_abs_self _
      _ = |j p| * |x| := abs_mul _ _
      _ ≤ A * 1 := mul_le_mul hj hx (abs_nonneg _) hA0
      _ = A := mul_one A
  have hf : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : A ^ m ≤ (m.factorial : ℝ) * Real.exp A := by
    have h := Real.pow_div_factorial_le_exp A hA0 m
    rw [div_le_iff₀ hf, mul_comm] at h
    exact h
  have h4 : Real.exp A * Real.exp A = Real.exp 2 ^ p.1 * Real.exp 2 ^ p.2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hA]
    ring
  have h5 : |j p ^ m| * Real.exp (j p * x) ≤
      (m.factorial : ℝ) * (Real.exp 2 ^ p.1 * Real.exp 2 ^ p.2) := by
    rw [← h4]
    calc |j p ^ m| * Real.exp (j p * x) ≤ A ^ m * Real.exp A :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg hA0 m)
      _ ≤ ((m.factorial : ℝ) * Real.exp A) * Real.exp A :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (m.factorial : ℝ) * (Real.exp A * Real.exp A) := by ring
  unfold term
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-2)), abs_of_pos hw,
    abs_of_pos (Real.exp_pos (j p * x))]
  have h6 : Real.exp (-2) * w p * (|j p ^ m| * Real.exp (j p * x)) ≤
      Real.exp (-2) * w p * ((m.factorial : ℝ) * (Real.exp 2 ^ p.1 * Real.exp 2 ^ p.2)) := by
    exact mul_le_mul_of_nonneg_left h5 (mul_nonneg (Real.exp_pos _).le hw.le)
  refine h6.trans (le_of_eq ?_)
  unfold u w
  ring

theorem summable_term (m : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Summable (fun p => term m p x) :=
  Summable.of_norm_bounded (summable_u m) (fun p => term_bound m p x hx)

theorem hasDerivAt_term (m : ℕ) (p : ℕ × ℕ) (x : ℝ) :
    HasDerivAt (term m p) (term (m + 1) p x) x := by
  have h := ((hasDerivAt_id' (x := x)).const_mul (j p)).exp
  have h2 := (h.const_mul (j p ^ m)).const_mul (Real.exp (-2) * w p)
  have h3 : term m p = fun y => Real.exp (-2) * w p * (j p ^ m * Real.exp (j p * y)) := by
    funext y
    rfl
  rw [h3]
  exact h2.congr_deriv (by unfold term; ring)

theorem hasSum_exp (y : ℝ) : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

theorem f_hasSum (x : ℝ) : HasSum (fun p => term 0 p x) (f x) := by
  have hA := hasSum_exp (Real.exp x)
  have hB := hasSum_exp (Real.exp (-x))
  have hAB := hA.mul hB (Summable.mul_of_nonneg hA.summable hB.summable
    (fun i => div_nonneg (pow_nonneg (Real.exp_pos _).le i) (Nat.cast_nonneg _))
    (fun i => div_nonneg (pow_nonneg (Real.exp_pos _).le i) (Nat.cast_nonneg _)))
  have hC := hAB.mul_left (Real.exp (-2))
  have hf : f x = Real.exp (-2) * (Real.exp (Real.exp x) * Real.exp (Real.exp (-x))) := by
    unfold f
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
    ring
  have hfun : (fun p => term 0 p x) = fun i : ℕ × ℕ => Real.exp (-2) *
      (Real.exp x ^ i.1 / (i.1.factorial : ℝ) * (Real.exp (-x) ^ i.2 / (i.2.factorial : ℝ))) := by
    funext p
    unfold term w j
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, pow_zero, one_mul]
    have he : Real.exp (((p.1 : ℝ) - p.2) * x) =
        Real.exp (p.1 * x) * Real.exp (p.2 * -x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  rw [hf, hfun]
  exact hC

theorem iteratedDeriv_f_eq (m : ℕ) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, iteratedDeriv m f x = ∑' p, term m p x := by
  induction m with
  | zero =>
    intro x _
    rw [iteratedDeriv_zero]
    exact (f_hasSum x).tsum_eq.symm
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m f =ᶠ[nhds x] (fun y => ∑' p, term m p y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ih y hy
    rw [heq.deriv_eq]
    have hd := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-1 : ℝ) 1) (summable_u (m + 1)) isOpen_Ioo
      isPreconnected_Ioo (fun p y _ => hasDerivAt_term m p y)
      (fun p y hy => term_bound (m + 1) p y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩))
      (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
      (summable_term m 0 (by simp)) hx
    exact hd.deriv

theorem key (n : ℕ) (hn : 0 < n) :
    ∃ s : ℝ, HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * n) * besselI (k + 1) 2) s ∧
      a n = 2 * Real.exp (-2) * s := by
  -- the summand of the double series at `x = 0`
  let F : ℕ × ℕ → ℝ := fun p => j p ^ (2 * n) * w p
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg ((even_two_mul n).pow_nonneg _) (w_pos p).le
  have hterm : (fun p => term (2 * n) p 0) = fun p => Real.exp (-2) * F p := by
    funext p
    simp only [term, F, mul_zero, Real.exp_zero, mul_one]
    ring
  have hsF : Summable F := by
    have h := summable_term (2 * n) 0 (by simp)
    rw [hterm] at h
    exact (summable_mul_left_iff (Real.exp_pos (-2)).ne').mp h
  have ha : a n = Real.exp (-2) * ∑' p, F p := by
    have h := iteratedDeriv_f_eq (2 * n) 0 (by norm_num)
    rw [hterm, tsum_mul_left] at h
    exact h
  -- split off the pairs with `a > b`
  let F1 : ℕ × ℕ → ℝ := fun p => if p.2 < p.1 then F p else 0
  have hF1le : ∀ p, F1 p ≤ F p := by
    intro p
    show (if p.2 < p.1 then F p else 0) ≤ F p
    by_cases hc : p.2 < p.1
    · exact (if_pos hc).le
    · exact (if_neg hc).le.trans (hF0 p)
  have hF1nn : ∀ p, 0 ≤ F1 p := by
    intro p
    show 0 ≤ (if p.2 < p.1 then F p else 0)
    by_cases hc : p.2 < p.1
    · exact (hF0 p).trans (if_pos hc).ge
    · exact (if_neg hc).ge
  have hs1 : Summable F1 := Summable.of_nonneg_of_le hF1nn hF1le hsF
  set S1 := ∑' p, F1 p with hS1
  have hF1sum : HasSum F1 S1 := hs1.hasSum
  -- the pairs with `a < b`, by the symmetry `(a, b) ↦ (b, a)`
  have hF2sum : HasSum (fun p : ℕ × ℕ => if p.1 < p.2 then F p else 0) S1 := by
    have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF1sum
    have hfun : (fun p : ℕ × ℕ => if p.1 < p.2 then F p else 0) =
        F1 ∘ ⇑(Equiv.prodComm ℕ ℕ) := by
      funext p
      show (if p.1 < p.2 then F p else 0) =
        (if ((Equiv.prodComm ℕ ℕ) p).2 < ((Equiv.prodComm ℕ ℕ) p).1 then
          F ((Equiv.prodComm ℕ ℕ) p) else 0)
      rw [Equiv.prodComm_apply]
      by_cases hc : p.1 < p.2
      · rw [if_pos hc, if_pos (show p.swap.2 < p.swap.1 from hc)]
        show j p ^ (2 * n) * w p = j p.swap ^ (2 * n) * w p.swap
        simp only [j, w, Prod.fst_swap, Prod.snd_swap]
        rw [show ((p.2 : ℝ) - p.1) = -((p.1 : ℝ) - p.2) by ring, (even_two_mul n).neg_pow]
        ring
      · rw [if_neg hc, if_neg (show ¬ p.swap.2 < p.swap.1 from hc)]
    rw [hfun]
    exact h
  have hFsum : HasSum F (S1 + S1) := by
    convert hF1sum.add hF2sum using 1
    funext p
    simp only [F1]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have h1 : ¬ p.2 < p.1 := by omega
      rw [if_neg h1, if_pos h, zero_add]
    · have hj : j p = 0 := by unfold j; rw [h, sub_self]
      have h1 : ¬ p.2 < p.1 := by omega
      have h2 : ¬ p.1 < p.2 := by omega
      rw [if_neg h1, if_neg h2, add_zero]
      show j p ^ (2 * n) * w p = 0
      rw [hj, zero_pow (show 2 * n ≠ 0 by omega), zero_mul]
    · have h2 : ¬ p.1 < p.2 := by omega
      rw [if_pos h, if_neg h2, add_zero]
  -- reindex the pairs with `a > b` as `(m + k + 1, m)`
  let φ : ℕ × ℕ → ℕ × ℕ := fun q => (q.2 + q.1 + 1, q.2)
  have hφinj : Function.Injective φ := by
    intro q q' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (by omega) h2
  have hφrange : ∀ p, p ∉ Set.range φ → F1 p = 0 := by
    intro p hp
    show (if p.2 < p.1 then F p else 0) = 0
    have hc : ¬ p.2 < p.1 := by
      intro hlt
      apply hp
      exact ⟨(p.1 - p.2 - 1, p.2), Prod.ext (by show p.2 + (p.1 - p.2 - 1) + 1 = p.1; omega) rfl⟩
    rw [if_neg hc]
  have hφsum : HasSum (F1 ∘ φ) S1 := (hφinj.hasSum_iff hφrange).mpr hF1sum
  have hfib := HasSum.prod_fiberwise hφsum (fun k => (hφsum.summable.prod_factor k).hasSum)
  refine ⟨S1, ?_, ?_⟩
  · convert hfib using 1
    funext k
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    have hfun : (fun m => (F1 ∘ φ) (k, m)) = fun m : ℕ => ((k : ℝ) + 1) ^ (2 * n) *
        (((2 : ℝ) / 2) ^ (2 * m + (k + 1)) /
          ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
      funext m
      have hlt : m < m + k + 1 := by omega
      simp only [Function.comp_apply, φ, F1, F, j, w, hlt, ↓reduceIte, h22, one_pow]
      rw [show m + (k + 1) = m + k + 1 from rfl]
      push_cast
      ring
    rw [hfun, tsum_mul_left]
    rfl
  · rw [ha, hFsum.tsum_eq]
    ring

end A000807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a000807.main := fun n hn => A000807Proof.key n hn
