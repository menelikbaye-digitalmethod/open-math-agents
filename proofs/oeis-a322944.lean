import OMAStatements.S_oeis_a322944

/-!
# Proof of OEIS A322944 conjecture

The polynomials `OMA.S_oeis_a322944.poly n` are shown to coincide with the real polynomial family
`Q n` defined by `Q 0 = 1` and `Q (n + 1) = (X + C (n + 1)) * Q n + C 3 * X * (Q n).derivative`.
This identification is established by taking derivatives at `t = 0` of the generating function
`g x t = (1 - t)⁻¹ * exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1))`, which satisfies the ODE
`(1 - t) ^ 4 * g' = ((1 - t) ^ 3 + x) * g`.
Repeated application of Rolle's theorem to `F n t = t ^ (n + 1) * exp (-t ^ 3 / 3) * Q n (-t ^ 3)`
on `[0, ∞)` shows by induction that `Q n` has `n` distinct strictly negative real roots.
Since `poly n` is monic of degree `n`, it splits completely into `n` distinct linear factors with
negative real roots, so every complex root is real, negative, and simple.
-/

open Polynomial

namespace OMA.Proof_oeis_a322944

noncomputable def Q : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X + C ((n : ℝ) + 1)) * Q n + C 3 * X * (Q n).derivative

lemma Q_monic_and_deg (n : ℕ) : (Q n).Monic ∧ (Q n).natDegree = n := by
  induction n with
  | zero =>
    simp [Q]
  | succ n ih =>
    rcases ih with ⟨hm, hd⟩
    have h1 : ((X + C ((n : ℝ) + 1)) * Q n).Monic := (monic_X_add_C _).mul hm
    have h1deg : ((X + C ((n : ℝ) + 1)) * Q n).natDegree = n + 1 := by
      rw [natDegree_mul (monic_X_add_C _).ne_zero hm.ne_zero, natDegree_X_add_C, hd, add_comm]
    have h2lt : (C (3 : ℝ) * X * (Q n).derivative).degree <
        ((X + C ((n : ℝ) + 1)) * Q n).degree := by
      rw [degree_eq_natDegree h1.ne_zero, h1deg]
      cases n with
      | zero =>
        simp [Q]
      | succ m =>
        by_cases h0 : C (3 : ℝ) * X * (Q (m + 1)).derivative = 0
        · rw [h0, degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree h0]
          norm_cast
          calc
            (C (3 : ℝ) * X * (Q (m + 1)).derivative).natDegree
                ≤ (C (3 : ℝ) * X).natDegree + (Q (m + 1)).derivative.natDegree := natDegree_mul_le
            _ ≤ 1 + ((Q (m + 1)).natDegree - 1) := by
              have hcx : (C (3 : ℝ) * X).natDegree ≤ 1 := by
                calc (C (3 : ℝ) * X).natDegree
                    ≤ (C (3 : ℝ)).natDegree + X.natDegree := natDegree_mul_le
                  _ ≤ 0 + 1 := by simp
                  _ = 1 := by omega
              exact Nat.add_le_add hcx (natDegree_derivative_le (Q (m + 1)))
            _ = m + 1 := by rw [hd]; omega
            _ < m + 2 := by omega
    refine ⟨?_, ?_⟩
    · rw [Q]
      exact h1.add_of_left h2lt
    · rw [Q, natDegree_add_eq_left_of_degree_lt h2lt, h1deg]

noncomputable def g (x t : ℝ) : ℝ :=
  (1 - t)⁻¹ * Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1))

noncomputable def h (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((1 - t) ^ (n + 1))⁻¹ * Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) *
    (Q n).eval (x * ((1 - t) ^ 3)⁻¹)

lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
  have h1 := (hasDerivAt_id t).const_sub (1 : ℝ)
  simpa using h1

lemma hasDerivAt_inv_one_sub_pow (k : ℕ) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (fun u : ℝ => ((1 - u) ^ k)⁻¹) ((k : ℝ) * ((1 - t) ^ (k + 1))⁻¹) t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hpow : HasDerivAt (fun u : ℝ => (1 - u) ^ k)
      ((k : ℝ) * (1 - t) ^ (k - 1) * (-1)) t :=
    (hasDerivAt_one_sub t).pow k
  have hinv : HasDerivAt (fun u : ℝ => ((1 - u) ^ k)⁻¹)
      (-((k : ℝ) * (1 - t) ^ (k - 1) * (-1)) / ((1 - t) ^ k) ^ 2) t :=
    hpow.inv (pow_ne_zero k h1t)
  have heq : (k : ℝ) * ((1 - t) ^ (k + 1))⁻¹ =
      -((k : ℝ) * (1 - t) ^ (k - 1) * (-1)) / ((1 - t) ^ k) ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      field_simp [h1t]
      ring
  rwa [heq]

lemma h_hasDerivAt (x : ℝ) (n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (h x n) (h x (n + 1) t) t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hd_pow : HasDerivAt (fun u : ℝ => ((1 - u) ^ (n + 1))⁻¹)
      (((n + 1 : ℕ) : ℝ) * ((1 - t) ^ (n + 2))⁻¹) t :=
    hasDerivAt_inv_one_sub_pow (n + 1) ht
  have hd_inv3 : HasDerivAt (fun u : ℝ => ((1 - u) ^ 3)⁻¹)
      ((3 : ℝ) * ((1 - t) ^ 4)⁻¹) t := by
    simpa using hasDerivAt_inv_one_sub_pow 3 ht
  have hd_exp : HasDerivAt (fun u : ℝ => Real.exp (x / 3 * (((1 - u) ^ 3)⁻¹ - 1)))
      (Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) * (x * ((1 - t) ^ 4)⁻¹)) t := by
    have hinner : HasDerivAt (fun u : ℝ => x / 3 * (((1 - u) ^ 3)⁻¹ - 1))
        (x / 3 * ((3 : ℝ) * ((1 - t) ^ 4)⁻¹)) t :=
      (hd_inv3.sub_const 1).const_mul (x / 3)
    have hexp := hinner.exp
    have heq : Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) * (x * ((1 - t) ^ 4)⁻¹) =
        Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) * (x / 3 * (3 * ((1 - t) ^ 4)⁻¹)) := by
      ring
    rwa [heq]
  have hd_arg : HasDerivAt (fun u : ℝ => x * ((1 - u) ^ 3)⁻¹)
      (x * ((3 : ℝ) * ((1 - t) ^ 4)⁻¹)) t :=
    hd_inv3.const_mul x
  have hd_poly : HasDerivAt (fun u : ℝ => (Q n).eval (x * ((1 - u) ^ 3)⁻¹))
      ((Q n).derivative.eval (x * ((1 - t) ^ 3)⁻¹) * (x * ((3 : ℝ) * ((1 - t) ^ 4)⁻¹))) t := by
    simpa [Function.comp_def] using
      ((Q n).hasDerivAt (x * ((1 - t) ^ 3)⁻¹)).comp t hd_arg
  have hprod : HasDerivAt (h x n)
      ((((n + 1 : ℕ) : ℝ) * ((1 - t) ^ (n + 2))⁻¹ * Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) +
        ((1 - t) ^ (n + 1))⁻¹ * (Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) * (x * ((1 - t) ^ 4)⁻¹))) *
        (Q n).eval (x * ((1 - t) ^ 3)⁻¹) +
        ((1 - t) ^ (n + 1))⁻¹ * Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) *
        ((Q n).derivative.eval (x * ((1 - t) ^ 3)⁻¹) * (x * ((3 : ℝ) * ((1 - t) ^ 4)⁻¹)))) t :=
    (hd_pow.mul hd_exp).mul hd_poly
  have heq : h x (n + 1) t =
      (((n + 1 : ℕ) : ℝ) * ((1 - t) ^ (n + 2))⁻¹ * Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) +
        ((1 - t) ^ (n + 1))⁻¹ * (Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) * (x * ((1 - t) ^ 4)⁻¹))) *
        (Q n).eval (x * ((1 - t) ^ 3)⁻¹) +
        ((1 - t) ^ (n + 1))⁻¹ * Real.exp (x / 3 * (((1 - t) ^ 3)⁻¹ - 1)) *
        ((Q n).derivative.eval (x * ((1 - t) ^ 3)⁻¹) * (x * ((3 : ℝ) * ((1 - t) ^ 4)⁻¹))) := by
    simp only [h, Q, eval_add, eval_mul, eval_X, eval_C]
    push_cast
    field_simp [h1t]
    ring
  rwa [heq]

lemma iteratedDeriv_g (x : ℝ) (n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    iteratedDeriv n (g x) t = h x n t := by
  induction n generalizing t with
  | zero =>
    simp [g, h, Q]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (g x) =ᶠ[nhds t] h x n := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact ih hu
    rw [heq.deriv_eq, (h_hasDerivAt x n ht).deriv]

lemma iteratedDeriv_g_zero (x : ℝ) (n : ℕ) :
    iteratedDeriv n (g x) 0 = (Q n).eval x := by
  rw [iteratedDeriv_g x n (by norm_num)]
  simp [h]

def SmoothAwayOne (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ u : ℝ, u ≠ 1 → DifferentiableAt ℝ (iteratedDeriv k f) u

lemma smoothAwayOne_g (x : ℝ) : SmoothAwayOne (g x) := by
  intro k u hu
  have heq : h x k =ᶠ[nhds u] iteratedDeriv k (g x) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    exact (iteratedDeriv_g x k hv).symm
  exact (h_hasDerivAt x k hu).differentiableAt.congr_of_eventuallyEq heq.symm

lemma smoothAwayOne_deriv {f : ℝ → ℝ} (hf : SmoothAwayOne f) : SmoothAwayOne (deriv f) := by
  intro k u hu
  rw [show iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f from
    (iteratedDeriv_succ' (f := f) (n := k)).symm]
  exact hf (k + 1) u hu

lemma iteratedDeriv_one_sub_mul {f : ℝ → ℝ} (hf : SmoothAwayOne f) (m : ℕ) {t : ℝ} (ht : t ≠ 1) :
    iteratedDeriv m (fun u => (1 - u) * f u) t =
      (1 - t) * iteratedDeriv m f t - (m : ℝ) * iteratedDeriv (m - 1) f t := by
  induction m generalizing t with
  | zero =>
    simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun u => (1 - u) * f u) =ᶠ[nhds t]
        fun u => (1 - u) * iteratedDeriv m f u - (m : ℝ) * iteratedDeriv (m - 1) f u := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := hasDerivAt_one_sub t
    have hdm : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) t := by
      rw [iteratedDeriv_succ]
      exact (hf m t ht).hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) * iteratedDeriv m f u)
        ((-1) * iteratedDeriv m f t + (1 - t) * iteratedDeriv (m + 1) f t) t :=
      hsub.mul hdm
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      rw [h1.deriv]
      simp only [Nat.add_sub_cancel]
      ring
    | succ k =>
      have hdk : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (hf k t ht).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => ((k + 1 : ℕ) : ℝ) * iteratedDeriv k f u)
          (((k + 1 : ℕ) : ℝ) * iteratedDeriv (k + 1) f t) t :=
        hdk.const_mul ((k + 1 : ℕ) : ℝ)
      have hdiff : HasDerivAt
          (fun u : ℝ => (1 - u) * iteratedDeriv (k + 1) f u -
            ((k + 1 : ℕ) : ℝ) * iteratedDeriv k f u)
          ((-1) * iteratedDeriv (k + 1) f t + (1 - t) * iteratedDeriv (k + 1 + 1) f t -
            ((k + 1 : ℕ) : ℝ) * iteratedDeriv (k + 1) f t) t :=
        h1.sub h2
      simp only [Nat.add_sub_cancel]
      rw [hdiff.deriv]
      push_cast
      ring

lemma iteratedDeriv_one_sub_mul_succ {f : ℝ → ℝ} (hf : SmoothAwayOne f) (m : ℕ) {t : ℝ}
    (ht : t ≠ 1) :
    iteratedDeriv (m + 1) (fun u => (1 - u) * f u) t =
      (1 - t) * iteratedDeriv (m + 1) f t - ((m + 1 : ℕ) : ℝ) * iteratedDeriv m f t := by
  simpa only [Nat.add_sub_cancel] using iteratedDeriv_one_sub_mul hf (m + 1) ht

lemma smoothAwayOne_one_sub_mul {f : ℝ → ℝ} (hf : SmoothAwayOne f) :
    SmoothAwayOne (fun u => (1 - u) * f u) := by
  intro k u hu
  have heq : (fun v => (1 - v) * iteratedDeriv k f v - (k : ℝ) * iteratedDeriv (k - 1) f v) =ᶠ[nhds u]
      iteratedDeriv k (fun v => (1 - v) * f v) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    exact (iteratedDeriv_one_sub_mul hf k hv).symm
  have hd : DifferentiableAt ℝ
      (fun v => (1 - v) * iteratedDeriv k f v - (k : ℝ) * iteratedDeriv (k - 1) f v) u :=
    ((hasDerivAt_one_sub u).differentiableAt.mul (hf k u hu)).sub
      ((hf (k - 1) u hu).const_mul (k : ℝ))
  exact hd.congr_of_eventuallyEq heq.symm

lemma iteratedDeriv_add_smooth {f₁ f₂ : ℝ → ℝ} (h1 : SmoothAwayOne f₁) (h2 : SmoothAwayOne f₂)
    (m : ℕ) {t : ℝ} (ht : t ≠ 1) :
    iteratedDeriv m (fun u => f₁ u + f₂ u) t = iteratedDeriv m f₁ t + iteratedDeriv m f₂ t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun u => f₁ u + f₂ u) =ᶠ[nhds t]
        fun u => iteratedDeriv m f₁ u + iteratedDeriv m f₂ u := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    have hadd : HasDerivAt (fun u => iteratedDeriv m f₁ u + iteratedDeriv m f₂ u)
        (deriv (iteratedDeriv m f₁) t + deriv (iteratedDeriv m f₂) t) t :=
      (h1 m t ht).hasDerivAt.add (h2 m t ht).hasDerivAt
    exact hadd.deriv

lemma iteratedDeriv_const_mul_smooth (c : ℝ) {f : ℝ → ℝ} (hf : SmoothAwayOne f)
    (m : ℕ) {t : ℝ} (ht : t ≠ 1) :
    iteratedDeriv m (fun u => c * f u) t = c * iteratedDeriv m f t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun u => c * f u) =ᶠ[nhds t]
        fun u => c * iteratedDeriv m f u := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    have hmul : HasDerivAt (fun u => c * iteratedDeriv m f u)
        (c * deriv (iteratedDeriv m f) t) t :=
      (hf m t ht).hasDerivAt.const_mul c
    exact hmul.deriv

lemma smoothAwayOne_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : SmoothAwayOne f) :
    SmoothAwayOne (fun u => c * f u) := by
  intro k u hu
  have heq : (fun v => c * iteratedDeriv k f v) =ᶠ[nhds u] iteratedDeriv k (fun v => c * f v) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    exact (iteratedDeriv_const_mul_smooth c hf k hv).symm
  exact ((hf k u hu).const_mul c).congr_of_eventuallyEq heq.symm

lemma Q_recurrence_eval (n : ℕ) (x : ℝ) :
    (Q (n + 4)).eval x =
      (x + (4 * (n : ℝ) + 13)) * (Q (n + 3)).eval x -
        (3 * ((n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * (Q (n + 2)).eval x +
        (((n : ℝ) + 3) * ((n : ℝ) + 2) * (4 * (n : ℝ) + 7)) * (Q (n + 1)).eval x -
        (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 1) ^ 2) * (Q n).eval x := by
  have hg : SmoothAwayOne (g x) := smoothAwayOne_g x
  have hdg : SmoothAwayOne (deriv (g x)) := smoothAwayOne_deriv hg
  have hode : (fun u => (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * deriv (g x) u)))) =ᶠ[nhds (0 : ℝ)]
      (fun u => (1 - u) * ((1 - u) * ((1 - u) * g x u)) + x * g x u) := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 1)] with u hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
    have hd : deriv (g x) u = h x 1 u := by
      have := iteratedDeriv_g x 1 hu
      simpa [iteratedDeriv_one] using this
    have h0 : g x u = h x 0 u := by
      have := iteratedDeriv_g x 0 hu
      simpa using this
    rw [hd, h0]
    simp only [h, Q, eval_add, eval_mul, eval_X, eval_C, eval_one, derivative_one, mul_zero,
      add_zero, Nat.cast_zero, zero_add]
    field_simp [h1u]
    ring
  have hiter : iteratedDeriv (n + 3)
      (fun u => (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * deriv (g x) u)))) 0 =
      iteratedDeriv (n + 3)
      (fun u => (1 - u) * ((1 - u) * ((1 - u) * g x u)) + x * g x u) 0 :=
    hode.iteratedDeriv_eq (n + 3)
  have hs1 := smoothAwayOne_one_sub_mul hdg
  have hs2 := smoothAwayOne_one_sub_mul hs1
  have hs3 := smoothAwayOne_one_sub_mul hs2
  have hg1 := smoothAwayOne_one_sub_mul hg
  have hg2 := smoothAwayOne_one_sub_mul hg1
  have hg3 := smoothAwayOne_one_sub_mul hg2
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  rw [iteratedDeriv_one_sub_mul_succ hs3 (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hs2 (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hs2 (n + 1) h01,
      iteratedDeriv_one_sub_mul_succ hs1 (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hs1 (n + 1) h01,
      iteratedDeriv_one_sub_mul_succ hs1 n h01,
      iteratedDeriv_one_sub_mul_succ hdg (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hdg (n + 1) h01,
      iteratedDeriv_one_sub_mul_succ hdg n h01,
      iteratedDeriv_one_sub_mul hdg n h01] at hiter
  rw [iteratedDeriv_add_smooth hg3 (smoothAwayOne_const_mul x hg) (n + 3) h01,
      iteratedDeriv_const_mul_smooth x hg (n + 3) h01,
      iteratedDeriv_one_sub_mul_succ hg2 (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hg1 (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hg1 (n + 1) h01,
      iteratedDeriv_one_sub_mul_succ hg (n + 2) h01,
      iteratedDeriv_one_sub_mul_succ hg (n + 1) h01,
      iteratedDeriv_one_sub_mul_succ hg n h01] at hiter
  have hd_shift : ∀ k : ℕ, iteratedDeriv k (deriv (g x)) 0 = iteratedDeriv (k + 1) (g x) 0 := by
    intro k
    exact congrFun (iteratedDeriv_succ' (f := g x) (n := k)).symm 0
  simp only [sub_zero, one_mul, hd_shift] at hiter
  cases n with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_zero, zero_mul, sub_zero, iteratedDeriv_g_zero] at hiter ⊢
    push_cast at hiter ⊢
    linarith
  | succ m =>
    simp only [Nat.add_sub_cancel, iteratedDeriv_g_zero] at hiter ⊢
    push_cast at hiter ⊢
    linarith

lemma Q_recurrence (n : ℕ) :
    Q (n + 4) =
      (X + C (4 * (n : ℝ) + 13)) * Q (n + 3) -
        C (3 * ((n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * Q (n + 2) +
        C (((n : ℝ) + 3) * ((n : ℝ) + 2) * (4 * (n : ℝ) + 7)) * Q (n + 1) -
        C (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 1) ^ 2) * Q n := by
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]
  exact Q_recurrence_eval n x

lemma poly_eq_Q_map (n : ℕ) :
    OMA.S_oeis_a322944.poly n = (Q n).map Complex.ofRealHom := by
  match n with
  | 0 =>
    simp [OMA.S_oeis_a322944.poly, Q]
  | 1 =>
    simp [OMA.S_oeis_a322944.poly, Q]
  | 2 =>
    simp [OMA.S_oeis_a322944.poly, Q, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, derivative_add, derivative_X, map_ofNat]
    ring
  | 3 =>
    simp [OMA.S_oeis_a322944.poly, Q, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, derivative_add, derivative_mul, derivative_X, map_ofNat]
    ring
  | n + 4 =>
    rw [OMA.S_oeis_a322944.poly, Q_recurrence n,
      poly_eq_Q_map (n + 3), poly_eq_Q_map (n + 2), poly_eq_Q_map (n + 1), poly_eq_Q_map n]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Complex.ofRealHom_eq_coe]
    push_cast
    ring

noncomputable def F (n : ℕ) (t : ℝ) : ℝ :=
  t ^ (n + 1) * Real.exp (-(t ^ 3) / 3) * (Q n).eval (-(t ^ 3))

lemma F_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (F n) (t ^ n * Real.exp (-(t ^ 3) / 3) * (Q (n + 1)).eval (-(t ^ 3))) t := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
    simpa using hasDerivAt_pow (n + 1) t
  have hcube : HasDerivAt (fun u : ℝ => -(u ^ 3)) (-(3 * t ^ 2)) t := by
    have hp : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    exact hp.neg
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 3) / 3))
      (Real.exp (-(t ^ 3) / 3) * (-(t ^ 2))) t := by
    have hdiv := (hcube.div_const 3).exp
    have heq : Real.exp (-(t ^ 3) / 3) * -(t ^ 2) =
        Real.exp (-(t ^ 3) / 3) * (-(3 * t ^ 2) / 3) := by
      ring
    rwa [heq]
  have hpoly : HasDerivAt (fun u : ℝ => (Q n).eval (-(u ^ 3)))
      ((Q n).derivative.eval (-(t ^ 3)) * (-(3 * t ^ 2))) t := by
    simpa [Function.comp_def] using ((Q n).hasDerivAt (-(t ^ 3))).comp t hcube
  have hprod : HasDerivAt (F n)
      ((((n + 1 : ℕ) : ℝ) * t ^ n * Real.exp (-(t ^ 3) / 3) +
        t ^ (n + 1) * (Real.exp (-(t ^ 3) / 3) * -(t ^ 2))) * (Q n).eval (-(t ^ 3)) +
        t ^ (n + 1) * Real.exp (-(t ^ 3) / 3) *
        ((Q n).derivative.eval (-(t ^ 3)) * -(3 * t ^ 2))) t :=
    (h1.mul hexp).mul hpoly
  have heq : t ^ n * Real.exp (-(t ^ 3) / 3) * (Q (n + 1)).eval (-(t ^ 3)) =
      (((n + 1 : ℕ) : ℝ) * t ^ n * Real.exp (-(t ^ 3) / 3) +
        t ^ (n + 1) * (Real.exp (-(t ^ 3) / 3) * -(t ^ 2))) * (Q n).eval (-(t ^ 3)) +
        t ^ (n + 1) * Real.exp (-(t ^ 3) / 3) *
        ((Q n).derivative.eval (-(t ^ 3)) * -(3 * t ^ 2)) := by
    simp only [Q, eval_add, eval_mul, eval_X, eval_C]
    push_cast
    ring
  rwa [heq]

lemma F_differentiable (n : ℕ) : Differentiable ℝ (F n) :=
  fun t => (F_hasDerivAt n t).differentiableAt

lemma F_zero (n : ℕ) : F n 0 = 0 := by
  simp [F]

lemma tendsto_pow_mul_exp_neg_cube (k : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t ^ 3) / 3)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with t ht
    have ht2 : 9 ≤ t ^ 2 := by nlinarith
    have ht3 : 3 * t ≤ t ^ 3 := by
      calc 3 * t ≤ 9 * t := by linarith
        _ ≤ t ^ 2 * t := by nlinarith
        _ = t ^ 3 := by ring
    have hle : -(t ^ 3) / 3 ≤ -t := by linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle)
      (pow_nonneg (by linarith) k)

lemma F_tendsto_zero (n : ℕ) : Filter.Tendsto (F n) Filter.atTop (nhds 0) := by
  have heq : F n = fun t : ℝ =>
      ∑ k ∈ Finset.range ((Q n).natDegree + 1),
        ((Q n).coeff k * (-1 : ℝ) ^ k) * (t ^ (n + 1 + 3 * k) * Real.exp (-(t ^ 3) / 3)) := by
    ext t
    simp only [F, eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show -(t ^ 3) = (-1 : ℝ) * t ^ 3 by ring, mul_pow, ← pow_mul, pow_add]
    ring
  rw [heq]
  have hsum := tendsto_finsetSum (Finset.range ((Q n).natDegree + 1)) (fun k _ => by
    simpa only [mul_zero] using (tendsto_pow_mul_exp_neg_cube (n + 1 + 3 * k)).const_mul
      ((Q n).coeff k * (-1 : ℝ) ^ k))
  simpa using hsum

lemma neg_cube_inj : Function.Injective (fun t : ℝ => -(t ^ 3)) := by
  intro a b hab
  have h3 : a ^ 3 = b ^ 3 := by linarith
  exact (Odd.strictMono_pow (Nat.odd_iff.mpr rfl)).injective h3

lemma F_exists_ne_zero (n : ℕ) (a : ℝ) : ∃ t > a, F n t ≠ 0 := by
  have hQne : Q n ≠ 0 := (Q_monic_and_deg n).1.ne_zero
  have hfin_roots : {x : ℝ | (Q n).eval x = 0}.Finite := by
    have hsub : {x : ℝ | (Q n).eval x = 0} ⊆ ((Q n).roots.toFinset : Set ℝ) := by
      intro x hx
      simpa [Multiset.mem_toFinset, mem_roots hQne, IsRoot] using hx
    exact ((Q n).roots.toFinset.finite_toSet).subset hsub
  have hfin : {t : ℝ | (Q n).eval (-(t ^ 3)) = 0}.Finite :=
    hfin_roots.preimage neg_cube_inj.injOn
  have hinf : (Set.Ioi (max a 0) \ {t : ℝ | (Q n).eval (-(t ^ 3)) = 0}).Infinite :=
    (Set.Ioi_infinite (max a 0)).sdiff hfin
  rcases hinf.nonempty with ⟨t, ht_gt, ht_ne⟩
  have hta : t > a := lt_of_le_of_lt (le_max_left a 0) ht_gt
  have ht0 : t > 0 := lt_of_le_of_lt (le_max_right a 0) ht_gt
  refine ⟨t, hta, ?_⟩
  simp only [F]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht0.ne') (Real.exp_pos _).ne') ht_ne

lemma exists_deriv_eq_zero_Ioi_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a t₀ : ℝ}
    (ha : f a = 0) (htop : Filter.Tendsto f Filter.atTop (nhds 0))
    (ht₀a : a < t₀) (hpos : 0 < f t₀) :
    ∃ c > a, deriv f c = 0 := by
  have hev : ∀ᶠ t in Filter.atTop, f t < f t₀ := htop.eventually (Iio_mem_nhds hpos)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  let M : ℝ := max N (t₀ + 1)
  have ht₀M : t₀ < M := lt_of_lt_of_le (by linarith) (le_max_right N (t₀ + 1))
  have hNM : N ≤ M := le_max_left N (t₀ + 1)
  have hfM : f M < f t₀ := hN M hNM
  have hne : (Set.Icc a M).Nonempty := ⟨t₀, ht₀a.le, ht₀M.le⟩
  rcases isCompact_Icc.exists_isMaxOn hne hf.continuous.continuousOn with ⟨c, hc_mem, hc_max⟩
  have hfc : f t₀ ≤ f c := hc_max ⟨ht₀a.le, ht₀M.le⟩
  have hac : a < c := lt_of_le_of_ne hc_mem.1 (by
    intro heq
    rw [← heq, ha] at hfc
    linarith)
  have hcM : c < M := lt_of_le_of_ne hc_mem.2 (by
    intro heq
    rw [heq] at hfc
    linarith)
  have hloc : IsLocalMax f c := hc_max.isLocalMax (Icc_mem_nhds hac hcM)
  exact ⟨c, hac, hloc.deriv_eq_zero⟩

lemma exists_deriv_eq_zero_Ioi {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ}
    (ha : f a = 0) (htop : Filter.Tendsto f Filter.atTop (nhds 0))
    (hne : ∃ t₀ > a, f t₀ ≠ 0) :
    ∃ c > a, deriv f c = 0 := by
  rcases hne with ⟨t₀, ht₀a, hft₀⟩
  rcases lt_or_gt_of_ne hft₀ with hneg | hpos
  · have hfn : Differentiable ℝ (fun t => -f t) := hf.neg
    have htop' : Filter.Tendsto (fun t => -f t) Filter.atTop (nhds 0) := by
      simpa using htop.neg
    rcases exists_deriv_eq_zero_Ioi_pos hfn (by simp [ha]) htop' ht₀a (by linarith) with
      ⟨c, hac, hdc⟩
    refine ⟨c, hac, ?_⟩
    have hdn : deriv (fun t => -f t) c = -deriv f c := (hf c).hasDerivAt.neg.deriv
    linarith
  · exact exists_deriv_eq_zero_Ioi_pos hf ha htop ht₀a hpos

lemma exists_pos_roots (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, (Q n).eval (-(r i) ^ 3) = 0) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rcases ih with ⟨r, hr_mono, hr_pos, hr_root⟩
    let a : Fin (n + 1) → ℝ := Fin.cons 0 r
    have ha_zero_val : a 0 = 0 := rfl
    have ha_mono : StrictMono a := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          exact (lt_irrefl _ hij).elim
        · intro _
          simpa [a] using hr_pos j'
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          exact (Nat.not_lt_zero _ hij).elim
        · intro hij
          exact hr_mono (Fin.succ_lt_succ_iff.mp hij)
    have ha_F : ∀ j : Fin (n + 1), F n (a j) = 0 := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [a] using F_zero n
      · simp [a, F, hr_root i]
    have hstep : ∀ j : Fin (n + 1),
        ∃ c : ℝ, a j < c ∧
          (∀ h : j.val < n, c < a ⟨j.val + 1, by omega⟩) ∧
          deriv (F n) c = 0 := by
      intro j
      by_cases hlt : j.val < n
      · let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
        have hjj' : a j < a j' := ha_mono (by simp [Fin.lt_def, j'])
        rcases exists_deriv_eq_zero hjj' (F_differentiable n).continuous.continuousOn
            ((ha_F j).trans (ha_F j').symm) with ⟨c, hc_mem, hcd⟩
        exact ⟨c, hc_mem.1, fun _ => hc_mem.2, hcd⟩
      · rcases exists_deriv_eq_zero_Ioi (F_differentiable n) (ha_F j) (F_tendsto_zero n)
            (F_exists_ne_zero n (a j)) with ⟨c, hca, hcd⟩
        exact ⟨c, hca, fun h => (hlt h).elim, hcd⟩
    let s : Fin (n + 1) → ℝ := fun j => Classical.choose (hstep j)
    have hs_spec : ∀ j : Fin (n + 1),
        a j < s j ∧ (∀ h : j.val < n, s j < a ⟨j.val + 1, by omega⟩) ∧ deriv (F n) (s j) = 0 :=
      fun j => Classical.choose_spec (hstep j)
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i j hij
      have hi_lt : i.val < n := by omega
      have h1 : s i < a ⟨i.val + 1, by omega⟩ := (hs_spec i).2.1 hi_lt
      have h2 : a ⟨i.val + 1, by omega⟩ ≤ a j := ha_mono.monotone (by simp [Fin.le_def]; omega)
      have h3 : a j < s j := (hs_spec j).1
      linarith
    · intro j
      have h0 : (0 : ℝ) ≤ a j := by
        rw [← ha_zero_val]
        exact ha_mono.monotone (Fin.zero_le j)
      linarith [(hs_spec j).1]
    · intro j
      have h0 : 0 < s j := by
        have h0' : (0 : ℝ) ≤ a j := by
          rw [← ha_zero_val]
          exact ha_mono.monotone (Fin.zero_le j)
        linarith [(hs_spec j).1]
      have hd : (s j) ^ n * Real.exp (-((s j) ^ 3) / 3) * (Q (n + 1)).eval (-((s j) ^ 3)) = 0 := by
        rw [← (F_hasDerivAt n (s j)).deriv]
        exact (hs_spec j).2.2
      have hne : (s j) ^ n * Real.exp (-((s j) ^ 3) / 3) ≠ 0 :=
        mul_ne_zero (pow_ne_zero n h0.ne') (Real.exp_pos _).ne'
      exact (mul_eq_zero.mp hd).resolve_left hne

lemma poly_eq_prod_roots (n : ℕ) :
    ∃ S : Finset ℂ,
      OMA.S_oeis_a322944.poly n = ∏ w ∈ S, (X - C w) ∧
      ∀ w ∈ S, w.im = 0 ∧ w.re < 0 := by
  rcases exists_pos_roots n with ⟨r, hr_mono, hr_pos, hr_root⟩
  let x : Fin n → ℂ := fun i => ((-(r i) ^ 3 : ℝ) : ℂ)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hreal : -(r i) ^ 3 = -(r j) ^ 3 := Complex.ofReal_injective hij
    exact hr_mono.injective (neg_cube_inj hreal)
  let S : Finset ℂ := Finset.univ.image x
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
  let p : ℂ[X] := OMA.S_oeis_a322944.poly n
  have hp_map : p = (Q n).map Complex.ofRealHom := poly_eq_Q_map n
  have hp_monic : p.Monic := by
    rw [hp_map]
    exact (Q_monic_and_deg n).1.map _
  have hp_deg : p.natDegree = n := by
    rw [hp_map, (Q_monic_and_deg n).1.natDegree_map, (Q_monic_and_deg n).2]
  have hS_roots : ∀ w ∈ S, p.IsRoot w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    simp only [IsRoot, hp_map, x]
    rw [show ((-(r i) ^ 3 : ℝ) : ℂ) = Complex.ofRealHom (-(r i) ^ 3) from rfl,
      eval_map_apply, hr_root i, map_zero]
  let q : ℂ[X] := ∏ w ∈ S, (X - C w)
  have hq_monic : q.Monic := monic_prod_of_monic S _ (fun w _ => monic_X_sub_C w)
  have hq_deg : q.natDegree = n := by
    rw [natDegree_prod_of_monic S _ (fun w _ => monic_X_sub_C w)]
    simp [hS_card]
  have hq_dvd : q ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro u _ v _ huv
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huv))
    · intro w hw
      exact dvd_iff_isRoot.mpr (hS_roots w hw)
  rcases hq_dvd with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact hp_monic.ne_zero hu
  have hu_deg : u.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hu
    rw [hp_deg, natDegree_mul hq_monic.ne_zero hu_ne, hq_deg] at hdeg
    omega
  have hu_lc : u.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hp_monic.leadingCoeff, leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hu_one : u = 1 := by
    rw [eq_C_of_natDegree_eq_zero hu_deg]
    have hc : u.coeff 0 = 1 := by
      rwa [← hu_deg]
    rw [hc, map_one]
  refine ⟨S, ?_, ?_⟩
  · simpa [q, hu_one] using hu
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact neg_lt_zero.mpr (pow_pos (hr_pos i) 3)

end OMA.Proof_oeis_a322944

theorem OMA.solution : type_of% @OMA.S_oeis_a322944.main := by
  intro n z hz
  rcases OMA.Proof_oeis_a322944.poly_eq_prod_roots n with ⟨S, hp, hS⟩
  have hz_mem : z ∈ S := by
    rw [hp, Polynomial.eval_prod] at hz
    rcases Finset.prod_eq_zero_iff.mp hz with ⟨w, hwS, hzw⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzw
    rwa [hzw]
  rcases hS z hz_mem with ⟨him, hre⟩
  refine ⟨him, hre, ?_⟩
  have hp_split : OMA.S_oeis_a322944.poly n =
      (Polynomial.X - Polynomial.C z) * ∏ v ∈ S.erase z, (Polynomial.X - Polynomial.C v) := by
    rw [hp, ← Finset.mul_prod_erase S (fun w => Polynomial.X - Polynomial.C w) hz_mem]
  rw [hp_split, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro v hv
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
