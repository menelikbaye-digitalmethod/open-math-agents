import OMAStatements.S_mo_396478

/-!
# Unique solution of a nonlinear system from the Showcase Showdown game

Source: https://mathoverflow.net/questions/396478
Lean statement credit: Sudharsan Rajendiran (statements/mo-396478.lean, PR #118982)
Lean proof and formalization: bdolan02 (Antigravity / Gemini 4 Neon)

For every integer `n > 1`, we prove that the Showcase Showdown equilibrium system
has a unique solution `(x, y)` in `[0, 1] × [0, 1]` with `x < y`.

Proof outline:
Set `A(t) = 1 + exp t * (t - 1)`, `B(x, y) = 1 + exp x * (y - 1)`, and
`I(x, y) = (1 - B(x, y)^n) / (n * exp x)`. On `0 ≤ x < y ≤ 1`, the system is equivalent
to `F2(x, y) = 0` and `Phi1(x, y) = 0`, where
* `F2(x, y) = B(x, y)^(n-1) - I(x, y) - A(y) * A(x)^(n-1)`,
* `Phi1(x, y) = (1 - exp y * I(x, y)) / (A(y) * (A(x) + (n - 1) * exp x)) - A(x)^(n-2)`.

We establish four elementary monotonicity properties for all `n ≥ 2`:
1. `y ↦ F2(x, y)` is strictly increasing on `[x, 1]`.
2. `y ↦ Phi1(x, y)` is strictly decreasing on `(x, 1]`.
3. `x ↦ Phi1(x, y)` is strictly decreasing on `[0, y]` for `y ∈ (0, 1]`.
4. Whenever `F2(x, y) = 0` with `0 < x < y < 1`, the partial derivative `∂_x F2(x, y)` is
   strictly negative, so `F2(x', y) < 0` for all `x' ∈ (x, y)`.

Existence follows by solving `F2(x, y₂(x)) = 0` uniquely on `[0, x_max]` where `F2(x_max, x_max) = 0`,
proving continuity of `y₂` directly from monotonicity of `F2` in `y`, and applying the intermediate
value theorem to `x ↦ Phi1(x, y₂(x))` using `Phi1(0, y₂(0)) > 0 > Phi1(x_max, x_max)`.
Uniqueness follows immediately from properties (1)-(4).
-/

namespace OMA.P_mo_396478

open Real
open OMA.S_mo_396478

section Proof

private noncomputable def A (t : ℝ) : ℝ :=
  1 + exp t * (t - 1)

private noncomputable def B (x y : ℝ) : ℝ :=
  1 + exp x * (y - 1)

private noncomputable def I (n : ℕ) (x y : ℝ) : ℝ :=
  (1 - B x y ^ n) / ((n : ℝ) * exp x)

private noncomputable def F2 (n : ℕ) (x y : ℝ) : ℝ :=
  B x y ^ (n - 1) - I n x y - A y * A x ^ (n - 1)

private noncomputable def Q (n : ℕ) (x y : ℝ) : ℝ :=
  (1 - exp y * I n x y) / (A x + ((n : ℝ) - 1) * exp x)

private noncomputable def Phi1 (n : ℕ) (x y : ℝ) : ℝ :=
  Q n x y / A y - A x ^ (n - 2)

private lemma A_zero : A 0 = 0 := by
  unfold A; norm_num

private lemma A_one : A 1 = 1 := by
  unfold A; norm_num

private lemma hasDerivAt_A (t : ℝ) : HasDerivAt A (t * exp t) t := by
  have h1 : HasDerivAt (fun s => 1 + exp s * (s - 1))
      (0 + (exp t * (t - 1) + exp t * (1 - 0))) t := by
    exact (hasDerivAt_const t (1 : ℝ)).add
      ((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))))
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma continuous_A : Continuous A :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_A t).continuousAt

private lemma strictMonoOn_A : StrictMonoOn A (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) continuous_A.continuousOn
  intro t ht
  rw [interior_Ici] at ht
  rw [(hasDerivAt_A t).deriv]
  exact mul_pos ht (exp_pos t)

private lemma A_pos {t : ℝ} (ht : 0 < t) : 0 < A t := by
  rw [← A_zero]
  exact strictMonoOn_A (Set.mem_Ici.mpr le_rfl) (le_of_lt ht) ht

private lemma A_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [A_zero]
  · exact le_of_lt (A_pos hlt)

private lemma A_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : A t < 1 := by
  rw [← A_one]
  exact strictMonoOn_A ht0 (by norm_num) ht1

private lemma A_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : A t ≤ 1 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp [A_one]
  · exact le_of_lt (A_lt_one ht0 hlt)

private lemma A_lt_mul_exp {t : ℝ} (ht : 0 < t) : A t < t * exp t := by
  have h1 : 1 < exp t := Real.one_lt_exp_iff.mpr ht
  unfold A
  linarith

private lemma exp_ge_sub_one_mul_A_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (exp 1 - 1) * A x + 1 ≤ exp x := by
  set h : ℝ → ℝ := fun t => exp t - (exp 1 - 1) * A t
  have hderiv : ∀ t, HasDerivAt h (exp t * (1 - (exp 1 - 1) * t)) t := fun t => by
    have h1 := (Real.hasDerivAt_exp t).sub ((hasDerivAt_A t).const_mul (exp 1 - 1))
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hexp1 : 2 < exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have he1pos : 0 < exp 1 - 1 := by linarith
  set c : ℝ := 1 / (exp 1 - 1)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [div_le_one he1pos]; linarith
  have h0 : h 0 = 1 := by simp [h, A_zero]
  have h1 : h 1 = 1 := by simp [h, A_one]
  have hge : 1 ≤ h x := by
    rcases le_total x c with hxc | hcx
    · have hmono : MonotoneOn h (Set.Icc 0 c) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hcont.continuousOn
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have ht1 : (exp 1 - 1) * t ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt he1pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt he1pos)] at this
        exact mul_nonneg (le_of_lt (exp_pos t)) (by linarith)
      rw [← h0]
      exact hmono ⟨le_rfl, hc0⟩ ⟨hx0, hxc⟩ hx0
    · have hanti : AntitoneOn h (Set.Icc c 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc c 1) hcont.continuousOn
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have ht1 : 1 ≤ (exp 1 - 1) * t := by
          have := mul_le_mul_of_nonneg_left (le_of_lt ht.1) (le_of_lt he1pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt he1pos)] at this
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (exp_pos t)) (by linarith)
      rw [← h1]
      exact hanti ⟨hcx, hx1⟩ ⟨hc1, le_rfl⟩ hx1
  dsimp [h] at hge
  linarith

private lemma B_self (x : ℝ) : B x x = A x := rfl

private lemma B_one (x : ℝ) : B x 1 = 1 := by
  unfold B; ring

private lemma A_lt_B {x y : ℝ} (hxy : x < y) : A x < B x y := by
  unfold A B
  have : 0 < exp x * (y - x) := mul_pos (exp_pos x) (by linarith)
  linarith

private lemma B_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : 0 < B x y :=
  lt_of_le_of_lt (A_nonneg hx) (A_lt_B hxy)

private lemma B_lt_one {x y : ℝ} (hy : y < 1) : B x y < 1 := by
  unfold B
  have : exp x * (y - 1) < 0 := mul_neg_of_pos_of_neg (exp_pos x) (by linarith)
  linarith

private lemma B_le_one {x y : ℝ} (hy : y ≤ 1) : B x y ≤ 1 := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp [B_one]
  · exact le_of_lt (B_lt_one hlt)

private lemma geom_sum_ident (n : ℕ) (b : ℝ) :
    (1 - b) * (∑ k ∈ Finset.range n, b ^ k) = 1 - b ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma I_eq_mul_sum {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    I n x y = (1 - y) * ((∑ k ∈ Finset.range n, B x y ^ k) / (n : ℝ)) := by
  unfold I
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hex : exp x ≠ 0 := ne_of_gt (exp_pos x)
  have h1B : 1 - B x y = exp x * (1 - y) := by unfold B; ring
  have hsum := geom_sum_ident n (B x y)
  rw [h1B] at hsum
  rw [← hsum]
  field_simp [hn', hex]

private lemma I_lt_one_sub {n : ℕ} (hn : 1 < n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    I n x y < 1 - y := by
  rw [I_eq_mul_sum (by omega : 0 < n)]
  have hB0 : 0 ≤ B x y := le_of_lt (B_pos hx hxy)
  have hB1 : B x y < 1 := B_lt_one hy
  have hsum_lt : (∑ k ∈ Finset.range n, B x y ^ k) < (n : ℝ) := by
    have hconst : (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
    rw [hconst]
    apply Finset.sum_lt_sum
    · intro k _
      exact pow_le_one₀ hB0 (le_of_lt hB1)
    · exact ⟨1, Finset.mem_range.mpr hn, by simpa using hB1⟩
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (∑ k ∈ Finset.range n, B x y ^ k) / (n : ℝ) < 1 := (div_lt_one hn').mpr hsum_lt
  nlinarith

private lemma one_sub_exp_mul_I_gt_A {n : ℕ} (hn : 1 < n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    A y < 1 - exp y * I n x y := by
  have hI := I_lt_one_sub hn hx hxy hy
  have hA : A y = 1 - exp y * (1 - y) := by unfold A; ring
  rw [hA]
  have := mul_lt_mul_of_pos_left hI (exp_pos y)
  linarith

private lemma denom_pos {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 ≤ x) :
    0 < A x + ((n : ℝ) - 1) * exp x := by
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have := A_nonneg hx
  have := mul_pos h1 (exp_pos x)
  linarith

private lemma isSol_iff {n : ℕ} (hn : 1 < n) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x < y) :
    IsSol n (x, y) ↔ F2 n x y = 0 ∧ Phi1 n x y = 0 := by
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  have hAy : 0 < A y := A_pos hy0
  have hAy_ne : A y ≠ 0 := ne_of_gt hAy
  have hex_ne : exp x ≠ 0 := ne_of_gt (exp_pos x)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD : 0 < A x + ((n : ℝ) - 1) * exp x := denom_pos hn hx0
  have hD_ne : A x + ((n : ℝ) - 1) * exp x ≠ 0 := ne_of_gt hD
  have hDeq : 1 + exp x * ((n : ℝ) - 2 + x) = A x + ((n : ℝ) - 1) * exp x := by
    unfold A; ring
  have h1 :
      A x ^ (n - 2) =
        (exp y * (B x y ^ n - 1) + exp x * (n : ℝ)) /
          (exp x * A y * (n : ℝ) * (1 + exp x * ((n : ℝ) - 2 + x))) ↔
      Phi1 n x y = 0 := by
    rw [hDeq]
    unfold Phi1 Q I
    constructor
    · intro h
      have h' :
          (1 - exp y * ((1 - B x y ^ n) / ((n : ℝ) * exp x))) /
            (A x + ((n : ℝ) - 1) * exp x) / A y =
          (exp y * (B x y ^ n - 1) + exp x * (n : ℝ)) /
            (exp x * A y * (n : ℝ) * (A x + ((n : ℝ) - 1) * exp x)) := by
        field_simp [hex_ne, hAy_ne, hn_ne, hD_ne]
        ring
      linarith
    · intro h
      have h' :
          (1 - exp y * ((1 - B x y ^ n) / ((n : ℝ) * exp x))) /
            (A x + ((n : ℝ) - 1) * exp x) / A y =
          (exp y * (B x y ^ n - 1) + exp x * (n : ℝ)) /
            (exp x * A y * (n : ℝ) * (A x + ((n : ℝ) - 1) * exp x)) := by
        field_simp [hex_ne, hAy_ne, hn_ne, hD_ne]
        ring
      linarith
  have h2 :
      A x ^ (n - 1) =
        (B x y ^ n - 1 + exp x * B x y ^ (n - 1) * (n : ℝ)) /
          (exp x * A y * (n : ℝ)) ↔
      F2 n x y = 0 := by
    unfold F2 I
    constructor
    · intro h
      have hm := congr_arg (fun z => z * A y) h
      have h' :
          (B x y ^ n - 1 + exp x * B x y ^ (n - 1) * (n : ℝ)) /
            (exp x * A y * (n : ℝ)) * A y =
          B x y ^ (n - 1) - (1 - B x y ^ n) / ((n : ℝ) * exp x) := by
        field_simp [hex_ne, hAy_ne, hn_ne]
        ring
      linarith
    · intro h
      have h' :
          (B x y ^ n - 1 + exp x * B x y ^ (n - 1) * (n : ℝ)) /
            (exp x * A y * (n : ℝ)) =
          (B x y ^ (n - 1) - (1 - B x y ^ n) / ((n : ℝ) * exp x)) / A y := by
        field_simp [hex_ne, hAy_ne, hn_ne]
        ring
      rw [h']
      exact (eq_div_iff hAy_ne).mpr (by linarith)
  unfold IsSol
  change (A x ^ (n - 2) = _ ∧ A x ^ (n - 1) = _) ↔ _
  tauto

/-! ### Property 1: `y ↦ F2 n x y` is strictly increasing on `[x, 1]` -/

private lemma hasDerivAt_B_y (x y : ℝ) : HasDerivAt (fun t => B x t) (exp x) y := by
  have h1 : HasDerivAt (fun t => 1 + exp x * (t - 1)) (0 + exp x * (1 - 0)) y :=
    (hasDerivAt_const y (1 : ℝ)).add
      (((hasDerivAt_id y).sub (hasDerivAt_const y (1 : ℝ))).const_mul (exp x))
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma hasDerivAt_I_y {n : ℕ} (hn : 1 < n) (x y : ℝ) :
    HasDerivAt (fun t => I n x t) (-(B x y ^ (n - 1))) y := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hex_ne : exp x ≠ 0 := ne_of_gt (exp_pos x)
  have hBn : HasDerivAt (fun t => B x t ^ n) ((n : ℝ) * B x y ^ (n - 1) * exp x) y :=
    (hasDerivAt_B_y x y).pow n
  have hnum : HasDerivAt (fun t => 1 - B x t ^ n) (0 - (n : ℝ) * B x y ^ (n - 1) * exp x) y :=
    (hasDerivAt_const y (1 : ℝ)).sub hBn
  have hdiv : HasDerivAt (fun t => (1 - B x t ^ n) / ((n : ℝ) * exp x))
      ((0 - (n : ℝ) * B x y ^ (n - 1) * exp x) / ((n : ℝ) * exp x)) y :=
    hnum.div_const ((n : ℝ) * exp x)
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  field_simp [hn_ne, hex_ne]
  ring

private lemma hasDerivAt_F2_y {n : ℕ} (hn : 1 < n) (x y : ℝ) :
    HasDerivAt (fun t => F2 n x t)
      (((n : ℝ) - 1) * exp x * B x y ^ (n - 2) + B x y ^ (n - 1) - y * exp y * A x ^ (n - 1)) y := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hsub : n - 1 - 1 = n - 2 := by omega
  have h1 : HasDerivAt (fun t => B x t ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * B x y ^ (n - 1 - 1) * exp x) y :=
    (hasDerivAt_B_y x y).pow (n - 1)
  have h2 := hasDerivAt_I_y hn x y
  have h3 : HasDerivAt (fun t => A t * A x ^ (n - 1)) (y * exp y * A x ^ (n - 1)) y :=
    (hasDerivAt_A y).mul_const (A x ^ (n - 1))
  have hcomb := (h1.sub h2).sub h3
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  rw [hcast, hsub]
  ring

private lemma strictMonoOn_F2_y {n : ℕ} (hn : 1 < n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    StrictMonoOn (fun y => F2 n x y) (Set.Icc x 1) := by
  have hcont : Continuous (fun y => F2 n x y) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_F2_y hn x y).continuousAt
  apply strictMonoOn_of_deriv_pos (convex_Icc x 1) hcont.continuousOn
  intro y hy
  rw [interior_Icc] at hy
  rw [(hasDerivAt_F2_y hn x y).deriv]
  have hBpos : 0 < B x y := B_pos hx0 hy.1
  have hAB : A x < B x y := A_lt_B hy.1
  have hAn0 : 0 ≤ A x := A_nonneg hx0
  have hpow_le : A x ^ (n - 2) ≤ B x y ^ (n - 2) := pow_le_pow_left₀ hAn0 (le_of_lt hAB) (n - 2)
  have hpow_pos : 0 < B x y ^ (n - 2) := pow_pos hBpos (n - 2)
  have hsub1 : n - 1 = (n - 2) + 1 := by omega
  have hB1 : B x y ^ (n - 1) = B x y ^ (n - 2) * B x y := by rw [hsub1, pow_succ]
  have hA1 : A x ^ (n - 1) = A x ^ (n - 2) * A x := by rw [hsub1, pow_succ]
  have hyey : y * exp y ≤ exp 1 := by
    have h1 : y ≤ 1 := le_of_lt hy.2
    have h2 : exp y ≤ exp 1 := Real.exp_le_exp.mpr h1
    have h3 : 0 ≤ y := le_trans hx0 (le_of_lt hy.1)
    nlinarith [exp_pos y]
  have hkey : (exp 1 - 1) * A x + 1 ≤ exp x := exp_ge_sub_one_mul_A_add_one hx0 hx1
  have hn2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinner : 1 ≤ ((n : ℝ) - 1) * exp x + B x y - y * exp y * A x := by
    have h1 : exp x ≤ ((n : ℝ) - 1) * exp x := by nlinarith [exp_pos x]
    have h2 : y * exp y * A x ≤ exp 1 * A x := mul_le_mul_of_nonneg_right hyey hAn0
    linarith
  have hterm : y * exp y * A x ^ (n - 1) ≤ y * exp y * (B x y ^ (n - 2) * A x) := by
    rw [hA1]
    have hy0 : 0 ≤ y * exp y := mul_nonneg (le_trans hx0 (le_of_lt hy.1)) (le_of_lt (exp_pos y))
    have h1 : A x ^ (n - 2) * A x ≤ B x y ^ (n - 2) * A x :=
      mul_le_mul_of_nonneg_right hpow_le hAn0
    exact mul_le_mul_of_nonneg_left h1 hy0
  rw [hB1]
  nlinarith

/-! ### Property 2: `y ↦ Phi1 n x y` is strictly decreasing on `(x, 1]` -/

private lemma strictAntiOn_Phi1_y {n : ℕ} (hn : 1 < n) {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x < 1) :
    StrictAntiOn (fun y => Phi1 n x y) (Set.Ioc x 1) := by
  set R : ℝ → ℝ := fun y => (1 - exp y * I n x y) / A y
  have hderivR : ∀ y ∈ Set.Ioo x 1,
      HasDerivAt R
        (exp y * (B x y ^ (n - 1) * A y + (exp y - 1) * I n x y - y) / A y ^ 2) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hy.1
    have hAy_ne : A y ≠ 0 := ne_of_gt (A_pos hy0)
    have hnum : HasDerivAt (fun t => 1 - exp t * I n x t)
        (0 - (exp y * I n x y + exp y * (-(B x y ^ (n - 1))))) y :=
      (hasDerivAt_const y (1 : ℝ)).sub ((Real.hasDerivAt_exp y).mul (hasDerivAt_I_y hn x y))
    have hquot := hnum.div (hasDerivAt_A y) hAy_ne
    refine (hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    unfold A
    ring
  have hcontR : ContinuousOn R (Set.Ioc x 1) := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hy.1
    have hAy_ne : A y ≠ 0 := ne_of_gt (A_pos hy0)
    have hIcont : Continuous (fun t => I n x t) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_I_y hn x t).continuousAt
    exact ((continuous_const.sub (Real.continuous_exp.mul hIcont)).continuousAt.div
      continuous_A.continuousAt hAy_ne).continuousWithinAt
  have hantiR : StrictAntiOn R (Set.Ioc x 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc x 1) hcontR
    intro y hy
    rw [interior_Ioc] at hy
    rw [(hderivR y hy).deriv]
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hy.1
    have hAy : 0 < A y := A_pos hy0
    have hB0 : 0 ≤ B x y := le_of_lt (B_pos hx0 hy.1)
    have hB1 : B x y < 1 := B_lt_one hy.2
    have hBpow : B x y ^ (n - 1) < 1 := pow_lt_one₀ hB0 hB1 (by omega)
    have hIlt : I n x y < 1 - y := I_lt_one_sub hn hx0 hy.1 hy.2
    have hey1 : 0 < exp y - 1 := by linarith [Real.one_lt_exp_iff.mpr hy0]
    have h1 : B x y ^ (n - 1) * A y < 1 * A y := mul_lt_mul_of_pos_right hBpow hAy
    have h2 : (exp y - 1) * I n x y < (exp y - 1) * (1 - y) := mul_lt_mul_of_pos_left hIlt hey1
    have hid : 1 * A y + (exp y - 1) * (1 - y) = y := by unfold A; ring
    have hneg : B x y ^ (n - 1) * A y + (exp y - 1) * I n x y - y < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos y) hneg) (sq_pos_of_pos hAy)
  intro y₁ hy₁ y₂ hy₂ hlt
  have hD : 0 < A x + ((n : ℝ) - 1) * exp x := denom_pos hn hx0
  have hR := hantiR hy₁ hy₂ hlt
  have hrewrite : ∀ y, Phi1 n x y = R y / (A x + ((n : ℝ) - 1) * exp x) - A x ^ (n - 2) := by
    intro y
    unfold Phi1 Q R
    rw [div_right_comm]
  dsimp only
  rw [hrewrite y₁, hrewrite y₂]
  have := div_lt_div_of_pos_right hR hD
  linarith

/-! ### Property 3: `x ↦ Phi1 n x y` is strictly decreasing on `[0, y]` -/

private lemma hasDerivAt_B_x (x y : ℝ) : HasDerivAt (fun t => B t y) (exp x * (y - 1)) x := by
  have h1 : HasDerivAt (fun t => 1 + exp t * (y - 1)) (0 + exp x * (y - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_exp x).mul_const (y - 1))
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma hasDerivAt_I_x {n : ℕ} (hn : 1 < n) (x y : ℝ) :
    HasDerivAt (fun t => I n t y) ((1 - y) * B x y ^ (n - 1) - I n x y) x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hex_ne : exp x ≠ 0 := ne_of_gt (exp_pos x)
  have hBn : HasDerivAt (fun t => B t y ^ n) ((n : ℝ) * B x y ^ (n - 1) * (exp x * (y - 1))) x :=
    (hasDerivAt_B_x x y).pow n
  have hnum : HasDerivAt (fun t => 1 - B t y ^ n)
      (0 - (n : ℝ) * B x y ^ (n - 1) * (exp x * (y - 1))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hBn
  have hden : HasDerivAt (fun t => (n : ℝ) * exp t) ((n : ℝ) * exp x) x :=
    (Real.hasDerivAt_exp x).const_mul (n : ℝ)
  have hquot := hnum.div hden (mul_ne_zero hn_ne hex_ne)
  refine (hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold I
  field_simp [hn_ne, hex_ne]
  ring

private lemma two_sum_pow_le {n : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    2 * (∑ k ∈ Finset.range n, b ^ k) ≤ (n : ℝ) * (1 + b ^ (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, (1 - b ^ k) * (1 - b ^ (n - 1 - k)) := by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hb0 hb1))
      (sub_nonneg.mpr (pow_le_one₀ hb0 hb1))
  have hrev : ∑ k ∈ Finset.range n, b ^ (n - 1 - k) = ∑ k ∈ Finset.range n, b ^ k :=
    Finset.sum_range_reflect (fun k => b ^ k) n
  have hexp :
      ∑ k ∈ Finset.range n, (1 - b ^ k) * (1 - b ^ (n - 1 - k)) =
      (n : ℝ) * (1 + b ^ (n - 1)) - 2 * ∑ k ∈ Finset.range n, b ^ k := by
    have hterm : ∀ k ∈ Finset.range n,
        (1 - b ^ k) * (1 - b ^ (n - 1 - k)) =
        (1 + b ^ (n - 1)) - b ^ k - b ^ (n - 1 - k) := by
      intro k hk
      have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      have hpow : b ^ k * b ^ (n - 1 - k) = b ^ (n - 1) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      linarith
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrev]
    ring
  linarith

private lemma strictAntiOn_Phi1_x {n : ℕ} (hn : 1 < n) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    StrictAntiOn (fun x => Phi1 n x y) (Set.Icc 0 y) := by
  have hderivQ : ∀ x ∈ Set.Icc 0 y,
      HasDerivAt (fun t => Q n t y)
        ((exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) * (A x + ((n : ℝ) - 1) * exp x) -
          (1 - exp y * I n x y) * ((x + ((n : ℝ) - 1)) * exp x)) /
          (A x + ((n : ℝ) - 1) * exp x) ^ 2) x := by
    intro x hx
    have hD_ne : A x + ((n : ℝ) - 1) * exp x ≠ 0 := ne_of_gt (denom_pos hn hx.1)
    have hN : HasDerivAt (fun t => 1 - exp y * I n t y)
        (0 - exp y * ((1 - y) * B x y ^ (n - 1) - I n x y)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_I_x hn x y).const_mul (exp y))
    have hD : HasDerivAt (fun t => A t + ((n : ℝ) - 1) * exp t)
        (x * exp x + ((n : ℝ) - 1) * exp x) x :=
      (hasDerivAt_A x).add ((Real.hasDerivAt_exp x).const_mul ((n : ℝ) - 1))
    have hquot := hN.div hD hD_ne
    refine (hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  have hcontQ : ContinuousOn (fun x => Q n x y) (Set.Icc 0 y) :=
    fun x hx => (hderivQ x hx).continuousAt.continuousWithinAt
  have hantiQ : StrictAntiOn (fun x => Q n x y) (Set.Icc 0 y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 y) hcontQ
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderivQ x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
    have hDpos : 0 < A x + ((n : ℝ) - 1) * exp x := denom_pos hn (le_of_lt hx.1)
    have hB0 : 0 ≤ B x y := le_of_lt (B_pos (le_of_lt hx.1) hx.2)
    have hB1 : B x y ≤ 1 := B_le_one hy1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_ge : (n : ℝ) * B x y ^ (n - 1) ≤ ∑ k ∈ Finset.range n, B x y ^ k := by
      have hconst : (n : ℝ) * B x y ^ (n - 1) = ∑ _k ∈ Finset.range n, B x y ^ (n - 1) := by
        simp
      rw [hconst]
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      exact pow_le_pow_of_le_one hB0 hB1 hkn
    have hI_ge : (1 - y) * B x y ^ (n - 1) ≤ I n x y := by
      rw [I_eq_mul_sum (by omega : 0 < n)]
      have hdiv : B x y ^ (n - 1) ≤ (∑ k ∈ Finset.range n, B x y ^ k) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left hdiv (by linarith)
    have hN'_nonneg : 0 ≤ exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) :=
      mul_nonneg (le_of_lt (exp_pos y)) (by linarith)
    have htwo : 2 * I n x y - (1 - y) * B x y ^ (n - 1) ≤ 1 - y := by
      rw [I_eq_mul_sum (by omega : 0 < n)]
      have hle := two_sum_pow_le (n := n) hB0 hB1
      have hdiv : 2 * ((∑ k ∈ Finset.range n, B x y ^ k) / (n : ℝ)) - B x y ^ (n - 1) ≤ 1 := by
        have h1 : 2 * (∑ k ∈ Finset.range n, B x y ^ k) / (n : ℝ) ≤ 1 + B x y ^ (n - 1) :=
          (div_le_iff₀ hn_pos).mpr (by linarith)
        rw [← mul_div_assoc]
        linarith
      nlinarith
    have hN'_lt_N : exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) < 1 - exp y * I n x y := by
      have hAy : 0 < A y := A_pos hy0
      have hAdef : A y = 1 - exp y * (1 - y) := by unfold A; ring
      have h1 : exp y * (2 * I n x y - (1 - y) * B x y ^ (n - 1)) ≤ exp y * (1 - y) :=
        mul_le_mul_of_nonneg_left htwo (le_of_lt (exp_pos y))
      linarith
    have hD_lt_Dp : A x + ((n : ℝ) - 1) * exp x < (x + ((n : ℝ) - 1)) * exp x := by
      have := A_lt_mul_exp hx.1
      linarith
    have hDp_pos : 0 < (x + ((n : ℝ) - 1)) * exp x := by linarith
    have hnum_neg :
        exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) * (A x + ((n : ℝ) - 1) * exp x) -
          (1 - exp y * I n x y) * ((x + ((n : ℝ) - 1)) * exp x) < 0 := by
      have h1 :
          exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) * (A x + ((n : ℝ) - 1) * exp x) ≤
          exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) * ((x + ((n : ℝ) - 1)) * exp x) :=
        mul_le_mul_of_nonneg_left (le_of_lt hD_lt_Dp) hN'_nonneg
      have h2 :
          exp y * (I n x y - (1 - y) * B x y ^ (n - 1)) * ((x + ((n : ℝ) - 1)) * exp x) <
          (1 - exp y * I n x y) * ((x + ((n : ℝ) - 1)) * exp x) :=
        mul_lt_mul_of_pos_right hN'_lt_N hDp_pos
      linarith
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hDpos)
  intro x₁ hx₁ x₂ hx₂ hlt
  have hAy : 0 < A y := A_pos hy0
  have hQlt := hantiQ hx₁ hx₂ hlt
  have hAle : A x₁ ^ (n - 2) ≤ A x₂ ^ (n - 2) :=
    pow_le_pow_left₀ (A_nonneg hx₁.1)
      (le_of_lt (strictMonoOn_A hx₁.1 hx₂.1 hlt)) (n - 2)
  unfold Phi1
  have := div_lt_div_of_pos_right hQlt hAy
  linarith

/-! ### Property 4: `∂_x F2(x, y) < 0` whenever `F2(x, y) = 0`, and 1D barrier lemma -/

private lemma hasDerivAt_F2_x {n : ℕ} (hn : 1 < n) (x y : ℝ) :
    HasDerivAt (fun t => F2 n t y)
      (-((n : ℝ) - 1) * exp x * (1 - y) * B x y ^ (n - 2) +
        I n x y - (1 - y) * B x y ^ (n - 1) -
        ((n : ℝ) - 1) * x * exp x * A y * A x ^ (n - 2)) x := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hsub : n - 1 - 1 = n - 2 := by omega
  have h1 : HasDerivAt (fun t => B t y ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * B x y ^ (n - 1 - 1) * (exp x * (y - 1))) x :=
    (hasDerivAt_B_x x y).pow (n - 1)
  have h2 := hasDerivAt_I_x hn x y
  have h3 : HasDerivAt (fun t => A y * A t ^ (n - 1))
      (A y * (((n - 1 : ℕ) : ℝ) * A x ^ (n - 1 - 1) * (x * exp x))) x :=
    ((hasDerivAt_A x).pow (n - 1)).const_mul (A y)
  have hcomb := (h1.sub h2).sub h3
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  rw [hcast, hsub]
  ring

private lemma deriv_F2_x_neg_of_eq_zero {n : ℕ} (hn : 1 < n) {x y : ℝ}
    (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) (hF : F2 n x y = 0) :
    -((n : ℝ) - 1) * exp x * (1 - y) * B x y ^ (n - 2) +
      I n x y - (1 - y) * B x y ^ (n - 1) -
      ((n : ℝ) - 1) * x * exp x * A y * A x ^ (n - 2) < 0 := by
  have hBpos : 0 < B x y := B_pos (le_of_lt hx0) hxy
  have hB1 : B x y < 1 := B_lt_one hy1
  have h1B_pos : 0 < 1 - B x y := by linarith
  have hex_ge : 1 ≤ exp x := Real.one_le_exp (le_of_lt hx0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAy : 0 < A y := A_pos (lt_trans hx0 hxy)
  have hAx : 0 < A x := A_pos hx0
  have hI_le : I n x y ≤ B x y ^ (n - 1) := by
    have hprod : 0 ≤ A y * A x ^ (n - 1) := mul_nonneg (le_of_lt hAy) (pow_nonneg (le_of_lt hAx) _)
    unfold F2 at hF
    linarith
  set S : ℝ := ∑ k ∈ Finset.range n, B x y ^ k
  have hS_pos : 0 < S := by
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => B x y ^ k)
      (fun k _ => pow_nonneg (le_of_lt hBpos) k) h0
    simp at hle
    linarith
  have hS_le : S ≤ (n : ℝ) := by
    have hconst : (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
    rw [hconst]
    exact Finset.sum_le_sum fun k _ => pow_le_one₀ (le_of_lt hBpos) (le_of_lt hB1)
  have h1Bn : (1 - B x y) * S = 1 - B x y ^ n := geom_sum_ident n (B x y)
  have hI_bound : (1 - B x y) * S ≤ (n : ℝ) * exp x * B x y ^ (n - 1) := by
    rw [h1Bn]
    unfold I at hI_le
    have htmp := (div_le_iff₀ (mul_pos hn_pos (exp_pos x))).mp hI_le
    linarith
  have hsub1 : n - 1 = (n - 2) + 1 := by omega
  have hBpow1 : B x y ^ (n - 1) = B x y ^ (n - 2) * B x y := by rw [hsub1, pow_succ]
  have hkey : S < (n : ℝ) * B x y ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * exp x * B x y ^ (n - 2) := by
    rcases le_or_gt (B x y) (((n : ℝ) - 1) * (1 - B x y)) with hcase | hcase
    · have h1 : ((n : ℝ) - 1) * ((1 - B x y) * S) ≤
          ((n : ℝ) - 1) * ((n : ℝ) * exp x * B x y ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hI_bound (by linarith)
      have h2 : B x y * S ≤ ((n : ℝ) - 1) * (1 - B x y) * S :=
        mul_le_mul_of_nonneg_right hcase (le_of_lt hS_pos)
      have h3 : B x y * S ≤ B x y * ((n : ℝ) * ((n : ℝ) - 1) * exp x * B x y ^ (n - 2)) := by
        have hrhs :
            ((n : ℝ) - 1) * ((n : ℝ) * exp x * B x y ^ (n - 1)) =
            B x y * ((n : ℝ) * ((n : ℝ) - 1) * exp x * B x y ^ (n - 2)) := by
          rw [hBpow1]; ring
        linarith
      have h4 : S ≤ (n : ℝ) * ((n : ℝ) - 1) * exp x * B x y ^ (n - 2) :=
        le_of_mul_le_mul_left h3 hBpos
      have h5 : 0 < (n : ℝ) * B x y ^ (n - 1) := mul_pos hn_pos (pow_pos hBpos _)
      linarith
    · have h1B_lt : 1 - B x y < 1 / (n : ℝ) := by
        rw [lt_div_iff₀ hn_pos]; linarith
      have hbern : 1 - ((n - 2 : ℕ) : ℝ) * (1 - B x y) ≤ B x y ^ (n - 2) := by
        have h2 := one_add_mul_le_pow (a := -(1 - B x y)) (by linarith : -2 ≤ -(1 - B x y)) (n - 2)
        have h3 : 1 + -(1 - B x y) = B x y := by ring
        rw [h3] at h2
        linarith
      have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      have hB2_ge : 2 / (n : ℝ) ≤ B x y ^ (n - 2) := by
        rw [hcast2] at hbern
        have hprod : ((n : ℝ) - 2) * (1 - B x y) ≤ ((n : ℝ) - 2) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt h1B_lt) (by linarith)
        have hsimp : 1 - ((n : ℝ) - 2) * (1 / (n : ℝ)) = 2 / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith
      have hterm_ge : 2 * ((n : ℝ) - 1) ≤ (n : ℝ) * ((n : ℝ) - 1) * B x y ^ (n - 2) := by
        have hmul := mul_le_mul_of_nonneg_left hB2_ge
          (mul_nonneg (le_of_lt hn_pos) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1))
        have hsimp : (n : ℝ) * ((n : ℝ) - 1) * (2 / (n : ℝ)) = 2 * ((n : ℝ) - 1) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have hterm_exp : (n : ℝ) * ((n : ℝ) - 1) * B x y ^ (n - 2) ≤
          (n : ℝ) * ((n : ℝ) - 1) * exp x * B x y ^ (n - 2) := by
        have hp : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * B x y ^ (n - 2) :=
          mul_nonneg (mul_nonneg (le_of_lt hn_pos) (by linarith)) (pow_nonneg (le_of_lt hBpos) _)
        nlinarith
      have h5 : 0 < (n : ℝ) * B x y ^ (n - 1) := mul_pos hn_pos (pow_pos hBpos _)
      linarith
  have hT12 :
      -((n : ℝ) - 1) * exp x * (1 - y) * B x y ^ (n - 2) + I n x y - (1 - y) * B x y ^ (n - 1) < 0 := by
    rw [I_eq_mul_sum (by omega : 0 < n)]
    have h1y : 0 < 1 - y := by linarith
    have hdiv :
        S / (n : ℝ) < B x y ^ (n - 1) + ((n : ℝ) - 1) * exp x * B x y ^ (n - 2) := by
      rw [div_lt_iff₀ hn_pos]
      linarith
    have := mul_lt_mul_of_pos_left hdiv h1y
    linarith
  have hT3 : 0 ≤ ((n : ℝ) - 1) * x * exp x * A y * A x ^ (n - 2) := by
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    have : 0 ≤ A x ^ (n - 2) := pow_nonneg (le_of_lt hAx) _
    positivity
  linarith

private lemma neg_of_zero_of_hasDerivAt_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hfa : f a = 0)
    (hderiv_neg : ∀ t ∈ Set.Icc a b, f t = 0 → ∃ d < 0, HasDerivAt f d t) :
    f b < 0 := by
  -- First find t₀ ∈ (a, b) with f t₀ < 0 using the negative derivative at a
  obtain ⟨da, hda, hfa'⟩ := hderiv_neg a ⟨le_rfl, le_of_lt hab⟩ hfa
  have htend : Filter.Tendsto (fun t => (f t - f a) / (t - a))
      (nhdsWithin a (Set.Ioi a)) (nhds da) := by
    have hsub : Set.Ioi a ⊆ ({a} : Set ℝ)ᶜ := fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)
    exact ((hasDerivAt_iff_tendsto_slope.mp hfa').mono_left (nhdsWithin_mono a hsub)).congr
      (fun t => slope_def_field f a t)
  have hev1 : ∀ᶠ t in nhdsWithin a (Set.Ioi a), (f t - f a) / (t - a) < 0 :=
    htend.eventually (gt_mem_nhds hda)
  have hev2 : ∀ᶠ t in nhdsWithin a (Set.Ioi a), t < b :=
    nhdsWithin_le_nhds (gt_mem_nhds hab)
  have hev3 : ∀ᶠ t in nhdsWithin a (Set.Ioi a), t ∈ Set.Ioi a := self_mem_nhdsWithin
  obtain ⟨t₀, hq0, ht0b, ht0a⟩ := (hev1.and (hev2.and hev3)).exists
  have hft0 : f t₀ < 0 := by
    rw [hfa, sub_zero] at hq0
    have : 0 < t₀ - a := by linarith [Set.mem_Ioi.mp ht0a]
    exact (div_neg_iff.mp hq0).resolve_left (fun h => by linarith) |>.1
  -- Suppose for contradiction 0 ≤ f b
  by_contra hfb_not_neg
  push Not at hfb_not_neg
  set S : Set ℝ := {t ∈ Set.Icc t₀ b | 0 ≤ f t}
  have hbS : b ∈ S := ⟨⟨le_of_lt ht0b, le_rfl⟩, hfb_not_neg⟩
  have hS_closed : IsClosed S := by
    have h1 : S = Set.Icc t₀ b ∩ (fun t => f t) ⁻¹' Set.Ici 0 := by ext t; simp [S]
    rw [h1]
    exact (hcont.mono (Set.Icc_subset_Icc (le_of_lt ht0a) le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨t₀, fun t ht => ht.1.1⟩
  set c := sInf S
  have hcS : c ∈ S := hS_closed.csInf_mem ⟨b, hbS⟩ hS_bdd
  have ht0c : t₀ < c := by
    rcases eq_or_lt_of_le hcS.1.1 with heq | hlt
    · rw [← heq] at hcS; linarith [hcS.2]
    · exact hlt
  have hneg_before : ∀ t ∈ Set.Ico t₀ c, f t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    have htS : t ∈ S := ⟨⟨ht.1, le_trans (le_of_lt ht.2) hcS.1.2⟩, hge⟩
    have := csInf_le hS_bdd htS
    linarith [ht.2]
  have hfc : f c = 0 := by
    apply le_antisymm _ hcS.2
    have hcont_c : ContinuousWithinAt f (Set.Ico t₀ c) c :=
      (hcont c ⟨le_trans (le_of_lt ht0a) hcS.1.1, hcS.1.2⟩).mono
        (fun t ht => ⟨le_trans (le_of_lt ht0a) ht.1, le_trans (le_of_lt ht.2) hcS.1.2⟩)
    have hne : (nhdsWithin c (Set.Ico t₀ c)).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht0c]
      exact nhdsLT_neBot c
    have hev_le : ∀ᶠ t in nhdsWithin c (Set.Ico t₀ c), f t ≤ 0 :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => le_of_lt (hneg_before t ht)
    exact le_of_tendsto hcont_c hev_le
  -- Negative derivative at c forces f t > 0 for t < c close to c, contradiction
  obtain ⟨dc, hdc, hfc'⟩ := hderiv_neg c ⟨le_trans (le_of_lt ht0a) hcS.1.1, hcS.1.2⟩ hfc
  have htend_c : Filter.Tendsto (fun t => (f t - f c) / (t - c))
      (nhdsWithin c (Set.Iio c)) (nhds dc) := by
    have hsub : Set.Iio c ⊆ ({c} : Set ℝ)ᶜ := fun t ht => ne_of_lt (Set.mem_Iio.mp ht)
    exact ((hasDerivAt_iff_tendsto_slope.mp hfc').mono_left (nhdsWithin_mono c hsub)).congr
      (fun t => slope_def_field f c t)
  have hevc1 : ∀ᶠ t in nhdsWithin c (Set.Iio c), (f t - f c) / (t - c) < 0 :=
    htend_c.eventually (gt_mem_nhds hdc)
  have hevc2 : ∀ᶠ t in nhdsWithin c (Set.Iio c), t₀ < t :=
    nhdsWithin_le_nhds (lt_mem_nhds ht0c)
  have hevc3 : ∀ᶠ t in nhdsWithin c (Set.Iio c), t ∈ Set.Iio c := self_mem_nhdsWithin
  obtain ⟨t, hqt, ht_gt, ht_lt⟩ := (hevc1.and (hevc2.and hevc3)).exists
  rw [hfc, sub_zero] at hqt
  have htc : t - c < 0 := by linarith [Set.mem_Iio.mp ht_lt]
  have hft_pos : 0 < f t := by
    rcases div_neg_iff.mp hqt with ⟨hpos, _⟩ | ⟨_, hpos⟩
    · exact hpos
    · linarith
  have hft_neg := hneg_before t ⟨le_of_lt ht_gt, Set.mem_Iio.mp ht_lt⟩
  linarith

private lemma F2_neg_of_eq_zero_lt {n : ℕ} (hn : 1 < n) {x₁ x₂ y : ℝ}
    (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h2y : x₂ < y) (hy1 : y < 1) (hF : F2 n x₁ y = 0) :
    F2 n x₂ y < 0 := by
  have hcont : ContinuousOn (fun t => F2 n t y) (Set.Icc x₁ x₂) :=
    fun t _ => (hasDerivAt_F2_x hn t y).continuousAt.continuousWithinAt
  apply neg_of_zero_of_hasDerivAt_neg h12 hcont hF
  intro t ht hFt
  exact ⟨_, deriv_F2_x_neg_of_eq_zero hn (lt_of_lt_of_le hx₁ ht.1) (lt_of_le_of_lt ht.2 h2y) hy1 hFt,
    hasDerivAt_F2_x hn t y⟩

/-! ### Existence via `x_max` and the implicit curve `y₂(x)` -/

private noncomputable def hDiag (n : ℕ) (x : ℝ) : ℝ :=
  A x ^ (n - 1) - (∑ k ∈ Finset.range n, A x ^ k) / ((n : ℝ) * exp x)

private lemma F2_diag {n : ℕ} (hn : 0 < n) (x : ℝ) :
    F2 n x x = (1 - A x) * hDiag n x := by
  unfold F2 hDiag I
  rw [B_self, ← geom_sum_ident n (A x)]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hex : exp x ≠ 0 := ne_of_gt (exp_pos x)
  have hsub : n - 1 + 1 = n := by omega
  have hApow : A x * A x ^ (n - 1) = A x ^ n := by rw [mul_comm, ← pow_succ, hsub]
  field_simp [hn', hex]
  ring

private lemma exists_xmax {n : ℕ} (hn : 1 < n) :
    ∃ x_max : ℝ, 0 < x_max ∧ x_max < 1 ∧
      hDiag n x_max = 0 ∧ (∀ x ∈ Set.Ico (0 : ℝ) x_max, F2 n x x < 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous (hDiag n) := by
    unfold hDiag
    refine (continuous_A.pow (n - 1)).sub ?_
    refine (continuous_finsetSum _ fun k _ => continuous_A.pow k).div
      (continuous_const.mul Real.continuous_exp) fun x => mul_ne_zero (ne_of_gt hn_pos) (ne_of_gt (exp_pos x))
  have h0 : hDiag n 0 < 0 := by
    unfold hDiag
    rw [A_zero, exp_zero, mul_one]
    have hpow0 : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by omega)
    have hsum0 : ∑ k ∈ Finset.range n, (0 : ℝ) ^ k = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; exact zero_pow hk
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    rw [hpow0, hsum0]
    have : 0 < (1 : ℝ) / (n : ℝ) := div_pos one_pos hn_pos
    linarith
  have h1 : 0 < hDiag n 1 := by
    unfold hDiag
    rw [A_one]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hdiv : (n : ℝ) / ((n : ℝ) * exp 1) = 1 / exp 1 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt (exp_pos 1)]
    rw [hdiv]
    have hexp1 : 1 < exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have : 1 / exp 1 < 1 := (div_lt_one (exp_pos 1)).mpr hexp1
    linarith
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
  obtain ⟨x_max, hx_mem, hxm⟩ := hivt ⟨le_of_lt h0, le_of_lt h1⟩
  have hxm0 : 0 < x_max := by
    rcases eq_or_lt_of_le hx_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hxm1 : x_max < 1 := by
    rcases eq_or_lt_of_le hx_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨x_max, hxm0, hxm1, hxm, ?_⟩
  intro x hx
  rw [F2_diag (by omega : 0 < n)]
  have h1A : 0 < 1 - A x := by linarith [A_lt_one hx.1 (lt_trans hx.2 hxm1)]
  suffices hneg : hDiag n x < 0 by exact mul_neg_of_pos_of_neg h1A hneg
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact h0
  -- Strict monotonicity of the ratio `n * exp t * A(t)^(n-1) / ∑ A(t)^k` on `(0, 1]`
  set a := A x
  set b := A x_max
  have ha_pos : 0 < a := A_pos hx_pos
  have hb_pos : 0 < b := A_pos hxm0
  have hab : a < b := strictMonoOn_A hx.1 (le_of_lt hxm0) hx.2
  have hsum_le : a ^ (n - 1) * (∑ k ∈ Finset.range n, b ^ k) ≤
      b ^ (n - 1) * (∑ k ∈ Finset.range n, a ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    have hrat : (a / b) ^ (n - 1) ≤ (a / b) ^ k :=
      pow_le_pow_of_le_one (div_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos))
        (le_of_lt ((div_lt_one hb_pos).mpr hab)) hkn
    rw [div_pow, div_pow] at hrat
    have h1 := (div_le_div_iff₀ (pow_pos hb_pos (n - 1)) (pow_pos hb_pos k)).mp hrat
    -- `a^(n-1) * b^k ≤ a^k * b^(n-1)`
    linarith
  have hSb_pos : 0 < ∑ k ∈ Finset.range n, b ^ k := by
    have h0' : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun k => b ^ k)
      (fun k _ => pow_nonneg (le_of_lt hb_pos) k) h0'
    simp at this
    linarith
  have hSa_pos : 0 < ∑ k ∈ Finset.range n, a ^ k := by
    have h0' : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun k => a ^ k)
      (fun k _ => pow_nonneg (le_of_lt ha_pos) k) h0'
    simp at this
    linarith
  have hex_lt : exp x < exp x_max := Real.exp_lt_exp.mpr hx.2
  have hxm_eq : (n : ℝ) * exp x_max * b ^ (n - 1) = ∑ k ∈ Finset.range n, b ^ k := by
    unfold hDiag at hxm
    have := eq_of_sub_eq_zero hxm
    have h2 := (eq_div_iff (mul_ne_zero (ne_of_gt hn_pos) (ne_of_gt (exp_pos x_max)))).mp this
    linarith
  have hstrict :
      (n : ℝ) * exp x * a ^ (n - 1) * (∑ k ∈ Finset.range n, b ^ k) <
      (n : ℝ) * exp x_max * b ^ (n - 1) * (∑ k ∈ Finset.range n, a ^ k) := by
    have h1 : (n : ℝ) * exp x * (a ^ (n - 1) * ∑ k ∈ Finset.range n, b ^ k) ≤
        (n : ℝ) * exp x * (b ^ (n - 1) * ∑ k ∈ Finset.range n, a ^ k) :=
      mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (le_of_lt hn_pos) (le_of_lt (exp_pos x)))
    have h2 : (n : ℝ) * exp x * (b ^ (n - 1) * ∑ k ∈ Finset.range n, a ^ k) <
        (n : ℝ) * exp x_max * (b ^ (n - 1) * ∑ k ∈ Finset.range n, a ^ k) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hex_lt hn_pos)
        (mul_pos (pow_pos hb_pos _) hSa_pos)
    linarith
  rw [hxm_eq] at hstrict
  have hlt2 : (n : ℝ) * exp x * a ^ (n - 1) < ∑ k ∈ Finset.range n, a ^ k :=
    lt_of_mul_lt_mul_right (by linarith :
      (n : ℝ) * exp x * a ^ (n - 1) * (∑ k ∈ Finset.range n, b ^ k) <
      (∑ k ∈ Finset.range n, a ^ k) * (∑ k ∈ Finset.range n, b ^ k)) (le_of_lt hSb_pos)
  unfold hDiag
  have : a ^ (n - 1) < (∑ k ∈ Finset.range n, a ^ k) / ((n : ℝ) * exp x) :=
    (lt_div_iff₀ (mul_pos hn_pos (exp_pos x))).mpr (by linarith)
  linarith

private lemma Phi1_zero_pos {n : ℕ} (hn : 1 < n) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < Phi1 n 0 y := by
  have hAy : 0 < A y := A_pos hy0
  have hgt : A y < 1 - exp y * I n 0 y := one_sub_exp_mul_I_gt_A hn le_rfl hy0 hy1
  have hQgt : A y / ((n : ℝ) - 1) < Q n 0 y := by
    unfold Q
    rw [A_zero, exp_zero, mul_one, zero_add]
    exact div_lt_div_of_pos_right hgt (by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
  have hdiv : 1 / ((n : ℝ) - 1) < Q n 0 y / A y := by
    have h1 := div_lt_div_of_pos_right hQgt hAy
    have h2 : A y / ((n : ℝ) - 1) / A y = 1 / ((n : ℝ) - 1) := by
      field_simp [ne_of_gt hAy]
    linarith
  unfold Phi1
  rw [A_zero]
  by_cases hn2 : n = 2
  · subst hn2
    norm_num at hdiv ⊢
    linarith
  · have hpow0 : (0 : ℝ) ^ (n - 2) = 0 := zero_pow (by omega)
    rw [hpow0]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos one_pos (by linarith)
    linarith

private lemma Phi1_diag_neg {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hF : F2 n x x = 0) :
    Phi1 n x x < 0 := by
  have hAx : 0 < A x := A_pos hx0
  have hD : 0 < A x + ((n : ℝ) - 1) * exp x := denom_pos hn (le_of_lt hx0)
  have hIeq : I n x x = A x ^ (n - 1) - A x * A x ^ (n - 1) := by
    unfold F2 at hF; rw [B_self] at hF; linarith
  have h1An : 1 - A x ^ n = (n : ℝ) * exp x * I n x x := by
    unfold I
    rw [B_self]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hex : exp x ≠ 0 := ne_of_gt (exp_pos x)
    field_simp [hn', hex]
  have hsub1 : n - 1 + 1 = n := by omega
  have hsub2 : n - 2 + 1 = n - 1 := by omega
  have hAp1 : A x * A x ^ (n - 1) = A x ^ n := by rw [mul_comm, ← pow_succ, hsub1]
  have hAp2 : A x * A x ^ (n - 2) = A x ^ (n - 1) := by rw [mul_comm, ← pow_succ, hsub2]
  have hdiff :
      A x ^ (n - 1) * (A x + ((n : ℝ) - 1) * exp x) - (1 - exp x * I n x x) =
      ((n : ℝ) - 1) * exp x * A x ^ n := by
    rw [hIeq, hAp1] at h1An ⊢
    linarith
  have hpos_rhs : 0 < ((n : ℝ) - 1) * exp x * A x ^ n := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact mul_pos (mul_pos this (exp_pos x)) (pow_pos hAx n)
  have hlt : 1 - exp x * I n x x < A x ^ (n - 1) * (A x + ((n : ℝ) - 1) * exp x) := by linarith
  unfold Phi1 Q
  rw [div_div, sub_lt_zero, div_lt_iff₀ (mul_pos hD hAx)]
  have : A x ^ (n - 2) * ((A x + ((n : ℝ) - 1) * exp x) * A x) =
      A x ^ (n - 1) * (A x + ((n : ℝ) - 1) * exp x) := by
    calc
      A x ^ (n - 2) * ((A x + ((n : ℝ) - 1) * exp x) * A x)
          = (A x * A x ^ (n - 2)) * (A x + ((n : ℝ) - 1) * exp x) := by ring
      _ = A x ^ (n - 1) * (A x + ((n : ℝ) - 1) * exp x) := by rw [hAp2]
  linarith

private lemma F2_at_one_pos {n : ℕ} (hn : 1 < n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < F2 n x 1 := by
  unfold F2 I
  rw [B_one, A_one]
  simp only [one_pow, sub_self, zero_div, sub_zero, one_mul]
  have hlt := pow_lt_one₀ (A_nonneg hx0) (A_lt_one hx0 hx1) (by omega : n - 1 ≠ 0)
  linarith

end Proof

private lemma main_proof :
    ∀ n : ℕ, 1 < n →
      ∃! p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 < p.2 ∧
        IsSol n p := by
  intro n hn
  -- Step 1: Existence
  obtain ⟨x_max, hxm0, hxm1, hxm_diag, hdiag_neg⟩ := exists_xmax hn
  have hF2_xm : F2 n x_max x_max = 0 := by
    rw [F2_diag (by omega : 0 < n), hxm_diag, mul_zero]
  -- For every x ∈ [0, x_max], there exists a unique y ∈ [x, 1] with F2 n x y = 0
  have hex_y : ∀ x ∈ Set.Icc (0 : ℝ) x_max, ∃ y ∈ Set.Icc x 1, F2 n x y = 0 := by
    intro x hx
    have hcont : Continuous (fun y => F2 n x y) :=
      continuous_iff_continuousAt.mpr fun y => (hasDerivAt_F2_y hn x y).continuousAt
    have hle : F2 n x x ≤ 0 := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact le_of_eq hF2_xm
      · exact le_of_lt (hdiag_neg x ⟨hx.1, hlt⟩)
    have hge : 0 ≤ F2 n x 1 := le_of_lt (F2_at_one_pos hn hx.1 (lt_of_le_of_lt hx.2 hxm1))
    exact intermediate_value_Icc (le_of_lt (lt_of_le_of_lt hx.2 hxm1)) hcont.continuousOn ⟨hle, hge⟩
  let y₂ : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Icc (0 : ℝ) x_max then (hex_y x hx).choose else 1
  have hy₂_mem : ∀ x ∈ Set.Icc (0 : ℝ) x_max, y₂ x ∈ Set.Icc x 1 ∧ F2 n x (y₂ x) = 0 := by
    intro x hx
    dsimp only [y₂]
    rw [dif_pos hx]
    exact (hex_y x hx).choose_spec
  have hy₂_lt_one : ∀ x ∈ Set.Icc (0 : ℝ) x_max, y₂ x < 1 := by
    intro x hx
    rcases eq_or_lt_of_le (hy₂_mem x hx).1.2 with heq | hlt
    · exfalso
      have h1 := (hy₂_mem x hx).2
      rw [heq] at h1
      linarith [F2_at_one_pos hn hx.1 (lt_of_le_of_lt hx.2 hxm1)]
    · exact hlt
  have hy₂_pos : ∀ x ∈ Set.Icc (0 : ℝ) x_max, 0 < y₂ x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · rcases eq_or_lt_of_le (hy₂_mem 0 hx).1.1 with heq | hlt
      · exfalso
        have h1 := (hy₂_mem 0 hx).2
        rw [← heq] at h1
        linarith [hdiag_neg 0 ⟨le_rfl, hxm0⟩]
      · exact hlt
    · exact lt_of_lt_of_le hpos (hy₂_mem x hx).1.1
  have hy₂_xm : y₂ x_max = x_max := by
    have hmem := hy₂_mem x_max ⟨le_of_lt hxm0, le_rfl⟩
    have hmono := strictMonoOn_F2_y hn (le_of_lt hxm0) (le_of_lt hxm1)
    by_contra hne
    have hlt : x_max < y₂ x_max := lt_of_le_of_ne hmem.1.1 (Ne.symm hne)
    have := hmono ⟨le_rfl, le_of_lt hxm1⟩ hmem.1 hlt
    linarith [hF2_xm, hmem.2]
  -- Continuity of y₂ on [0, x_max] from strict monotonicity of F2 in y
  have hy₂_cont : ContinuousOn y₂ (Set.Icc 0 x_max) := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    have hy₀_mem := hy₂_mem x₀ hx₀
    have hy₀_lt1 := hy₂_lt_one x₀ hx₀
    -- Upper bound: y₂ x < y₂ x₀ + ε
    obtain ⟨δ_hi, hδ_hi_pos, h_hi⟩ :
        ∃ δ > 0, ∀ x ∈ Set.Icc (0 : ℝ) x_max, |x - x₀| < δ → y₂ x < y₂ x₀ + ε := by
      set y_hi := min 1 (y₂ x₀ + ε / 2)
      have hy_hi_gt : y₂ x₀ < y_hi := lt_min hy₀_lt1 (by linarith)
      have hy_hi_le1 : y_hi ≤ 1 := min_le_left _ _
      have hy_hi_lt_eps : y_hi < y₂ x₀ + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hF_pos : 0 < F2 n x₀ y_hi := by
        have hmono := strictMonoOn_F2_y hn hx₀.1 (le_of_lt (lt_of_le_of_lt hx₀.2 hxm1))
        have := hmono hy₀_mem.1 ⟨le_trans hy₀_mem.1.1 (le_of_lt hy_hi_gt), hy_hi_le1⟩ hy_hi_gt
        linarith [hy₀_mem.2]
      have hcont_x : Continuous (fun t => F2 n t y_hi) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_F2_x hn t y_hi).continuousAt
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (F2 n x₀ y_hi) hF_pos
      have hx₀_lt_yhi : x₀ < y_hi := lt_of_le_of_lt hy₀_mem.1.1 hy_hi_gt
      refine ⟨min δ₁ (y_hi - x₀), lt_min hδ₁_pos (by linarith), ?_⟩
      intro x hx hdist
      have hdist1 : |x - x₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hx_lt_yhi : x < y_hi := by
        have : x - x₀ < y_hi - x₀ := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hdist (min_le_right _ _))
        linarith
      have hFx_pos : 0 < F2 n x y_hi := by
        have hclose := hδ₁ (by simpa [Real.dist_eq] using hdist1)
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      have hmono := strictMonoOn_F2_y hn hx.1 (le_of_lt (lt_of_le_of_lt hx.2 hxm1))
      have hyx_lt : y₂ x < y_hi := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [heq] at hFx_pos; linarith [(hy₂_mem x hx).2]
        · have := hmono ⟨le_of_lt hx_lt_yhi, hy_hi_le1⟩ (hy₂_mem x hx).1 hgt
          linarith [(hy₂_mem x hx).2]
      exact lt_trans hyx_lt hy_hi_lt_eps
    -- Lower bound: y₂ x₀ - ε < y₂ x
    obtain ⟨δ_lo, hδ_lo_pos, h_lo⟩ :
        ∃ δ > 0, ∀ x ∈ Set.Icc (0 : ℝ) x_max, |x - x₀| < δ → y₂ x₀ - ε < y₂ x := by
      rcases eq_or_lt_of_le hy₀_mem.1.1 with heq | hstrict
      · refine ⟨ε, hε, ?_⟩
        intro x hx hdist
        have hx_gt : x₀ - ε < x := by linarith [(abs_lt.mp hdist).1]
        linarith [(hy₂_mem x hx).1.1]
      · set y_lo := max ((x₀ + y₂ x₀) / 2) (y₂ x₀ - ε / 2)
        have hy_lo_gt_x0 : x₀ < y_lo := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hy_lo_lt : y_lo < y₂ x₀ := max_lt (by linarith) (by linarith)
        have hy_lo_gt_eps : y₂ x₀ - ε < y_lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hF_neg : F2 n x₀ y_lo < 0 := by
          have hmono := strictMonoOn_F2_y hn hx₀.1 (le_of_lt (lt_of_le_of_lt hx₀.2 hxm1))
          have := hmono ⟨le_of_lt hy_lo_gt_x0, le_trans (le_of_lt hy_lo_lt) hy₀_mem.1.2⟩ hy₀_mem.1 hy_lo_lt
          linarith [hy₀_mem.2]
        have hcont_x : Continuous (fun t => F2 n t y_lo) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_F2_x hn t y_lo).continuousAt
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (-F2 n x₀ y_lo) (by linarith)
        refine ⟨min δ₁ (y_lo - x₀), lt_min hδ₁_pos (by linarith), ?_⟩
        intro x hx hdist
        have hdist1 : |x - x₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
        have hx_lt_ylo : x < y_lo := by
          have : x - x₀ < y_lo - x₀ := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hdist (min_le_right _ _))
          linarith
        have hFx_neg : F2 n x y_lo < 0 := by
          have hclose := hδ₁ (by simpa [Real.dist_eq] using hdist1)
          rw [Real.dist_eq] at hclose
          linarith [(abs_lt.mp hclose).2]
        have hmono := strictMonoOn_F2_y hn hx.1 (le_of_lt (lt_of_le_of_lt hx.2 hxm1))
        have hyx_gt : y_lo < y₂ x := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [← heq] at hFx_neg; linarith [(hy₂_mem x hx).2]
          · have := hmono (hy₂_mem x hx).1 ⟨le_of_lt hx_lt_ylo, le_trans (le_of_lt hy_lo_lt) hy₀_mem.1.2⟩ hlt
            linarith [(hy₂_mem x hx).2]
        exact lt_trans hy_lo_gt_eps hyx_gt
    refine ⟨min δ_hi δ_lo, lt_min hδ_hi_pos hδ_lo_pos, ?_⟩
    intro x hx hdist
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_lt]
    exact ⟨by linarith [h_lo x hx (lt_of_lt_of_le hdist (min_le_right _ _))],
           by linarith [h_hi x hx (lt_of_lt_of_le hdist (min_le_left _ _))]⟩
  -- Continuity of g(x) = Phi1 n x (y₂ x) on [0, x_max]
  have hg_cont : ContinuousOn (fun x => Phi1 n x (y₂ x)) (Set.Icc 0 x_max) := by
    have hB_cont : ContinuousOn (fun x => B x (y₂ x)) (Set.Icc 0 x_max) := by
      unfold B
      exact continuousOn_const.add (Real.continuous_exp.continuousOn.mul (hy₂_cont.sub continuousOn_const))
    have hI_cont : ContinuousOn (fun x => I n x (y₂ x)) (Set.Icc 0 x_max) := by
      unfold I
      exact (continuousOn_const.sub (hB_cont.pow n)).div
        (continuousOn_const.mul Real.continuous_exp.continuousOn)
        (fun x _ => mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (ne_of_gt (exp_pos x)))
    have hQ_cont : ContinuousOn (fun x => Q n x (y₂ x)) (Set.Icc 0 x_max) := by
      unfold Q
      exact (continuousOn_const.sub ((Real.continuous_exp.comp_continuousOn hy₂_cont).mul hI_cont)).div
        (continuous_A.continuousOn.add (continuousOn_const.mul Real.continuous_exp.continuousOn))
        (fun x hx => ne_of_gt (denom_pos hn hx.1))
    unfold Phi1
    exact (hQ_cont.div (continuous_A.comp_continuousOn hy₂_cont)
      (fun x hx => ne_of_gt (A_pos (hy₂_pos x hx)))).sub (continuous_A.continuousOn.pow (n - 2))
  have hg0 : 0 < Phi1 n 0 (y₂ 0) :=
    Phi1_zero_pos hn (hy₂_pos 0 ⟨le_rfl, le_of_lt hxm0⟩) (hy₂_lt_one 0 ⟨le_rfl, le_of_lt hxm0⟩)
  have hgxm : Phi1 n x_max (y₂ x_max) < 0 := by
    rw [hy₂_xm]
    exact Phi1_diag_neg hn hxm0 hxm1 hF2_xm
  obtain ⟨x_star, hx_star_mem, hPhi_star⟩ :=
    intermediate_value_Icc' (le_of_lt hxm0) hg_cont ⟨le_of_lt hgxm, le_of_lt hg0⟩
  have hx_star_lt_xm : x_star < x_max := by
    rcases eq_or_lt_of_le hx_star_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  set y_star := y₂ x_star
  have hy_star_mem := hy₂_mem x_star hx_star_mem
  have hx_lt_y : x_star < y_star := by
    rcases eq_or_lt_of_le hy_star_mem.1.1 with heq | hlt
    · exfalso
      have h1 := hy_star_mem.2
      rw [← heq] at h1
      linarith [hdiag_neg x_star ⟨hx_star_mem.1, hx_star_lt_xm⟩]
    · exact hlt
  have hsol_star :
      x_star ∈ Set.Icc (0 : ℝ) 1 ∧ y_star ∈ Set.Icc (0 : ℝ) 1 ∧ x_star < y_star ∧
        IsSol n (x_star, y_star) := by
    refine ⟨⟨hx_star_mem.1, le_of_lt (lt_trans hx_star_lt_xm hxm1)⟩,
            ⟨le_trans hx_star_mem.1 (le_of_lt hx_lt_y), hy_star_mem.1.2⟩,
            hx_lt_y, ?_⟩
    exact (isSol_iff hn hx_star_mem.1 hx_lt_y).mpr ⟨hy_star_mem.2, hPhi_star⟩
  -- Step 2: Uniqueness
  refine ⟨(x_star, y_star), hsol_star, ?_⟩
  rintro ⟨x, y⟩ ⟨hx_mem, hy_mem, hxy, hsol⟩
  -- Auxiliary lemma: two solutions cannot have strictly ordered first coordinates
  have no_strict_x : ∀ x₁ y₁ x₂ y₂ : ℝ,
      x₁ ∈ Set.Icc (0 : ℝ) 1 → y₁ ∈ Set.Icc (0 : ℝ) 1 → x₁ < y₁ → IsSol n (x₁, y₁) →
      x₂ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 → x₂ < y₂ → IsSol n (x₂, y₂) →
      x₁ < x₂ → False := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hxy₁ hs₁ hx₂ hy₂ hxy₂ hs₂ h12
    obtain ⟨hF₁, hP₁⟩ := (isSol_iff hn hx₁.1 hxy₁).mp hs₁
    obtain ⟨hF₂, hP₂⟩ := (isSol_iff hn hx₂.1 hxy₂).mp hs₂
    have hy₁_lt1 : y₁ < 1 := by
      rcases eq_or_lt_of_le hy₁.2 with rfl | hlt
      · linarith [F2_at_one_pos hn hx₁.1 (lt_of_lt_of_le hxy₁ hy₁.2)]
      · exact hlt
    have hx₁_pos : 0 < x₁ := by
      rcases eq_or_lt_of_le hx₁.1 with rfl | hlt
      · linarith [Phi1_zero_pos hn hxy₁ hy₁_lt1]
      · exact hlt
    rcases le_or_gt y₁ y₂ with hy12 | hy21
    · -- Case 2: x₁ < x₂ and y₁ ≤ y₂; walk up in y then right in x with Phi1
      have hstep1 : Phi1 n x₁ y₂ ≤ Phi1 n x₁ y₁ := by
        rcases eq_or_lt_of_le hy12 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (strictAntiOn_Phi1_y hn hx₁.1 (lt_of_lt_of_le hxy₁ hy₁.2)
            ⟨hxy₁, hy₁.2⟩ ⟨lt_trans hxy₁ hlt, hy₂.2⟩ hlt)
      have hstep2 : Phi1 n x₂ y₂ < Phi1 n x₁ y₂ :=
        strictAntiOn_Phi1_x hn (lt_trans hx₁_pos (lt_trans h12 hxy₂)) hy₂.2
          ⟨hx₁.1, le_of_lt (lt_trans h12 hxy₂)⟩ ⟨hx₂.1, le_of_lt hxy₂⟩ h12
      linarith
    · -- Case 3: x₁ < x₂ and y₂ < y₁; walk right in x then down in y with F2
      have hx2_lt_y1 : x₂ < y₁ := lt_trans hxy₂ hy21
      have hstep1 : F2 n x₂ y₁ < 0 :=
        F2_neg_of_eq_zero_lt hn hx₁_pos h12 hx2_lt_y1 hy₁_lt1 hF₁
      have hstep2 : F2 n x₂ y₂ < F2 n x₂ y₁ :=
        strictMonoOn_F2_y hn hx₂.1 (le_of_lt (lt_of_lt_of_le hxy₂ hy₂.2))
          ⟨le_of_lt hxy₂, hy₂.2⟩ ⟨le_of_lt hx2_lt_y1, hy₁.2⟩ hy21
      linarith
  have hx_eq : x = x_star := by
    rcases lt_trichotomy x x_star with hlt | heq | hgt
    · exact absurd hlt (fun h => no_strict_x x y x_star y_star hx_mem hy_mem hxy hsol
        hsol_star.1 hsol_star.2.1 hsol_star.2.2.1 hsol_star.2.2.2 h)
    · exact heq
    · exact absurd hgt (fun h => no_strict_x x_star y_star x y
        hsol_star.1 hsol_star.2.1 hsol_star.2.2.1 hsol_star.2.2.2 hx_mem hy_mem hxy hsol h)
  have hy_eq : y = y_star := by
    subst hx_eq
    have hF := ((isSol_iff hn hx_mem.1 hxy).mp hsol).1
    have hFs := ((isSol_iff hn hsol_star.1.1 hsol_star.2.2.1).mp hsol_star.2.2.2).1
    have hmono := strictMonoOn_F2_y hn hx_mem.1 hx_mem.2
    rcases lt_trichotomy y y_star with hlt | heq | hgt
    · have := hmono ⟨le_of_lt hxy, hy_mem.2⟩ ⟨le_of_lt hsol_star.2.2.1, hsol_star.2.1.2⟩ hlt
      linarith
    · exact heq
    · have := hmono ⟨le_of_lt hsol_star.2.2.1, hsol_star.2.1.2⟩ ⟨le_of_lt hxy, hy_mem.2⟩ hgt
      linarith
  exact Prod.ext hx_eq hy_eq

end OMA.P_mo_396478

theorem OMA.solution : type_of% @OMA.S_mo_396478.main := OMA.P_mo_396478.main_proof

