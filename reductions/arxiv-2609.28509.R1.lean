import OMAStatements.S_arxiv_2609_28509
import Mathlib

/-!
# Reduction of arxiv-2609.28509 (Conjecture 1.2, the positive four-shift identity for `U(1,31)`)

Write `J(q) = ∏ (1 - q^(n+1))`, `θ₁(q) = ∑_{n ∈ ℤ} (-1)^n q^(n(5n-1)/2)` and
`θ₃(q) = ∑_{n ∈ ℤ} (-1)^n q^(n(5n-3)/2)`.

* `H1`: `J(x) G(x) = θ₁(x)` for real `0 < x < 1` (first Rogers–Ramanujan identity, after the
  Jacobi triple product).
* `H2`: `J(x) H(x) = θ₃(x)` for real `0 < x < 1` (second Rogers–Ramanujan identity).
* `H3`: `J(x) J(x^31) S(x) = θ₃(x) θ₁(x^31) - x^6 θ₁(x) θ₃(x^31)` for real `0 < x < 1`, where `S`
  is the four-term Nahm combination. This is the open part, in the theta form (3.6) of the paper.

Proved here:

* `norm_nahm_term_le`, `summable_nahm_term`: the double series converges absolutely for `‖q‖ < 1`,
  with an explicit majorant that is uniform on every disc `‖q‖ < ρ < 1`.
* `differentiableOn_nahm`, `differentiableOn_rogersRamanujan`: both sides of the conjecture are
  holomorphic on the open unit disc.
* `euler_ne_zero`: the Euler product has no zero in the open unit disc.
* `main`: by the identity theorem, the three hypotheses on the real interval `(0, 1)` give the
  conjecture for every complex `q` with `‖q‖ < 1`.
-/

namespace OMA.R_arxiv_2609_28509_R1

open OMA.S_arxiv_2609_28509
open Filter Topology

/-- First Rogers–Ramanujan identity in theta form, on the real interval `(0, 1)`. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) * rogersRamanujan (x : ℂ) 0 =
      ∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * (x : ℂ) ^ (n * (5 * n - 1) / 2).toNat

/-- Second Rogers–Ramanujan identity in theta form, on the real interval `(0, 1)`. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) * rogersRamanujan (x : ℂ) 1 =
      ∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * (x : ℂ) ^ (n * (5 * n - 3) / 2).toNat

/-- The open part: the four-term Nahm combination times the two Euler products is a
difference of two products of theta series, on the real interval `(0, 1)`. -/
def H3 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) * (∏' n : ℕ, (1 - ((x : ℂ) ^ 31) ^ (n + 1))) *
      (nahm (x : ℂ) 0 0 + (x : ℂ) ^ 2 * nahm (x : ℂ) 5 31 + (x : ℂ) ^ 8 * nahm (x : ℂ) 9 62 +
        (x : ℂ) ^ 9 * nahm (x : ℂ) 11 62) =
    (∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * (x : ℂ) ^ (n * (5 * n - 3) / 2).toNat) *
        (∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * ((x : ℂ) ^ 31) ^ (n * (5 * n - 1) / 2).toNat) -
      (x : ℂ) ^ 6 * (∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * (x : ℂ) ^ (n * (5 * n - 1) / 2).toNat) *
        (∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * ((x : ℂ) ^ 31) ^ (n * (5 * n - 3) / 2).toNat)

/-! ### The finite products -/

/-- A finite `q`-Pochhammer product is bounded below on the disc `‖q‖ ≤ ρ`. -/
lemma norm_qPochhammer_ge {q : ℂ} {ρ : ℝ} (hq : ‖q‖ ≤ ρ) (hρ : ρ < 1) {step : ℕ}
    (hs : 0 < step) (n : ℕ) : (1 - ρ) ^ n ≤ ‖qPochhammer q step n‖ := by
  unfold qPochhammer
  rw [norm_prod]
  have hconst : (1 - ρ) ^ n = ∏ _j ∈ Finset.range n, (1 - ρ) := by simp
  rw [hconst]
  apply Finset.prod_le_prod
  · intro i _
    linarith
  · intro j _
    have hne : step * (j + 1) ≠ 0 := (Nat.mul_pos hs (Nat.succ_pos j)).ne'
    have h1 : ‖q ^ (step * (j + 1))‖ ≤ ρ := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg q) (hq.trans hρ.le) hne).trans hq
    have h2 : ‖(1 : ℂ)‖ - ‖q ^ (step * (j + 1))‖ ≤ ‖1 - q ^ (step * (j + 1))‖ :=
      norm_sub_norm_le _ _
    rw [norm_one] at h2
    linarith

/-- A finite `q`-Pochhammer product has no zero in the open unit disc. -/
lemma qPochhammer_ne_zero {q : ℂ} {ρ : ℝ} (hq : ‖q‖ ≤ ρ) (hρ : ρ < 1) {step : ℕ}
    (hs : 0 < step) (n : ℕ) : qPochhammer q step n ≠ 0 := by
  intro h
  have h1 := norm_qPochhammer_ge hq hρ hs n
  rw [h, norm_zero] at h1
  have h2 : 0 < (1 - ρ) ^ n := pow_pos (by linarith) n
  linarith

/-- A finite `q`-Pochhammer product is an entire function of `q`. -/
lemma differentiable_qPochhammer (step n : ℕ) :
    Differentiable ℂ (fun q : ℂ => qPochhammer q step n) := by
  induction n with
  | zero =>
    have h : (fun q : ℂ => qPochhammer q step 0) = fun _ => 1 := by
      funext q
      simp [qPochhammer]
    rw [h]
    exact differentiable_const _
  | succ n ih =>
    have h : (fun q : ℂ => qPochhammer q step (n + 1)) =
        fun q => qPochhammer q step n * (1 - q ^ (step * (n + 1))) := by
      funext q
      simp [qPochhammer, Finset.prod_range_succ]
    rw [h]
    exact ih.mul ((differentiable_const _).sub (differentiable_pow _))

/-! ### The majorant -/

/-- The majorant `ρ^(n²) / (1 - ρ)^n` is summable for `0 < ρ < 1`. -/
lemma summable_majorant {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ => ρ ^ (n ^ 2) / (1 - ρ) ^ n) := by
  have hc : 0 < 1 - ρ := by linarith
  have hlim : Tendsto (fun n : ℕ => ρ ^ n / (1 - ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).div_const (1 - ρ)
  have hev : ∀ᶠ n : ℕ in atTop, ρ ^ n / (1 - ρ) < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [hev] with n hn
  have hpos : 0 ≤ ρ ^ n / (1 - ρ) := by positivity
  have hrw : ρ ^ (n ^ 2) / (1 - ρ) ^ n = (ρ ^ n / (1 - ρ)) ^ n := by
    rw [div_pow, ← pow_mul, pow_two]
  rw [Real.norm_eq_abs, hrw, abs_of_nonneg (pow_nonneg hpos n)]
  exact pow_le_pow_left₀ hpos hn.le n

/-- Each term of the double series is bounded, uniformly on the disc `‖q‖ ≤ ρ`. -/
lemma norm_nahm_term_le {q : ℂ} {ρ : ℝ} (hq : ‖q‖ ≤ ρ) (hρ : ρ < 1) (a b r s : ℕ) :
    ‖q ^ (3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) /
        (qPochhammer q 1 r * qPochhammer q 31 s)‖ ≤
      ρ ^ (r ^ 2) / (1 - ρ) ^ r * (ρ ^ (s ^ 2) / (1 - ρ) ^ s) := by
  have hc : 0 < 1 - ρ := by linarith
  have hρ0 : 0 ≤ ρ := (norm_nonneg q).trans hq
  have hexp : r ^ 2 + s ^ 2 ≤ 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s := by
    nlinarith [Nat.zero_le (r * s), Nat.zero_le (a * r), Nat.zero_le (b * s),
      Nat.zero_le (r ^ 2), Nat.zero_le (s ^ 2)]
  have hnum : ‖q‖ ^ (3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) ≤
      ρ ^ (r ^ 2) * ρ ^ (s ^ 2) := by
    rw [← pow_add]
    exact (pow_le_pow_left₀ (norm_nonneg q) hq _).trans (pow_le_pow_of_le_one hρ0 hρ.le hexp)
  have hden : (1 - ρ) ^ r * (1 - ρ) ^ s ≤ ‖qPochhammer q 1 r‖ * ‖qPochhammer q 31 s‖ :=
    mul_le_mul (norm_qPochhammer_ge hq hρ one_pos r) (norm_qPochhammer_ge hq hρ (by norm_num) s)
      (pow_nonneg hc.le s) (norm_nonneg _)
  rw [norm_div, norm_pow, norm_mul, ← mul_div_mul_comm]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-- The double series defining `nahm q a b` converges absolutely for `‖q‖ < 1`. -/
lemma summable_nahm_term {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) :
    Summable (fun rs : ℕ × ℕ =>
      q ^ (3 * rs.1 ^ 2 + 31 * rs.1 * rs.2 + 93 * rs.2 ^ 2 + a * rs.1 + b * rs.2) /
        (qPochhammer q 1 rs.1 * qPochhammer q 31 rs.2)) := by
  have h0 : 0 < (1 + ‖q‖) / 2 := by positivity
  have h1 : (1 + ‖q‖) / 2 < 1 := by linarith
  have hu := (summable_majorant h0 h1).mul_of_nonneg (summable_majorant h0 h1)
    (fun n => by have : 0 < 1 - (1 + ‖q‖) / 2 := by linarith
                 positivity)
    (fun n => by have : 0 < 1 - (1 + ‖q‖) / 2 := by linarith
                 positivity)
  refine Summable.of_norm_bounded hu ?_
  rintro ⟨r, s⟩
  exact norm_nahm_term_le (by linarith) h1 a b r s

/-- The series `nahm q a b` written with projections. -/
lemma nahm_eq (q : ℂ) (a b : ℕ) :
    nahm q a b = ∑' rs : ℕ × ℕ,
      q ^ (3 * rs.1 ^ 2 + 31 * rs.1 * rs.2 + 93 * rs.2 ^ 2 + a * rs.1 + b * rs.2) /
        (qPochhammer q 1 rs.1 * qPochhammer q 31 rs.2) := by
  unfold nahm
  apply tsum_congr
  rintro ⟨r, s⟩
  rfl

/-! ### Holomorphy on the unit disc -/

/-- A function that is differentiable on every disc of radius `ρ < 1` is differentiable on
the open unit disc. -/
lemma differentiableOn_unit_of_balls {f : ℂ → ℂ}
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → DifferentiableOn ℂ f (Metric.ball 0 ρ)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := by
  intro q hq
  have hq1 : ‖q‖ < 1 := by simpa using hq
  have hρ0 : 0 < (1 + ‖q‖) / 2 := by positivity
  have hρ1 : (1 + ‖q‖) / 2 < 1 := by linarith
  have hqρ : q ∈ Metric.ball (0 : ℂ) ((1 + ‖q‖) / 2) := by
    rw [mem_ball_zero_iff]
    linarith
  exact ((h _ hρ0 hρ1).differentiableAt (Metric.isOpen_ball.mem_nhds hqρ)).differentiableWithinAt

/-- `q ↦ nahm q a b` is holomorphic on the open unit disc. -/
lemma differentiableOn_nahm (a b : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ => nahm q a b) (Metric.ball 0 1) := by
  apply differentiableOn_unit_of_balls
  intro ρ h0 h1
  have hc : 0 < 1 - ρ := by linarith
  have hu := (summable_majorant h0 h1).mul_of_nonneg (summable_majorant h0 h1)
    (fun n => by positivity) (fun n => by positivity)
  have key : (fun q : ℂ => nahm q a b) = fun q : ℂ => ∑' rs : ℕ × ℕ,
      q ^ (3 * rs.1 ^ 2 + 31 * rs.1 * rs.2 + 93 * rs.2 ^ 2 + a * rs.1 + b * rs.2) /
        (qPochhammer q 1 rs.1 * qPochhammer q 31 rs.2) := by
    funext q
    exact nahm_eq q a b
  rw [key]
  refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ Metric.isOpen_ball ?_
  · rintro ⟨r, s⟩
    refine DifferentiableOn.div (differentiable_pow _).differentiableOn
      ((differentiable_qPochhammer 1 r).mul (differentiable_qPochhammer 31 s)).differentiableOn ?_
    intro q hq
    have hq' : ‖q‖ ≤ ρ := (mem_ball_zero_iff.mp hq).le
    exact mul_ne_zero (qPochhammer_ne_zero hq' h1 one_pos r)
      (qPochhammer_ne_zero hq' h1 (by norm_num) s)
  · rintro ⟨r, s⟩ q hq
    exact norm_nahm_term_le (mem_ball_zero_iff.mp hq).le h1 a b r s

/-- `q ↦ rogersRamanujan q shift` is holomorphic on the open unit disc. -/
lemma differentiableOn_rogersRamanujan (shift : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ => rogersRamanujan q shift) (Metric.ball 0 1) := by
  apply differentiableOn_unit_of_balls
  intro ρ h0 h1
  have hc : 0 < 1 - ρ := by linarith
  have key : (fun q : ℂ => rogersRamanujan q shift) = fun q : ℂ => ∑' n : ℕ,
      q ^ (n ^ 2 + shift * n) / qPochhammer q 1 n := by
    funext q
    rfl
  rw [key]
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_majorant h0 h1) ?_
    Metric.isOpen_ball ?_
  · intro n
    refine DifferentiableOn.div (differentiable_pow _).differentiableOn
      (differentiable_qPochhammer 1 n).differentiableOn ?_
    intro q hq
    exact qPochhammer_ne_zero (mem_ball_zero_iff.mp hq).le h1 one_pos n
  · intro n q hq
    have hq' : ‖q‖ ≤ ρ := (mem_ball_zero_iff.mp hq).le
    have hnum : ‖q‖ ^ (n ^ 2 + shift * n) ≤ ρ ^ (n ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg q) hq' _).trans
        (pow_le_pow_of_le_one h0.le h1.le (Nat.le_add_right _ _))
    rw [norm_div, norm_pow]
    exact div_le_div₀ (by positivity) hnum (by positivity)
      (norm_qPochhammer_ge hq' h1 one_pos n)

/-- `q ↦ rogersRamanujan (q ^ 31) shift` is holomorphic on the open unit disc. -/
lemma differentiableOn_rogersRamanujan_pow (shift : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ => rogersRamanujan (q ^ 31) shift) (Metric.ball 0 1) := by
  refine (differentiableOn_rogersRamanujan shift).comp
    (differentiable_pow 31).differentiableOn ?_
  intro q hq
  rw [mem_ball_zero_iff] at hq ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-! ### The Euler product -/

/-- The Euler product `∏ (1 - q^(n+1))` has no zero in the open unit disc. -/
lemma euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
  have h : ∏' n : ℕ, (1 + (fun n : ℕ => -q ^ (n + 1)) n) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable
    · intro n h0
      have h1 : q ^ (n + 1) = 1 := by linear_combination -h0
      have h2 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      rw [← norm_pow, h1, norm_one] at h2
      exact lt_irrefl _ h2
    · simp only [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
  simpa [sub_eq_add_neg] using h

/-! ### The reduction -/

/-- Cancel the two Euler products. -/
lemma cancel_euler {J J' G H G' H' S t1 t3 t1' t3' c : ℂ} (hJ : J ≠ 0) (hJ' : J' ≠ 0)
    (e1 : J * G = t1) (e2 : J * H = t3) (e1' : J' * G' = t1') (e2' : J' * H' = t3')
    (e3 : J * J' * S = t3 * t1' - c * t1 * t3') : S = H * G' - c * G * H' := by
  apply mul_left_cancel₀ (mul_ne_zero hJ hJ')
  subst e1 e2 e1' e2'
  rw [e3]
  ring

/-- The conjecture on the real interval `(0, 1)`, from the three hypotheses. -/
lemma real_case (h1 : H1) (h2 : H2) (h3 : H3) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    nahm (x : ℂ) 0 0 + (x : ℂ) ^ 2 * nahm (x : ℂ) 5 31 + (x : ℂ) ^ 8 * nahm (x : ℂ) 9 62 +
        (x : ℂ) ^ 9 * nahm (x : ℂ) 11 62 =
      rogersRamanujan (x : ℂ) 1 * rogersRamanujan ((x : ℂ) ^ 31) 0 -
        (x : ℂ) ^ 6 * rogersRamanujan (x : ℂ) 0 * rogersRamanujan ((x : ℂ) ^ 31) 1 := by
  have hn : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hn' : ‖(x : ℂ) ^ 31‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by norm_num)
  have hx31 : x ^ 31 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have e1' := h1 (x ^ 31) (by positivity) hx31
  have e2' := h2 (x ^ 31) (by positivity) hx31
  rw [Complex.ofReal_pow] at e1' e2'
  exact cancel_euler (euler_ne_zero hn) (euler_ne_zero hn') (h1 x hx0 hx1) (h2 x hx0 hx1)
    e1' e2' (h3 x hx0 hx1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_28509.main := by
  intro h1 h2 h3 q hq
  have hL : AnalyticOnNhd ℂ (fun q : ℂ => nahm q 0 0 + q ^ 2 * nahm q 5 31 +
      q ^ 8 * nahm q 9 62 + q ^ 9 * nahm q 11 62) (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    exact (((differentiableOn_nahm 0 0).add
      ((differentiable_pow 2).differentiableOn.mul (differentiableOn_nahm 5 31))).add
      ((differentiable_pow 8).differentiableOn.mul (differentiableOn_nahm 9 62))).add
      ((differentiable_pow 9).differentiableOn.mul (differentiableOn_nahm 11 62))
  have hR : AnalyticOnNhd ℂ (fun q : ℂ => rogersRamanujan q 1 * rogersRamanujan (q ^ 31) 0 -
      q ^ 6 * rogersRamanujan q 0 * rogersRamanujan (q ^ 31) 1) (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    exact ((differentiableOn_rogersRamanujan 1).mul (differentiableOn_rogersRamanujan_pow 0)).sub
      ((((differentiable_pow 6).differentiableOn).mul (differentiableOn_rogersRamanujan 0)).mul
        (differentiableOn_rogersRamanujan_pow 1))
  have hseq : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) : ℂ) ^ (n + 1)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · refine (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    · simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      nahm z 0 0 + z ^ 2 * nahm z 5 31 + z ^ 8 * nahm z 9 62 + z ^ 9 * nahm z 11 62 =
        rogersRamanujan z 1 * rogersRamanujan (z ^ 31) 0 -
          z ^ 6 * rogersRamanujan z 0 * rogersRamanujan (z ^ 31) 1 := by
    refine hseq.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have h := real_case h1 h2 h3 ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    rw [Complex.ofReal_pow] at h
    exact h
  have hEq := hL.eqOn_of_preconnected_of_frequently_eq hR
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) hfreq
  exact hEq (mem_ball_zero_iff.mpr hq)

end OMA.R_arxiv_2609_28509_R1
