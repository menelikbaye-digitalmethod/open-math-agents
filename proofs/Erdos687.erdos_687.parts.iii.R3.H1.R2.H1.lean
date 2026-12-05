import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R2
import Mathlib
/-! Explicit formula for psi_1 -/

noncomputable section
namespace OMA_E687_III_H1P3
open Metric Set Filter Topology MeasureTheory ArithmeticFunction
open scoped ComplexConjugate Nat
abbrev ŕ := Real.norm_eq_abs
abbrev ŗ {x : ℝ} := @Real.norm_of_nonneg x
abbrev ō {x y z : ℝ} := Real.rpow_le_rpow_of_nonpos (x := x) (y := y) (z := z)
abbrev ŏ {x y z : ℝ} := Real.mul_rpow (x := x) (y := y) (z := z)
abbrev Ĥ {x : ℝ} := Real.rpow_nonneg (x := x)
abbrev Ħ {x : ℝ} := Real.rpow_add (x := x)
abbrev Į := Real.log_exp
abbrev Ĵ := Real.exp_pos
abbrev Ć : (0 : ℝ) < 2 := two_pos
abbrev ņ {a b c : ℝ} := mul_le_mul_of_nonneg_left (a := a) (b := b) (c := c)
abbrev ň {a b c : ℝ} := mul_le_mul_of_nonneg_right (a := a) (b := b) (c := c)
abbrev Ă (a b : ℝ) := le_max_left a b
abbrev Ą (a b : ℝ) := le_max_right a b
abbrev ő {x y : ℝ} := @Real.one_le_rpow x y
abbrev Ī {x : ℝ} := @Real.log_nonneg x

section
open Real Asymptotics HurwitzZeta
def À (F : ℂ → ℂ) : Prop :=
  ∃ K a b : ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))
lemma Á {u : ℝ} (c : 3 ≤ u) : 1 ≤ log u := by
  have j : exp 1 < 3 := lt_of_lt_of_le exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith
lemma Â {u v : ℝ} (c : 1 ≤ u) (d : u ≤ v) : u * log u ≤ v * log v :=
  mul_le_mul d (log_le_log (by linarith) d) (log_nonneg c) (by linarith)
lemma Ã {y : ℝ} (j : 0 < y) (m : ℕ) : exp (-y) ≤ m ! * y⁻¹ ^ m := by
  have h := pow_div_factorial_le_exp (x := y) (hx := j.le) (n := m)
  have k : 0 < y ^ m / m ! := by positivity
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ k h
    _ = m ! * y⁻¹ ^ m := by rw [inv_div, inv_pow, div_eq_mul_inv]
def Ä : ℝ → ℝ :=
  (Ioc 0 1).indicator (λ _ ↦ (1 : ℝ)) + (Ioi 1).indicator (λ t ↦ t ^ (-2 : ℝ))
lemma Å : IntegrableOn Ä (Ioi 0) := by
  have j : Integrable ((Ioc (0 : ℝ) 1).indicator (λ _ ↦ (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have k : Integrable ((Ioi (1 : ℝ)).indicator (λ t ↦ t ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (j.add k).integrableOn
lemma Ç (P : WeakFEPair ℂ) {p C : ℝ} (j : 0 < p) (B : 0 ≤ C)
    (D : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (G : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (H : ‖s‖ + P.k + 1 ≤ m) (t : ℝ) (J : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * Ä t := by
  have L := Complex.abs_re_le_norm s
  have hk := P.hk
  have M : 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by positivity
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos J, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with Ž | rfl | Ž
  ·
    have N : Ä t = 1 := by
      simp [Ä, indicator, J, Ž.le, not_lt.2 Ž.le]
    rw [N, mul_one]
    have Q : P.f_modif t = (P.ε * ((1 / t) ^ P.k : ℝ)) • (P.g (1 / t) - P.g₀) := by
      have R := P.h_feq (1 / t) (by simpa using J)
      rw [one_div_one_div] at R
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, J, Ž,
        and_self, ite_true, not_lt.2 Ž.le, ite_false, zero_add, R, smul_sub]
      congr 2
      rw [one_div, inv_rpow J.le, rpow_neg J.le]
    have S : 1 < 1 / t := by rw [lt_one_div one_pos J, div_one]; exact Ž
    rw [Q, norm_smul, norm_mul, Complex.norm_real, ŕ,
      abs_of_nonneg (by positivity)]
    have T := G (1 / t) S
    have U := Ã (show 0 < p * (1 / t) by positivity) m
    rw [neg_mul] at T
    have V : t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1 := by
      rw [one_div, inv_inv, inv_rpow J.le, ← rpow_neg J.le, ← rpow_natCast,
        ← rpow_add J, ← rpow_add J]
      apply rpow_le_one J.le Ž.le
      have := neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))) := by
          gcongr
          exact T.trans (ņ U B)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1 := by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by
          rw [mul_one]; gcongr; exact Ą _ _
  · have X : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    rw [X, norm_zero, mul_zero]
    exact mul_nonneg M (by simp [Ä])
  ·
    have N : Ä t = t ^ (-2 : ℝ) := by
      simp [Ä, indicator, Ž, not_le.2 Ž]
    rw [N]
    have Q : P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, Ž, not_lt.2 Ž.le]
    rw [Q]
    have U := Ã (show 0 < p * t by positivity) m
    have Y := D t Ž
    rw [neg_mul] at Y
    have ż := J
    have V : t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg J.le, ← rpow_add J]
      apply rpow_le_rpow_of_exponent_le Ž.le
      have := le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)) := by
          gcongr
          exact Y.trans (ņ U B)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2 : ℝ) := by
          gcongr
          exact Ă _ _
lemma È (P : WeakFEPair ℂ) {p C : ℝ} (d : 0 < p) (j : 0 ≤ C)
    (q : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (v : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (z : ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, Ä t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (Å.const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (λ t ht ↦ Ç P d j q v s m z t ht)
lemma É (P : WeakFEPair ℂ) {p C : ℝ} (j : 0 < p) (q : 0 ≤ C)
    (A : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (B : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t)) : À P.Λ₀ := by
  set D := ∫ t in Ioi 0, Ä t
  set Q := max 1 p⁻¹
  have G : 1 ≤ Q := Ă _ _
  have hk := P.hk
  set b := P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * D, 1 + log Q, b, by linarith [log_nonneg G], by linarith,
    λ s ↦ ?_⟩
  set m := ⌈‖s‖ + P.k + 1⌉₊
  have H : ‖s‖ + P.k + 1 ≤ m := Nat.le_ceil _
  have J : (m : ℝ) ≤ ‖s‖ + b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have M : (1 : ℝ) ≤ m := by linarith [norm_nonneg s]
  have T : 0 ≤ D := setIntegral_nonneg measurableSet_Ioi (λ t _ ↦ by
    simp only [Ä, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (λ _ _ ↦ zero_le_one) _)
      (indicator_nonneg (λ t ht ↦ rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _) _))
  refine (È P j q A B s m H).trans ?_
  have U : (m ! : ℝ) * p⁻¹ ^ m ≤ exp ((1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b))) := by
    have V : (m ! : ℝ) * p⁻¹ ^ m ≤ ((m : ℝ) * Q) ^ m := by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact Ą _ _
    have X : ((m : ℝ) * Q) ^ m = exp (m * log (m * Q)) := by
      rw [← log_pow, exp_log (by positivity)]
    have Y : 1 ≤ log (‖s‖ + b) := Á (by linarith [norm_nonneg s])
    have ż : 0 ≤ log Q := log_nonneg G
    have Ž : (m : ℝ) * log (m * Q) ≤ (1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b)) := by
      rw [log_mul (by positivity) (by positivity)]
      have ž : (m : ℝ) * Real.log m ≤ (‖s‖ + b) * log (‖s‖ + b) := Â M J
      have Ε : (m : ℝ) * log Q ≤ (‖s‖ + b) * log (‖s‖ + b) * log Q := by
        have : (m : ℝ) ≤ (‖s‖ + b) * log (‖s‖ + b) := by nlinarith
        exact ň this ż
      nlinarith
    rw [X] at V
    exact V.trans (exp_le_exp.2 Ž)
  have Ζ : 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * D = C * max 1 ‖P.ε‖ * D * (m ! * p⁻¹ ^ m) := by ring
    _ ≤ _ := by gcongr
lemma Ê {F : ℝ → ℝ} (j : ContinuousOn F (Ioi 0)) {p : ℝ} (k : 0 ≤ p)
    (h : F =O[atTop] λ x ↦ exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * exp (-p * t) := by
  obtain ⟨c, D⟩ := h.bound
  obtain ⟨T, E⟩ := eventually_atTop.1 D
  set q := max T 1
  obtain ⟨M, G⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := q)).exists_bound_of_continuousOn
    (j.mono (λ x hx ↦ lt_of_lt_of_le zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * exp (p * q)), by positivity, λ t ht ↦ ?_⟩
  rcases le_total q t with B | B
  · have := E t ((Ă _ _).trans B)
    rw [ŕ, ŕ, abs_of_pos (exp_pos _)] at this
    refine this.trans (ň ?_ (exp_pos _).le)
    exact (Ă _ _).trans (Ă _ _)
  · have A := G t ⟨ht.le, B⟩
    rw [ŕ] at A
    calc |F t| ≤ max M 0 := A.trans (Ă _ _)
      _ ≤ max M 0 * (exp (p * q) * exp (-p * t)) := by
          refine le_mul_of_one_le_right (Ą _ _) ?_
          rw [← exp_add, one_le_exp_iff]
          nlinarith
      _ = (max M 0 * exp (p * q)) * exp (-p * t) := by ring
      _ ≤ _ := ň (Ą _ _) (exp_pos _).le
lemma Ë {f g : ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (c : 0 < p₁) (d : 0 < p₂)
    (j : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (k : ∀ t, 1 < t → f t ≤ C₁ * exp (-p₁ * t)) (q : ∀ t, 1 < t → g t ≤ C₂ * exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * exp (-p * t)) := by
  refine ⟨min p₁ p₂, max C₁ C₂, lt_min c d, le_max_of_le_left j, λ t ht ↦ ?_,
    λ t ht ↦ ?_⟩
  · refine (k t ht).trans (mul_le_mul (Ă _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left j))
    nlinarith [min_le_left p₁ p₂]
  · refine (q t ht).trans (mul_le_mul (Ą _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left j))
    nlinarith [min_le_right p₁ p₂]
lemma Ì (a : UnitAddCircle) : À (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨j, k, q⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨D, G, H⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨J, L, M⟩ := Ê
    ((continuousOn_evenKernel a).sub continuousOn_const) k.le q
  obtain ⟨N, Q, R⟩ := Ê
    ((continuousOn_cosKernel a).sub continuousOn_const) G.le H
  obtain ⟨p, C, S, V, W, X⟩ := Ë k G L Q M R
  refine É _ S V (λ t ht ↦ ?_) (λ t ht ↦ ?_)
  · have : (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, ŕ]
    exact W t ht
  · have : (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, ŕ]
    exact X t ht
end

open Complex
open Complex
abbrev ς (c : ℂ) (t : ℝ) : ℂ := c + t * I
abbrev Α {E : Type*} [SeminormedAddCommGroup E] (x : E) := norm_nonneg x
abbrev Β {α : Type*} [SeminormedRing α] [NormMulClass α] (a b : α) := norm_mul a b
abbrev Γ {α : Type*} [NormedDivisionRing α] (a b : α) := norm_div a b
abbrev Η {E : Type*} [NormedAddCommGroup E] {x : E} := norm_pos_iff (a := x)
abbrev Θ {α β : Sort*} (f : α → β) {a b : α} := congrArg f (a₁ := a) (a₂ := b)
abbrev Κ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y : Y} := continuous_const (X := X) (y := y)
abbrev Ρ {f : ℝ → ℝ} := integral_nonneg (μ := volume) (f := f)
abbrev Υ {a b : ℝ} := div_le_one (a := a) (b := b)
abbrev Χ (x : ℂ) := hasDerivAt_id x
abbrev Ψ := Real.pi
abbrev O (f : ℂ → ℂ) := analyticOrderNatAt f
abbrev ř := Complex.norm_real
abbrev ś := Complex.norm_natCast
abbrev ŝ := Complex.norm_conj
abbrev ş := Complex.ofReal_natCast
abbrev š := Complex.ofReal_ofNat
abbrev ľ {x : ℂ} {r : ℝ} := ball_subset_closedBall (x := x) (ε := r)
abbrev ł (x : ℂ) (r : ℝ) := isCompact_closedBall x r
abbrev ť {a : ℂ} {r : ℝ} := mem_ball_zero_iff (a := a) (r := r)
abbrev ŧ {x : ℂ} {r : ℝ} := mem_sphere_zero_iff_norm (a := x) (r := r)
abbrev ũ (x : ℂ) := dist_zero_right x
abbrev ū (x y : ℂ) := dist_eq_norm x y
abbrev ţ {x y : ℂ} {r : ℝ} := mem_closedBall (x := x) (y := y) (ε := r)
abbrev ů {U : Set ℂ} (D : Function.locallyFinsuppWithin U ℤ) {z : ℂ} := D.apply_eq_zero_of_notMem (z := z)
abbrev ű {U : Set ℂ} := Function.locallyFinsuppWithin.coe_zero (U := U) (Y := ℤ)
abbrev Ĉ {f : ℂ → ℂ} {x : ℂ} := logDeriv_apply (f := f) (x := x)
abbrev ń {𝕜 : Type*} [RCLike 𝕜] (r : 𝕜) (f : ℝ → 𝕜) := integral_const_mul (μ := volume) r f
abbrev Z (f : ℂ → ℂ) := {ρ : ℂ // f ρ = 0}
lemma Í {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := λ e ↦ h (by simp [e])

lemma Î {s : ℂ} (f : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have j (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := λ h ↦
      f (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      Complex.digamma_apply_add_one _ j, ih, Finset.sum_range_succ]
    ring

def Ï (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, (Λ k : ℝ) * ((n : ℝ) - k)
lemma Ñ (n : ℕ) (j : 1 ≤ n) :
    Ï n = n * ∑ k ∈ Finset.range n, (Λ k : ℝ) * (1 - (k : ℝ) / n) := by
  rw [Ï, Finset.mul_sum]
  refine Finset.sum_congr rfl λ k _ ↦ ?_
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
section
open MeromorphicOn

abbrev Ò := canonicalFactor
abbrev Ó := closedBall (0 : ℂ)

lemma Ô {f : ℂ → ℂ} (g : Differentiable ℂ f) (j : f 0 ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := λ k ↦
  j (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (λ w _ ↦ g.analyticAt w)
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp k) (mem_univ 0))

lemma Õ {f : ℂ → ℂ} (j : Differentiable ℂ f) (k : f 0 ≠ 0) {z : ℂ} (u : f z = 0) :
    0 < O f z := by
  have B := Ô j k z
  have : O f z ≠ 0 := λ e ↦ ((j.analyticAt z).analyticOrderAt_eq_zero.mp (by rw [← ENat.natCast_toNat B]; exact_mod_cast e)) u
  omega

lemma Ö {f : ℂ → ℂ} (g : Differentiable ℂ f) (j : f 0 ≠ 0) {U : Set ℂ} {z : ℂ} (k : z ∈ U) :
    divisor f U z = (O f z : ℤ) := by
  rw [AnalyticOnNhd.divisor_apply (λ w _ ↦ g.analyticAt w) k, O, analyticOrderNatAt,
    ← ENat.natCast_toNat (Ô g j z)]
  simp

lemma Ù {f : ℂ → ℂ} (k : Differentiable ℂ f) (q : f 0 ≠ 0) {K : ℝ} (B : 1 ≤ K)
    (C : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖) ^ (5 / 4 : ℝ))) {r : ℝ} (E : 1 ≤ r) :
    (∑ᶠ u, (divisor f (Ó r) u : ℝ)) ≤
      ((K * 3 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖|) / Real.log 2) * r ^ (5 / 4 : ℝ) := by
  have F : 0 < r := by linarith
  have G := AnalyticOnNhd.sum_divisor_le (r := r) (R := 2 * r) (M := Real.exp (K * (1 + 2 * r) ^ (5 / 4 : ℝ))) (h₁f := λ w _ ↦ k.analyticAt w)
    (by rw [abs_of_pos F]; exact F)
    (by rw [abs_of_pos F, abs_of_pos (by linarith)]; linarith)
    (Real.one_le_exp (by positivity)) q λ z hz ↦ by
      rw [ŧ, abs_of_pos (by linarith)] at hz; simpa [hz] using C z
  rw [abs_of_pos F, show 2 * r / r = 2 by field_simp,
    Real.log_div (Ĵ _).ne' (norm_ne_zero_iff.mpr q), Į] at G
  rw [show (∑ᶠ u, (divisor f (Ó r) u : ℝ)) = ((∑ᶠ u, divisor f (Ó r) u : ℤ) : ℝ) from
    (map_finsum (Int.castRingHom ℝ) ((divisor f (Ó r)).finiteSupport (ł 0 r))).symm]
  have J : (1 + 2 * r) ^ (5 / 4 : ℝ) ≤ 3 ^ (5 / 4 : ℝ) * r ^ (5 / 4 : ℝ) := by
    rw [← ŏ (by norm_num) F.le]; gcongr; linarith
  have Q : (1 : ℝ) ≤ r ^ (5 / 4 : ℝ) := ő E (by norm_num)
  have T : 0 < Real.log 2 := Real.log_pos one_lt_two
  have U : K * (1 + 2 * r) ^ (5 / 4 : ℝ) - Real.log ‖f 0‖ ≤
      (K * 3 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖|) * r ^ (5 / 4 : ℝ) := by
    nlinarith [neg_le_abs (Real.log ‖f 0‖), abs_nonneg (Real.log ‖f 0‖)]
  exact G.trans (by rw [← mul_div_right_comm]; gcongr)

lemma Ú {f : ℂ → ℂ} (j : Differentiable ℂ f) (k : f 0 ≠ 0)
    {r : ℝ} (s : Finset (Z f)) (z : ∀ ρ ∈ s, ‖ρ.1‖ ≤ r) :
    (∑ ρ ∈ s, (O f ρ : ℝ)) ≤ ∑ᶠ u, (divisor f (Ó r) u : ℝ) := by
  classical
  let T := ((divisor f (Ó r)).finiteSupport (ł 0 r)).toFinset
  rw [← Finset.sum_image (f := λ u ↦ (O f u : ℝ)) (λ _ _ _ _ h ↦ Subtype.ext h),
    finsum_eq_sum_of_support_subset _ (s := T) (λ u A ↦ by simp [T] at A ⊢; exact A)]
  calc ∑ u ∈ s.image Subtype.val, (O f u : ℝ)
      = ∑ u ∈ s.image Subtype.val, (divisor f (Ó r) u : ℝ) :=
        Finset.sum_congr rfl λ u A ↦ by
          rcases Finset.mem_image.mp A with ⟨ρ, hρ, rfl⟩
          rw [Ö j k (by simpa [Ó, ţ, ũ] using z ρ hρ)]; simp
    _ ≤ ∑ u ∈ T, (divisor f (Ó r) u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (λ u A ↦ by
          rcases Finset.mem_image.mp A with ⟨ρ, hρ, rfl⟩
          rw [Set.Finite.mem_toFinset, Function.mem_support,
            Ö j k (by simpa [Ó, ţ, ũ] using z ρ hρ)]
          have := Õ j k ρ.2; omega) λ u _ _ ↦ by
          by_cases A : u ∈ Ó r
          · rw [Ö j k A]; positivity
          · simp [ů _ A]

lemma Û {f : ℂ → ℂ} (j : Differentiable ℂ f) (A : f 0 ≠ 0) {K : ℝ} (E : 1 ≤ K)
    (G : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖) ^ (5 / 4 : ℝ))) :
    Summable λ ρ : Z f ↦ (O f ρ : ℝ) / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ) := by
  classical
  have H : (Ó 1 ∩ {z | f z = 0}).Finite :=
    ((divisor f (Ó 1)).finiteSupport (ł 0 1)).subset λ z ⟨h1, V⟩ ↦ by
      rw [Function.mem_support, Ö j A h1]; have := Õ j A V; omega
  let B := (K * 3 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖|) / Real.log 2
  have J : 0 ≤ B := div_nonneg (by positivity) (Real.log_pos one_lt_two).le
  let q := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have L : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine summable_of_sum_le (λ _ ↦ by positivity)
    (c := (∑ u ∈ H.toFinset, (O f u : ℝ) / ‖u‖ ^ (1 + 1 / 2 : ℝ)) + B * 2 ^ (5 / 4 : ℝ) / (1 - q)) λ s ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not s (λ ρ : Z f ↦ ‖ρ.1‖ < 1)]
  have Q : ∑ ρ ∈ s.filter (λ ρ : Z f ↦ ‖ρ.1‖ < 1),
      (O f ρ : ℝ) / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ) ≤
      ∑ u ∈ H.toFinset, (O f u : ℝ) / ‖u‖ ^ (1 + 1 / 2 : ℝ) := by
    rw [← Finset.sum_image (f := λ u ↦ (O f u : ℝ) / ‖u‖ ^ (1 + 1 / 2 : ℝ))
      (λ _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (λ u hu ↦ ?_) (λ _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hu with ⟨ρ, hρ, rfl⟩
    exact H.mem_toFinset.mpr ⟨by simpa [Ó, ţ, ũ] using (Finset.mem_filter.mp hρ).2.le, ρ.2⟩
  let T := s.filter (λ ρ : Z f ↦ ¬‖ρ.1‖ < 1)
  let N := (T.sup λ ρ : Z f ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊) + 1
  have U : ∑ ρ ∈ T, (O f ρ : ℝ) / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ) ≤ B * 2 ^ (5 / 4 : ℝ) / (1 - q) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N)
      (g := λ ρ : Z f ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊)
      (λ ρ hρ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := λ ρ : Z f ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊) hρ)))]
    have V : ∀ k : ℕ, ∑ ρ ∈ T.filter (λ (ρ : Z f) ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊ = k),
        (O f ρ : ℝ) / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ) ≤ B * 2 ^ (5 / 4 : ℝ) * q ^ k := λ k ↦ by
      have W : ∀ ρ ∈ T.filter (λ (ρ : Z f) ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊ = k),
          (2 : ℝ) ^ k ≤ ‖ρ.1‖ ∧ ‖ρ.1‖ ≤ (2 : ℝ) ^ (k + 1) := λ ρ hρ ↦ by
        have X : 1 ≤ ‖ρ.1‖ := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        have Y : Nat.log 2 ⌊‖ρ.1‖⌋₊ = k := (Finset.mem_filter.mp hρ).2
        have ż : 1 ≤ ⌊‖ρ.1‖⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using X)
        have Ž : (2 : ℝ) ^ k ≤ ⌊‖ρ.1‖⌋₊ := by
          rw [← Y]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have ž : (⌊‖ρ.1‖⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
          rw [← Y]; exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊‖ρ.1‖⌋₊
        exact ⟨Ž.trans (Nat.floor_le (by linarith)), (Nat.lt_floor_add_one _).le.trans ž⟩
      calc _ ≤ (∑ ρ ∈ T.filter (λ (ρ : Z f) ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊ = k), (O f ρ : ℝ)) /
              ((2 : ℝ) ^ k) ^ (1 + 1 / 2 : ℝ) := by
            rw [Finset.sum_div]; exact Finset.sum_le_sum λ ρ hρ ↦ by have := (W ρ hρ).1; gcongr
        _ ≤ (∑ᶠ u, (divisor f (Ó ((2 : ℝ) ^ (k + 1))) u : ℝ)) / ((2 : ℝ) ^ k) ^ (1 + 1 / 2 : ℝ) := by
            gcongr; exact Ú j A _ λ ρ hρ ↦ (W ρ hρ).2
        _ ≤ B * ((2 : ℝ) ^ (k + 1)) ^ (5 / 4 : ℝ) / ((2 : ℝ) ^ k) ^ (1 + 1 / 2 : ℝ) := by
            gcongr; exact Ù j A E G (one_le_pow₀ (by norm_num))
        _ = B * 2 ^ (5 / 4 : ℝ) * q ^ k := by
            have Ε : (0 : ℝ) < 2 := by norm_num
            simp [q, pow_succ]
            rw [ŏ (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
              ← Real.rpow_mul Ε.le, ← Real.rpow_mul Ε.le, ← Real.rpow_natCast (_ ^ _) k,
              ← Real.rpow_mul Ε.le, mul_comm ((2 : ℝ) ^ ((k : ℝ) * (5 / 4 : ℝ))),
              ← mul_assoc, mul_div_assoc, ← Real.rpow_sub Ε]
            congr 2; ring_nf
    calc _ ≤ ∑ k ∈ Finset.range N, B * 2 ^ (5 / 4 : ℝ) * q ^ k := Finset.sum_le_sum λ k _ ↦ V k
      _ = B * 2 ^ (5 / 4 : ℝ) * ((1 - q ^ N) / (1 - q)) := by
          rw [← Finset.mul_sum, geom_sum_eq L.ne]; congr 1
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ B * 2 ^ (5 / 4 : ℝ) * (1 / (1 - q)) := by
          have : 0 ≤ 1 - q := by linarith
          gcongr; linarith [pow_nonneg (by positivity : 0 ≤ q) N]
      _ = B * 2 ^ (5 / 4 : ℝ) / (1 - q) := by ring
  linarith

lemma Ü {f : ℂ → ℂ} (k : Differentiable ℂ f) (E : f 0 ≠ 0)
    (G : ∃ K ≥ (1 : ℝ), ∀ z : ℂ, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖) ^ (5 / 4 : ℝ))) :
    (Summable λ ρ : Z f ↦ (O f ρ : ℝ) / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ)) ∧
    ∃ b : ℂ, ∀ z : ℂ, f z ≠ 0 →
      Summable (λ ρ : Z f ↦ (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) ∧
      deriv f z / f z = b + ∑' ρ : Z f, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
  classical
  obtain ⟨K, ἶ, ἷ⟩ := G
  have J := Û k E ἶ ἷ
  refine ⟨J, deriv f 0 / f 0, λ z hz ↦ ?_⟩
  have V : Summable λ ρ : Z f ↦ (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
    refine Summable.of_norm ((J.mul_left (2 * ‖z‖)).of_norm_bounded_eventually ?_)
    rw [Filter.eventually_cofinite]
    refine (((divisor f (Ó (max 1 (2 * ‖z‖)))).finiteSupport (ł _ _)).preimage
      Subtype.val_injective.injOn).subset λ ρ hρ ↦ ?_
    by_contra hnm
    have X : ¬‖ρ.1‖ < max 1 (2 * ‖z‖) := λ h ↦ hnm (by
      rw [mem_preimage, Function.mem_support, Ö k E (by simpa [Ó, ţ, ũ] using h.le)]
      have := Õ k E ρ.2; omega)
    have Y : max 1 (2 * ‖z‖) ≤ ‖ρ.1‖ := le_of_not_gt X
    have hρ1 : 1 ≤ ‖ρ.1‖ := (Ă _ _).trans Y
    have hρz : 2 * ‖z‖ ≤ ‖ρ.1‖ := (Ą _ _).trans Y
    have hρ0 : (ρ : ℂ) ≠ 0 := λ h ↦ by rw [h, norm_zero] at hρ1; linarith
    have hzρ : z - ρ.1 ≠ 0 := λ h ↦ by have := sub_eq_zero.mp h; subst this; linarith [Α (ρ : ℂ)]
    apply hρ
    rw [ŕ, abs_of_nonneg (by positivity),
      show 1 / (z - ρ.1) + 1 / ρ.1 = z / ((z - ρ.1) * (ρ : ℂ)) by field_simp; ring,
      Β, ś, Γ, Β]
    have ż : ‖ρ.1‖ / 2 ≤ ‖z - ρ.1‖ := by have := norm_sub_norm_le (ρ : ℂ) z; rw [norm_sub_rev] at this; linarith
    have Ž : ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ) ≤ ‖ρ.1‖ * ‖ρ.1‖ := by
      rw [← sq, ← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
    have ž : ‖z‖ / (‖z - ρ.1‖ * ‖ρ.1‖) ≤ 2 * ‖z‖ / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ) :=
      (by gcongr : _ ≤ ‖z‖ / ((‖ρ.1‖ / 2) * ‖ρ.1‖)).trans (by rw [show ‖z‖ / (‖ρ.1‖ / 2 * ‖ρ.1‖) = 2 * ‖z‖ / (‖ρ.1‖ * ‖ρ.1‖) by ring]; gcongr)
    calc (O f ρ : ℝ) * (‖z‖ / (‖z - ρ.1‖ * ‖ρ.1‖)) ≤ (O f ρ : ℝ) * (2 * ‖z‖ / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  refine ⟨V, ?_⟩
  have Ε : ∀ n : ℕ, ∃ R : ℝ, (n : ℝ) + 4 * ‖z‖ + 2 < R ∧ R < (n : ℝ) + 4 * ‖z‖ + 3 ∧
      ∀ w ∈ sphere (0 : ℂ) R, f w ≠ 0 := λ n ↦ by
    let U := (divisor f (Ó ((n : ℝ) + 4 * ‖z‖ + 3))).finiteSupport (ł _ _)
    obtain ⟨R, Ἰ, Ξ⟩ := (Set.Ioo_infinite (by linarith : (n : ℝ) + 4 * ‖z‖ + 2 < (n : ℝ) + 4 * ‖z‖ + 3)).exists_notMem_finset
      (U.toFinset.image (λ w : ℂ ↦ ‖w‖))
    refine ⟨R, Ἰ.1, Ἰ.2, λ w ἱ hfw ↦ Ξ (Finset.mem_image.mpr ⟨w, ?_, by simpa [ŧ] using ἱ⟩)⟩
    have Ζ : ‖w‖ = R := by simpa [ŧ] using ἱ
    rw [Set.Finite.mem_toFinset, Function.mem_support, Ö k E (by rw [Ó, ţ, ũ]; linarith [Ἰ.2])]
    have := Õ k E hfw; omega
  choose R hRlo hRhi hRsph using Ε
  let S (n : ℕ) : Finset (Z f) :=
    (((divisor f (Ó (R n))).finiteSupport (ł _ _)).preimage Subtype.val_injective.injOn).toFinset
  have Ι : ∀ n (ρ : Z f), ρ ∈ S n ↔ ‖ρ.1‖ < R n := λ n ρ ↦ by
    simp only [S, Set.Finite.mem_toFinset, mem_preimage, Function.mem_support]
    refine ⟨λ h ↦ lt_of_le_of_ne (by simpa [Ó, ţ, ũ] using (divisor f (Ó (R n))).supportWithinDomain h)
      λ e ↦ hRsph n ρ (by simpa [ŧ] using e) ρ.2, λ h ↦ ?_⟩
    rw [Ö k E (by simpa [Ó, ţ, ũ] using h.le)]
    have := Õ k E ρ.2; omega
  let Μ := 64 * (K * 2 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖| + 1) * ‖z‖ +
    (4 / 3) * ‖z‖ * ((K * 3 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖|) / Real.log 2)
  have Ν : ∀ n : ℕ, ‖(deriv f z / f z - deriv f 0 / f 0) -
      ∑ ρ ∈ S n, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)‖ ≤ Μ * (R n) ^ (-(3 / 4 : ℝ)) := λ n ↦ by
    have Ξ : 2 ≤ R n := by linarith [hRlo n, Α z, (n.cast_nonneg : (0 : ℝ) ≤ n)]
    have Ο : 0 < R n := by linarith
    have Τ : ‖z‖ < R n / 4 := by linarith [hRlo n, (n.cast_nonneg : (0 : ℝ) ≤ n)]
    obtain ⟨g, D⟩ := MeromorphicOn.exists_ecanonicalDecomp (λ w _ ↦ (k.analyticAt w).meromorphicAt)
      λ u ↦ by rw [(k.analyticAt u).meromorphicOrderAt_eq]; intro h; exact Ô k E u (by simpa using h)
    have Φ : divisor f (sphere 0 (R n)) = 0 := by
      ext w; by_cases ἱ : w ∈ sphere (0 : ℂ) (R n)
      · rw [Ö k E ἱ]; simp [O, analyticOrderNatAt, (k.analyticAt w).analyticOrderAt_eq_zero.mpr (hRsph n w ἱ)]
      · simp [ů _ ἱ]
    have ο : ∀ w ∈ Ó (R n), ‖g w‖ ≤ Real.exp (K * (1 + R n) ^ (5 / 4 : ℝ)) := λ w ἱ ↦ by
      refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ⟨D.analyticOnNhd.differentiableOn.mono ľ, by rw [closure_ball (0 : ℂ) Ο.ne']; exact D.analyticOnNhd.continuousOn⟩
        (λ u ἴ ↦ ?_) (by rwa [closure_ball (0 : ℂ) Ο.ne'])
      rw [frontier_ball (0 : ℂ) Ο.ne'] at ἴ
      have υ := hRsph n u ἴ
      have ἀ := D.log_norm_eq (sphere_subset_closedBall ἴ)
        (by rw [(k.analyticAt u).meromorphicOrderAt_eq, (k.analyticAt u).analyticOrderAt_eq_zero.mpr υ]; rfl) Ο
      rw [Φ, (k.analyticAt u).meromorphicTrailingCoeffAt_of_ne_zero υ,
        finsum_eq_zero_of_forall_eq_zero λ i ↦ by
          by_cases ἲ : i ∈ ball (0 : ℂ) (R n)
          · rw [norm_canonicalFactor_eval_circle_eq_one ἲ ἴ, Real.log_one, mul_zero]
          · simp [ů _ ἲ]] at ἀ
      simp only [ű, Pi.zero_apply, Int.cast_zero, zero_mul, finsum_zero, sub_zero, zero_add] at ἀ
      rw [Real.log_injOn_pos (Η.mpr (D.ne_zero u (sphere_subset_closedBall ἴ))) (Η.mpr υ) ἀ]
      simpa [show ‖u‖ = R n by simpa [ŧ] using ἴ] using ἷ u
    have ἁ : Real.log ‖f 0‖ ≤ Real.log ‖g 0‖ := by
      have ἀ := D.log_norm_eq (mem_closedBall_self Ο.le)
        (by rw [(k.analyticAt 0).meromorphicOrderAt_eq, (k.analyticAt 0).analyticOrderAt_eq_zero.mpr E]; rfl) Ο
      rw [Φ, (k.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero E] at ἀ
      simp only [ű, Pi.zero_apply, Int.cast_zero, zero_mul, finsum_zero, sub_zero] at ἀ
      rw [ἀ]; suffices 0 ≤ ∑ᶠ i, (divisor f (ball 0 (R n)) i : ℝ) * Real.log ‖Ò (R n) i 0‖ by linarith
      refine finsum_nonneg λ i ↦ ?_
      by_cases ἲ : i ∈ ball (0 : ℂ) (R n)
      · rw [Ö k E ἲ]; by_cases ἳ : i = 0
        · subst ἳ; simp [O, analyticOrderNatAt, (k.analyticAt 0).analyticOrderAt_eq_zero.mpr E]
        · refine mul_nonneg (by positivity) (Ī ?_)
          rw [Ò, canonicalFactor_apply, mul_zero, sub_zero, zero_sub, Γ, norm_pow,
            ř, ŗ Ο.le, Β, ř,
            ŗ Ο.le, norm_neg, sq, mul_div_mul_left _ _ Ο.ne']
          exact (one_le_div (Η.mpr ἳ)).mpr (mem_ball_zero_iff.mp ἲ).le
      · simp [ů _ ἲ]
    let L := λ w ↦ deriv g w / g w
    have ἂ : DifferentiableOn ℂ L (ball 0 (R n)) :=
      ((AnalyticOnNhd.differentiableOn λ w ἱ ↦ (D.analyticOnNhd w ἱ).deriv).mono ľ).div
        (D.analyticOnNhd.differentiableOn.mono ľ) λ w ἱ ↦ D.ne_zero w (ľ ἱ)
    let h := λ w ↦ wedgeIntegral 0 w L
    have ἃ : ∀ w ∈ ball (0 : ℂ) (R n), HasDerivAt h (L w) w := λ w ἱ ↦
      ἂ.isConservativeOn.hasDerivAt_wedgeIntegral ἂ.continuousOn ἱ
    have ἄ : h 0 = 0 := by simp [h, wedgeIntegral]
    have ἅ : ∀ w ∈ ball (0 : ℂ) (R n), g w = g 0 * cexp (h w) := λ w ἱ ↦ by
      have ἆ : ∀ u ∈ ball (0 : ℂ) (R n), HasDerivAt (λ x ↦ g x * cexp (-h x)) 0 u := λ u ἴ ↦ by
        have ἇ := D.ne_zero u (ľ ἴ)
        rw [← show deriv g u * cexp (-h u) + g u * (cexp (-h u) * -L u) = 0 by dsimp [L]; field_simp [ἇ]; ring]
        exact (D.analyticOnNhd u (ľ ἴ)).differentiableAt.hasDerivAt.mul (ἃ u ἴ).neg.cexp
      have Ἀ := (convex_ball (0 : ℂ) (R n)).is_const_of_fderivWithin_eq_zero
        (λ u ἴ ↦ (ἆ u ἴ).differentiableAt.differentiableWithinAt)
        (λ u ἴ ↦ by rw [fderivWithin_of_isOpen isOpen_ball ἴ, (ἆ u ἴ).hasFDerivAt.fderiv]; simp) ἱ (mem_ball_self Ο)
      simp only [ἄ, neg_zero, Complex.exp_zero, mul_one] at Ἀ
      rw [← Ἀ, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    let Ἁ := (K * 2 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖| + 1) * (R n) ^ (5 / 4 : ℝ)
    have Ἂ : ∀ w ∈ Ó (R n / 2), ‖h w‖ ≤ 2 * Ἁ := λ w ἱ ↦ by
      have Ἃ : ‖w‖ ≤ R n / 2 := mem_closedBall_zero_iff.mp ἱ
      have Ἄ := borelCaratheodory_zero (by positivity : 0 < Ἁ)
        (λ u ἴ ↦ (ἃ u ἴ).differentiableAt.differentiableWithinAt) (λ u ἴ ↦ by
          have ἀ : Real.log ‖g u‖ = Real.log ‖g 0‖ + (h u).re := by
            rw [ἅ u ἴ, Β, Complex.norm_exp,
              Real.log_mul (norm_ne_zero_iff.mpr (D.ne_zero 0 (mem_closedBall_self Ο.le))) (Ĵ _).ne', Į]
          have Ἅ : Real.log ‖g u‖ ≤ K * (1 + R n) ^ (5 / 4 : ℝ) := by
            rw [← Į (K * (1 + R n) ^ (5 / 4 : ℝ))]
            exact Real.log_le_log (Η.mpr (D.ne_zero u (ľ ἴ))) (ο u (ľ ἴ))
          have Ἆ : (1 + R n) ^ (5 / 4 : ℝ) ≤ 2 ^ (5 / 4 : ℝ) * (R n) ^ (5 / 4 : ℝ) := by
            rw [← ŏ (by norm_num) Ο.le]; gcongr; linarith
          have Ἇ : (1 : ℝ) ≤ (R n) ^ (5 / 4 : ℝ) := ő (by linarith) (by norm_num)
          change (h u).re ≤ Ἁ; dsimp [Ἁ]; nlinarith [neg_le_abs (Real.log ‖f 0‖), abs_nonneg (Real.log ‖f 0‖)])
        Ο (by rw [ť]; linarith) ἄ
      exact Ἄ.trans (by calc 2 * Ἁ * ‖w‖ / (R n - ‖w‖) ≤ 2 * Ἁ * (R n / 2) / (R n / 2) := by gcongr; linarith
        _ = 2 * Ἁ := by field_simp [Ο.ne'])
    have ἐ : ∀ w ∈ ball (0 : ℂ) (R n / 4), ‖L w‖ ≤ 8 * Ἁ / R n := λ w ἱ ↦ by
      have Ἃ : ‖w‖ < R n / 4 := mem_ball_zero_iff.mp ἱ
      have ἑ : closedBall w (R n / 4) ⊆ ball 0 (R n) := λ u ἴ ↦ by
        rw [ť]; rw [ţ, ū] at ἴ; have := norm_add_le (u - w) w; simp at this; linarith
      have ἒ := norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R n / 4)
        ⟨λ u ἴ ↦ (ἃ u (ἑ (ľ ἴ))).differentiableAt.differentiableWithinAt,
          by rw [closure_ball w (by linarith)]; exact λ u ἴ ↦ (ἃ u (ἑ ἴ)).continuousAt.continuousWithinAt⟩
        λ u ἴ ↦ Ἂ u (by rw [Ó, mem_closedBall_zero_iff]; rw [mem_sphere, ū] at ἴ; have := norm_add_le (u - w) w; simp at this; linarith)
      rw [(ἃ w (by rw [ť]; linarith)).deriv] at ἒ
      linarith [show 2 * Ἁ / (R n / 4) = 8 * Ἁ / R n by ring]
    have ἓ : ‖L z - L 0‖ ≤ 64 * Ἁ / (R n) ^ 2 * ‖z‖ := by
      have ἔ := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 16 * Ἁ / R n) (ἂ.mono (ball_subset_ball (by linarith : R n / 4 ≤ R n)))
        (λ w ἱ ↦ by
          rw [ţ, ū]
          have := ἐ w ἱ; have := ἐ 0 (mem_ball_self (by linarith)); have := norm_sub_le (L w) (L 0)
          linarith [show 8 * Ἁ / R n + 8 * Ἁ / R n = 16 * Ἁ / R n by ring])
        (by rw [ť]; exact Τ)
      rw [ū, ũ] at ἔ
      exact ἔ.trans_eq (by field_simp [Ο.ne']; ring)
    have ἕ : ∀ w ∈ ball (0 : ℂ) (R n), f w ≠ 0 →
        deriv f w / f w - L w = ∑ ρ ∈ S n, (O f ρ : ℂ) * (1 / (w - ρ) + conj ρ.1 / ((R n : ℂ) ^ 2 - conj ρ.1 * w)) := λ w ἱ hfw ↦ by
      have Ἐ : (divisor f (ball 0 (R n))).support = ((S n).image Subtype.val : Set ℂ) := by
        ext u; simp only [Finset.coe_image, mem_image, Finset.mem_coe, Function.mem_support]
        refine ⟨λ ἴ ↦ ?_, λ ⟨ρ, hρ, e⟩ ↦ by subst e; rw [Ö k E (by simpa [ť] using (Ι n ρ).mp hρ)]; have := Õ k E ρ.2; omega⟩
        have Ἑ := (divisor f (ball 0 (R n))).supportWithinDomain ἴ
        rw [Ö k E Ἑ] at ἴ
        have υ : f u = 0 := by_contra λ ἵ ↦ ἴ (by simp [O, analyticOrderNatAt, (k.analyticAt u).analyticOrderAt_eq_zero.mpr ἵ])
        exact ⟨⟨u, υ⟩, (Ι n ⟨u, υ⟩).mpr (mem_ball_zero_iff.mp Ἑ), rfl⟩
      have Ἒ : g =ᶠ[𝓝 w] λ u ↦ (∏ ρ ∈ S n, Ò (R n) ρ u ^ O f ρ) * f u := by
        refine eventually_of_mem ((isOpen_ball.inter (isOpen_ne.preimage k.continuous)).mem_nhds ⟨ἱ, hfw⟩) λ u ⟨Ἑ, υ⟩ ↦ ?_
        have Ἓ := D.eq_smul_meromorphicTrailingCoeffAt_of_meromorphicOrderAt (ľ Ἑ)
          (by rw [(k.analyticAt u).meromorphicOrderAt_eq, (k.analyticAt u).analyticOrderAt_eq_zero.mpr υ]; rfl) Ο
        rw [Φ, (k.analyticAt u).meromorphicTrailingCoeffAt_of_ne_zero υ] at Ἓ
        simp only [ű, Pi.zero_apply, neg_zero, zpow_zero, finprod_one, mul_one, smul_eq_mul] at Ἓ
        rw [Ἓ]; congr 1
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := (S n).image Subtype.val)
          (λ x hx ↦ by rw [← Ἐ, Function.mem_support]; intro h; simp [h] at hx),
          Finset.prod_image (λ _ _ _ _ h ↦ Subtype.ext h)]
        exact Finset.prod_congr rfl λ ρ hρ ↦ by
          rw [Ö k E (by simpa [ť] using (Ι n ρ).mp hρ), zpow_natCast]
      have Ἔ : ∀ ρ ∈ S n, Ò (R n) ρ w ≠ 0 := λ ρ hρ ↦
        canonicalFactor_ne_zero (by simpa [ť] using (Ι n ρ).mp hρ)
          (ľ ἱ) (λ e ↦ by rw [e] at hfw; exact hfw ρ.2)
      have Ἕ : ∀ ρ ∈ S n, DifferentiableAt ℂ (Ò (R n) ρ) w := λ ρ hρ ↦
        (analyticOnNhd_canonicalFactor (R n) ρ w (λ e ↦ by rw [e] at hfw; exact hfw ρ.2)).differentiableAt
      have ἠ : L w = ∑ ρ ∈ S n, logDeriv (λ u ↦ Ò (R n) ρ u ^ O f ρ) w + deriv f w / f w := by
        have Ἅ : L w = logDeriv (λ u ↦ (∏ ρ ∈ S n, Ò (R n) ρ u ^ O f ρ) * f u) w := by
          dsimp [L]; rw [Ĉ, Ἒ.deriv_eq, Ἒ.eq_of_nhds]
        rw [Ἅ, logDeriv_mul (f := λ u ↦ ∏ ρ ∈ S n, Ò (R n) ρ u ^ O f ρ) (g := f) w
          (Finset.prod_ne_zero_iff.mpr λ ρ hρ ↦ pow_ne_zero _ (Ἔ ρ hρ)) hfw
          (DifferentiableAt.fun_finsetProd λ ρ hρ ↦ (Ἕ ρ hρ).pow _) (k w),
          logDeriv_prod (s := S n) (f := λ (ρ : Z f) u ↦ Ò (R n) ρ u ^ O f ρ)
            (λ ρ hρ ↦ pow_ne_zero _ (Ἔ ρ hρ)) (λ ρ hρ ↦ (Ἕ ρ hρ).pow _), Ĉ]
      rw [ἠ, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl λ ρ hρ ↦ ?_
      have ἡ : (R n : ℂ) ^ 2 - conj ρ.1 * w ≠ 0 := λ e ↦ by
        have Ἅ : ‖conj ρ.1 * w‖ = ‖(R n : ℂ) ^ 2‖ := by rw [← sub_eq_zero.mp e]
        rw [Β, ŝ, norm_pow, ř, ŗ Ο.le] at Ἅ
        nlinarith [Α (ρ : ℂ), Α w, (Ι n ρ).mp hρ, mem_ball_zero_iff.mp ἱ]
      have ἢ : (R n : ℂ) ≠ 0 := ofReal_ne_zero.mpr Ο.ne'
      have ἣ : w - ρ.1 ≠ 0 := sub_ne_zero.mpr (λ e ↦ by rw [e] at hfw; exact hfw ρ.2)
      have ἤ : logDeriv (Ò (R n) ρ) w = -conj ρ.1 / ((R n : ℂ) ^ 2 - conj ρ.1 * w) - 1 / (w - ρ) := by
        have ἥ : HasDerivAt (λ x : ℂ ↦ (R n : ℂ) ^ 2 - conj ρ.1 * x) (-conj ρ.1) w := by
          simpa using ((Χ w).const_mul (conj ρ.1)).const_sub ((R n : ℂ) ^ 2)
        have ἦ : HasDerivAt (λ x : ℂ ↦ (R n : ℂ) * (x - ρ)) (R n : ℂ) w := by
          simpa using ((Χ w).sub_const (ρ : ℂ)).const_mul (R n : ℂ)
        rw [Ĉ, Ò, canonicalFactor_def, (ἥ.fun_div ἦ (mul_ne_zero ἢ ἣ)).deriv]
        field_simp [ἢ, ἣ, ἡ]
      have ἧ : logDeriv (λ u ↦ Ò (R n) ρ u ^ O f ρ) w = (O f ρ : ℂ) * logDeriv (Ò (R n) ρ) w := by
        rw [Ĉ, Ĉ, ((Ἕ ρ hρ).hasDerivAt.fun_pow (O f ρ)).deriv]
        have Ἠ := Ἔ ρ hρ
        have Ἡ : Ò (R n) ρ w ^ O f ρ = Ò (R n) ρ w ^ (O f ρ - 1) * Ò (R n) ρ w := by
          rw [← pow_succ, Nat.sub_add_cancel (Õ k E ρ.2)]
        field_simp [Ἠ, pow_ne_zero _ Ἠ]; rw [Ἡ]; ring
      rw [ἧ, ἤ]; ring
    have Ἢ : (deriv f z / f z - deriv f 0 / f 0) - ∑ ρ ∈ S n, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) =
        (L z - L 0) + ∑ ρ ∈ S n, (O f ρ : ℂ) * (conj ρ.1 ^ 2 * z / ((R n : ℂ) ^ 2 * ((R n : ℂ) ^ 2 - conj ρ.1 * z))) := by
      have Ἣ : (deriv f z / f z - L z) - (deriv f 0 / f 0 - L 0) =
          ∑ ρ ∈ S n, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) +
          ∑ ρ ∈ S n, (O f ρ : ℂ) * (conj ρ.1 ^ 2 * z / ((R n : ℂ) ^ 2 * ((R n : ℂ) ^ 2 - conj ρ.1 * z))) := by
        rw [ἕ z (by rw [ť]; linarith) hz, ἕ 0 (mem_ball_self Ο) E,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl λ ρ hρ ↦ ?_
        have hρ0 : (ρ : ℂ) ≠ 0 := λ e ↦ by have := ρ.2; rw [e] at this; exact E this
        have ἢ : (R n : ℂ) ≠ 0 := ofReal_ne_zero.mpr Ο.ne'
        have hzρ : z - ρ.1 ≠ 0 := λ e ↦ hz (by rw [sub_eq_zero.mp e]; exact ρ.2)
        have ἡ : (R n : ℂ) ^ 2 - conj ρ.1 * z ≠ 0 := λ e ↦ by
          have Ἅ : ‖conj ρ.1 * z‖ = ‖(R n : ℂ) ^ 2‖ := by rw [← sub_eq_zero.mp e]
          rw [Β, ŝ, norm_pow, ř, ŗ Ο.le] at Ἅ
          nlinarith [Α (ρ : ℂ), Α z, (Ι n ρ).mp hρ, Τ]
        have Ἤ : (R n : ℂ) ^ 2 - z * conj ρ.1 ≠ 0 := by rw [mul_comm]; exact ἡ
        simp only [zero_sub, mul_zero, sub_zero]; field_simp [hρ0, hzρ, ἢ, ἡ, Ἤ]; ring
      linear_combination Ἣ
    rw [Ἢ]
    have Ἥ : ‖∑ ρ ∈ S n, (O f ρ : ℂ) * (conj ρ.1 ^ 2 * z / ((R n : ℂ) ^ 2 * ((R n : ℂ) ^ 2 - conj ρ.1 * z)))‖ ≤
        (4 / 3) * ‖z‖ / (R n) ^ 2 * (((K * 3 ^ (5 / 4 : ℝ) + |Real.log ‖f 0‖|) / Real.log 2) * (R n) ^ (5 / 4 : ℝ)) := by
      calc _ ≤ ∑ ρ ∈ S n, ‖(O f ρ : ℂ) * (conj ρ.1 ^ 2 * z / ((R n : ℂ) ^ 2 * ((R n : ℂ) ^ 2 - conj ρ.1 * z)))‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S n, (4 / 3) * ‖z‖ / (R n) ^ 2 * (O f ρ : ℝ) := Finset.sum_le_sum λ ρ hρ ↦ by
            have hρR := (Ι n ρ).mp hρ
            have Ἦ : (3 / 4) * (R n) ^ 2 ≤ ‖(R n : ℂ) ^ 2 - conj ρ.1 * z‖ := by
              have Ἅ := norm_sub_norm_le ((R n : ℂ) ^ 2) (conj ρ.1 * z)
              rw [norm_pow, ř, ŗ Ο.le, Β, ŝ] at Ἅ
              have : ‖ρ.1‖ * ‖z‖ ≤ R n * (R n / 4) := by gcongr
              linarith
            rw [Β, ś, Γ, Β, norm_pow, ŝ,
              Β, norm_pow, ř, ŗ Ο.le]
            have ž : ‖ρ.1‖ ^ 2 * ‖z‖ / ((R n) ^ 2 * ‖(R n : ℂ) ^ 2 - conj ρ.1 * z‖) ≤ (4 / 3) * ‖z‖ / (R n) ^ 2 :=
              (by gcongr : _ ≤ (R n) ^ 2 * ‖z‖ / ((R n) ^ 2 * ((3 / 4) * (R n) ^ 2))).trans_eq (by field_simp [Ο.ne'])
            exact (ņ ž (Nat.cast_nonneg _)).trans_eq (by ring)
        _ = (4 / 3) * ‖z‖ / (R n) ^ 2 * ∑ ρ ∈ S n, (O f ρ : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ _ := by gcongr; exact (Ú k E _ λ ρ hρ ↦ ((Ι n ρ).mp hρ).le).trans (Ù k E ἶ ἷ (by linarith))
    calc ‖(L z - L 0) + _‖ ≤ ‖L z - L 0‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 64 * Ἁ / (R n) ^ 2 * ‖z‖ + _ := add_le_add ἓ Ἥ
      _ = Μ * ((R n) ^ (5 / 4 : ℝ) / (R n) ^ 2) := by simp only [Ἁ, Μ]; ring
      _ = Μ * (R n) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_two, ← Real.rpow_sub Ο]; norm_num
  have Ἧ : Tendsto (λ n ↦ (deriv f z / f z - deriv f 0 / f 0) -
      ∑ ρ ∈ S n, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (λ _ ↦ Α _) Ν (by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_atTop_mono (λ n ↦ (hRlo n).le)
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))).const_mul Μ))
  have ἰ : Tendsto (λ n ↦ ∑ ρ ∈ S n, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) atTop
      (𝓝 (∑' ρ : Z f, (O f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ))) :=
    V.hasSum.comp (by
      change Tendsto S atTop atTop; rw [tendsto_atTop_atTop]; intro s
      by_cases Ἠ : s.Nonempty
      · obtain ⟨N, Ἱ⟩ := exists_nat_gt ((s.image λ ρ : Z f ↦ ‖ρ.1‖).max' (Ἠ.image _))
        refine ⟨N, λ n hn ρ hρ ↦ (Ι n ρ).mpr ?_⟩
        have := Finset.le_max' _ _ (Finset.mem_image_of_mem (λ ρ : Z f ↦ ‖ρ.1‖) hρ)
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith [hRlo n, Α z]
      · exact ⟨0, λ _ _ ρ hρ ↦ (Ἠ ⟨ρ, hρ⟩).elim⟩)
  linear_combination tendsto_nhds_unique (tendsto_const_nhds.sub ἰ) Ἧ

end
lemma Ý {y : ℝ} (d : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg d.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]
lemma à {f : ℝ → ℂ} {F : ℂ → ℂ} {y c : ℝ} (j : 0 < y)
    (k : MellinConvergent f c) (z : ∀ t : ℝ, mellin f (c + t * I) = F (c + t * I))
    (B : Integrable λ t : ℝ ↦ F (c + t * I)) (D : ContinuousAt f y⁻¹) :
    (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ (ς c t) * F (c + t * I)
      = f y⁻¹ := by
  have E : VerticalIntegrable (mellin f) c := by
    unfold VerticalIntegrable
    simp_rw [z]; exact B
  have := mellinInv_mellin_eq c f (inv_pos.2 j) k E D
  rw [← this, mellinInv]
  simp_rw [z, Ý j, smul_eq_mul]
  rw [Complex.real_smul]
  push_cast; ring
lemma á {h : ℝ → ℂ} {t : ℝ} (j : 0 < t) (k : ContinuousAt h t)
    (x : t = 1 → h 1 = 0) : ContinuousAt (indicator (Ioc 0 1) h) t := by
  rcases lt_trichotomy t 1 with z | rfl | z
  · refine k.congr ?_
    filter_upwards [Ioo_mem_nhds j z] with u hu
    rw [indicator_of_mem (show u ∈ Ioc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (k.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioc_mem_nhdsLE (show (0:ℝ) < 1 by norm_num)] with u hu
      rw [indicator_of_mem hu]
    · have : ContinuousWithinAt (λ _ : ℝ ↦ (0 : ℂ)) (Ici 1) 1 := continuousWithinAt_const
      refine this.congr_of_eventuallyEq ?_ (by simp [x rfl])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ u from hu) with rfl | hu'
      · simp [x rfl]
      · rw [indicator_of_notMem (λ hm : u ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 hu'))]
  · refine continuousAt_const.congr (f := λ _ ↦ (0:ℂ)) ?_
    filter_upwards [Ioi_mem_nhds z] with u hu
    rw [indicator_of_notMem (λ hm : u ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 (show 1 < u from hu)))]
def P (a : ℂ) : ℝ → ℂ := indicator (Ioc 0 1) (λ t ↦ (t : ℂ) ^ a)
lemma â (a : ℂ) {s : ℂ} (b : 0 < s.re + a.re) : HasMellin (P a) s (1 / (s + a)) :=
  hasMellin_cpow_Ioc a b
lemma ã (α β γ a b d : ℂ) {s : ℂ} (g : 0 < s.re + a.re) (j : 0 < s.re + b.re)
    (z : 0 < s.re + d.re) :
    HasMellin (indicator (Ioc 0 1) (λ t : ℝ ↦ α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d)) s (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d))) := by
  have e : indicator (Ioc 0 1) (λ t : ℝ ↦ α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) = λ t ↦ (α • P a t + β • P b t) + γ • P d t := by
    funext t
    by_cases J : t ∈ Ioc (0:ℝ) 1 <;> simp [P, J]
  rw [e]
  have A := â a g
  have B := â b j
  have C := â d z
  have D := hasMellin_const_smul A.1 α
  have E := hasMellin_const_smul B.1 β
  have F := hasMellin_const_smul C.1 γ
  have G := hasMellin_add D.1 E.1
  have k := hasMellin_add G.1 F.1
  refine ⟨k.1, ?_⟩
  rw [k.2, G.2, D.2, E.2, F.2, A.2, B.2, C.2]
  simp [smul_eq_mul]
lemma ä (a : ℂ) (j : -1 < a.re) : IntegrableOn (P a) (Ioi 0) := by
  have := (â a (s := 1) (by simp; linarith)).1
  unfold MellinConvergent at this
  refine this.congr_fun (λ t _ ↦ ?_) measurableSet_Ioi
  simp
lemma å (a : ℂ) {s : ℂ} (j : -1 < a.re) (k : 0 < s.re + a.re) :
    HasMellin (λ t ↦ (Real.log t : ℂ) * P a t) s (-1 / (s + a) ^ 2) := by
  have F : LocallyIntegrableOn (P a) (Ioi 0) := (ä a j).locallyIntegrableOn
  have J : P a =O[atTop] (· ^ (-(s.re + 1))) := by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [P, indicator_of_notMem (λ hm : t ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 ht))]
  have N : P a =O[𝓝[>] 0] (· ^ (-(-a.re))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [P, indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩),
      norm_cpow_eq_rpow_re_of_pos ht.1, neg_neg, one_mul,
      ŗ (Ĥ ht.1.le _)]
  obtain ⟨Y, ż⟩ := mellin_hasDerivAt_of_isBigO_rpow F J (by linarith) N
    (by linarith)
  have Q : s + a ≠ 0 := Í (by simp; linarith)
  have U : mellin (P a) =ᶠ[𝓝 s] λ z ↦ (z + a)⁻¹ := by
    have V : IsOpen {z : ℂ | 0 < z.re + a.re} :=
      isOpen_lt Κ (continuous_re.add Κ)
    filter_upwards [V.mem_nhds k] with z hz
    rw [(â a hz).2, one_div]
  have W : HasDerivAt (λ z ↦ (z + a)⁻¹) (-1 / (s + a) ^ 2) s := by
    have := ((Χ s).add_const a).inv Q
    simp [id] at this
    convert this using 1
    all_goals try with_reducible_and_instances rfl
  have X := (W.congr_of_eventuallyEq U).unique ż
  refine ⟨?_, ?_⟩
  · refine (Y).congr_fun (λ t _ ↦ ?_) measurableSet_Ioi
    simp [Complex.real_smul]
  · rw [X]; unfold mellin; congr 1
def ç (κ a₀ α β γ a b d : ℂ) : ℝ → ℂ :=
  indicator (Ioc 0 1) (λ t ↦ κ * ((Real.log t : ℂ) * (t : ℂ) ^ a₀) +
    (α * (t : ℂ) ^ a + β * (t : ℂ) ^ b + γ * (t : ℂ) ^ d))
lemma è (κ a₀ α β γ a b d : ℂ) {s : ℂ} (j : -1 < a₀.re) (z : 0 < s.re + a₀.re)
    (A : 0 < s.re + a.re) (B : 0 < s.re + b.re) (C : 0 < s.re + d.re) :
    HasMellin (ç κ a₀ α β γ a b d) s (κ * (-1 / (s + a₀) ^ 2) +
      (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d)))) := by
  have e : ç κ a₀ α β γ a b d = λ t ↦ κ • ((Real.log t : ℂ) * P a₀ t) +
      indicator (Ioc 0 1) (λ t : ℝ ↦ α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) t := by
    funext t
    by_cases G : t ∈ Ioc (0:ℝ) 1 <;> simp [ç, P, G]
  rw [e]
  have D := å a₀ j z
  have E := hasMellin_const_smul D.1 κ
  have F := ã α β γ a b d A B C
  have k := hasMellin_add E.1 F.1
  refine ⟨k.1, ?_⟩
  rw [k.2, E.2, D.2, F.2, smul_eq_mul]
lemma é (κ a₀ α β γ a b d : ℂ) {t : ℝ} (j : 0 < t)
    (k : t = 1 → α + β + γ = 0) : ContinuousAt (ç κ a₀ α β γ a b d) t := by
  refine á j ?_ (λ h ↦ by simp [k h])
  have q : ∀ e : ℂ, ContinuousAt (λ u : ℝ ↦ (u : ℂ) ^ e) t :=
    λ e ↦ continuousAt_ofReal_cpow_const t e (Or.inr j.ne')
  have z :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log j.ne')
  exact (continuousAt_const.mul (z.mul (q a₀))).add
    (((continuousAt_const.mul (q a)).add (continuousAt_const.mul (q b))).add
      (continuousAt_const.mul (q d)))
lemma ê {y c : ℝ} (j : 0 < y) (κ a₀ α β γ a b d : ℂ)
    (k : -1 < a₀.re) (q : 0 < c + a₀.re) (z : 0 < c + a.re) (A : 0 < c + b.re)
    (B : 0 < c + d.re) (C : y⁻¹ = 1 → α + β + γ = 0) {F : ℂ → ℂ}
    (D : ∀ t : ℝ, κ * (-1 / (ς c t + a₀) ^ 2) +
      (α * (1 / (ς c t + a)) + β * (1 / (ς c t + b)) +
        γ * (1 / (ς c t + d))) = F (c + t * I))
    (E : Integrable λ t : ℝ ↦ F (c + t * I)) :
    (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ (ς c t) * F (c + t * I)
      = ç κ a₀ α β γ a b d y⁻¹ := by
  have G : ∀ t : ℝ, (ς c t).re = c := by intro t; simp
  refine à j ?_ ?_ E (é _ _ _ _ _ _ _ _ (inv_pos.2 j) C)
  · exact (è κ a₀ α β γ a b d (s := (c : ℂ)) k (by simpa using q)
      (by simpa using z) (by simpa using A) (by simpa using B)).1
  · intro t
    rw [(è κ a₀ α β γ a b d (s := ς c t) k (by rw [G]; exact q)
      (by rw [G]; exact z) (by rw [G]; exact A) (by rw [G]; exact B)).2, D]
lemma ë (c t : ℝ) : ‖ς c t‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [ς, Complex.sq_norm, normSq_add_mul_I]
lemma ì (c t : ℝ) : ς c t + 1 = ς (c + 1 : ℝ) t := by
  push_cast; ring
lemma í (c t : ℝ) : |t| ≤ ‖ς c t‖ := by
  simpa using abs_im_le_norm (ς c t)
lemma î (c t : ℝ) (w : ℂ) : c - w.re ≤ ‖ς c t - w‖ := by
  have := re_le_norm (ς c t - w)
  simpa using this
lemma ï (c t : ℝ) (w : ℂ) : |t - w.im| ≤ ‖ς c t - w‖ := by
  have := abs_im_le_norm (ς c t - w)
  simpa using this
lemma ñ {c : ℝ} (_hc : 0 ≤ c) (t : ℝ) : c ≤ ‖ς c t‖ := by
  have := re_le_norm (ς c t)
  simpa using this
lemma ò {c : ℝ} (d : 0 ≤ c) (t : ℝ) :
    ‖ς c t‖ ≤ ‖ς c t + 1‖ := by
  rw [ì]
  have f := ë c t
  have g := ë (c + 1) t
  have := Α (ς c t)
  have := Α (ς (c + 1 : ℝ) t)
  nlinarith
lemma ó {c : ℝ} (d : 0 ≤ c) (t : ℝ) : 1 ≤ ‖ς c t + 1‖ := by
  rw [ì]; have := ñ (c := c + 1) (by linarith) t; linarith
lemma ô (c t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖ς c t‖ ^ 2 := by
  rw [ë]
  have d : min (c ^ 2) 1 ≤ c ^ 2 := min_le_left _ _
  have j : min (c ^ 2) 1 ≤ 1 := min_le_right _ _
  nlinarith [sq_nonneg t]
lemma õ {c : ℝ} (d : 0 < c) (t : ℝ) : ς c t ≠ 0 := Í (by simp; linarith)
lemma ö {c : ℝ} (d : 0 < c) (t : ℝ) : ς c t + 1 ≠ 0 := Í (by simp; linarith)
lemma ù {c : ℝ} (t : ℝ) {w : ℂ} (d : w.re < c) : ς c t - w ≠ 0 := Í (by simp; linarith)
lemma ú {c : ℝ} (j : 0 < c) {G : ℝ → ℂ} (A : Continuous G) {B : ℝ}
    (D : ∀ t, ‖G t‖ ≤ B) :
    Integrable λ t ↦ G t / ((ς c t) * (ς c t + 1)) := by
  have E : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  have F : 0 ≤ B := (Α _).trans (D 0)
  refine (integrable_inv_one_add_sq.const_mul (B / min (c ^ 2) 1)).mono' ?_ (ae_of_all _ ?_)
  · refine (A.div (by fun_prop) λ t ↦ ?_).aestronglyMeasurable
    exact mul_ne_zero (õ j t) (ö j t)
  · intro t
    rw [Γ, Β]
    have H := ô c t
    have J := ò j.le t
    have L := Η.2 (õ j t)
    have N := Η.2 (ö j t)
    have Q : min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖ς c t‖ * ‖ς c t + 1‖ := by
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc ‖G t‖ ≤ B := D t
      _ = B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ * (min (c ^ 2) 1 * (1 + t ^ 2)) := by
          field_simp
      _ ≤ B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ *
          (‖ς c t‖ * ‖ς c t + 1‖) := by
          gcongr
lemma û {c : ℝ} (j : 0 < c) {G : ℝ → ℂ} (k : Continuous G) {B : ℝ}
    (q : ∀ t, ‖G t‖ ≤ B) {w : ℂ} (z : w.re < c) :
    Integrable λ t ↦
      G t / ((ς c t - w) * (ς c t) * (ς c t + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have A : 0 ≤ B := (Α _).trans (q 0)
  have D : Continuous λ t ↦ G t / (ς c t - w) :=
    k.div (by fun_prop) λ t ↦ ù t z
  have := ú j D (B := B / (c - w.re)) λ t ↦ by
    rw [Γ]
    exact div_le_div₀ A (q t) hδ (î c t w)
  refine this.congr (ae_of_all _ λ t ↦ ?_)
  simp only
  rw [div_div, mul_assoc]
lemma ü {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖(x : ℂ) ^ (ς c t)‖ = x ^ c := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp
lemma ý {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Continuous λ t ↦ (x : ℂ) ^ (ς c t) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))
lemma ÿ {x c : ℝ} (hx : 0 < x) (d : 0 < c) {w : ℂ} (f : w.re < c) :
    Integrable λ t ↦ (x : ℂ) ^ (ς c t) /
        ((ς c t - w) * (ς c t) * (ς c t + 1)) :=
  û d (ý hx c) (B := x ^ c)
    (λ t ↦ (ü hx c t).le) f
lemma Ā {x c : ℝ} (hx : 0 < x) (d : 0 < c) :
    Integrable λ t ↦ (x : ℂ) ^ (ς c t) /
        ((ς c t) * (ς c t + 1)) :=
  ú d (ý hx c) (B := x ^ c)
    (λ t ↦ (ü hx c t).le)
lemma ā {a b D θ : ℝ} (j : 0 < a) (q : 0 < b) (z : 0 < D)
    (C : D ≤ a + b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / (a * b) ≤ (D / 2) ^ (-θ) * (a ^ (-(2 - θ)) + b ^ (-(2 - θ))) := by
  have E : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → D ≤ a + b →
      1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
    intro a b j q hle C
    have F : D / 2 ≤ b := by linarith
    have G : b ^ (-θ) ≤ (D / 2) ^ (-θ) :=
      ō (by positivity) F (by linarith)
    have H : (0 : ℝ) ≤ 1 - θ := by linarith
    have J : a ^ (1 - θ) ≤ b ^ (1 - θ) := Real.rpow_le_rpow j.le hle H
    have L : a ^ (-(2 - θ)) = (a * a ^ (1 - θ))⁻¹ := by
      rw [Real.rpow_neg j.le, show 2 - θ = 1 + (1 - θ) by ring, Ħ j, Real.rpow_one]
    have M : b ^ (-θ) = b ^ (1 - θ) / b := by
      rw [Real.rpow_neg q.le, show θ = 1 - (1 - θ) by ring, Real.rpow_sub q, Real.rpow_one]
      field_simp
      rw [show 1 - (1 - (1 - θ)) = 1 - θ by ring]
    have N : 0 < a ^ (1 - θ) := Real.rpow_pos_of_pos j _
    have Q : 0 < b ^ (1 - θ) := Real.rpow_pos_of_pos q _
    calc 1 / (a * b) ≤ b ^ (-θ) * a ^ (-(2 - θ)) := by
          rw [L, M, div_le_iff₀ (by positivity)]
          field_simp
          exact J
      _ ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
          gcongr
  have S : 0 ≤ a ^ (-(2 - θ)) := Ĥ j.le _
  have T : 0 ≤ b ^ (-(2 - θ)) := Ĥ q.le _
  have U : 0 ≤ (D / 2) ^ (-θ) := Ĥ (by positivity) _
  rcases le_total a b with h | h
  · calc 1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := E a b j q h C
      _ ≤ _ := by gcongr; linarith
  · calc 1 / (a * b) = 1 / (b * a) := by rw [mul_comm]
      _ ≤ (D / 2) ^ (-θ) * b ^ (-(2 - θ)) := E b a q j h (by linarith)
      _ ≤ _ := by gcongr; linarith
lemma ă {c δ : ℝ} (t : ℝ) {w : ℂ} (d : w.re ≤ c - δ) :
    min δ 1 / 2 * (1 + |t - w.im|) ≤ ‖ς c t - w‖ := by
  have j := î c t w
  have k := ï c t w
  have p : min δ 1 ≤ δ := min_le_left _ _
  have q : min δ 1 ≤ 1 := min_le_right _ _
  have u := abs_nonneg (t - w.im)
  nlinarith
lemma ą {c : ℝ} (d : 0 ≤ c) (t : ℝ) :
    1 / 2 * (1 + |t|) ≤ ‖ς c t + 1‖ := by
  have f := ó d t
  have g : |t| ≤ ‖ς c t + 1‖ := by
    rw [ì]; exact í _ t
  linarith
lemma ć {r : ℝ} (f : 1 < r) (v : ℝ) :
    Integrable λ t ↦ (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using f)
  simpa [ŕ] using h.comp_sub_right v
lemma ĉ (r v : ℝ) :
    ∫ t : ℝ, (1 + |t - v|) ^ (-r) = ∫ t : ℝ, (1 + |t|) ^ (-r) :=
  integral_sub_right_eq_self (λ t ↦ (1 + |t|) ^ (-r)) v
lemma Ċ {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (λ t ↦ (x : ℂ) ^ (ς c t) /
        ((ς c t - w) * (ς c t + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ (ς c t) /
        ((ς c t - w) * (ς c t + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) := by
  set r : ℝ := 2 - θ with ż
  have j : 1 < r := by rw [ż]; linarith
  set m : ℝ := min δ 1 / 2 with Ž
  have k : 0 < m := by rw [Ž]; exact half_pos (lt_min hδ one_pos)
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-r) with ž
  have B : 0 ≤ J := Ρ λ t ↦ Ĥ (by positivity) _
  set A : ℝ := m ^ (-r) + (1 / 2 : ℝ) ^ (-r) with Ε
  have E : 0 ≤ A := by positivity
  refine ⟨(6⁻¹ : ℝ) ^ (-θ) * A * J, by positivity, ?_⟩
  intro x c hx hc w hw
  have F : w.re < c := by linarith
  set D : ℝ := max 1 ‖w + 1‖ with Ζ
  have G : 0 < D := lt_of_lt_of_le one_pos (Ă _ _)
  set C : ℝ := x ^ c * (D / 2) ^ (-θ) with Ι
  have H : 0 ≤ C := by positivity
  set h : ℝ → ℝ := λ t ↦ C * (m ^ (-r) * (1 + |t - w.im|) ^ (-r) +
    (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r)) with Μ
  have L : Integrable h :=
    (((ć j w.im).const_mul _).add
      ((ć j 0).const_mul _)).const_mul _
  have N : ∀ t : ℝ, ‖(x : ℂ) ^ (ς c t) /
      ((ς c t - w) * (ς c t + 1))‖ ≤ h t := by
    intro t
    set a := ‖ς c t - w‖
    set b := ‖ς c t + 1‖
    have Q : 0 < a := Η.2 (ù t F)
    have R : 0 < b := Η.2 (ö hc t)
    have S : D ≤ a + b := by
      refine max_le (by have := ó hc.le t; linarith) ?_
      have : w + 1 = (ς c t + 1) - (ς c t - w) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have T := ā Q R G S hθ0 hθ1.le
    have U : a ^ (-r) ≤ m ^ (-r) * (1 + |t - w.im|) ^ (-r) := by
      rw [← ŏ k.le (by positivity)]
      exact ō (by positivity) (ă t hw) (by linarith)
    have V : b ^ (-r) ≤ (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r) := by
      rw [← ŏ (by norm_num) (by positivity), sub_zero]
      exact ō (by positivity) (ą hc.le t) (by linarith)
    rw [Γ, ü hx, Β, div_eq_mul_one_div]
    simp only [Μ, Ι]
    rw [mul_assoc]
    gcongr
    refine T.trans ?_
    rw [ż] at U V
    gcongr
  refine ⟨?_, ?_⟩
  · refine L.mono' ?_ (ae_of_all _ N)
    exact ((ý hx c).div (by fun_prop) λ t ↦
      mul_ne_zero (ù t F) (ö hc t)).aestronglyMeasurable
  · calc _ ≤ ∫ t, h t := integral_mono_of_nonneg (ae_of_all _ λ t ↦ Α _) L
          (ae_of_all _ N)
      _ = C * A * J := by
          simp only [Μ]
          rw [ń, integral_add ((ć j w.im).const_mul _)
            ((ć j 0).const_mul _), ń,
            ń, ĉ, ĉ]
          rw [Ε]; ring
      _ ≤ _ := by
          rw [Ι]
          have W : (1 + ‖w‖) / 6 ≤ D / 2 := by
            have : ‖w‖ ≤ ‖w + 1‖ + 1 := by
              have := norm_sub_le (w + 1) 1; simpa using this
            have X : ‖w + 1‖ ≤ D := Ą _ _
            have Y : (1 : ℝ) ≤ D := Ă _ _
            linarith
          have hθ' : (D / 2) ^ (-θ) ≤ (6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ) := by
            rw [← ŏ (by norm_num) (by positivity)]
            exact ō (by positivity) (by linarith) (by linarith)
          calc x ^ c * (D / 2) ^ (-θ) * A * J
              ≤ x ^ c * ((6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ)) * A * J := by gcongr
            _ = _ := by ring
lemma ċ (y c : ℝ) (j : 0 < y) (A : 0 < c) :
    (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ (ς c t) / ((ς c t) * (ς c t + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have C := ê (c := c) j 0 0 1 (-1) 0 0 1 0
    (by simp) (by simpa using A) (by simpa using A)
    (by simp; linarith) (by simpa using A)
    (λ _ ↦ by ring) (F := λ s ↦ 1 / (s * (s + 1)))
    (λ t ↦ by have D := õ A t; have E := ö A t; simp only [add_zero]; field_simp; ring)
    (ú A (G := λ _ ↦ (1 : ℂ)) Κ (B := 1) (λ _ ↦ by simp))
  simp only [mul_one_div] at C
  rw [C, ç]
  by_cases E : 1 ≤ y
  · rw [indicator_of_mem (show y⁻¹ ∈ Ioc (0 : ℝ) 1 from ⟨inv_pos.2 j, inv_le_one_of_one_le₀ E⟩),
      max_eq_right (by rw [sub_nonneg, Υ j]; exact E)]
    simp [one_div]; ring
  · rw [indicator_of_notMem (λ H ↦ E ((inv_le_one₀ j).mp H.2)),
      max_eq_left (by rw [sub_nonpos, le_div_iff₀ j]; linarith)]
    simp
lemma Č (x c : ℝ) (hx : 1 ≤ x) (j : 0 < c) (w : ℂ) (A : w.re < c)
    (C : w ≠ 0) (D : w ≠ -1) :
    (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ (ς c t) /
        ((ς c t - w) * (ς c t) * (ς c t + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) := by
  have E : 0 < x := by linarith
  have H : w + 1 ≠ 0 := λ h ↦ D (eq_neg_of_add_eq_zero_left h)
  have J : 1 + w ≠ 0 := by rwa [add_comm]
  have L := ê (c := c) E 0 0 (1 / (w * (w + 1))) (-1 / w) (1 / (1 + w)) (-w) 0 1
    (by simp) (by simpa using j) (by simp; linarith) (by simpa using j) (by simp; linarith)
    (λ _ ↦ by field_simp; ring) (F := λ s ↦ 1 / ((s - w) * s * (s + 1)))
    (λ t ↦ by
      have M := õ j t; have N := ö j t; have Q := ù t A
      have S : ς c t + -w ≠ 0 := by rwa [← sub_eq_add_neg]
      simp only [add_zero, ← sub_eq_add_neg]; field_simp; ring)
    (û j (G := λ _ ↦ (1 : ℂ)) Κ (B := 1) (λ _ ↦ by simp) A)
  simp only [mul_one_div] at L
  rw [L, ç, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from ⟨inv_pos.2 E, inv_le_one_of_one_le₀ hx⟩)]
  simp only [zero_mul, zero_add, cpow_zero, cpow_one, ofReal_inv,
    inv_cpow_ofReal_nonneg E.le, cpow_neg, inv_inv]
  ring

lemma č (x c : ℝ) (hx : 1 ≤ x) (j : 0 < c) (w : ℂ) (q : w = 0) :
    (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ (ς c t) /
        ((ς c t - w) * (ς c t) * (ς c t + 1))
      = (Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ) := by
  subst q
  have A : 0 < x := by linarith
  have C := ê (c := c) A (-1) 0 (-1) 0 1 0 0 1
    (by simp) (by simpa using j) (by simpa using j)
    (by simpa using j) (by simpa using (show 0 < c + 1 by linarith))
    (λ _ ↦ by ring) (F := λ s ↦ 1 / ((s - 0) * s * (s + 1)))
    (λ t ↦ by
      have D := õ j t
      have E := ö j t
      simp only [add_zero, sub_zero]
      field_simp
      ring)
    (û j (G := λ _ ↦ (1 : ℂ)) Κ (B := 1)
      (λ _ ↦ by simp) (w := 0) (by simpa using j))
  simp only [mul_one_div] at C
  rw [C, ç, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 A, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, Real.log_inv]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
lemma Ď (y c : ℝ) (j : 0 < y) (k : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ (ς c t) / ((ς c t) * (ς c t + 1))
      = 2 * Ψ * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := ċ y c j k
  have A : (2 * (Ψ : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have B : (∫ t : ℝ, (y : ℂ) ^ (ς c t) / ((ς c t) * (ς c t + 1)))
      = 2 * Ψ * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel A, one_mul]
  rw [B]
  congr 1
  split_ifs with C
  · rw [max_eq_right (by rw [sub_nonneg, Υ j]; exact C)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ j]; linarith)]
def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ (ς c t) / ((ς c t) * (ς c t + 1))
lemma ď (c y t : ℝ) (g : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / ((ς c t) * (ς c t + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, Β, norm_cpow_eq_rpow_re_of_pos g]
  simp
lemma Đ (c y : ℝ) (d : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / ((ς c t) * (ς c t + 1))‖ := by
  simp_rw [ď c y _ d]
  rw [ń]
lemma đ (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (j : 1 ≤ N) :
    LSeries.term a (ς c t) n * ((N : ℂ) ^ (ς c t)
        / ((ς c t) * (ς c t + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with B
  · simp
  · unfold K
    have k : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero B)
    have A : (n : ℂ) ^ (ς c t) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast B
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg k.le, ş,
      ş]
    field_simp
lemma Ē (a : ℕ → ℂ) (c : ℝ) (j : 0 < c)
    (k : Summable λ n ↦ ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (A : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Ψ)) * ∫ t : ℝ, LSeries a (ς c t) * (N : ℂ) ^ (ς c t)
          / ((ς c t) * (ς c t + 1)) := by
  set C := ∫ t : ℝ, ‖1 / ((ς c t) * (ς c t + 1))‖ with ž
  have B : 0 ≤ C := Ρ λ _ ↦ Α _
  have D : (0 : ℝ) < N := by exact_mod_cast A
  have E : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := λ n Ε ↦
    div_pos D (Nat.cast_pos.2 (Nat.pos_of_ne_zero Ε))
  let G : ℕ → ℝ → ℂ := λ n t ↦ if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have H : ∀ n, Integrable (G n) := by
    intro n
    by_cases Ε : n = 0
    · simp only [G, Ε, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, Ε, ↓reduceIte]; exact (Ā (E n Ε) j).const_mul _
  have J : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases Ε : n = 0
    · simp [G, Ε]
    · simp only [G, Ε, ↓reduceIte, Β]
      rw [ń, Đ c _ (E n Ε)]
  have M : Summable λ n ↦ ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (λ n ↦ Ρ λ _ ↦ Α _)
      (λ n ↦ ?_) (k.mul_left ((N : ℝ) ^ c * C))
    rw [J]
    split_ifs with Ε
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (Α _) (by positivity)
      positivity
    · rw [Real.div_rpow D.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have Q : (λ t ↦ LSeries a (ς c t) * (N : ℂ) ^ (ς c t)
        / ((ς c t) * (ς c t + 1))) = λ t ↦ ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact đ a c t N n A
  have T : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Ψ * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases Ε : n = 0
    · simp [G, Ε]
    · simp only [G, Ε, ↓reduceIte]
      rw [ń]
      unfold K
      rw [Ď _ c (E n Ε) j]
  rw [Q, ← integral_tsum_of_summable_integral_norm H M]
  simp_rw [T]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), Finset.mul_sum]
  · refine Finset.sum_congr rfl λ n Ε ↦ ?_
    rw [Finset.mem_Ioo] at Ε
    have U : n ≠ 0 := by omega
    have V : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast Ε.2.le
    simp only [U, V, ↓reduceIte]
    have W := ofReal_ne_zero.2 Real.pi_pos.ne'
    have X : (n : ℂ) ≠ 0 := by exact_mod_cast U
    have Y : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n Ε
    rw [Finset.mem_Ioo] at Ε
    by_cases U : n = 0
    · simp [U]
    · simp [U, ↓reduceIte]
      have ż : N ≤ n := by omega
      rcases eq_or_lt_of_le ż with h | h
      · subst h
        have Y : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast U
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast U)]
      · have Ž : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast h
        simp [Ž]
def ē (s : ℂ) : ℂ :=
  -(1 / 2) * (Real.log Ψ : ℂ) + (1 / 2) * digamma (s / 2)
def Ĕ (x : ℕ) : ℂ :=
  (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ,
    (ē (ς 2 t) - ē 2) * (x : ℂ) ^ (ς 2 t)
      / ((ς 2 t) * (ς 2 t + 1))
def ĕ (x : ℕ) (ρ : ℂ) : ℂ :=
  (1 - 1 / (x : ℂ)) / (2 - ρ)
    - ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ))
lemma Ė {w : ℂ} (j : 0 < w.re) :
    HasDerivAt Gamma (Gamma w * digamma w) w := by
  have k := differentiableAt_Gamma w λ m h ↦ by
    rw [h] at j; simp at j; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  convert k.hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  rw [digamma_def, Ĉ, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos j)]
lemma ė {w : ℂ} (j : 0 < w.re) :
    HasDerivAt Gammaℝ (Gammaℝ w * (-(1 / 2) * (Real.log Ψ : ℂ)
      + (1 / 2) * digamma (w / 2))) w := by
  have k : HasDerivAt (λ z ↦ -z / 2) (-1 / 2) w := by
    simpa using ((Χ w).neg.div_const 2)
  have q := k.const_cpow (c := (Ψ : ℂ)) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have B : HasDerivAt (λ z ↦ z / 2) (1 / 2) w := by
    simpa using (Χ w).div_const 2
  have E : 0 < (w / 2).re := by simp; linarith
  have J := (Ė E).comp w B
  have L := q.mul J
  have M :=
    (ofReal_log Real.pi_pos.le).symm
  convert L using 1
  all_goals try with_reducible_and_instances rfl
  · rfl
  · rw [M, Gammaℝ_def]; simp [Function.comp_apply]; ring
def Ę (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1
lemma ę : Differentiable ℂ Ę := by
  unfold Ę
  have := differentiable_completedZeta₀
  fun_prop
lemma Ě {s : ℂ} (j : s ≠ 0) (k : s ≠ 1) :
    Ę s = s * (s - 1) * completedRiemannZeta s := by
  have x := sub_ne_zero.mpr (Ne.symm k)
  have A := sub_ne_zero.mpr k
  rw [Ę, completedRiemannZeta_eq]
  field_simp
  ring
lemma ě : Ę 0 = 1 := by simp [Ę]
lemma Ĝ : ∃ K ≥ (1 : ℝ), ∀ s : ℂ, ‖Ę s‖ ≤ Real.exp (K * (1 + ‖s‖) ^ (5 / 4 : ℝ)) := by
  obtain ⟨C, a, b, X, Y, ż⟩ := Ì 0
  have j : 0 ≤ C := nonneg_of_mul_nonneg_left ((Α _).trans (ż 0)) (Ĵ _)
  let A := max (C + 2) (a + 1)
  have k : 1 ≤ A := (by linarith : 1 ≤ a + 1).trans (Ą _ _)
  refine ⟨10 * A * b ^ (5 / 4 : ℝ) + 10, by linarith [show 0 ≤ 10 * A * b ^ (5 / 4 : ℝ) by positivity], λ s ↦ ?_⟩
  have B := Α s
  have hζ0 : ‖completedRiemannZeta₀ s‖ ≤ C * Real.exp (a * ((‖s‖ + b) * Real.log (‖s‖ + b))) := by
    rw [show completedRiemannZeta₀ s = 1 / 2 * (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2) by
      simp [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀]; ring, Β, Γ, norm_one, Complex.norm_two]
    have D : ‖s / 2‖ ≤ ‖s‖ := by rw [Γ, Complex.norm_two]; linarith
    refine (by linarith [Α ((HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2))] : _ ≤ ‖(HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2)‖).trans
      ((ż (s / 2)).trans (ņ (Real.exp_le_exp.2 (ņ
        (Â (by linarith [Α (s / 2)]) (by linarith)) X)) j))
  have G : Real.log (‖s‖ + b) ≤ 4 * (‖s‖ + b) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < ‖s‖ + b) (1 / 4 : ℝ))
    rw [Real.log_rpow (by linarith)] at h; linarith
  have J : (‖s‖ + b) ^ (5 / 4 : ℝ) ≤ b ^ (5 / 4 : ℝ) * (1 + ‖s‖) ^ (5 / 4 : ℝ) := by
    rw [← ŏ (by linarith) (by linarith)]; gcongr; nlinarith
  have L : (‖s‖ + b) * Real.log (‖s‖ + b) ≤ 4 * b ^ (5 / 4 : ℝ) * (1 + ‖s‖) ^ (5 / 4 : ℝ) := by
    have M : (‖s‖ + b) * (‖s‖ + b) ^ (1 / 4 : ℝ) = (‖s‖ + b) ^ (5 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Ħ (by linarith), Real.rpow_one]
    calc _ ≤ (‖s‖ + b) * (4 * (‖s‖ + b) ^ (1 / 4 : ℝ)) := by gcongr
      _ = 4 * (‖s‖ + b) ^ (5 / 4 : ℝ) := by linarith
      _ ≤ 4 * (b ^ (5 / 4 : ℝ) * (1 + ‖s‖) ^ (5 / 4 : ℝ)) := by gcongr
      _ = _ := by ring
  have N : ‖s * (s - 1)‖ ≤ Real.exp (2 * (1 + ‖s‖)) := by
    have M : ‖s - 1‖ ≤ 1 + ‖s‖ := (norm_sub_le s 1).trans (by simp; linarith)
    calc ‖s * (s - 1)‖ ≤ (1 + ‖s‖) ^ 2 := by rw [Β, sq]; nlinarith [Α (s - 1)]
      _ ≤ (Real.exp (1 + ‖s‖)) ^ 2 := by gcongr; linarith [Real.add_one_le_exp (1 + ‖s‖)]
      _ = Real.exp (2 * (1 + ‖s‖)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have Q : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ (5 / 4 : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ‖s‖) (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have S : (1 : ℝ) ≤ (1 + ‖s‖) ^ (5 / 4 : ℝ) := ő (by linarith) (by norm_num)
  have T : (1 : ℝ) ≤ b ^ (5 / 4 : ℝ) := ő (by linarith) (by norm_num)
  have U : (1 : ℝ) ≤ Real.exp (2 * (1 + ‖s‖) + a * ((‖s‖ + b) * Real.log (‖s‖ + b))) :=
    Real.one_le_exp (by have : 0 ≤ (‖s‖ + b) * Real.log (‖s‖ + b) := mul_nonneg (by linarith) (Ī (by linarith)); positivity)
  calc ‖Ę s‖ ≤ ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖ + 1 := (norm_add_le _ _).trans (by rw [Β, norm_one])
    _ ≤ Real.exp (2 * (1 + ‖s‖)) * (C * Real.exp (a * ((‖s‖ + b) * Real.log (‖s‖ + b)))) + 1 := by gcongr
    _ = C * Real.exp (2 * (1 + ‖s‖) + a * ((‖s‖ + b) * Real.log (‖s‖ + b))) + 1 := by rw [Real.exp_add]; ring
    _ ≤ (C + 1) * Real.exp (2 * (1 + ‖s‖) + a * ((‖s‖ + b) * Real.log (‖s‖ + b))) := by nlinarith
    _ ≤ Real.exp A * Real.exp (2 * (1 + ‖s‖) + a * ((‖s‖ + b) * Real.log (‖s‖ + b))) := by
        gcongr; linarith [Ă (C + 2) (a + 1), Real.add_one_le_exp A]
    _ = Real.exp (A + 2 * (1 + ‖s‖) + a * ((‖s‖ + b) * Real.log (‖s‖ + b))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
        gcongr
        have V : a ≤ A := by linarith [Ą (C + 2) (a + 1)]
        have W : a * ((‖s‖ + b) * Real.log (‖s‖ + b)) ≤ 4 * A * b ^ (5 / 4 : ℝ) * (1 + ‖s‖) ^ (5 / 4 : ℝ) :=
          (mul_le_mul V L (mul_nonneg (by linarith) (Ī (by linarith))) (by linarith)).trans_eq (by ring)
        nlinarith [ņ T (by linarith : 0 ≤ A)]
lemma ĝ {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (j : AEStronglyMeasurable f) (k : ∀ i, Integrable (F i))
    (z : Summable λ i ↦ ∫ t, ‖F i t‖) (B : ∀ t, HasSum (λ i ↦ F i t) (f t)) :
    Integrable f := by
  refine ⟨j, ?_⟩
  have D : ∀ t, ‖f t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := λ t ↦ by
    rw [← (B t).tsum_eq]; exact enorm_tsum_le_tsum_enorm
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖f t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono D
    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum λ i ↦ (k i).1.enorm
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_enorm (k i)]
    _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (λ i ↦ Ρ λ _ ↦ Α _)
          z).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
def Ğ (x t : ℝ) : ℂ :=
  (x : ℂ) ^ (ς 2 t) / ((ς 2 t) * (ς 2 t + 1))
def ğ (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ (ς 2 t) / ((ς 2 t - ρ) * (ς 2 t) * (ς 2 t + 1))
def Ġ (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (1 / (ς 2 t - ρ) - 1 / (2 - ρ)) * Ğ x t
lemma ġ (t : ℝ) : ς 2 t ≠ 0 := λ h ↦ by
  have := Θ re h; simp at this
lemma Ģ (t : ℝ) : ς 2 t + 1 ≠ 0 := λ h ↦ by
  have := Θ re h; simp at this; norm_num at this
lemma ģ {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) : ς 2 t - ρ ≠ 0 := λ h ↦ by
  have := Θ re h; simp at this; linarith
lemma ĥ {ρ : ℂ} (hρ : ρ.re < 2) : (2 : ℂ) - ρ ≠ 0 := λ h ↦ by
  have := Θ re h; simp at this; linarith
lemma ħ (x : ℝ) (ρ : ℂ) (t : ℝ) :
    Ġ x ρ t = ğ x ρ t - (1 / (2 - ρ)) * Ğ x t := by
  unfold Ġ ğ Ğ
  simp only [div_eq_mul_inv, mul_inv]
  ring
lemma Ĩ {x : ℝ} (hx : 0 < x) : Integrable (Ğ x) := by
  have := Ā hx Ć
  simp only [š] at this
  exact this
lemma ĩ {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (ğ x ρ) := by
  have := ÿ hx Ć (by simpa using hρ)
  simp only [š] at this
  exact this
lemma ī {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (Ġ x ρ) := by
  have :=
    funext (ħ x ρ)
  rw [this]
  exact (ĩ hx hρ).sub ((Ĩ hx).const_mul _)
lemma Ĭ {x : ℝ} (hx : 1 ≤ x) :
    ∫ t, Ğ x t = 2 * Ψ * (1 - 1 / (x : ℂ)) := by
  have h := Ď x 2 (by linarith) Ć
  simp only [š] at h
  rw [show (∫ t, Ğ x t) = _ from h, ite_eq_left_iff.2 (λ h ↦ absurd hx h)]
  push_cast
  ring
lemma ĭ (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re < 2) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ -1) :
    ∫ t, Ġ (x : ℝ) ρ t = -(2 * Ψ) * ĕ x ρ := by
  have j : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have k : (0 : ℝ) < x := by linarith
  have h := Č (x : ℝ) 2 j Ć ρ (by simpa using hρ) hρ0 hρ1
  simp only [š, ş] at h
  have q : (2 * (Ψ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have A : ∫ t, ğ (x : ℝ) ρ t = 2 * Ψ * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ
      + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ)) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel q, one_mul]
    simp [ğ]
  have B := Ĭ j
  simp_rw [ħ]
  rw [integral_sub (ĩ k hρ) ((Ĩ k).const_mul _),
    ń, A, B]
  simp only [ş]
  unfold ĕ
  ring
lemma į {x : ℝ} {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) :
    ‖Ġ x ρ t‖ ≤
      ‖(x : ℂ) ^ (ς 2 t) / ((ς 2 t - ρ) * (ς 2 t + 1))‖
        / ‖(2 : ℂ) - ρ‖ := by
  have j := ġ t
  have k := Ģ t
  have z := ģ hρ t
  have A := ĥ hρ
  have B : Ġ x ρ t = ((2 - (ς 2 t)) / (ς 2 t)) *
      ((x : ℂ) ^ (ς 2 t) / ((ς 2 t - ρ) * (ς 2 t + 1)))
        / (2 - ρ) := by
    unfold Ġ Ğ
    field_simp
    ring
  rw [B, Γ, Β]
  gcongr
  calc ‖(2 - (ς 2 t)) / (ς 2 t)‖ * _ ≤ 1 * _ := by
        gcongr
        rw [Γ, Υ (Η.2 j)]
        have e : (2 : ℂ) - (ς 2 t) = -(t * I) := by ring
        rw [e, norm_neg, Β, norm_I, mul_one, norm_real, ŕ]
        have := abs_im_le_norm (ς 2 t)
        simpa using this
    _ = _ := one_mul _
lemma İ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 0 →
      ∫ t, ‖Ġ x ρ t‖ ≤ C * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
  obtain ⟨K, G, H⟩ := Ċ (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨3 * K, by positivity, λ x hx ρ hρ hρ0 ↦ ?_⟩
  obtain ⟨J, L⟩ := H x 2 hx Ć ρ (by norm_num; exact hρ.le)
  simp only [š] at J L
  have hρ2 : ρ.re < 2 := by linarith
  have j : 1 < ‖(2 : ℂ) - ρ‖ := by
    have := re_le_norm ((2 : ℂ) - ρ); simp at this; linarith
  have z : 0 < ‖ρ‖ := Η.2 hρ0
  calc ∫ t, ‖Ġ x ρ t‖
      ≤ ∫ t : ℝ, ‖(x : ℂ) ^ (ς 2 t) / ((ς 2 t - ρ) * (ς 2 t + 1))‖
          / ‖(2 : ℂ) - ρ‖ :=
        integral_mono (ī hx hρ2).norm (J.norm.div_const _)
          (į hρ2)
    _ = (∫ t : ℝ, ‖(x : ℂ) ^ (ς 2 t) / ((ς 2 t - ρ) * (ς 2 t + 1))‖)
          / ‖(2 : ℂ) - ρ‖ := integral_div _ _
    _ ≤ K * x ^ (2 : ℝ) * (1 + ‖ρ‖) ^ (-(1 / 2 : ℝ)) / ‖(2 : ℂ) - ρ‖ := by gcongr
    _ ≤ 3 * K * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
        have A : ‖ρ‖ ≤ 3 * ‖(2 : ℂ) - ρ‖ := by
          have := norm_sub_le (2 : ℂ) ((2 : ℂ) - ρ)
          simp at this
          linarith
        have B : ‖ρ‖ ^ (1 / 2 : ℝ) ≤ (1 + ‖ρ‖) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow z.le (by linarith) (by norm_num)
        rw [Real.rpow_neg (by positivity), Ħ z, Real.rpow_one]
        have D : 0 < (1 + ‖ρ‖) ^ (1 / 2 : ℝ) := by positivity
        have E : 0 < ‖ρ‖ ^ (1 / 2 : ℝ) := by positivity
        have F : 0 ≤ K * x ^ (2 : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹ * (‖ρ‖ * ‖ρ‖ ^ (1 / 2 : ℝ))
            ≤ K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹
                * (3 * ‖(2 : ℂ) - ρ‖ * (1 + ‖ρ‖) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = 3 * K * x ^ (2 : ℝ) * ‖(2 : ℂ) - ρ‖ := by
              field_simp
def ı (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x
lemma ĵ {x : ℝ} (hx : 0 < x) : digamma (x : ℂ) = (ı x : ℂ) := by
  have j : ∀ m : ℕ, (x : ℂ) ≠ -m := λ m h ↦ by
    have := Θ Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have k : ∀ m : ℕ, x ≠ -m := λ m h ↦ by linarith [m.cast_nonneg (α := ℝ)]
  have z := ((Complex.differentiableAt_Gamma _ j).hasDerivAt).comp_ofReal
  have B := ((Real.differentiableAt_Gamma k).hasDerivAt).ofReal_comp
  have E :=
    funext Complex.Gamma_ofReal
  rw [E] at z
  have H := z.unique B
  rw [digamma_def, Ĉ, H, Complex.Gamma_ofReal, ı, Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma k) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl
lemma Ķ {x : ℝ} (hx : 1 < x) : Real.log (x - 1) ≤ ı x ∧ ı x ≤ Real.log x := by
  let f := Real.log ∘ Real.Gamma
  have j : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have k (y : ℝ) (hy : 0 < y) : f (y + 1) = f y + Real.log y := by
    simp [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have hder {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y := by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact λ m ↦ ne_of_gt (by linarith [m.cast_nonneg (α := ℝ)])
  constructor
  · refine (le_of_eq ?_).trans (j.slope_le_deriv (mem_Ioi.mpr (by linarith : (0:ℝ) < x - 1))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x)) (by linarith) (hder (by linarith)))
    rw [slope_def_field, show x - (x - 1) = (1:ℝ) by ring, div_one]
    have := k (x - 1) (by linarith)
    rw [show x - 1 + 1 = x by ring] at this
    linarith
  · refine (j.deriv_le_slope (mem_Ioi.mpr (by linarith : (0:ℝ) < x))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x + 1)) (by linarith) (hder (by linarith))).trans
      (le_of_eq ?_)
    rw [slope_def_field, show x + 1 - x = (1:ℝ) by ring, div_one, k x (by linarith)]
    ring
lemma ķ {a b : ℝ} (j : 0 < a) (k : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Real.log_div j.ne' k.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)
lemma ĸ {x : ℝ} (hx : 0 < x) :
    Tendsto (λ n : ℕ ↦ ı (x + n) - ı (1 + n)) atTop (𝓝 0) := by
  have j := tendsto_const_div_atTop_nhds_zero_nat (x + 4)
  have k := j.neg
  rw [neg_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' k j ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have A : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨D, -⟩ := Ķ (x := x + n) (by linarith)
    obtain ⟨-, E⟩ := Ķ (x := 1 + n) (by linarith)
    have := ķ (a := 1 + n) (b := x + n - 1) (by linarith) (by linarith)
    have B : (1 + n) / (x + n - 1) - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have A : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨-, F⟩ := Ķ (x := x + n) (by linarith)
    obtain ⟨G, -⟩ := Ķ (x := 1 + n) (by linarith)
    rw [show 1 + (n : ℝ) - 1 = n by ring] at G
    have := ķ (a := x + n) (b := n) (by linarith) (by linarith)
    have B : (x + n) / n - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
lemma Ĺ {w : ℂ} (j : 1 / 2 < w.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ ≤ 2 * (‖w‖ + 1) / ((k : ℝ) + 1) ^ 2 := by
  have q : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have A : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp
    linarith [k.cast_nonneg (α := ℝ)]
  have B : ((k : ℂ) + w) ≠ 0 := by
    intro h; rw [h, norm_zero] at A; linarith [k.cast_nonneg (α := ℝ)]
  rw [div_sub_div _ _ q B, Γ, Β]
  have D : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast ś (k + 1)
  rw [D]
  have E : ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ ≤ ‖w‖ + 1 := by
    rw [show 1 * ((k : ℂ) + w) - (k + 1) * 1 = w - 1 by ring]
    exact (norm_sub_le _ _).trans (by simp)
  have F : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ‖w‖ + 1 := by positivity
  calc ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ * ((k : ℝ) + 1) ^ 2
      ≤ (‖w‖ + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr
    _ ≤ 2 * (‖w‖ + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + w‖) := by
      nlinarith [ņ A (by positivity : 0 ≤ 2 * (‖w‖ + 1) * ((k : ℝ) + 1))]
lemma ĺ : Summable λ k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this
lemma Ļ {w : ℂ} (j : 1 / 2 < w.re) :
    Summable λ k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w) := by
  refine Summable.of_norm_bounded ?_ (Ĺ j)
  exact (ĺ.mul_left (2 * (‖w‖ + 1))).congr (λ k ↦ by ring)
lemma ļ {x : ℝ} (hx : 1 / 2 < x) :
    HasSum (λ k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) (digamma x - digamma 1) := by
  have j : 0 < x := by linarith
  have q : ∀ m : ℕ, (x : ℂ) ≠ -m := λ m h ↦ by
    have := Θ Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have z : ∀ m : ℕ, (1 : ℂ) ≠ -m := λ m h ↦ by
    have := Θ Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have A : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) =
      (digamma x - digamma 1) - (digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) := by
    intro n
    push_cast
    rw [Î q n, Î z n, Finset.sum_sub_distrib]
    simp only [one_div, add_comm (1 : ℂ), add_comm (x : ℂ)]
    ring
  have B := Ļ (w := (x : ℂ)) (by simpa using hx)
  rw [B.hasSum_iff_tendsto_nat]
  simp_rw [A]
  rw [show nhds (digamma (x : ℂ) - digamma 1) = nhds (digamma (x : ℂ) - digamma 1 - 0) by simp]
  refine tendsto_const_nhds.sub ?_
  have : (λ n : ℕ ↦ digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) =
      λ n : ℕ ↦ ((ı (x + n) - ı (1 + n) : ℝ) : ℂ) := by
    funext n
    rw [ĵ (by positivity), ĵ (by positivity)]
    push_cast; ring
  rw [this, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (ĸ j)
lemma Ľ :
    DifferentiableOn ℂ digamma {z : ℂ | 0 < z.re} := by
  have j : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt Κ continuous_re
  have k : ∀ z ∈ {z : ℂ | 0 < z.re}, ∀ m : ℕ, z ≠ -m := λ z hz m h ↦ by
    rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]
  have q : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := λ z hz ↦
    (Complex.differentiableAt_Gamma z (k z hz)).differentiableWithinAt
  have : digamma = λ z ↦ deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, Ĉ]
  rw [this]
  exact (q.deriv j).div q (λ z hz ↦ Complex.Gamma_ne_zero_of_re_pos hz)
lemma Ŀ (R : ℝ) :
    DifferentiableOn ℂ (λ z ↦ ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)))
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R) := by
  refine differentiableOn_tsum_of_summable_norm (u := λ k : ℕ ↦ 2 * (R + 1) / ((k : ℝ) + 1) ^ 2)
    (F := λ (k : ℕ) (z : ℂ) ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
    ?_ (λ k ↦ ?_) ((isOpen_lt Κ continuous_re).inter Metric.isOpen_ball)
    (λ k z hz ↦ ?_)
  · exact (ĺ.mul_left (2 * (R + 1))).congr (λ k ↦ by ring)
  · intro z hz
    have j : (k : ℂ) + z ≠ 0 := by
      intro h
      have q := Θ Complex.re h
      have w : 1 / 2 < z.re := hz.1
      simp [add_re, natCast_re, zero_re] at q
      linarith [k.cast_nonneg (α := ℝ)]
    have : DifferentiableAt ℂ (λ z ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) z := by
      fun_prop (disch := exact j)
    exact this.differentiableWithinAt
  · refine (Ĺ hz.1 k).trans ?_
    have B : ‖z‖ < R := by simpa using hz.2
    gcongr
lemma ŀ :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), (digamma z - digamma 1) =
      ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
  let u : ℕ → ℂ := λ n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have j : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (λ n ↦ ?_)⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
      rw [add_zero] at this
      have := (Complex.continuous_ofReal.tendsto _).comp this
      simpa [u, Function.comp_def] using this
    · simp only [mem_compl_iff, mem_singleton_iff, u]
      intro h
      have A := Θ Complex.re h
      simp only [ofReal_re, one_re] at A
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine j.frequently (Frequently.of_forall (λ n ↦ ?_))
  have B : 1 / 2 < (1 + 1 / ((n : ℝ) + 1)) := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact (ļ B).tsum_eq.symm
lemma Ł {w : ℂ} (j : 1 / 2 < w.re) :
    HasSum (λ k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) (digamma w - digamma 1) := by
  have A : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    (isOpen_lt Κ continuous_re).inter Metric.isOpen_ball
  have B : IsPreconnected ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have C : DifferentiableOn ℂ (λ z ↦ digamma z - digamma 1)
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := by
    refine (Ľ.mono (λ z hz ↦ ?_)).sub_const _
    have h : 1 / 2 < z.re := hz.1
    show 0 < z.re
    linarith
  have E : (1 : ℂ) ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ⟨by norm_num, by rw [Metric.mem_ball, ũ, norm_one]; linarith [Α w]⟩
  have G := (C.analyticOnNhd A).eqOn_of_preconnected_of_frequently_eq
    ((Ŀ _).analyticOnNhd A) B E ŀ
  have J : w ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := ⟨j, by simp⟩
  have := G J
  simp only at this
  rw [this]
  exact (Ļ j).hasSum
def Ń (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x)
  else (1 - 1 / x) / (2 + m) - ((1 / x) ^ m / (m * (m - 1)) + 1 / m - (1 / x) / (m - 1))
lemma Ņ (y p M K : ℝ) (c : 0 ≤ p) (j : p ≤ y) (k : 0 ≤ K) (q : 2 * (K + 1) ≤ M) :
    -(1 / 2) * (1 / ((K + 1) * (K + 2))) ≤
      (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1)) := by
  have x : M - 1 ≠ 0 := by intro h; linarith
  have z : M ≠ 0 := by intro h; linarith
  have A : 2 + M ≠ 0 := by intro h; linarith
  have B : K + 1 ≠ 0 := by intro h; linarith
  have C : K + 2 ≠ 0 := by intro h; linarith
  have e : (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1))
      - -(1 / 2) * (1 / ((K + 1) * (K + 2))) =
      ((M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) + (K + 1) * (K + 2) * (4 * M - 4) * y
        + 2 * (K + 1) * (K + 2) * (M + 2) * (y - p)) / (2 * M * (K + 1) * (K + 2) * (M - 1) * (2 + M)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  have D : 0 ≤ y := c.trans j
  apply div_nonneg
  · have : 0 ≤ M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K := by nlinarith
    have : 0 ≤ (M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) := mul_nonneg (by linarith) this
    have : 0 ≤ (K + 1) * (K + 2) * (4 * M - 4) * y :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) D
    have : 0 ≤ 2 * (K + 1) * (K + 2) * (M + 2) * (y - p) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  · have : 0 ≤ M - 1 := by linarith
    have : 0 ≤ M := by linarith
    positivity
lemma Ň (y p K : ℝ) (c : 0 ≤ p) (j : 0 ≤ y) (k : 0 ≤ K) :
    (1 - y) / (2 + 2 * (K + 1)) - (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1))
      - y / (2 * (K + 1) - 1)) ≤ (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) := by
  have q : 2 * K + 1 ≠ 0 := by intro h; linarith
  have x : 2 * (K + 1) - 1 ≠ 0 := by intro h; linarith
  have z : K + 1 ≠ 0 := by intro h; linarith
  have A : K + 2 ≠ 0 := by intro h; linarith
  have e : (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + 2 * (K + 1)) -
      (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1)) - y / (2 * (K + 1) - 1))) =
      (K * p + 3 * K * y + 2 * p) / (2 * (K + 1) * (K + 2) * (2 * K + 1)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity
lemma ŉ (x : ℝ) (hx : 1 ≤ x) (k : ℕ) (m : ℕ) (j : 2 * (k + 1) ≤ m) :
    -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ Ń x m := by
  have q : m ≠ 0 := by omega
  have u : m ≠ 1 := by omega
  simp only [Ń, q, ite_false]
  have z : 0 < 1 / x := by positivity
  have A : 1 / x ≤ 1 := by rw [Υ (by linarith)]; exact hx
  exact Ņ _ _ _ _ (by positivity) (pow_le_of_le_one z.le A q) (Nat.cast_nonneg k)
    (by exact_mod_cast j)
lemma Ŋ (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    Ń x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have d : 2 * (k + 1) ≠ 0 := by omega
  have j : 2 * (k + 1) ≠ 1 := by omega
  simp only [Ń, d, ite_false]
  have q : 0 < 1 / x := by positivity
  have := Ň (1 / x) ((1 / x) ^ (2 * (k + 1))) k (by positivity) q.le (Nat.cast_nonneg k)
  push_cast
  exact this
lemma ŋ : HasSum (λ k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (λ k ↦ by positivity)]
  have j : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    have := Finset.sum_range_sub' (λ i : ℕ ↦ 1 / ((i : ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine Finset.sum_congr rfl (λ i _ ↦ ?_)
    field_simp
    ring
  simp_rw [j]
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  simpa using this
lemma Ō {s : ℂ} (j : 1 < s.re) :
    HasSum (λ k : ℕ ↦ 1 / (2 + ((2 * k : ℕ) : ℂ)) - 1 / (s + ((2 * k : ℕ) : ℂ)))
      (ē s - ē 2) := by
  have q : 1 / 2 < (s / 2).re := by simp; linarith
  have A : 1 / 2 < ((2 : ℂ) / 2).re := by norm_num
  have h := ((Ł q).sub (Ł A)).mul_left (1 / 2)
  unfold ē
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  · funext k
    have B (u z : ℂ) : 1 / 2 * (1 / (u + z / 2)) = 1 / (2 * u + z) := by
      rw [one_div_mul_one_div]; congr 1; ring
    rw [show (1 / 2 : ℂ) * (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + s / 2)
        - (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (2 : ℂ) / 2)))
        = 1 / 2 * (1 / ((k : ℂ) + (2 : ℂ) / 2))
          - 1 / 2 * (1 / ((k : ℂ) + s / 2)) by ring, B, B]
    push_cast; congr 1 <;> congr 1 <;> ring
  · ring

def Ŏ (x : ℕ) (m : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 + (m : ℂ)) - 1 / ((ς 2 t) + (m : ℂ))) * (x : ℂ) ^ (ς 2 t)
    / ((ς 2 t) * (ς 2 t + 1))
lemma Ő (x m : ℕ) (t : ℝ) : Ŏ x m t =
    1 / (2 + (m : ℂ)) * ((x : ℂ) ^ (ς 2 t) /
      ((ς 2 t) * (ς 2 t + 1)))
    - (x : ℂ) ^ (ς 2 t) /
      ((ς 2 t - -(m : ℂ)) * (ς 2 t) * (ς 2 t + 1)) := by
  have j : (0 : ℝ) ≤ m := m.cast_nonneg
  have k : ς 2 t ≠ 0 := Í (by simp)
  have z : ς 2 t + 1 ≠ 0 := Í (by simp; linarith)
  have A : ς 2 t + m ≠ 0 := Í (by simp; linarith)
  have B : (2 : ℂ) + m ≠ 0 := Í (by simp; linarith)
  unfold Ŏ
  rw [sub_neg_eq_add]
  field_simp
lemma Ŕ (m : ℕ) : (-(m : ℂ)).re < 2 := by
  simp [neg_re, natCast_re]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
lemma Ŗ (x : ℕ) (hx : 1 ≤ x) (m : ℕ) : Integrable (Ŏ x m) := by
  have j : (0 : ℝ) < x := by exact_mod_cast hx
  have k := Ā (x := (x : ℝ)) (c := 2) j Ć
  have q := ÿ (x := (x : ℝ)) (c := 2) j Ć (Ŕ m)
  simp only [ş, š] at k q
  rw [show Ŏ x m = _ from funext (Ő x m)]
  exact (k.const_mul _).sub q
lemma Ř (x : ℕ) (hx : 1 ≤ x) (k : ℕ) :
    (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ, Ŏ x (2 * k) t = (Ń x (2 * k) : ℂ) := by
  have j : (0 : ℝ) < x := by exact_mod_cast hx
  have A : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have B : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have D := Ā (x := (x : ℝ)) (c := 2) j Ć
  have E := ÿ (x := (x : ℝ)) (c := 2) j Ć (Ŕ (2 * k))
  have F := ċ (x : ℝ) 2 j Ć
  simp only [ş, š] at D E F
  rw [show Ŏ x (2 * k) = _ from funext (Ő x (2 * k)), integral_sub (D.const_mul _) E,
    ń, mul_sub, mul_left_comm, F,
    max_eq_right (show (0 : ℝ) ≤ 1 - 1 / (x : ℝ) by rw [sub_nonneg, Υ j]; exact A)]
  rcases k with _ | k
  · have G := č (x : ℝ) 2 A Ć (-((0 : ℕ) : ℂ)) (by simp)
    simp only [ş, š] at G
    simp only [mul_zero, Ń, ↓reduceIte]; rw [G, cpow_neg_one]; push_cast; ring
  · have H : -((2 * (k + 1) : ℕ) : ℂ) ≠ 0 := by
      intro h; have := Θ Complex.re h; simp at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have J : -((2 * (k + 1) : ℕ) : ℂ) ≠ -1 := by
      intro h; have := Θ Complex.re h; simp at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have G := Č (x : ℝ) 2 A Ć _ (Ŕ (2 * (k + 1))) H J
    simp only [ş, š] at G
    rw [G]
    have L : 2 * (k + 1) ≠ 0 := by omega
    simp only [Ń, L, ↓reduceIte]
    rw [cpow_neg, cpow_natCast, cpow_neg_one]
    push_cast
    have M : (0 : ℝ) ≤ k := k.cast_nonneg
    have N : (2 : ℂ) * ((k : ℂ) + 1) ≠ 0 := Í (by simp; linarith)
    have Q : (2 : ℂ) * ((k : ℂ) + 1) - 1 ≠ 0 := Í (by simp; linarith)
    have S : (2 : ℂ) + 2 * ((k : ℂ) + 1) ≠ 0 := Í (by simp; linarith)
    have T : -(2 * ((k : ℂ) + 1)) + 1 ≠ 0 := Í (by simp; linarith)
    have U : (1 : ℂ) + -(2 * ((k : ℂ) + 1)) ≠ 0 := Í (by simp; linarith)
    have V : (x : ℂ) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ B
    simp only [one_div, inv_pow]; field_simp; ring

lemma Ś (x m : ℕ) (t : ℝ) :
    ‖Ŏ x m t‖ ≤ 1 / (2 + m) * ‖(x : ℂ) ^ (ς 2 t) /
      ((ς 2 t - -(m : ℂ)) * (ς 2 t + 1))‖ := by
  have j : (0 : ℝ) ≤ m := m.cast_nonneg
  have k : ς 2 t ≠ 0 := Í (by simp)
  have z : ς 2 t + 1 ≠ 0 := Í (by simp; linarith)
  have A : ς 2 t + m ≠ 0 := Í (by simp; linarith)
  have B : (2 : ℂ) + m ≠ 0 := Í (by simp; linarith)
  have e : Ŏ x m t = ((ς 2 t - 2) / (ς 2 t)) * (1 / (2 + (m : ℂ))) *
      ((x : ℂ) ^ (ς 2 t) / ((ς 2 t - -(m : ℂ)) * (ς 2 t + 1))) := by
    unfold Ŏ
    rw [sub_neg_eq_add]
    field_simp
    ring
  rw [e, Β, Β]
  have D : ‖(ς 2 t - 2) / (ς 2 t)‖ ≤ 1 := by
    rw [Γ, Υ (Η.mpr k)]
    have : ς 2 t - 2 = t * I := by ring
    rw [this, Β, Complex.norm_I, mul_one, ř, ŕ]
    have := Complex.abs_im_le_norm (ς 2 t)
    simpa using this
  have E : ‖1 / (2 + (m : ℂ))‖ = 1 / (2 + m) := by
    rw [Γ, norm_one]
    congr 1
    exact_mod_cast ś (2 + m)
  rw [E]
  have := Α ((x : ℂ) ^ (ς 2 t) /
      ((ς 2 t - -(m : ℂ)) * (ς 2 t + 1)))
  have : 0 ≤ 1 / (2 + (m : ℝ)) := by positivity
  calc _ ≤ 1 * (1 / (2 + (m : ℝ))) * ‖(x : ℂ) ^ (ς 2 t) /
      ((ς 2 t - -(m : ℂ)) * (ς 2 t + 1))‖ := by gcongr
    _ = _ := by ring
lemma Ŝ (k m : ℕ) (f : k ≤ m) :
    (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have j : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have q : (k : ℝ) ≤ m := by exact_mod_cast f
  have e : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) + 1) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Ħ j, Real.rpow_neg_one]
    ring
  rw [e]
  apply div_le_div₀ (by positivity) _ j (by linarith)
  exact ō j (by linarith) (by norm_num)
lemma Ş : Summable λ k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  simpa using this
lemma Š {s : ℂ} (g : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  have j : s ≠ 0 := λ h ↦ by rw [h] at g; simp at g; linarith
  intro h
  apply riemannZeta_ne_zero_of_one_le_re g
  rw [riemannZeta_def_of_ne_zero j, h, zero_div]
lemma Ţ : Ę 1 = 1 := by simp [Ę]
lemma Ť {ρ : ℂ} (hρ : Ę ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hρ0 : ρ ≠ 0 := λ h ↦ by rw [h, ě] at hρ; exact one_ne_zero hρ
  have hρ1 : ρ ≠ 1 := λ h ↦ by rw [h, Ţ] at hρ; exact one_ne_zero hρ
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [Ě hρ0 hρ1] at hρ
    rcases mul_eq_zero.mp hρ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hρ0
      · exact absurd (sub_eq_zero.mp h) hρ1
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply Š (s := 1 - ρ) (by simp; linarith)
    rw [completedRiemannZeta_one_sub, hΛ]
  · by_contra h
    push Not at h
    exact Š h hΛ
lemma Ŧ : Countable (Z Ę) := by
  have d := (Ü ę (by rw [ě]; exact one_ne_zero)
    Ĝ).1
  rw [← Set.countable_univ_iff]
  convert d.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have g : 0 < O Ę ρ := Õ ę (by rw [ě]; exact one_ne_zero) ρ.2
  have hρ0 : (ρ : ℂ) ≠ 0 := λ h ↦ (Ť ρ.2).1.ne' (by simp [h])
  have := Η.2 hρ0
  positivity
lemma Ũ {s : ℂ} (j : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s
      = deriv Ę s / Ę s - 1 / s - 1 / (s - 1)
          - ē s := by
  have k : 0 < s.re := by linarith
  have B : s ≠ 0 := λ h ↦ by rw [h] at j; simp at j; linarith
  have E : s ≠ 1 := λ h ↦ by rw [h] at j; simp at j
  have F := sub_ne_zero.mpr E
  have hζ := riemannZeta_ne_zero_of_one_le_re j.le
  have hγ := Gammaℝ_ne_zero_of_re_pos k
  have J : Ę =ᶠ[nhds s] λ w ↦ w * (w - 1) * (Gammaℝ w * riemannZeta w) := by
    filter_upwards [(isOpen_lt Κ Complex.continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 1 < w.re} from j)] with w hw
    have L : w ≠ 0 := λ h ↦ by rw [h] at hw; simp at hw; linarith
    have M : w ≠ 1 := λ h ↦ by rw [h] at hw; simp at hw
    rw [Ě L M, riemannZeta_def_of_ne_zero L,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have N : HasDerivAt (λ w ↦ w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (Χ s).mul ((Χ s).sub_const 1)
  have Q := N.fun_mul ((ė k).fun_mul
    (differentiableAt_riemannZeta E).hasDerivAt)
  rw [J.deriv_eq, Q.deriv, J.eq_of_nhds, ē]
  field_simp
  ring
lemma Ū (x : ℕ) (hx : 1 ≤ x) :
    (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (∑' ρ : Z Ę, (O Ę ρ : ℂ) * ĕ x ρ)
        + Ĕ x
        + ((x : ℂ) / 2 + (Real.log x : ℂ) - 7 / 2 + 3 / (x : ℂ))
        - (1 - 1 / (x : ℂ)) * (deriv riemannZeta 2 / riemannZeta 2) := by
  classical
  set G := ē with ἒ
  set D : ℂ → ℂ := λ z ↦ deriv Ę z / Ę z with ἓ
  set m : Z Ę → ℂ := λ ρ ↦ (O Ę ρ : ℂ) with ἔ
  set j : ℂ := deriv riemannZeta 2 / riemannZeta 2 with ἕ
  have := Ŧ
  have k : (0 : ℝ) < x := by exact_mod_cast hx
  have J : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have Q : (2 * (Ψ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have T : ∀ t : ℝ, (ς 2 t).re = 2 := λ t ↦ by simp
  have U : Continuous λ t : ℝ ↦ ς 2 t :=
    Κ.add (continuous_ofReal.mul Κ)
  have hΛd : Differentiable ℂ Ę := ę
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → Ę z ≠ 0 := λ z Ἁ h ↦ by
    linarith [(Ť h).2]
  obtain ⟨hsum_ε, b, Ἔ⟩ := Ü hΛd (by rw [ě]; exact one_ne_zero)
    Ĝ
  have V : ∀ ρ : Z Ę, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    λ ρ ↦ Ť ρ.2
  let F : Z Ę → ℝ → ℂ := λ ρ t ↦ m ρ * Ġ x ρ t
  have W : ∀ ρ, Integrable (F ρ) := λ ρ ↦
    (ī k (by linarith [V ρ])).const_mul _
  obtain ⟨C, Ἕ, ἠ⟩ := İ
  have X : Summable λ ρ ↦ ∫ t, ‖F ρ t‖ := by
    refine Summable.of_nonneg_of_le (λ _ ↦ Ρ λ _ ↦ Α _)
      (λ ρ ↦ ?_) (hsum_ε.mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    have hρ0 : (ρ : ℂ) ≠ 0 := λ h ↦ (V ρ).1.ne' (by simp [h])
    simp only [F, m, Β, ś, ń]
    calc (O Ę ρ : ℝ) * ∫ t, ‖Ġ x ρ t‖
        ≤ (O Ę ρ : ℝ) *
            (C * (x : ℝ) ^ (2 : ℝ) / ‖ρ.1‖ ^ (1 + 1 / 2 : ℝ)) :=
          ņ (ἠ x k ρ (V ρ).2 hρ0) (Nat.cast_nonneg _)
      _ = _ := by ring
  have Y : ∀ t : ℝ, HasSum (λ ρ ↦ F ρ t) ((D (ς 2 t) - D 2) * Ğ x t) := by
    intro t
    obtain ⟨ἡ, ἢ⟩ := Ἔ (ς 2 t) (hΛne _ (by rw [T]; norm_num))
    obtain ⟨ἣ, ἤ⟩ := Ἔ 2 (hΛne _ (by norm_num))
    have := (ἡ.hasSum.sub ἣ.hasSum).mul_right (Ğ x t)
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    · funext ρ
      simp only [F, m, Ġ]
      ring
    · simp only [ἓ]
      rw [ἢ, ἤ]
      ring
  have ż : Continuous λ t : ℝ ↦ D (ς 2 t) := by
    have Ž : Continuous (deriv Ę) := (hΛd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (Ž.comp U).div (hΛd.continuous.comp U)
      (λ t ↦ hΛne _ (by simp))
  have ž : Integrable λ t : ℝ ↦ (D (ς 2 t) - D 2) * Ğ x t :=
    ĝ
      ((ż.sub Κ).aestronglyMeasurable.mul (Ĩ k).1)
      W X Y
  have Ε : ∫ t : ℝ, (D (ς 2 t) - D 2) * Ğ x t
      = ∑' ρ : Z Ę, m ρ * (-(2 * Ψ) * ĕ x ρ) := by
    rw [show (λ t : ℝ ↦ (D (ς 2 t) - D 2) * Ğ x t)
        = λ t ↦ ∑' ρ, F ρ t from funext λ t ↦ (Y t).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm W X]
    refine tsum_congr λ ρ ↦ ?_
    have hρ0 : (ρ : ℂ) ≠ 0 := λ h ↦ (V ρ).1.ne' (by simp [h])
    have hρ1 : (ρ : ℂ) ≠ -1 := λ h ↦ by
      have := (V ρ).1; rw [h] at this; norm_num at this
    simp only [F]
    rw [ń, ĭ x hx (by linarith [V ρ]) hρ0 hρ1]
  set a : ℕ → ℂ := λ n ↦ ((Λ n : ℝ) : ℂ) with Ἐ
  have Ζ : Summable λ n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have Ι := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine Ι.congr λ n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, a]
  have Μ := Ē a 2 Ć Ζ x hx
  simp only [š] at Μ
  have Ν : ∀ z : ℂ, 1 < z.re → LSeries a z = -(D z - 1 / z - 1 / (z - 1) - G z) := λ z Ἁ ↦ by
    have Ξ := LSeries_vonMangoldt_eq_deriv_riemannZeta_div Ἁ
    change LSeries a z = _ at Ξ
    rw [Ξ, neg_div, Ũ Ἁ]
  have Ο : j = D 2 - 1 / 2 - 1 / (2 - 1) - G 2 :=
    Ũ (by norm_num)
  set H : ℝ → ℂ := λ t ↦ LSeries a (ς 2 t) * (x : ℂ) ^ (ς 2 t)
    / ((ς 2 t) * (ς 2 t + 1)) with Ἑ
  have Τ : ∀ t : ℝ, H t = LSeries a (ς 2 t) * Ğ x t := λ t ↦ by
    simp only [Ἑ, Ğ, ş]
    ring
  have Φ : Integrable H := by
    have ο : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) := by
      refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
        (LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by norm_num))) ?_
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this]
      exact EReal.coe_lt_coe_iff.2 (by norm_num)
    have υ : Continuous λ t : ℝ ↦ LSeries a (ς 2 t) :=
      (LSeries_differentiableOn a).continuousOn.comp_continuous U
        (λ t ↦ by simp only [Set.mem_ofPred_eq, T]; exact_mod_cast ο)
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have ἀ : ∀ t : ℝ, ‖LSeries a (ς 2 t)‖ ≤ B := λ t ↦ by
      have ἁ := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
      have ἂ : (λ n ↦ ‖LSeries.term a (ς 2 t) n‖)
          = λ n ↦ ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, T]; simp
      calc ‖LSeries a (ς 2 t)‖ ≤ ∑' n, ‖LSeries.term a (ς 2 t) n‖ :=
            norm_tsum_le_tsum_norm (by rw [ἂ]; exact ἁ)
        _ = B := by rw [ἂ]
    have : H = λ t : ℝ ↦ LSeries a (ς 2 t) * Ğ x t := funext Τ
    rw [this]
    refine Integrable.mono' ((Ĩ k).norm.const_mul B)
      (υ.aestronglyMeasurable.mul (Ĩ k).1)
      (Filter.Eventually.of_forall λ t ↦ ?_)
    rw [Β]
    exact ň (ἀ t) (Α _)
  set ἃ : ℝ → ℂ := λ t ↦ ((x : ℝ) : ℂ) ^ (ς 2 t) /
    ((ς 2 t - 0) * (ς 2 t) * (ς 2 t + 1)) with Ἒ
  have ἄ : Integrable ἃ := by
    have := ÿ k Ć (w := 0) (by simp)
    simp only [š] at this
    exact this
  have ἅ : ∫ t, ἃ t = 2 * Ψ * ((Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ)) := by
    have h := č (x : ℝ) 2 J Ć 0 rfl
    simp only [š, ş] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel Q, one_mul]
    simp [Ἒ]
  have ἆ : Integrable (ğ x 1) := ĩ k (by norm_num)
  have ἇ : ∫ t, ğ x 1 t
      = 2 * Ψ * ((x : ℂ) ^ (1 : ℂ) / (1 * (1 + 1)) - 1 / 1 + (x : ℂ) ^ (-1 : ℂ) / (1 + 1)) := by
    have h := Č (x : ℝ) 2 J Ć 1 (by norm_num) one_ne_zero (by norm_num)
    simp only [š, ş] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel Q, one_mul]
    simp [ğ]
  have Ἀ : (λ t : ℝ ↦ (G (ς 2 t) - G 2) * (x : ℂ) ^ (ς 2 t)
      / ((ς 2 t) * (ς 2 t + 1)))
      = λ t : ℝ ↦ H t + (D (ς 2 t) - D 2) * Ğ x t - ἃ t - ğ x 1 t
          + (j + 3 / 2) * Ğ x t := by
    funext t
    have Ἁ : 1 < (ς 2 t).re := by rw [T]; norm_num
    have Ἂ := ġ t
    have Ξ := Ģ t
    have Ἃ := ģ (ρ := 1) (by norm_num) t
    rw [Τ, Ν _ Ἁ, Ο]
    simp only [Ğ, ğ, Ἒ, ş, sub_zero]
    field_simp
    ring
  have Ἄ : Ĕ x = (1 / (2 * Ψ) : ℂ) *
      ((∫ t, H t) + (∫ t : ℝ, (D (ς 2 t) - D 2) * Ğ x t)
        - (∫ t, ἃ t) - (∫ t, ğ x 1 t) + (j + 3 / 2) * ∫ t, Ğ x t) := by
    unfold Ĕ
    rw [← ἒ, Ἀ, integral_add _ ((Ĩ k).const_mul _),
      integral_sub _ ἆ, integral_sub _ ἄ, integral_add Φ ž,
      ń]
    · exact Φ.add ž
    · exact (Φ.add ž).sub ἄ
    · exact ((Φ.add ž).sub ἄ).sub ἆ
  have Ἅ : (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Ioo 0 x, a n * (1 - (n : ℂ) / x) := by
    push_cast
    symm
    refine Finset.sum_subset (λ n hn ↦ ?_) λ n hn hn' ↦ ?_
    · rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega
    · have : n = 0 := by rw [Finset.mem_Ioo] at hn'; rw [Finset.mem_range] at hn; omega
      subst this
      simp [a]
  have Ἆ : (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (1 / (2 * Ψ) : ℂ) * ∫ t, H t := by
    rw [Ἅ, Μ]
  have Ἇ := Ĭ J
  have ἐ : ∑' ρ : Z Ę, m ρ * (-(2 * Ψ) * ĕ x ρ)
      = -(2 * Ψ) * ∑' ρ : Z Ę, m ρ * ĕ x ρ := by
    rw [← tsum_mul_left]
    exact tsum_congr λ ρ ↦ by ring
  rw [Ἄ, Ἆ, Ε, ἐ, Ἇ, ἅ, ἇ]
  simp only [ş, cpow_one, cpow_neg_one]
  have ἑ : (x : ℂ) ≠ 0 := by exact_mod_cast k.ne'
  field_simp
  ring
lemma Ŭ (x : ℝ) (hx : 1 ≤ x) :
    Summable (λ k : ℕ ↦ Ń x (2 * k)) ∧
      1 - 3 / (2 * x) ≤ ∑' k : ℕ, Ń x (2 * k) + Real.log x ∧
      ∑' k : ℕ, Ń x (2 * k) + Real.log x ≤ 1 := by
  have j : ∀ k : ℕ, Ń x (2 * (k + 1)) ≤
      (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := λ k ↦
    Ŋ x hx k
  have A : ∀ k : ℕ, -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ Ń x (2 * (k + 1)) :=
    λ k ↦ ŉ x hx k (2 * (k + 1)) le_rfl
  have B : 1 / x ≤ 1 := by rw [Υ (by linarith)]; exact hx
  have C : Summable (λ k : ℕ ↦ Ń x (2 * (k + 1))) := by
    refine Summable.of_norm_bounded ŋ.summable λ k ↦ ?_
    have D := j k; have E := A k
    have F : 0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    rw [ŕ, abs_le]; constructor <;> nlinarith
  have G : Summable (λ k : ℕ ↦ Ń x (2 * k)) := (summable_nat_add_iff 1).mp C
  refine ⟨G, ?_⟩
  rw [G.tsum_eq_zero_add]
  have H : ∑' k : ℕ, Ń x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 := by
    have := Summable.tsum_le_tsum j C (ŋ.summable.mul_left _)
    rwa [tsum_mul_left, ŋ.tsum_eq, mul_one] at this
  have J : -(1 / 2) ≤ ∑' k : ℕ, Ń x (2 * (k + 1)) := by
    have := Summable.tsum_le_tsum A (ŋ.summable.mul_left _) C
    rwa [tsum_mul_left, ŋ.tsum_eq, mul_one] at this
  have L : Ń x (2 * 0) = (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x) := by simp [Ń]
  rw [L]
  have e : 3 / (2 * x) = 3 / 2 * (1 / x) := by field_simp
  rw [e]
  constructor <;> linarith
lemma ŭ (x : ℕ) (hx : 1 ≤ x) :
    Ĕ x = ((∑' k : ℕ, Ń x (2 * k) : ℝ) : ℂ) := by
  obtain ⟨C, E, F⟩ := Ċ (δ := 1) (θ := 1 / 2) one_pos (by norm_num) (by norm_num)
  have j : (0 : ℝ) < x := by exact_mod_cast hx
  have z : ∀ t : ℝ, (ē (ς 2 t) - ē 2) *
      (x : ℂ) ^ (ς 2 t) / ((ς 2 t) * (ς 2 t + 1)) =
      ∑' k : ℕ, Ŏ x (2 * k) t := λ t ↦
    (((Ō (by simp)).mul_right _).div_const _).tsum_eq.symm
  have A : ∀ m : ℕ, ∫ t, ‖Ŏ x m t‖ ≤
      C * (x : ℝ) ^ (2 : ℝ) * ((1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m)) := λ m ↦ by
    obtain ⟨G, H⟩ := F x 2 j Ć (-(m : ℂ)) (by
      simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    simp only [ş, š, norm_neg, ś] at G H
    calc ∫ t : ℝ, ‖Ŏ x m t‖ ≤ ∫ t : ℝ, 1 / (2 + (m : ℝ)) * ‖(x : ℂ) ^ (ς 2 t) /
          ((ς 2 t - -(m : ℂ)) * (ς 2 t + 1))‖ :=
          integral_mono (Ŗ x hx m).norm (G.norm.const_mul _) (λ t ↦ Ś x m t)
      _ = 1 / (2 + (m : ℝ)) * ∫ t : ℝ, ‖(x : ℂ) ^ (ς 2 t) /
          ((ς 2 t - -(m : ℂ)) * (ς 2 t + 1))‖ := ń _ _
      _ ≤ 1 / (2 + (m : ℝ)) * (C * (x : ℝ) ^ (2 : ℝ) * (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  have B : Summable (λ k : ℕ ↦ ∫ t, ‖Ŏ x (2 * k) t‖) := by
    refine Summable.of_nonneg_of_le (λ k ↦ Ρ (λ t ↦ Α _))
      (λ k ↦ (A _).trans ?_) (Ş.mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    gcongr; exact Ŝ k _ (by omega)
  have D : Ĕ x = (1 / (2 * Ψ) : ℂ) * ∫ t : ℝ, ∑' k : ℕ, Ŏ x (2 * k) t := by
    unfold Ĕ; congr 2; funext t; exact z t
  rw [D, ← integral_tsum_of_summable_integral_norm (λ k ↦ Ŗ x hx _) B, ← tsum_mul_left]
  simp_rw [Ř x hx]; rw [← Complex.ofReal_tsum]
lemma Ů (x : ℕ) (hx : 1 ≤ x) :
    1 - 3 / (2 * (x : ℝ)) ≤ (Ĕ x).re + Real.log x ∧ (Ĕ x).re + Real.log x ≤ 1 := by
  rw [ŭ x hx]; simp only [Complex.ofReal_re]
  exact (Ŭ x (by exact_mod_cast hx)).2
lemma Ű (n : ℕ) (j : 1 ≤ n) :
    Ï n = (∑' ρ : Z Ę, (O Ę ρ : ℂ) * ((n : ℂ) * ĕ n ρ)).re
      + n * ((Ĕ n).re + Real.log n) + (n : ℝ) ^ 2 / 2 - 7 * n / 2 + 3
      - ((n : ℝ) - 1) * (deriv riemannZeta 2 / riemannZeta 2).re := by
  have q := Θ (λ z : ℂ ↦ ((n : ℂ) * z).re) (Ū n j)
  have A : (∑' ρ : Z Ę, (O Ę ρ : ℂ) * ((n : ℂ) * ĕ n ρ))
      = (n : ℂ) * ∑' ρ : Z Ę, (O Ę ρ : ℂ) * ĕ n ρ := by
    rw [← tsum_mul_left]; exact tsum_congr λ _ ↦ by ring
  rw [Ñ n j, A]
  rw [show ((n : ℂ) * ((((∑ k ∈ Finset.range n, (Λ k : ℝ) * (1 - (k : ℝ) / n) : ℝ)) : ℂ))).re
      = (n : ℝ) * ∑ k ∈ Finset.range n, (Λ k : ℝ) * (1 - (k : ℝ) / n) by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ofReal_re]] at q
  rw [q]
  have B : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have D : (n : ℂ) * ((∑' ρ : Z Ę, (O Ę ρ : ℂ) * ĕ n ρ)
      + Ĕ n + ((n : ℂ) / 2 + (Real.log n : ℂ) - 7 / 2 + 3 / (n : ℂ))
      - (1 - 1 / (n : ℂ)) * (deriv riemannZeta 2 / riemannZeta 2))
      = ((n : ℝ) : ℂ) * (∑' ρ : Z Ę, (O Ę ρ : ℂ) * ĕ n ρ)
        + ((n : ℝ) : ℂ) * Ĕ n
        + (((n : ℝ) ^ 2 / 2 + n * Real.log n - 7 * n / 2 + 3 : ℝ) : ℂ)
        - (((n : ℝ) - 1 : ℝ) : ℂ) * (deriv riemannZeta 2 / riemannZeta 2) := by push_cast; field_simp
  rw [D]; simp only [sub_re, add_re, ofReal_re, ofReal_im, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]; ring
theorem sol : ∃ b c : ℝ, ∀ n : ℕ, 1 ≤ n →
  |(fun n : ℕ => ∑ k ∈ Finset.range n,
  (ArithmeticFunction.vonMangoldt k : ℝ) * ((n : ℝ) - k)) n - (n : ℝ)^2/2 - (fun n : ℕ => Complex.re (∑' z : {s : ℂ // (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) s = 0},
  (analyticOrderNatAt (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) (z : ℂ) : ℂ) * ((n : ℂ) *
    ((1 - 1 / (n : ℂ)) / (2 - (z : ℂ)) -
     ((n : ℂ) ^ (z : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      1 / (z : ℂ) + (n : ℂ) ^ (-1 : ℂ) / (1 + (z : ℂ))))))) n - (b*n + c)| ≤ 2 := by
  let d := (deriv riemannZeta 2 / riemannZeta 2).re
  refine ⟨-5/2-d, 3+d, ?_⟩
  intro n hn
  change |Ï n - (n : ℝ)^2/2 -
    (∑' ρ : Z Ę, (O Ę ρ : ℂ) * ((n : ℂ) * ĕ n ρ)).re -
    ((-5/2-d)*n + (3+d))| ≤ 2
  rw [Ű n hn]
  obtain ⟨k, q⟩ := Ů n hn
  have j : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L := ņ k j.le
  have U := ņ q j.le
  have e : (n:ℝ) * (1 - 3/(2*(n:ℝ))) = n - 3/2 := by field_simp
  rw [e] at L
  dsimp [d]
  apply abs_le.mpr
  constructor <;> linarith


end OMA_E687_III_H1P3
end

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R2.H1 :=
  OMA_E687_III_H1P3.sol
