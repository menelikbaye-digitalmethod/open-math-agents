import OMAStatements.S_mo_103668
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

-- Problem: bounding the entropy of a convolution (MathOverflow 103668)
-- Upstream: statements/mo-103668.lean (declaration OMA.S_mo_103668.main)
-- Disproof: on Z_2^n with n = 2m, t = 2^m, M = t^2 - 1, eps = 4/t, take f = sqrt(1-eps) at 0
-- and sqrt(eps/M) elsewhere. Then H(f) <= 16 log t / t while H(f*f/|f*f|) >= (1/2) log t.

namespace OMA.P103668

open OMA.S_mo_103668

theorem add_self_zero {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  show x i + x i = 0
  generalize x i = w
  revert w
  decide

theorem add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ y = x := by
  constructor
  · intro h
    calc y = (x + x) + y := by rw [add_self_zero, zero_add]
      _ = x + (x + y) := by abel
      _ = x := by rw [h, add_zero]
  · intro h
    rw [h]
    exact add_self_zero x

theorem card_eq (n : ℕ) : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

theorem sum_split {n : ℕ} (F : (Fin n → ZMod 2) → ℝ) (p q : ℝ) (h0 : F 0 = p)
    (h1 : ∀ x, x ≠ 0 → F x = q) : ∑ x, F x = p + ((2 : ℝ) ^ n - 1) * q := by
  have hF : ∀ x, F x = q + (if x = 0 then p - q else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · simp [hx, h1 x hx]
  simp only [hF, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, nsmul_eq_mul, Finset.card_univ, card_eq]
  ring

noncomputable def f {n : ℕ} (a b : ℝ) : (Fin n → ZMod 2) → ℝ := fun x => if x = 0 then a else b

theorem conv_ne {n : ℕ} (a b : ℝ) (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    conv (f a b) x = 2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2 := by
  have hF : ∀ y, f a b y * f a b (x + y) =
      b ^ 2 + (if y = 0 then a * b - b ^ 2 else 0) + (if y = x then b * a - b ^ 2 else 0) := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      simp [f, hx, Ne.symm hx]
    · by_cases hyx : y = x
      · subst hyx
        simp [f, hy0, add_self_zero]
      · have hxy : x + y ≠ 0 := fun h => hyx ((add_eq_zero_iff x y).1 h)
        simp [f, hy0, hyx, hxy]; ring
  unfold conv
  simp only [hF, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, nsmul_eq_mul, Finset.card_univ, card_eq]
  ring

theorem conv_zero {n : ℕ} (a b : ℝ) (h : ∑ x, (f (n := n) a b) x ^ 2 = 1) :
    conv (f (n := n) a b) 0 = 1 := by
  unfold conv
  simp only [zero_add]
  rw [← h]
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem entropy_f {n : ℕ} (a b : ℝ) :
    entropy (f (n := n) a b) = -(a ^ 2 * Real.log (a ^ 2) +
      ((2 : ℝ) ^ n - 1) * (b ^ 2 * Real.log (b ^ 2))) := by
  unfold entropy
  rw [sum_split _ (a ^ 2 * Real.log (a ^ 2)) (b ^ 2 * Real.log (b ^ 2))]
  · simp [f]
  · intro x hx; simp [f, hx]

theorem entropy_g {n : ℕ} (a b : ℝ) (h : ∑ x, (f (n := n) a b) x ^ 2 = 1) :
    entropy (fun x => conv (f (n := n) a b) x / l2norm (conv (f (n := n) a b))) =
      -(1 / (1 + ((2 : ℝ) ^ n - 1) * (2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2) ^ 2) *
          Real.log (1 / (1 + ((2 : ℝ) ^ n - 1) * (2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2) ^ 2)) +
        ((2 : ℝ) ^ n - 1) * ((2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2) ^ 2 /
          (1 + ((2 : ℝ) ^ n - 1) * (2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2) ^ 2) *
          Real.log ((2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2) ^ 2 /
            (1 + ((2 : ℝ) ^ n - 1) * (2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2) ^ 2)))) := by
  set v := 2 * a * b + ((2 : ℝ) ^ n - 2) * b ^ 2 with hv
  set S := 1 + ((2 : ℝ) ^ n - 1) * v ^ 2 with hS
  have hl : l2norm (conv (f (n := n) a b)) = Real.sqrt S := by
    unfold l2norm
    rw [sum_split _ 1 (v ^ 2)]
    · rw [conv_zero a b h]; norm_num
    · intro x hx; rw [conv_ne a b x hx]
  have hS0 : 0 ≤ S := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    positivity
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  unfold entropy
  rw [hl, sum_split _ (1 / S * Real.log (1 / S)) (v ^ 2 / S * Real.log (v ^ 2 / S))]
  · show (conv (f a b) 0 / Real.sqrt S) ^ 2 * Real.log ((conv (f a b) 0 / Real.sqrt S) ^ 2) = _
    rw [conv_zero a b h, div_pow, hsq, one_pow]
  · intro x hx
    show (conv (f a b) x / Real.sqrt S) ^ 2 * Real.log ((conv (f a b) x / Real.sqrt S) ^ 2) = _
    rw [conv_ne a b x hx, div_pow, hsq]

/-- Lower bound for the entropy of the normalized convolution. -/
theorem lower (M v : ℝ) (hM : 1 ≤ M) (hv : 1 ≤ M * v ^ 2) :
    Real.log M / 2 ≤ -(1 / (1 + M * v ^ 2) * Real.log (1 / (1 + M * v ^ 2)) +
      M * (v ^ 2 / (1 + M * v ^ 2) * Real.log (v ^ 2 / (1 + M * v ^ 2)))) := by
  have hS : 0 < 1 + M * v ^ 2 := by linarith
  have h1 : 1 / (1 + M * v ^ 2) * Real.log (1 / (1 + M * v ^ 2)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply Real.log_nonpos (by positivity)
    rw [div_le_one hS]; linarith
  have hv2 : 0 < v ^ 2 := by
    rcases (sq_nonneg v).lt_or_eq with h | h
    · exact h
    · rw [← h] at hv; linarith
  have hq : 0 < v ^ 2 / (1 + M * v ^ 2) := div_pos hv2 hS
  have hqM : v ^ 2 / (1 + M * v ^ 2) ≤ M⁻¹ := by
    rw [div_le_iff₀ hS]
    have hM0 : 0 < M := by linarith
    field_simp
    nlinarith
  have hlog : Real.log (v ^ 2 / (1 + M * v ^ 2)) ≤ -Real.log M := by
    rw [← Real.log_inv]
    exact Real.log_le_log hq hqM
  have hMq : 1 / 2 ≤ M * (v ^ 2 / (1 + M * v ^ 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hS]
    linarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  have h2 : M * (v ^ 2 / (1 + M * v ^ 2) * Real.log (v ^ 2 / (1 + M * v ^ 2))) ≤
      -(Real.log M / 2) := by
    have hM0 : 0 ≤ M * (v ^ 2 / (1 + M * v ^ 2)) := by positivity
    calc M * (v ^ 2 / (1 + M * v ^ 2) * Real.log (v ^ 2 / (1 + M * v ^ 2)))
        = (M * (v ^ 2 / (1 + M * v ^ 2))) * Real.log (v ^ 2 / (1 + M * v ^ 2)) := by ring
      _ ≤ (M * (v ^ 2 / (1 + M * v ^ 2))) * (-Real.log M) :=
          mul_le_mul_of_nonneg_left hlog hM0
      _ ≤ (1 / 2) * (-Real.log M) := by nlinarith
      _ = -(Real.log M / 2) := by ring
  linarith

/-- Upper bound for the entropy of `f`. -/
theorem upper (ε M : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 0 < M) :
    -((1 - ε) * Real.log (1 - ε) + M * (ε / M * Real.log (ε / M))) ≤
      ε + ε * Real.log (M / ε) := by
  have h1 : 1 - (1 - ε)⁻¹ ≤ Real.log (1 - ε) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have h1' : -ε ≤ (1 - ε) * Real.log (1 - ε) := by
    have hpos : 0 < 1 - ε := by linarith
    have : (1 - ε) * (1 - (1 - ε)⁻¹) = -ε := by field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left h1 hpos.le
  have h2 : M * (ε / M * Real.log (ε / M)) = -(ε * Real.log (M / ε)) := by
    rw [show ε / M = (M / ε)⁻¹ by rw [inv_div], Real.log_inv]
    field_simp
  rw [h2]
  linarith

theorem nonneg_f (ε M : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hM : ε ≤ M) :
    0 ≤ -((1 - ε) * Real.log (1 - ε) + M * (ε / M * Real.log (ε / M))) := by
  have hM0 : 0 < M := by linarith
  have h1 : (1 - ε) * Real.log (1 - ε) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have h2 : M * (ε / M * Real.log (ε / M)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hM0.le
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact Real.log_nonpos (by positivity) (by rw [div_le_one hM0]; exact hM)
  linarith

end OMA.P103668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103668.main) := by
  open OMA.P103668 OMA.S_mo_103668 in
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 8 (32 * |C|))
  have ht : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  set t : ℝ := (2 : ℝ) ^ m with ht_def
  have ht8 : 8 < t := lt_trans (lt_of_le_of_lt (le_max_left _ _) hm) ht
  have htC : 32 * |C| < t := lt_trans (lt_of_le_of_lt (le_max_right _ _) hm) ht
  have hN : (2 : ℝ) ^ (2 * m) = t ^ 2 := by rw [mul_comm, pow_mul]
  have ht0 : 0 < t := by linarith
  set ε : ℝ := 4 / t with hε
  set M : ℝ := t ^ 2 - 1 with hM
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε, div_lt_one ht0]; linarith
  have hMt : t ≤ M := by nlinarith
  have hM0 : 0 < M := by linarith
  have hεM : ε ≤ M := by
    have : ε ≤ 1 := hε1.le
    linarith
  set a : ℝ := Real.sqrt (1 - ε) with ha
  set b : ℝ := Real.sqrt (ε / M) with hb
  have ha2 : a ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = ε / M := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hsum : ∑ x, (f (n := 2 * m) a b) x ^ 2 = 1 := by
    rw [sum_split _ (a ^ 2) (b ^ 2)]
    · rw [hN, ha2, hb2, ← hM]; field_simp; ring
    · simp [f]
    · intro x hx; simp [f, hx]
  have key := hC (2 * m) (f a b) hsum
  rw [entropy_g a b hsum, entropy_f, hN, ha2, hb2, ← hM] at key
  set v : ℝ := 2 * a * b + (t ^ 2 - 2) * (ε / M) with hv
  have hv2 : 2 / t ≤ v := by
    have hab : 0 ≤ 2 * a * b := by positivity
    have : 2 / t ≤ (t ^ 2 - 2) * (ε / M) := by
      rw [hε, hM, div_le_iff₀ ht0]
      have hM1 : 0 < t ^ 2 - 1 := by nlinarith
      rw [show (t ^ 2 - 2) * (4 / t / (t ^ 2 - 1)) * t = 4 * (t ^ 2 - 2) / (t ^ 2 - 1) by
        field_simp]
      rw [le_div_iff₀ hM1]
      nlinarith
    linarith
  have hMv : 1 ≤ M * v ^ 2 := by
    have h2t : 0 ≤ 2 / t := by positivity
    have : (2 / t) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ h2t hv2 2
    have h4 : 1 ≤ M * (2 / t) ^ 2 := by
      rw [hM, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hlow := lower M v (by linarith) hMv
  have hup := upper ε M hε0 hε1 hM0
  have hnn := nonneg_f ε M hε0 hε1 hεM
  have hlogt : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogM : Real.log t ≤ Real.log M := Real.log_le_log ht0 hMt
  have hlogMe : Real.log (M / ε) ≤ 3 * Real.log t := by
    have h3 : Real.log (t ^ 3) = 3 * Real.log t := by rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hε0, hε, hM]
    have : t ^ 3 * (4 / t) = 4 * t ^ 2 := by field_simp
    rw [this]
    have : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  have hHf : ε + ε * Real.log (M / ε) ≤ 16 * Real.log t / t := by
    have e1 : ε * Real.log (M / ε) ≤ ε * (3 * Real.log t) :=
      mul_le_mul_of_nonneg_left hlogMe hε0.le
    have e2 : ε * 1 ≤ ε * Real.log t := mul_le_mul_of_nonneg_left hlogt hε0.le
    have : ε + ε * Real.log (M / ε) ≤ ε * (4 * Real.log t) := by linarith
    calc ε + ε * Real.log (M / ε) ≤ ε * (4 * Real.log t) := this
      _ = 16 * Real.log t / t := by rw [hε]; ring
  set Hf := -((1 - ε) * Real.log (1 - ε) + M * (ε / M * Real.log (ε / M))) with hHf_def
  have hCH : C * Hf ≤ |C| * (16 * Real.log t / t) := by
    calc C * Hf ≤ |C| * Hf := mul_le_mul_of_nonneg_right (le_abs_self C) hnn
      _ ≤ |C| * (16 * Real.log t / t) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have hfin : |C| * (16 * Real.log t / t) < Real.log t / 2 := by
    have hl0 : 0 < Real.log t := by linarith
    have hc : |C| * 16 / t < 1 / 2 := by rw [div_lt_iff₀ ht0]; linarith
    calc |C| * (16 * Real.log t / t) = (|C| * 16 / t) * Real.log t := by ring
      _ < (1 / 2) * Real.log t := mul_lt_mul_of_pos_right hc hl0
      _ = Real.log t / 2 := by ring
  linarith
