import OMAStatements.S_oeis_a402435
import Mathlib

namespace OMA.S_oeis_a402435

open PowerSeries

/-!
## Section 1: Formal trigonometric power series and the ODE for A386381
-/

private def ec (j : ℕ) : ℚ := if j % 2 = 0 then (-1 : ℚ) ^ (j / 2) else 0
private def es (j : ℕ) : ℚ := if j % 2 = 1 then (-1 : ℚ) ^ (j / 2) else 0

private lemma ec_zero : ec 0 = 1 := by simp [ec]
private lemma es_zero : es 0 = 0 := by simp [es]

private lemma ec_succ (j : ℕ) : ec (j + 1) = -es j := by
  unfold ec es
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have h1 : (j + 1) % 2 = 1 := by omega
    simp [hj, h1]
  · have h0 : (j + 1) % 2 = 0 := by omega
    have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
    simp [hj, h0, hdiv, pow_succ]

private lemma es_succ (j : ℕ) : es (j + 1) = ec j := by
  unfold ec es
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have h1 : (j + 1) % 2 = 1 := by omega
    have hdiv : (j + 1) / 2 = j / 2 := by omega
    simp [hj, h1, hdiv]
  · have h0 : (j + 1) % 2 = 0 := by omega
    simp [hj, h0]

private noncomputable def cosPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => ec n / (n.factorial : ℚ)

private noncomputable def sinPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => es n / (n.factorial : ℚ)

private noncomputable def cos2PS : PowerSeries ℚ :=
  PowerSeries.mk fun n => ec n * (2 : ℚ) ^ n / (n.factorial : ℚ)

private noncomputable def sin2PS : PowerSeries ℚ :=
  PowerSeries.mk fun n => es n * (2 : ℚ) ^ n / (n.factorial : ℚ)

private lemma eq_of_derivative_eq {f g : PowerSeries ℚ}
    (hd : (PowerSeries.derivative ℚ) f = (PowerSeries.derivative ℚ) g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n
  cases n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have hn := congrArg (PowerSeries.coeff n) hd
    simp only [PowerSeries.coeff_derivative] at hn
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (by simpa [mul_comm] using hn)


private lemma coeff_mul_eq_sum (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff (n - j) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]

private lemma deriv_C_mul (a : ℚ) (f : PowerSeries ℚ) :
    (PowerSeries.derivative ℚ) (PowerSeries.C a * f) = PowerSeries.C a * (PowerSeries.derivative ℚ) f := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]

private lemma deriv_ofNat_mul (k : ℕ) (f : PowerSeries ℚ) :
    (PowerSeries.derivative ℚ) ((k : PowerSeries ℚ) * f) = (k : PowerSeries ℚ) * (PowerSeries.derivative ℚ) f := by
  simp [deriv_C_mul]

private lemma deriv_cosPS : (PowerSeries.derivative ℚ) cosPS = -sinPS := by
  ext n
  simp only [PowerSeries.coeff_derivative, cosPS, sinPS, map_neg, PowerSeries.coeff_mk,
    ec_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma deriv_sinPS : (PowerSeries.derivative ℚ) sinPS = cosPS := by
  ext n
  simp only [PowerSeries.coeff_derivative, cosPS, sinPS, PowerSeries.coeff_mk,
    es_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma deriv_cos2PS : (PowerSeries.derivative ℚ) cos2PS = -PowerSeries.C 2 * sin2PS := by
  ext n
  rw [PowerSeries.coeff_derivative, show -PowerSeries.C (2 : ℚ) * sin2PS = PowerSeries.C (-2 : ℚ) * sin2PS by
    simp, PowerSeries.coeff_C_mul]
  simp only [cos2PS, sin2PS, PowerSeries.coeff_mk, ec_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma deriv_sin2PS : (PowerSeries.derivative ℚ) sin2PS = PowerSeries.C 2 * cos2PS := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [cos2PS, sin2PS, PowerSeries.coeff_mk, es_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma cosPS_const : PowerSeries.constantCoeff cosPS = 1 := by
  simp [cosPS, ec_zero]

private lemma sinPS_const : PowerSeries.constantCoeff sinPS = 0 := by
  simp [sinPS, es_zero]

private lemma cos2PS_const : PowerSeries.constantCoeff cos2PS = 1 := by
  simp [cos2PS, ec_zero]

private lemma sin2PS_const : PowerSeries.constantCoeff sin2PS = 0 := by
  simp [sin2PS, es_zero]

private lemma cosPS_sq_add_sinPS_sq : cosPS ^ 2 + sinPS ^ 2 = 1 := by
  apply eq_of_derivative_eq
  · rw [map_add, sq, sq, Derivation.leibniz, Derivation.leibniz, deriv_cosPS, deriv_sinPS,
      Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]
    ring
  · simp [cosPS_const, sinPS_const]

private lemma double_angle_PS :
    cosPS ^ 2 - sinPS ^ 2 = cos2PS ∧ (2 : PowerSeries ℚ) * cosPS * sinPS = sin2PS := by
  set D := cosPS ^ 2 - sinPS ^ 2 - cos2PS
  set S := (2 : PowerSeries ℚ) * cosPS * sinPS - sin2PS
  have hD' : (PowerSeries.derivative ℚ) D = -PowerSeries.C 2 * S := by
    simp only [D, S, map_sub, sq, Derivation.leibniz, deriv_cosPS, deriv_sinPS, deriv_cos2PS,
      smul_eq_mul]
    have h2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
    rw [h2]
    ring
  have hS' : (PowerSeries.derivative ℚ) S = PowerSeries.C 2 * D := by
    have h2eq : (2 : PowerSeries ℚ) * cosPS * sinPS = PowerSeries.C 2 * (cosPS * sinPS) := by
      rw [map_ofNat, mul_assoc]
    dsimp only [D, S]
    rw [map_sub, h2eq, deriv_C_mul, Derivation.leibniz, deriv_cosPS, deriv_sinPS, deriv_sin2PS]
    simp only [smul_eq_mul]
    ring
  have hzero : ∀ n, PowerSeries.coeff n D = 0 ∧ PowerSeries.coeff n S = 0 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp [D, cosPS_const, sinPS_const, cos2PS_const]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp [S, cosPS_const, sinPS_const, sin2PS_const]
    | succ n ih =>
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      constructor
      · have h1 := congrArg (PowerSeries.coeff n) hD'
        rw [PowerSeries.coeff_derivative,
          show -PowerSeries.C (2 : ℚ) * S = PowerSeries.C (-2 : ℚ) * S by simp,
          PowerSeries.coeff_C_mul, ih.2] at h1
        simp only [mul_zero] at h1
        exact mul_left_cancel₀ hne (by linarith)
      · have h1 := congrArg (PowerSeries.coeff n) hS'
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, ih.1] at h1
        simp only [mul_zero] at h1
        exact mul_left_cancel₀ hne (by linarith)
  constructor
  · exact sub_eq_zero.mp (PowerSeries.ext fun n => (hzero n).1)
  · exact sub_eq_zero.mp (PowerSeries.ext fun n => (hzero n).2)

private lemma two_mul_cosPS_sq : (2 : PowerSeries ℚ) * cosPS ^ 2 = 1 + cos2PS := by
  have h1 := cosPS_sq_add_sinPS_sq
  have h2 := double_angle_PS.1
  calc (2 : PowerSeries ℚ) * cosPS ^ 2
      = (cosPS ^ 2 + sinPS ^ 2) + (cosPS ^ 2 - sinPS ^ 2) := by ring
    _ = 1 + cos2PS := by rw [h1, h2]

private lemma two_mul_cosPS_sinPS : (2 : PowerSeries ℚ) * cosPS * sinPS = sin2PS :=
  double_angle_PS.2

private lemma isUnit_cosPS : IsUnit cosPS :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [cosPS_const]; exact isUnit_one)

/-- Recursive definition of `cSeq n = A386381(n+1) / (n!)^2` via `(1 - sin x)(x p'(x))' = cos(x) p(x)`. -/
private def cSeq : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (1 / ((n + 1 : ℚ) ^ 2)) *
      ((∑ j ∈ Finset.range (n + 1), ec j / (j.factorial : ℚ) * cSeq (n - j)) +
       (∑ j ∈ Finset.range n,
          es (j + 1) / ((j + 1).factorial : ℚ) * ((n - j : ℕ) : ℚ) ^ 2 * cSeq (n - j)))
termination_by n => n
decreasing_by
  all_goals omega

private lemma cSeq_zero : cSeq 0 = 1 := by simp [cSeq]

private lemma cSeq_succ (n : ℕ) :
    ((n + 1 : ℚ) ^ 2) * cSeq (n + 1) =
      (∑ j ∈ Finset.range (n + 1), ec j / (j.factorial : ℚ) * cSeq (n - j)) +
      (∑ j ∈ Finset.range n,
        es (j + 1) / ((j + 1).factorial : ℚ) * ((n - j : ℕ) : ℚ) ^ 2 * cSeq (n - j)) := by
  rw [cSeq]
  have hne : ((n + 1 : ℚ) ^ 2) ≠ 0 := by positivity
  field_simp

private noncomputable def pPS : PowerSeries ℚ := PowerSeries.mk cSeq

private noncomputable def HPS : PowerSeries ℚ :=
  (PowerSeries.derivative ℚ) (PowerSeries.X * (PowerSeries.derivative ℚ) pPS)

private lemma coeff_pPS (n : ℕ) : PowerSeries.coeff n pPS = cSeq n := by
  simp [pPS]

private lemma coeff_HPS (n : ℕ) : PowerSeries.coeff n HPS = ((n + 1 : ℚ) ^ 2) * cSeq (n + 1) := by
  simp only [HPS, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, coeff_pPS]
  ring

private lemma ode_one_sub_sin : (1 - sinPS) * HPS = cosPS * pPS := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  ext n
  rw [map_add, coeff_HPS, cSeq_succ, coeff_mul_eq_sum, coeff_mul_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [cosPS, coeff_pPS]
  · rw [Finset.sum_range_succ']
    simp only [sinPS, PowerSeries.coeff_mk, es_zero, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hsub : n - (j + 1) + 1 = n - j := by omega
    have hsub' : ((n - (j + 1) : ℕ) : ℚ) + 1 = ((n - j : ℕ) : ℚ) := by exact_mod_cast hsub
    rw [coeff_HPS, hsub, hsub']
    ring

private lemma ode_cos : cosPS * HPS = (1 + sinPS) * pPS := by
  have h1 := congrArg ((1 + sinPS) * ·) ode_one_sub_sin
  have hsq : (1 + sinPS) * (1 - sinPS) = cosPS ^ 2 := by
    have := cosPS_sq_add_sinPS_sq
    linear_combination -this
  have h2 : cosPS * (cosPS * HPS) = cosPS * ((1 + sinPS) * pPS) := by
    calc cosPS * (cosPS * HPS)
        = (1 + sinPS) * ((1 - sinPS) * HPS) := by rw [← mul_assoc (1 + sinPS), hsq, sq, mul_assoc]
      _ = (1 + sinPS) * (cosPS * pPS) := h1
      _ = cosPS * ((1 + sinPS) * pPS) := by ring
  exact isUnit_cosPS.mul_left_cancel h2

private def gSeq (n : ℕ) : ℚ := (n.factorial : ℚ) * cSeq n
private def hSeq (n : ℕ) : ℚ := ((n + 1 : ℕ) : ℚ) * gSeq (n + 1)

private lemma hSeq_eq (n : ℕ) :
    hSeq n = (n.factorial : ℚ) * ((n + 1 : ℚ) ^ 2) * cSeq (n + 1) := by
  simp only [hSeq, gSeq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private def Gfun (a b : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (a + 1),
    (Nat.choose a j : ℚ) * (ec j * gSeq (a + b - j) + es j * hSeq (a + b - j))

private def Lfun (a b : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (a + 1),
    (Nat.choose a j : ℚ) * (ec j * hSeq (a + b - j) - es j * gSeq (a + b - j))

private lemma Gfun_zero_left (b : ℕ) : Gfun 0 b = gSeq b := by
  simp [Gfun, ec_zero, es_zero]

private lemma Lfun_zero_left (b : ℕ) : Lfun 0 b = hSeq b := by
  simp [Lfun, ec_zero, es_zero]

private lemma Gfun_zero_right (b : ℕ) : Gfun b 0 = hSeq b := by
  have hode := congrArg (PowerSeries.coeff b) ode_one_sub_sin
  rw [sub_mul, one_mul, map_sub, sub_eq_iff_eq_add] at hode
  have hmul := congrArg ((b.factorial : ℚ) * ·) hode
  rw [coeff_HPS, ← mul_assoc, ← hSeq_eq, coeff_mul_eq_sum, coeff_mul_eq_sum,
    mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at hmul
  rw [hmul, Gfun]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (b.factorial : ℚ) =
      (Nat.choose b j : ℚ) * (j.factorial : ℚ) * ((b - j).factorial : ℚ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial hjle
    exact_mod_cast hc.symm
  have hjne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [cosPS, sinPS, PowerSeries.coeff_mk, coeff_pPS, coeff_HPS, add_zero, gSeq, hSeq_eq]
  rw [hch]
  field_simp

private lemma Gfun_step (a b : ℕ) : Gfun (a + 1) b - Gfun a (b + 1) = Lfun a b := by
  unfold Gfun Lfun
  have h1 :
      ∑ j ∈ Finset.range (a + 1 + 1),
        (Nat.choose (a + 1) j : ℚ) * (ec j * gSeq (a + 1 + b - j) + es j * hSeq (a + 1 + b - j)) =
      gSeq (a + 1 + b) +
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose (a + 1) (k + 1) : ℚ) * (ec (k + 1) * gSeq (a + b - k) + es (k + 1) * hSeq (a + b - k)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ec_zero, es_zero, zero_mul, add_zero,
      Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : a + 1 + b - (k + 1) = a + b - k := by omega
    rw [hsub]
  have h2 :
      ∑ j ∈ Finset.range (a + 1),
        (Nat.choose a j : ℚ) * (ec j * gSeq (a + (b + 1) - j) + es j * hSeq (a + (b + 1) - j)) =
      gSeq (a + 1 + b) +
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a (k + 1) : ℚ) * (ec (k + 1) * gSeq (a + b - k) + es (k + 1) * hSeq (a + b - k)) := by
    have hext :
        ∑ j ∈ Finset.range (a + 1 + 1),
          (Nat.choose a j : ℚ) * (ec j * gSeq (a + (b + 1) - j) + es j * hSeq (a + (b + 1) - j)) =
        ∑ j ∈ Finset.range (a + 1),
          (Nat.choose a j : ℚ) * (ec j * gSeq (a + (b + 1) - j) + es j * hSeq (a + (b + 1) - j)) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
      simp
    rw [← hext, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ec_zero, es_zero, zero_mul, add_zero,
      Nat.sub_zero, show a + (b + 1) = a + 1 + b by omega]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : a + 1 + b - (k + 1) = a + b - k := by omega
    rw [hsub]
  rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ, Nat.cast_add, ec_succ, es_succ]
  ring

private lemma Lfun_step (a b : ℕ) : Lfun (a + 1) b - Lfun a (b + 1) = -Gfun a b := by
  unfold Gfun Lfun
  have h1 :
      ∑ j ∈ Finset.range (a + 1 + 1),
        (Nat.choose (a + 1) j : ℚ) * (ec j * hSeq (a + 1 + b - j) - es j * gSeq (a + 1 + b - j)) =
      hSeq (a + 1 + b) +
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose (a + 1) (k + 1) : ℚ) * (ec (k + 1) * hSeq (a + b - k) - es (k + 1) * gSeq (a + b - k)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ec_zero, es_zero, zero_mul, sub_zero,
      Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : a + 1 + b - (k + 1) = a + b - k := by omega
    rw [hsub]
  have h2 :
      ∑ j ∈ Finset.range (a + 1),
        (Nat.choose a j : ℚ) * (ec j * hSeq (a + (b + 1) - j) - es j * gSeq (a + (b + 1) - j)) =
      hSeq (a + 1 + b) +
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a (k + 1) : ℚ) * (ec (k + 1) * hSeq (a + b - k) - es (k + 1) * gSeq (a + b - k)) := by
    have hext :
        ∑ j ∈ Finset.range (a + 1 + 1),
          (Nat.choose a j : ℚ) * (ec j * hSeq (a + (b + 1) - j) - es j * gSeq (a + (b + 1) - j)) =
        ∑ j ∈ Finset.range (a + 1),
          (Nat.choose a j : ℚ) * (ec j * hSeq (a + (b + 1) - j) - es j * gSeq (a + (b + 1) - j)) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
      simp
    rw [← hext, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ec_zero, es_zero, zero_mul, sub_zero,
      Nat.sub_zero, show a + (b + 1) = a + 1 + b by omega]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : a + 1 + b - (k + 1) = a + b - k := by omega
    rw [hsub]
  rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ, Nat.cast_add, ec_succ, es_succ]
  ring

private lemma Lfun_eq_Gfun : ∀ n a b, a + b = n → Lfun a b = Gfun b a := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rw [Lfun_zero_left, Gfun_zero_right]
  | succ n ihn =>
    intro a
    induction a with
    | zero =>
      intro b _
      rw [Lfun_zero_left, Gfun_zero_right]
    | succ a iha =>
      intro b hab
      have h1 := Lfun_step a b
      have h2 := iha (b + 1) (by omega)
      have h3 := ihn b a (by omega)
      have h4 := Gfun_step b a
      linarith

private lemma Gfun_boustrophedon (a b : ℕ) : Gfun (a + 1) b = Gfun a (b + 1) + Gfun b a := by
  have h1 := Gfun_step a b
  have h2 := Lfun_eq_Gfun (a + b) a b rfl
  linarith

private lemma T_diag_eq_pred (n : ℕ) (hn : 2 ≤ n) : T n n = T n (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change T (m + 2) (m + 2) = T (m + 2) (m + 1)
  rw [T]
  have hsub : m + 1 + 1 - (m + 2) = 0 := by omega
  rw [hsub, T]
  simp

private lemma T_eq_Gfun :
    ∀ n : ℕ, (∀ k ≤ n, (T (n + 2) (k + 1) : ℚ) = (n.factorial : ℚ) * Gfun k (n - k)) ∧
      (T (n + 1) (n + 1) : ℚ) = ((n.factorial : ℚ) ^ 2) * cSeq n := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [T, Gfun_zero_left, gSeq, cSeq_zero]
    · simp [T, cSeq_zero]
  | succ n ih =>
    have hdiag : (T (n + 2) (n + 2) : ℚ) = (((n + 1).factorial : ℚ) ^ 2) * cSeq (n + 1) := by
      rw [T_diag_eq_pred (n + 2) (by omega)]
      have h1 := ih.1 n le_rfl
      simp only [Nat.sub_self, Gfun_zero_right, hSeq_eq] at h1
      rw [show n + 2 - 1 = n + 1 by omega, h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    refine ⟨?_, hdiag⟩
    intro k hk
    induction k with
    | zero =>
      rw [T, hdiag, Gfun_zero_left, gSeq]
      simp only [Nat.sub_zero]
      ring
    | succ k ihk =>
      have hk_le : k ≤ n := by omega
      have hT : T (n + 3) (k + 2) = T (n + 3) (k + 1) + (n + 1) * T (n + 2) (n + 1 - k) := by
        change T ((n + 2) + 1) (k + 2) = _
        rw [T]
        have h1 : n + 2 + 1 - 2 = n + 1 := by omega
        have h2 : n + 2 + 1 - (k + 2) = n + 1 - k := by omega
        rw [h1, h2]
      rw [hT, Nat.cast_add, Nat.cast_mul, ihk (by omega)]
      have hprev := ih.1 (n - k) (by omega)
      have hidx : n - k + 1 = n + 1 - k := by omega
      have hsub2 : n - (n - k) = k := by omega
      rw [hidx, hsub2] at hprev
      rw [hprev, Nat.factorial_succ, Nat.cast_mul]
      have hbou := Gfun_boustrophedon k (n - k)
      have hsub3 : n + 1 - (k + 1) = n - k := by omega
      have hsub4 : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub3, hsub4]
      push_cast
      linear_combination (n + 1 : ℚ) * (n.factorial : ℚ) * hbou.symm

private lemma A386381_eq_cSeq (n : ℕ) :
    (A386381 (n + 1) : ℚ) = ((n.factorial : ℚ) ^ 2) * cSeq n :=
  (T_eq_Gfun n).2

/-!
## Section 2: Even/odd splitting, `wPS = cosPS * uPS`, `tanPS`, and the golden equation
-/

private noncomputable def uPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then cSeq n else 0

private noncomputable def vPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 1 then cSeq n else 0

private noncomputable def Hu : PowerSeries ℚ :=
  (PowerSeries.derivative ℚ) (PowerSeries.X * (PowerSeries.derivative ℚ) uPS)

private noncomputable def Hv : PowerSeries ℚ :=
  (PowerSeries.derivative ℚ) (PowerSeries.X * (PowerSeries.derivative ℚ) vPS)

private lemma pPS_eq_u_add_v : pPS = uPS + vPS := by
  ext n
  rw [map_add, coeff_pPS]
  simp only [uPS, vPS, PowerSeries.coeff_mk]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma HPS_eq_Hu_add_Hv : HPS = Hu + Hv := by
  simp only [HPS, Hu, Hv, pPS_eq_u_add_v, map_add, mul_add]

private lemma coeff_uPS_odd {n : ℕ} (hn : n % 2 = 1) : PowerSeries.coeff n uPS = 0 := by
  simp [uPS, hn]

private lemma coeff_vPS_even {n : ℕ} (hn : n % 2 = 0) : PowerSeries.coeff n vPS = 0 := by
  simp [vPS, hn]

private lemma coeff_Hu_even {n : ℕ} (hn : n % 2 = 0) : PowerSeries.coeff n Hu = 0 := by
  simp only [Hu, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, uPS, PowerSeries.coeff_mk]
  have h1 : (n + 1) % 2 = 1 := by omega
  simp [h1]

private lemma coeff_Hv_odd {n : ℕ} (hn : n % 2 = 1) : PowerSeries.coeff n Hv = 0 := by
  simp only [Hv, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, vPS, PowerSeries.coeff_mk]
  have h0 : (n + 1) % 2 = 0 := by omega
  simp [h0]

private lemma coeff_cosPS_odd {n : ℕ} (hn : n % 2 = 1) : PowerSeries.coeff n cosPS = 0 := by
  simp [cosPS, ec, hn]

private lemma coeff_sinPS_even {n : ℕ} (hn : n % 2 = 0) : PowerSeries.coeff n sinPS = 0 := by
  simp [sinPS, es, hn]

private lemma coeff_mul_zero_of_parity {f g : PowerSeries ℚ} (pf pg : ℕ)
    (hf : ∀ k, k % 2 ≠ pf → PowerSeries.coeff k f = 0)
    (hg : ∀ k, k % 2 ≠ pg → PowerSeries.coeff k g = 0)
    {n : ℕ} (hn : n % 2 ≠ (pf + pg) % 2) :
    PowerSeries.coeff n (f * g) = 0 := by
  rw [coeff_mul_eq_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases h1 : j % 2 = pf
  · have h2 : (n - j) % 2 ≠ pg := by omega
    rw [hg (n - j) h2, mul_zero]
  · rw [hf j h1, zero_mul]

private lemma parity_split {e1 o1 e2 o2 : PowerSeries ℚ}
    (he1 : ∀ n, n % 2 = 1 → PowerSeries.coeff n e1 = 0)
    (ho1 : ∀ n, n % 2 = 0 → PowerSeries.coeff n o1 = 0)
    (he2 : ∀ n, n % 2 = 1 → PowerSeries.coeff n e2 = 0)
    (ho2 : ∀ n, n % 2 = 0 → PowerSeries.coeff n o2 = 0)
    (h : e1 + o1 = e2 + o2) : e1 = e2 ∧ o1 = o2 := by
  constructor <;> ext n
  · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have := congrArg (PowerSeries.coeff n) h
      simp only [map_add, ho1 n hn, ho2 n hn, add_zero] at this
      exact this
    · rw [he1 n hn, he2 n hn]
  · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [ho1 n hn, ho2 n hn]
    · have := congrArg (PowerSeries.coeff n) h
      simp only [map_add, he1 n hn, he2 n hn, zero_add] at this
      exact this

private lemma split_ode_cos :
    cosPS * Hv = uPS + sinPS * vPS ∧ cosPS * Hu = vPS + sinPS * uPS := by
  have h := ode_cos
  rw [HPS_eq_Hu_add_Hv, pPS_eq_u_add_v] at h
  have hre : cosPS * Hv + cosPS * Hu = (uPS + sinPS * vPS) + (vPS + sinPS * uPS) := by
    linear_combination h
  refine parity_split ?_ ?_ ?_ ?_ hre
  · intro n hn
    exact coeff_mul_zero_of_parity 0 0 (fun k hk => coeff_cosPS_odd (by omega))
      (fun k hk => coeff_Hv_odd (by omega)) (by omega)
  · intro n hn
    exact coeff_mul_zero_of_parity 0 1 (fun k hk => coeff_cosPS_odd (by omega))
      (fun k hk => coeff_Hu_even (by omega)) (by omega)
  · intro n hn
    rw [map_add, coeff_uPS_odd hn, zero_add]
    exact coeff_mul_zero_of_parity 1 1 (fun k hk => coeff_sinPS_even (by omega))
      (fun k hk => coeff_vPS_even (by omega)) (by omega)
  · intro n hn
    rw [map_add, coeff_vPS_even hn, zero_add]
    exact coeff_mul_zero_of_parity 1 0 (fun k hk => coeff_sinPS_even (by omega))
      (fun k hk => coeff_uPS_odd (by omega)) (by omega)

private lemma split_ode_one_sub_sin :
    Hv = cosPS * uPS + sinPS * Hu ∧ Hu = cosPS * vPS + sinPS * Hv := by
  have h := ode_one_sub_sin
  rw [HPS_eq_Hu_add_Hv, pPS_eq_u_add_v] at h
  have hre : Hv + Hu = (cosPS * uPS + sinPS * Hu) + (cosPS * vPS + sinPS * Hv) := by
    linear_combination h
  refine parity_split ?_ ?_ ?_ ?_ hre
  · exact fun n hn => coeff_Hv_odd hn
  · exact fun n hn => coeff_Hu_even hn
  · intro n hn
    rw [map_add,
      coeff_mul_zero_of_parity 0 0 (fun k hk => coeff_cosPS_odd (by omega))
        (fun k hk => coeff_uPS_odd (by omega)) (by omega),
      coeff_mul_zero_of_parity 1 1 (fun k hk => coeff_sinPS_even (by omega))
        (fun k hk => coeff_Hu_even (by omega)) (by omega),
      add_zero]
  · intro n hn
    rw [map_add,
      coeff_mul_zero_of_parity 0 1 (fun k hk => coeff_cosPS_odd (by omega))
        (fun k hk => coeff_vPS_even (by omega)) (by omega),
      coeff_mul_zero_of_parity 1 0 (fun k hk => coeff_sinPS_even (by omega))
        (fun k hk => coeff_Hv_odd (by omega)) (by omega),
      add_zero]

private noncomputable def wPS : PowerSeries ℚ := cosPS * uPS
private noncomputable def secPS : PowerSeries ℚ := (isUnit_cosPS.unit⁻¹ : (PowerSeries ℚ)ˣ)
private noncomputable def tanPS : PowerSeries ℚ := sinPS * secPS

private lemma secPS_mul_cosPS : secPS * cosPS = 1 := isUnit_cosPS.unit.inv_val
private lemma cosPS_mul_secPS : cosPS * secPS = 1 := isUnit_cosPS.unit.val_inv

private lemma tanPS_mul_cosPS : tanPS * cosPS = sinPS := by
  rw [tanPS, mul_assoc, secPS_mul_cosPS, mul_one]

private lemma coeff_secPS_odd : ∀ n, n % 2 = 1 → PowerSeries.coeff n secPS = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h0 := congrArg (PowerSeries.coeff n) secPS_mul_cosPS
    rw [PowerSeries.coeff_one, if_neg (by omega), coeff_mul_eq_sum, Finset.sum_range_succ] at h0
    have hrest : ∑ j ∈ Finset.range n, PowerSeries.coeff j secPS * PowerSeries.coeff (n - j) cosPS = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
      · rw [coeff_cosPS_odd (by omega), mul_zero]
      · rw [ih j hjlt hj1, zero_mul]
    rw [hrest, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, cosPS_const, mul_one] at h0
    exact h0

private lemma coeff_tanPS_even {n : ℕ} (hn : n % 2 = 0) : PowerSeries.coeff n tanPS = 0 :=
  coeff_mul_zero_of_parity 1 0 (fun k hk => coeff_sinPS_even (by omega))
    (fun k hk => coeff_secPS_odd k (by omega)) (by omega)

private lemma coeff_wPS_odd {n : ℕ} (hn : n % 2 = 1) : PowerSeries.coeff n wPS = 0 :=
  coeff_mul_zero_of_parity 0 0 (fun k hk => coeff_cosPS_odd (by omega))
    (fun k hk => coeff_uPS_odd (by omega)) (by omega)

private lemma deriv_tanPS : (PowerSeries.derivative ℚ) tanPS = 1 + tanPS ^ 2 := by
  have h1 := congrArg (PowerSeries.derivative ℚ) tanPS_mul_cosPS
  rw [Derivation.leibniz, deriv_cosPS, deriv_sinPS] at h1
  simp only [smul_eq_mul] at h1
  have h2 : (PowerSeries.derivative ℚ) tanPS * cosPS = cosPS + tanPS * sinPS := by
    linear_combination h1
  have h3 := congrArg (· * secPS) h2
  rw [mul_assoc, cosPS_mul_secPS, mul_one, add_mul, cosPS_mul_secPS, mul_assoc, ← tanPS, ← sq] at h3
  exact h3

private noncomputable def tSeq (d : ℕ) : ℚ := PowerSeries.coeff (2 * d - 1) tanPS

private lemma coeff_tanPS_odd (d : ℕ) (_hd : 1 ≤ d) :
    PowerSeries.coeff (2 * d - 1) tanPS = tSeq d := rfl

private lemma tSeq_one : tSeq 1 = 1 := by
  have h0 : PowerSeries.coeff 0 (tanPS ^ 2) = 0 := by
    rw [sq, coeff_mul_eq_sum]
    simp [coeff_tanPS_even (n := 0) rfl]
  have h' := congrArg (PowerSeries.coeff 0) deriv_tanPS
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one, if_pos rfl, h0, add_zero] at h'
  simpa [tSeq] using h'

private lemma coeff_tanPS_sq_even (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.coeff (2 * d) (tanPS ^ 2) = ((2 * d + 1 : ℕ) : ℚ) * tSeq (d + 1) := by
  have h := congrArg (PowerSeries.coeff (2 * d)) deriv_tanPS
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add] at h
  have heq : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  rw [tSeq, heq, ← h]
  push_cast
  ring

private lemma tSeq_rec' (d : ℕ) (hd : 2 ≤ d) :
    ((2 * d - 1 : ℕ) : ℚ) * tSeq d =
      ∑ j ∈ Finset.Ico 1 d, tSeq j * tSeq (d - j) := by
  have h1 := coeff_tanPS_sq_even (d - 1) (by omega)
  have hd1 : d - 1 + 1 = d := by omega
  have h2d : 2 * (d - 1) = 2 * d - 2 := by omega
  have h2d1 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
  rw [hd1, h2d1, h2d] at h1
  rw [← h1, sq, coeff_mul_eq_sum]
  have hfilt :
      ∑ k ∈ Finset.range (2 * d - 2 + 1),
        PowerSeries.coeff k tanPS * PowerSeries.coeff (2 * d - 2 - k) tanPS =
      ∑ k ∈ (Finset.range (2 * d - 2 + 1)).filter (fun k => k % 2 = 1),
        PowerSeries.coeff k tanPS * PowerSeries.coeff (2 * d - 2 - k) tanPS := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [coeff_tanPS_even (by omega), zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_Ico] at hj1 hj2
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(k + 1) / 2, ?_, ?_⟩
    · simp only [Finset.mem_Ico]; omega
    · omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    have hsub : 2 * d - 2 - (2 * j - 1) = 2 * (d - j) - 1 := by omega
    rw [tSeq, tSeq, hsub]

private lemma tSeq_two : tSeq 2 = 1 / 3 := by
  have h := tSeq_rec' 2 (by omega)
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton] at h
  norm_num [tSeq_one] at h
  linarith

private lemma tSeq_three : tSeq 3 = 2 / 15 := by
  have h := tSeq_rec' 3 (by omega)
  rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  norm_num [tSeq_one, tSeq_two] at h
  linarith

private lemma tSeq_four : tSeq 4 = 17 / 315 := by
  have h := tSeq_rec' 4 (by omega)
  rw [show Finset.Ico 1 4 = {1, 2, 3} by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  norm_num [tSeq_one, tSeq_two, tSeq_three] at h
  linarith

/-- Equation (Eq-W): `2 * wPS = (1 + cos2PS) * Hv - sin2PS * vPS`. -/
private lemma two_mul_wPS :
    (2 : PowerSeries ℚ) * wPS = (1 + cos2PS) * Hv - sin2PS * vPS := by
  have hu : uPS = cosPS * Hv - sinPS * vPS := by
    linear_combination -split_ode_cos.1
  calc (2 : PowerSeries ℚ) * wPS
      = (2 : PowerSeries ℚ) * cosPS * (cosPS * Hv - sinPS * vPS) := by rw [wPS, hu]; ring
    _ = ((2 : PowerSeries ℚ) * cosPS ^ 2) * Hv - ((2 : PowerSeries ℚ) * cosPS * sinPS) * vPS := by
        ring
    _ = (1 + cos2PS) * Hv - sin2PS * vPS := by rw [two_mul_cosPS_sq, two_mul_cosPS_sinPS]

/-- Equation (Eq-Hv): `Hv - wPS = tanPS * vPS + tanPS ^ 2 * wPS`. -/
private lemma Hv_sub_wPS : Hv - wPS = tanPS * vPS + tanPS ^ 2 * wPS := by
  have h1 := split_ode_one_sub_sin.1
  have h2 := congrArg (tanPS * ·) split_ode_cos.2
  rw [← mul_assoc, tanPS_mul_cosPS] at h2
  have h3 : tanPS * (sinPS * uPS) = tanPS ^ 2 * wPS := by
    rw [wPS, ← tanPS_mul_cosPS]; ring
  calc Hv - wPS
      = sinPS * Hu := by rw [wPS]; linear_combination h1
    _ = tanPS * (vPS + sinPS * uPS) := h2
    _ = tanPS * vPS + tanPS ^ 2 * wPS := by rw [mul_add, h3]

/-- Equation (Eq-v): `vPS = (X * wPS')' + 2 * X * tanPS * wPS' + X * (1 + 2 * tanPS ^ 2) * wPS`. -/
private lemma vPS_golden :
    vPS = (PowerSeries.derivative ℚ) (PowerSeries.X * (PowerSeries.derivative ℚ) wPS) +
      (2 : PowerSeries ℚ) * PowerSeries.X * tanPS * (PowerSeries.derivative ℚ) wPS +
      PowerSeries.X * (1 + (2 : PowerSeries ℚ) * tanPS ^ 2) * wPS := by
  have hd1 := congrArg (PowerSeries.derivative ℚ) (show cosPS * uPS = wPS from rfl)
  rw [Derivation.leibniz, deriv_cosPS] at hd1
  simp only [smul_eq_mul] at hd1
  have hcu' : cosPS * (PowerSeries.derivative ℚ) uPS = (PowerSeries.derivative ℚ) wPS + tanPS * wPS := by
    have hsin : sinPS * uPS = tanPS * wPS := by rw [wPS, ← tanPS_mul_cosPS]; ring
    linear_combination hd1 + hsin
  have hcxu' : cosPS * (PowerSeries.X * (PowerSeries.derivative ℚ) uPS) =
      PowerSeries.X * (PowerSeries.derivative ℚ) wPS + PowerSeries.X * tanPS * wPS := by
    calc cosPS * (PowerSeries.X * (PowerSeries.derivative ℚ) uPS)
        = PowerSeries.X * (cosPS * (PowerSeries.derivative ℚ) uPS) := by ring
      _ = PowerSeries.X * ((PowerSeries.derivative ℚ) wPS + tanPS * wPS) := by rw [hcu']
      _ = PowerSeries.X * (PowerSeries.derivative ℚ) wPS + PowerSeries.X * tanPS * wPS := by ring
  have hd2 := congrArg (PowerSeries.derivative ℚ) hcxu'
  rw [Derivation.leibniz, deriv_cosPS, map_add,
    show PowerSeries.X * tanPS * wPS = PowerSeries.X * (tanPS * wPS) by ring,
    Derivation.leibniz (a := PowerSeries.X) (b := tanPS * wPS),
    Derivation.leibniz (a := tanPS) (b := wPS),
    PowerSeries.derivative_X, deriv_tanPS] at hd2
  simp only [smul_eq_mul] at hd2
  have hsin_xu' : sinPS * (PowerSeries.X * (PowerSeries.derivative ℚ) uPS) =
      tanPS * (PowerSeries.X * (PowerSeries.derivative ℚ) wPS + PowerSeries.X * tanPS * wPS) := by
    calc sinPS * (PowerSeries.X * (PowerSeries.derivative ℚ) uPS)
        = tanPS * (cosPS * (PowerSeries.X * (PowerSeries.derivative ℚ) uPS)) := by
            rw [← mul_assoc tanPS cosPS, tanPS_mul_cosPS]
      _ = tanPS * (PowerSeries.X * (PowerSeries.derivative ℚ) wPS + PowerSeries.X * tanPS * wPS) := by
            rw [hcxu']
  have hcos_Hu : cosPS * Hu = vPS + tanPS * wPS := by
    have h := split_ode_cos.2
    have hsin : sinPS * uPS = tanPS * wPS := by rw [wPS, ← tanPS_mul_cosPS]; ring
    linear_combination h + hsin
  have hHu_def : (PowerSeries.derivative ℚ) (PowerSeries.X * (PowerSeries.derivative ℚ) uPS) = Hu := rfl
  rw [hHu_def] at hd2
  linear_combination -hcos_Hu + hd2 + hsin_xu'

/-!
## Section 3: Elementary 2-adic toolkit (`Div2k`), Legendre/Kummer bounds, and `tSeq` integrality
-/

private def Div2k (k : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, Odd b ∧ x = ((2 : ℚ) ^ k) * (a : ℚ) / (b : ℚ)

private lemma Div2k.zero (k : ℕ) : Div2k k 0 :=
  ⟨0, 1, ⟨0, rfl⟩, by simp⟩

private lemma Div2k.of_int (a : ℤ) : Div2k 0 (a : ℚ) :=
  ⟨a, 1, ⟨0, rfl⟩, by simp⟩

private lemma Div2k.of_nat (a : ℕ) : Div2k 0 (a : ℚ) :=
  ⟨a, 1, ⟨0, rfl⟩, by simp⟩

private lemma Div2k.mono {k m : ℕ} {x : ℚ} (h : Div2k k x) (hm : m ≤ k) : Div2k m x := by
  rcases h with ⟨a, b, hb, hx⟩
  refine ⟨2 ^ (k - m) * a, b, hb, ?_⟩
  rw [hx, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc, ← pow_add,
    Nat.add_sub_of_le hm]

private lemma Div2k.add {k : ℕ} {x y : ℚ} (hx : Div2k k x) (hy : Div2k k y) :
    Div2k k (x + y) := by
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  have h1 : (b1 : ℚ) ≠ 0 := by rcases hb1 with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
  have h2 : (b2 : ℚ) ≠ 0 := by rcases hb2 with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, hb1.mul hb2, ?_⟩
  push_cast
  field_simp

private lemma Div2k.neg {k : ℕ} {x : ℚ} (hx : Div2k k x) : Div2k k (-x) := by
  rcases hx with ⟨a, b, hb, rfl⟩
  refine ⟨-a, b, hb, ?_⟩
  push_cast
  ring

private lemma Div2k.sub {k : ℕ} {x y : ℚ} (hx : Div2k k x) (hy : Div2k k y) :
    Div2k k (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

private lemma Div2k.mul {k1 k2 : ℕ} {x y : ℚ} (hx : Div2k k1 x) (hy : Div2k k2 y) :
    Div2k (k1 + k2) (x * y) := by
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, hb1.mul hb2, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma Div2k.div_odd_int {k : ℕ} {x : ℚ} {d : ℤ} (hx : Div2k k x) (hd : Odd d) :
    Div2k k (x / (d : ℚ)) := by
  rcases hx with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul hd, ?_⟩
  push_cast
  ring

private lemma Div2k.sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} {k : ℕ}
    (hf : ∀ i ∈ s, Div2k k (f i)) : Div2k k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Div2k.zero k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma Div2k.of_dvd_nat {k n : ℕ} (h : 2 ^ k ∣ n) : Div2k k (n : ℚ) := by
  rcases h with ⟨q, rfl⟩
  refine ⟨q, 1, ⟨0, rfl⟩, ?_⟩
  push_cast
  ring

private lemma Div2k.of_dvd_int {k : ℕ} {n : ℤ} (h : (2 : ℤ) ^ k ∣ n) : Div2k k (n : ℚ) := by
  rcases h with ⟨q, rfl⟩
  refine ⟨q, 1, ⟨0, rfl⟩, ?_⟩
  push_cast
  ring

private lemma Div2k.dvd_nat_of_div {k n : ℕ} (h : Div2k 0 ((n : ℚ) / (2 : ℚ) ^ k)) :
    2 ^ k ∣ n := by
  rcases h with ⟨a, b, hb, hq⟩
  have hb0 : (b : ℚ) ≠ 0 := by rcases hb with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
  have h20 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  have heq : ((n : ℤ) * b : ℚ) = ((2 : ℤ) ^ k * a : ℚ) := by
    have h1 := congrArg (· * ((2 : ℚ) ^ k * (b : ℚ))) hq
    field_simp at h1
    push_cast
    linarith
  have hint : (n : ℤ) * b = (2 : ℤ) ^ k * a := by exact_mod_cast heq
  have hdvd_int : ((2 : ℤ) ^ k) ∣ (n : ℤ) * b := ⟨a, hint⟩
  have hcop : IsCoprime ((2 : ℤ) ^ k) b := by
    apply IsCoprime.pow_left
    rcases hb with ⟨t, rfl⟩
    exact ⟨-t, 1, by ring⟩
  have hdvd_n : ((2 : ℤ) ^ k) ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_right hdvd_int
  exact_mod_cast hdvd_n

private lemma Div2k.mod_eq_of_sub {k : ℕ} {n : ℕ} {r : ℤ}
    (h : Div2k k ((n : ℚ) - (r : ℚ))) : (n : ℤ) % (2 : ℤ) ^ k = r % (2 : ℤ) ^ k := by
  rcases h with ⟨a, b, hb, hq⟩
  have hb0 : (b : ℚ) ≠ 0 := by rcases hb with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
  have heq : (((n : ℤ) - r) * b : ℚ) = ((2 : ℤ) ^ k * a : ℚ) := by
    have h1 := congrArg (· * (b : ℚ)) hq
    field_simp at h1
    push_cast
    linarith
  have hint : ((n : ℤ) - r) * b = (2 : ℤ) ^ k * a := by exact_mod_cast heq
  have hcop : IsCoprime ((2 : ℤ) ^ k) b := by
    apply IsCoprime.pow_left
    rcases hb with ⟨t, rfl⟩
    exact ⟨-t, 1, by ring⟩
  have hdvd : ((2 : ℤ) ^ k) ∣ ((n : ℤ) - r) := hcop.dvd_of_dvd_mul_right ⟨a, hint⟩
  rcases hdvd with ⟨q, hq'⟩
  have : (n : ℤ) = r + (2 : ℤ) ^ k * q := by linarith
  rw [this, Int.add_mul_emod_self_left]

private lemma Div2k.cong_mul {k : ℕ} {c1 c2 x1 x2 : ℚ}
    (hc0 : Div2k 0 c1) (hx0 : Div2k 0 x2)
    (hc : Div2k k (c1 - c2)) (hx : Div2k k (x1 - x2)) :
    Div2k k (c1 * x1 - c2 * x2) := by
  have heq : c1 * x1 - c2 * x2 = c1 * (x1 - x2) + (c1 - c2) * x2 := by ring
  rw [heq]
  have h1 : Div2k k (c1 * (x1 - x2)) := by simpa using hc0.mul hx
  have h2 : Div2k k ((c1 - c2) * x2) := by simpa using hc.mul hx0
  exact h1.add h2

private lemma tSeq_div2k0 : ∀ d : ℕ, 1 ≤ d → Div2k 0 (tSeq d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hd1 : d = 1
    · subst hd1; rw [tSeq_one]; exact Div2k.of_nat 1
    · have hd2 : 2 ≤ d := by omega
      have hrec := tSeq_rec' d hd2
      have hsum : Div2k 0 (∑ j ∈ Finset.Ico 1 d, tSeq j * tSeq (d - j)) := by
        apply Div2k.sum
        intro j hj
        simp only [Finset.mem_Ico] at hj
        exact (ih j hj.2 hj.1).mul (ih (d - j) (by omega) (by omega))
      have hodd : Odd ((2 * d - 1 : ℕ) : ℤ) := ⟨(d - 1 : ℕ), by omega⟩
      have hdiv := hsum.div_odd_int hodd
      have hne : (((2 * d - 1 : ℕ) : ℚ)) ≠ 0 := by
        have : 1 ≤ 2 * d - 1 := by omega
        positivity
      have heq : tSeq d = (∑ j ∈ Finset.Ico 1 d, tSeq j * tSeq (d - j)) /
          (((2 * d - 1 : ℕ) : ℤ) : ℚ) := by
        push_cast
        rw [← hrec]
        field_simp
      rw [heq]
      exact hdiv

private def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_two_mul_add (n r : ℕ) (hr : r < 2) : s2 (2 * n + r) = s2 n + r := by
  unfold s2
  by_cases hn : n = 0
  · subst hn
    interval_cases r <;> simp
  · have hpos : 0 < 2 * n + r := by omega
    have hdig : Nat.digits 2 (2 * n + r) = r :: Nat.digits 2 n := by
      rw [Nat.digits_def' (by omega) hpos]
      have hmod : (2 * n + r) % 2 = r := by omega
      have hdiv : (2 * n + r) / 2 = n := by omega
      rw [hmod, hdiv]
    rw [hdig, List.sum_cons, add_comm]

private lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  simpa using s2_two_mul_add n 0 (by omega)

private lemma s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 :=
  s2_two_mul_add n 1 (by omega)

private lemma s2_pow_mul_add (k a b : ℕ) (hb : b < 2 ^ k) :
    s2 (2 ^ k * a + b) = s2 a + s2 b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [s2_zero]
  | succ k ih =>
    have hbdiv : b / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have h1 : 2 ^ (k + 1) * a + b = 2 * (2 ^ k * a + b / 2) + b % 2 := by
      have hpow : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by rw [pow_succ]; ring
      omega
    have h2 : b = 2 * (b / 2) + b % 2 := by omega
    rw [h1, s2_two_mul_add _ _ (Nat.mod_lt b (by omega)), ih a (b / 2) hbdiv]
    conv_rhs => rw [h2, s2_two_mul_add _ _ (Nat.mod_lt b (by omega))]
    omega

private lemma s2_pow_sub_one (k : ℕ) : s2 (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [s2_zero]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h1 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [h1, s2_two_mul_add_one, ih]

private lemma s2_succ_le (x : ℕ) : s2 (x + 1) ≤ s2 x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ihx =>
    by_cases hx : x = 0
    · subst hx; decide
    · rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
      · have hx' : x = 2 * (x / 2) := by omega
        have hx1' : x + 1 = 2 * (x / 2) + 1 := by omega
        rw [hx1', s2_two_mul_add_one]
        conv_rhs => rw [hx', s2_two_mul]
      · have hx' : x = 2 * (x / 2) + 1 := by omega
        have hx1' : x + 1 = 2 * (x / 2 + 1) := by omega
        rw [hx1', s2_two_mul]
        conv_rhs => rw [hx', s2_two_mul_add_one]
        have := ihx (x / 2) (Nat.div_lt_self (by omega) (by omega))
        omega

private lemma s2_add_le (a b : ℕ) : s2 (a + b) ≤ s2 a + s2 b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; simp [s2_zero]
    · have ha_lt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have ha_eq : a = 2 * (a / 2) + a % 2 := by omega
      have hb_eq : b = 2 * (b / 2) + b % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · have h1 : a + b = 2 * (a / 2 + b / 2) := by omega
        rw [h1, s2_two_mul]
        conv_rhs => rw [ha_eq, hb_eq, ha0, hb0, add_zero, add_zero, s2_two_mul, s2_two_mul]
        exact ih (a / 2) ha_lt (b / 2)
      · have h1 : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        rw [h1, s2_two_mul_add_one]
        conv_rhs => rw [ha_eq, hb_eq, ha0, hb1, add_zero, s2_two_mul, s2_two_mul_add_one]
        have := ih (a / 2) ha_lt (b / 2); omega
      · have h1 : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        rw [h1, s2_two_mul_add_one]
        conv_rhs => rw [ha_eq, hb_eq, ha1, hb0, add_zero, s2_two_mul_add_one, s2_two_mul]
        have := ih (a / 2) ha_lt (b / 2); omega
      · have h1 : a + b = 2 * (a / 2 + (b / 2 + 1)) := by omega
        rw [h1, s2_two_mul]
        conv_rhs => rw [ha_eq, hb_eq, ha1, hb1, s2_two_mul_add_one, s2_two_mul_add_one]
        have hle := ih (a / 2) ha_lt (b / 2 + 1)
        have hle1 := s2_succ_le (b / 2)
        omega

private lemma s2_le (n : ℕ) : s2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [s2_zero]
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have heq : n = 2 * (n / 2) + n % 2 := by omega
      conv_lhs => rw [heq]
      rw [s2_two_mul_add _ _ (Nat.mod_lt n (by omega))]
      have := ih (n / 2) hlt
      omega

private lemma s2_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ s2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have heq : n = 2 * (n / 2) := by omega
      rw [heq, s2_two_mul]
      exact ih (n / 2) (Nat.div_lt_self (by omega) (by omega)) (by omega)
    · have heq : n = 2 * (n / 2) + 1 := by omega
      rw [heq, s2_two_mul_add_one]
      omega

private lemma d_sub_s2_ge_three {d : ℕ} (hd : 4 ≤ d) : 3 ≤ d - s2 d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h8 : d < 8
    · interval_cases d <;> decide
    · have heq : d = 2 * (d / 2) + d % 2 := by omega
      have h1 : s2 d = s2 (d / 2) + d % 2 := by
        conv_lhs => rw [heq]
        exact s2_two_mul_add _ _ (Nat.mod_lt d (by omega))
      have h2 := s2_le (d / 2)
      omega

private lemma padicValNat_two_factorial (n : ℕ) : padicValNat 2 (n.factorial) = n - s2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  simpa [s2] using h

private lemma two_pow_dvd_factorial (n : ℕ) : 2 ^ (n - s2 n) ∣ n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero n), padicValNat_two_factorial]

private lemma s2_two_mul_sub_one {d : ℕ} (hd : 1 ≤ d) :
    s2 (2 * d - 1) = s2 d + padicValNat 2 d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 d
  have hdvd : 2 ^ v ∣ d := pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu⟩
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have : u = 0 := by omega
    subst this
    simp at hu
    omega
  have hu_odd : u % 2 = 1 := by
    by_contra hev
    have h2u : 2 ∣ u := by omega
    rcases h2u with ⟨u', rfl⟩
    have hdiv : 2 ^ (v + 1) ∣ d := ⟨u', by rw [hu]; ring⟩
    have hle := (padicValNat_dvd_iff_le (by omega : d ≠ 0)).mp hdiv
    omega
  have h1 : 2 * d - 1 = 2 ^ (v + 1) * (u - 1) + (2 ^ (v + 1) - 1) := by
    have hpow : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow
    have h2 : 2 * d = 2 ^ (v + 1) * u := by rw [hu]; ring
    have h3 : 2 ^ (v + 1) * u = 2 ^ (v + 1) * (u - 1) + 2 ^ (v + 1) := by
      calc 2 ^ (v + 1) * u = 2 ^ (v + 1) * ((u - 1) + 1) := by congr 1; omega
        _ = 2 ^ (v + 1) * (u - 1) + 2 ^ (v + 1) := by ring
    omega
  rw [h1, s2_pow_mul_add (v + 1) (u - 1) (2 ^ (v + 1) - 1) (by
    have := Nat.one_le_two_pow (n := v + 1); omega), s2_pow_sub_one]
  have hu_s2 : s2 u = s2 (u - 1) + 1 := by
    have h2 : u = 2 * (u / 2) + 1 := by omega
    have h3 : u - 1 = 2 * (u / 2) := by omega
    conv_lhs => rw [h2]
    rw [s2_two_mul_add_one, h3, s2_two_mul]
  have hd_s2 : s2 d = s2 u := by
    rw [hu, show 2 ^ v * u = 2 ^ v * u + 0 by omega,
      s2_pow_mul_add v u 0 (Nat.one_le_two_pow), s2_zero, add_zero]
  omega

private lemma two_pow_dvd_choose_odd {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    2 ^ (padicValNat 2 d + 1) ∣ Nat.choose (2 * m) (2 * d - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hch_pos : Nat.choose (2 * m) (2 * d - 1) ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (by omega))
  rw [padicValNat_dvd_iff_le hch_pos]
  have hmul := Nat.choose_mul_factorial_mul_factorial (show 2 * d - 1 ≤ 2 * m by omega)
  have hv := congrArg (padicValNat 2) hmul
  rw [padicValNat.mul (mul_ne_zero hch_pos (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hch_pos (Nat.factorial_ne_zero _),
    padicValNat_two_factorial, padicValNat_two_factorial, padicValNat_two_factorial] at hv
  -- Goal: padicValNat 2 d + 1 <= s2 (2*d - 1) + s2 (2*m - (2*d - 1)) - s2 (2*m)
  set v := padicValNat 2 d
  have hdvd : 2 ^ v ∣ d := pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu⟩
  have hu_pos : 1 ≤ u := by
    by_contra h0; have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hu; omega
  have hb_odd : (2 * m - (2 * d - 1)) % 2 = 1 := by omega
  set b := 2 * m - (2 * d - 1)
  set q := b / 2 ^ (v + 1)
  set r := b % 2 ^ (v + 1)
  have hr_lt : r < 2 ^ (v + 1) := Nat.mod_lt b (by positivity)
  have hr_odd : r % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ (v + 1) := ⟨2 ^ v, by ring⟩
    rcases h2dvd with ⟨c, hc⟩
    have hb_eq : b = 2 * (c * q) + r := by
      have h' : b = 2 ^ (v + 1) * q + r := (Nat.div_add_mod b (2 ^ (v + 1))).symm
      rw [hc, mul_assoc] at h'; exact h'
    omega
  have hr_pos : 1 ≤ r := by omega
  have h2d1 : 2 * d - 1 = 2 ^ (v + 1) * (u - 1) + (2 ^ (v + 1) - 1) := by
    have hpow : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow
    have h2 : 2 * d = 2 ^ (v + 1) * u := by rw [hu]; ring
    have h3 : 2 ^ (v + 1) * u = 2 ^ (v + 1) * (u - 1) + 2 ^ (v + 1) := by
      calc 2 ^ (v + 1) * u = 2 ^ (v + 1) * ((u - 1) + 1) := by congr 1; omega
        _ = 2 ^ (v + 1) * (u - 1) + 2 ^ (v + 1) := by ring
    omega
  have hb_eq : b = 2 ^ (v + 1) * q + r := (Nat.div_add_mod b (2 ^ (v + 1))).symm
  have h2m_eq : 2 * m = 2 ^ (v + 1) * (u + q) + (r - 1) := by
    have hsum : 2 * m = (2 * d - 1) + b := by omega
    have hpow : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow
    have hmul' : 2 ^ (v + 1) * (u + q) = 2 ^ (v + 1) * (u - 1) + 2 ^ (v + 1) * q + 2 ^ (v + 1) := by
      calc 2 ^ (v + 1) * (u + q)
          = 2 ^ (v + 1) * ((u - 1) + q + 1) := by congr 1; omega
        _ = 2 ^ (v + 1) * (u - 1) + 2 ^ (v + 1) * q + 2 ^ (v + 1) := by ring
    omega
  have hs_2d1 : s2 (2 * d - 1) = s2 (u - 1) + (v + 1) := by
    rw [h2d1, s2_pow_mul_add _ _ _ (by have := Nat.one_le_two_pow (n := v + 1); omega),
      s2_pow_sub_one]
  have hs_b : s2 b = s2 q + s2 r := by
    conv_lhs => rw [hb_eq]
    exact s2_pow_mul_add (v + 1) q r hr_lt
  have hs_2m : s2 (2 * m) = s2 (u + q) + s2 (r - 1) := by
    conv_lhs => rw [h2m_eq]
    exact s2_pow_mul_add (v + 1) (u + q) (r - 1) (by omega)
  have hs_r : s2 r = s2 (r - 1) + 1 := by
    have h1 : r = 2 * (r / 2) + 1 := by omega
    have h2 : r - 1 = 2 * (r / 2) := by omega
    conv_lhs => rw [h1]
    rw [s2_two_mul_add_one, h2, s2_two_mul]
  have hs_uq : s2 (u + q) ≤ s2 (u - 1) + s2 q + 1 := by
    have h1 : u + q = (u - 1) + (q + 1) := by omega
    rw [h1]
    have h2 := s2_add_le (u - 1) (q + 1)
    have h3 := s2_succ_le q
    omega
  have hle1 := s2_le (2 * d - 1)
  have hle2 := s2_le b
  have hle3 := s2_le (2 * m)
  omega

/-!
## Section 4: Mutual 2-adic integral recurrence and exact period-16 tables for `W(m)` and `B(m)`
-/

private def Bseq (m : ℕ) : ℚ := (A386381 (2 * m + 2) : ℚ) / (2 : ℚ) ^ (2 * m)

private noncomputable def Wseq (m : ℕ) : ℚ :=
  (((2 * m).factorial : ℚ) ^ 2 / (2 : ℚ) ^ (2 * m)) * PowerSeries.coeff (2 * m) wPS

private noncomputable def Yseq (m : ℕ) : ℚ := Bseq m - Wseq m

private lemma coeff_vPS_eq_Bseq (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) vPS =
      (2 : ℚ) ^ (2 * k) / (((2 * k + 1).factorial : ℚ) ^ 2) * Bseq k := by
  have hA := A386381_eq_cSeq (2 * k + 1)
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp only [vPS, PowerSeries.coeff_mk, hmod, ↓reduceIte, Bseq]
  have h1 : (((2 * k + 1).factorial : ℚ) ^ 2) ≠ 0 := by positivity
  have h2 : ((2 : ℚ) ^ (2 * k)) ≠ 0 := by positivity
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at hA
  rw [hA]
  field_simp

private lemma coeff_Hv_eq_Bseq (k : ℕ) :
    PowerSeries.coeff (2 * k) Hv =
      (2 : ℚ) ^ (2 * k) / (((2 * k).factorial : ℚ) ^ 2) * Bseq k := by
  simp only [Hv, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, coeff_vPS_eq_Bseq,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((2 * k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (((2 * k).factorial : ℚ) ^ 2) ≠ 0 := by positivity
  field_simp

private lemma coeff_wPS_eq_Wseq (k : ℕ) :
    PowerSeries.coeff (2 * k) wPS =
      (2 : ℚ) ^ (2 * k) / (((2 * k).factorial : ℚ) ^ 2) * Wseq k := by
  simp only [Wseq]
  have h1 : (((2 * k).factorial : ℚ) ^ 2) ≠ 0 := by positivity
  have h2 : ((2 : ℚ) ^ (2 * k)) ≠ 0 := by positivity
  field_simp

private def y1Coeff (m r : ℕ) : ℚ :=
  -((-1 : ℚ) ^ r) * ((Nat.choose (2 * m) (2 * r) : ℚ) ^ 2) * ((2 * r).factorial : ℚ) / 2

private def y2Coeff (m r : ℕ) : ℚ :=
  ((-1 : ℚ) ^ r) * ((Nat.choose (2 * m) (2 * r + 1) : ℚ) ^ 2) * ((2 * r + 1).factorial : ℚ) / 4

private lemma Yseq_eq_sum (m : ℕ) :
    Yseq m =
      (∑ r ∈ Finset.Ico 1 (m + 1), y1Coeff m r * Bseq (m - r)) +
      (∑ r ∈ Finset.range m, y2Coeff m r * Bseq (m - 1 - r)) := by
  have h := congrArg (PowerSeries.coeff (2 * m)) two_mul_wPS
  rw [show (2 : PowerSeries ℚ) * wPS = PowerSeries.C 2 * wPS by rw [map_ofNat],
    PowerSeries.coeff_C_mul, map_sub, add_mul, one_mul, map_add,
    coeff_wPS_eq_Wseq, coeff_Hv_eq_Bseq,
    coeff_mul_eq_sum, coeff_mul_eq_sum] at h
  -- Filter first sum to even indices j = 2*r
  have hsum1 :
      ∑ j ∈ Finset.range (2 * m + 1),
        PowerSeries.coeff j cos2PS * PowerSeries.coeff (2 * m - j) Hv =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ r * (2 : ℚ) ^ (2 * r) / ((2 * r).factorial : ℚ)) *
        ((2 : ℚ) ^ (2 * (m - r)) / (((2 * (m - r)).factorial : ℚ) ^ 2) * Bseq (m - r)) := by
    have hf :
        ∑ j ∈ Finset.range (2 * m + 1),
          PowerSeries.coeff j cos2PS * PowerSeries.coeff (2 * m - j) Hv =
        ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 0),
          PowerSeries.coeff j cos2PS * PowerSeries.coeff (2 * m - j) Hv := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · simp [cos2PS, ec, hj]
    rw [hf]
    symm
    refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro r1 _ r2 _ heq; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j / 2, by simp; omega, by omega⟩
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub : 2 * m - 2 * r = 2 * (m - r) := by omega
      rw [hsub, coeff_Hv_eq_Bseq]
      simp [cos2PS, ec]
  -- Filter second sum to odd indices j = 2*r + 1
  have hsum2 :
      ∑ j ∈ Finset.range (2 * m + 1),
        PowerSeries.coeff j sin2PS * PowerSeries.coeff (2 * m - j) vPS =
      ∑ r ∈ Finset.range m,
        ((-1 : ℚ) ^ r * (2 : ℚ) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℚ)) *
        ((2 : ℚ) ^ (2 * (m - 1 - r)) / (((2 * (m - 1 - r) + 1).factorial : ℚ) ^ 2) *
          Bseq (m - 1 - r)) := by
    have hf :
        ∑ j ∈ Finset.range (2 * m + 1),
          PowerSeries.coeff j sin2PS * PowerSeries.coeff (2 * m - j) vPS =
        ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 1),
          PowerSeries.coeff j sin2PS * PowerSeries.coeff (2 * m - j) vPS := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · simp [sin2PS, es, hj]
    rw [hf]
    symm
    refine Finset.sum_bij (fun r _ => 2 * r + 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro r1 _ r2 _ heq; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j / 2, by simp; omega, by omega⟩
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub : 2 * m - (2 * r + 1) = 2 * (m - 1 - r) + 1 := by omega
      rw [hsub, coeff_vPS_eq_Bseq]
      have hdiv : (2 * r + 1) / 2 = r := by omega
      have hmod : (2 * r + 1) % 2 = 1 := by omega
      simp [sin2PS, es, hdiv, hmod]
  rw [hsum1, hsum2, Finset.sum_range_succ'] at h
  simp only [pow_zero, mul_one, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Nat.sub_zero] at h
  -- Multiply h by ((2*m)!)^2 / (2 * 2^(2*m))
  set scale : ℚ := (((2 * m).factorial : ℚ) ^ 2) / (2 * (2 : ℚ) ^ (2 * m))
  have hsc : scale * ((2 : ℚ) ^ (2 * m) / (((2 * m).factorial : ℚ) ^ 2)) = 1 / 2 := by
    simp only [scale]
    have h1 : (((2 * m).factorial : ℚ) ^ 2) ≠ 0 := by positivity
    have h2 : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
    field_simp
  have hm := congrArg (scale * ·) h
  have hW : scale * (2 * ((2 : ℚ) ^ (2 * m) / (((2 * m).factorial : ℚ) ^ 2) * Wseq m)) = Wseq m := by
    calc scale * (2 * ((2 : ℚ) ^ (2 * m) / (((2 * m).factorial : ℚ) ^ 2) * Wseq m))
        = 2 * (scale * ((2 : ℚ) ^ (2 * m) / (((2 * m).factorial : ℚ) ^ 2))) * Wseq m := by ring
      _ = 2 * (1 / 2) * Wseq m := by rw [hsc]
      _ = Wseq m := by ring
  have hB : scale * ((2 : ℚ) ^ (2 * m) / (((2 * m).factorial : ℚ) ^ 2) * Bseq m) = (1 / 2) * Bseq m := by
    rw [← mul_assoc, hsc]
  rw [hW, mul_sub, mul_add, mul_add, hB] at hm
  have hY : Yseq m =
      -(scale * ∑ x ∈ Finset.range m,
          ((-1 : ℚ) ^ (x + 1) * (2 : ℚ) ^ (2 * (x + 1)) / ((2 * (x + 1)).factorial : ℚ)) *
          ((2 : ℚ) ^ (2 * (m - (x + 1))) / (((2 * (m - (x + 1))).factorial : ℚ) ^ 2) *
            Bseq (m - (x + 1)))) +
      (scale * ∑ r ∈ Finset.range m,
          ((-1 : ℚ) ^ r * (2 : ℚ) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℚ)) *
          ((2 : ℚ) ^ (2 * (m - 1 - r)) / (((2 * (m - 1 - r) + 1).factorial : ℚ) ^ 2) *
            Bseq (m - 1 - r))) := by
    unfold Yseq
    linarith
  rw [hY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Ico]; omega
    · intro x1 _ x2 _ heq; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr
      exact ⟨r - 1, by simp; omega, by omega⟩
    · intro x hx
      simp only [Finset.mem_range] at hx
      set r := x + 1
      have hrm : r ≤ m := by omega
      have hch : ((2 * m).factorial : ℚ) =
          (Nat.choose (2 * m) (2 * r) : ℚ) * ((2 * r).factorial : ℚ) *
          ((2 * (m - r)).factorial : ℚ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * m by omega)
        have hsub : 2 * m - 2 * r = 2 * (m - r) := by omega
        rw [hsub] at hc
        exact_mod_cast hc.symm
      have hpow : (2 : ℚ) ^ (2 * r) * (2 : ℚ) ^ (2 * (m - r)) = (2 : ℚ) ^ (2 * m) := by
        rw [← pow_add]; congr 1; omega
      have h1 : ((2 * r).factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((2 * (m - r)).factorial : ℚ) ≠ 0 := by positivity
      have h3 : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
      simp only [scale, y1Coeff]
      rw [hch]
      calc -(((Nat.choose (2 * m) (2 * r) : ℚ) * ((2 * r).factorial : ℚ) *
              ((2 * (m - r)).factorial : ℚ)) ^ 2 / (2 * (2 : ℚ) ^ (2 * m)) *
            ((-1 : ℚ) ^ r * (2 : ℚ) ^ (2 * r) / ((2 * r).factorial : ℚ) *
              ((2 : ℚ) ^ (2 * (m - r)) / ((2 * (m - r)).factorial : ℚ) ^ 2 * Bseq (m - r))))
          = -((-1 : ℚ) ^ r) * (Nat.choose (2 * m) (2 * r) : ℚ) ^ 2 * ((2 * r).factorial : ℚ) *
              ((2 : ℚ) ^ (2 * r) * (2 : ℚ) ^ (2 * (m - r))) / (2 * (2 : ℚ) ^ (2 * m)) *
              Bseq (m - r) := by field_simp
        _ = -((-1 : ℚ) ^ r) * (Nat.choose (2 * m) (2 * r) : ℚ) ^ 2 * ((2 * r).factorial : ℚ) / 2 *
              Bseq (m - r) := by rw [hpow]; field_simp
  · refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hch : ((2 * m).factorial : ℚ) =
        (Nat.choose (2 * m) (2 * r + 1) : ℚ) * ((2 * r + 1).factorial : ℚ) *
        ((2 * (m - 1 - r) + 1).factorial : ℚ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * r + 1 ≤ 2 * m by omega)
      have hsub : 2 * m - (2 * r + 1) = 2 * (m - 1 - r) + 1 := by omega
      rw [hsub] at hc
      exact_mod_cast hc.symm
    have hpow : (2 : ℚ) ^ (2 * r + 1) * (2 : ℚ) ^ (2 * (m - 1 - r)) * 2 = (2 : ℚ) ^ (2 * m) := by
      calc (2 : ℚ) ^ (2 * r + 1) * (2 : ℚ) ^ (2 * (m - 1 - r)) * 2
          = (2 : ℚ) ^ (2 * r + 1 + 2 * (m - 1 - r) + 1) := by rw [← pow_add, ← pow_succ]
        _ = (2 : ℚ) ^ (2 * m) := by congr 1; omega
    have h1 : ((2 * r + 1).factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * (m - 1 - r) + 1).factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
    simp only [scale, y2Coeff]
    rw [hch]
    calc ((Nat.choose (2 * m) (2 * r + 1) : ℚ) * ((2 * r + 1).factorial : ℚ) *
            ((2 * (m - 1 - r) + 1).factorial : ℚ)) ^ 2 / (2 * (2 : ℚ) ^ (2 * m)) *
          ((-1 : ℚ) ^ r * (2 : ℚ) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℚ) *
            ((2 : ℚ) ^ (2 * (m - 1 - r)) / ((2 * (m - 1 - r) + 1).factorial : ℚ) ^ 2 *
              Bseq (m - 1 - r)))
        = ((-1 : ℚ) ^ r) * (Nat.choose (2 * m) (2 * r + 1) : ℚ) ^ 2 * ((2 * r + 1).factorial : ℚ) *
            ((2 : ℚ) ^ (2 * r + 1) * (2 : ℚ) ^ (2 * (m - 1 - r)) * 2) / (4 * (2 : ℚ) ^ (2 * m)) *
            Bseq (m - 1 - r) := by field_simp; ring
      _ = ((-1 : ℚ) ^ r) * (Nat.choose (2 * m) (2 * r + 1) : ℚ) ^ 2 *
            ((2 * r + 1).factorial : ℚ) / 4 * Bseq (m - 1 - r) := by rw [hpow]; field_simp

private noncomputable def cB4 (m d : ℕ) : ℚ :=
  tSeq d * ((Nat.choose (2 * m) (2 * d - 1) : ℚ) ^ 2) *
    (((2 * d - 1).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d + 2)

private noncomputable def cW12_4 (m d : ℕ) : ℚ :=
  (((2 * d + 1 : ℕ) : ℚ) - 2 * ((2 * m + 1 : ℕ) : ℚ) ^ 3) * tSeq (d + 1) *
    ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) * (((2 * d).factorial : ℚ) ^ 2) /
    (2 : ℚ) ^ (2 * d + 2)

private def diagW (m : ℕ) : ℚ :=
  -((m : ℚ) * (((m + 1 : ℕ) : ℚ) + ((2 * m + 1 : ℕ) : ℚ) ^ 2))

private lemma Wseq_succ_eq (m : ℕ) :
    Wseq (m + 1) =
      diagW m * Wseq m +
      (∑ d ∈ Finset.Ico 1 (m + 1), (cB4 m d + cW12_4 m d) * Wseq (m - d)) +
      (∑ d ∈ Finset.Ico 1 (m + 1), cB4 m d * Yseq (m - d)) := by
  have hv := congrArg (PowerSeries.coeff (2 * m + 1)) vPS_golden
  have hHv := congrArg (PowerSeries.coeff (2 * m)) Hv_sub_wPS
  -- First express Bseq m from Hv_sub_wPS (multiplied by ((2*m)!)^2 / 2^(2*m)):
  set sc : ℚ := (((2 * m).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * m)
  have hsc_inv : sc * ((2 : ℚ) ^ (2 * m) / (((2 * m).factorial : ℚ) ^ 2)) = 1 := by
    simp only [sc]
    have h1 : (((2 * m).factorial : ℚ) ^ 2) ≠ 0 := by positivity
    have h2 : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
    field_simp
  have hY_tan :
      Yseq m =
        (∑ d ∈ Finset.Ico 1 (m + 1), 4 * cB4 m d * Bseq (m - d)) +
        (∑ d ∈ Finset.Ico 1 (m + 1),
          ((2 * d + 1 : ℕ) : ℚ) * tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d)) := by
    have h1 := congrArg (sc * ·) hHv
    rw [map_sub, coeff_Hv_eq_Bseq, coeff_wPS_eq_Wseq, mul_sub, ← mul_assoc, ← mul_assoc, hsc_inv,
      one_mul, one_mul] at h1
    change Yseq m = _ at h1
    rw [h1, map_add, mul_add, coeff_mul_eq_sum, coeff_mul_eq_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · -- tanPS * vPS at 2*m: odd indices j = 2*d - 1 (1 <= d <= m)
      have hf :
          ∑ j ∈ Finset.range (2 * m + 1),
            sc * (PowerSeries.coeff j tanPS * PowerSeries.coeff (2 * m - j) vPS) =
          ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 1),
            sc * (PowerSeries.coeff j tanPS * PowerSeries.coeff (2 * m - j) vPS) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · rw [coeff_tanPS_even (by omega), zero_mul, mul_zero]
      rw [hf]
      symm
      refine Finset.sum_bij (fun d _ => 2 * d - 1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ico] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro d1 hd1 d2 hd2 heq; simp only [Finset.mem_Ico] at hd1 hd2; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨(j + 1) / 2, by simp; omega, by omega⟩
      · intro d hd
        simp only [Finset.mem_Ico] at hd
        have hsub : 2 * m - (2 * d - 1) = 2 * (m - d) + 1 := by omega
        rw [hsub, coeff_vPS_eq_Bseq, coeff_tanPS_odd d hd.1]
        have hch : ((2 * m).factorial : ℚ) =
            (Nat.choose (2 * m) (2 * d - 1) : ℚ) * ((2 * d - 1).factorial : ℚ) *
            ((2 * (m - d) + 1).factorial : ℚ) := by
          have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * d - 1 ≤ 2 * m by omega)
          rw [hsub] at hc
          exact_mod_cast hc.symm
        have hpow : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * (m - d)) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (2 : ℚ) ^ (2 * d + 2) = 4 * (2 : ℚ) ^ (2 * d) := by
          rw [pow_add]; norm_num; ring
        have h1 : ((2 * (m - d) + 1).factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((2 : ℚ) ^ (2 * d)) ≠ 0 := by positivity
        have h3 : ((2 : ℚ) ^ (2 * (m - d))) ≠ 0 := by positivity
        simp only [sc, cB4]
        rw [hch, hpow, hpow2]
        field_simp
    · -- tanPS ^ 2 * wPS at 2*m: even indices j = 2*d (1 <= d <= m; j = 0 vanishes)
      have hf :
          ∑ j ∈ Finset.range (2 * m + 1),
            sc * (PowerSeries.coeff j (tanPS ^ 2) * PowerSeries.coeff (2 * m - j) wPS) =
          ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 0 ∧ 0 < j),
            sc * (PowerSeries.coeff j (tanPS ^ 2) * PowerSeries.coeff (2 * m - j) wPS) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj_mem => ?_
        have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        split_ifs with hj
        · rfl
        · by_cases hj0 : j = 0
          · subst hj0
            have h0 : PowerSeries.coeff 0 (tanPS ^ 2) = 0 := by
              rw [sq, coeff_mul_eq_sum]
              simp [coeff_tanPS_even (n := 0) rfl]
            rw [h0, zero_mul, mul_zero]
          · have hodd : (2 * m - j) % 2 = 1 := by omega
            rw [coeff_wPS_odd hodd, mul_zero, mul_zero]
      rw [hf]
      symm
      refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ico] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro d1 _ d2 _ heq; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨j / 2, by simp; omega, by omega⟩
      · intro d hd
        simp only [Finset.mem_Ico] at hd
        have hsub : 2 * m - 2 * d = 2 * (m - d) := by omega
        rw [hsub, coeff_wPS_eq_Wseq, coeff_tanPS_sq_even d hd.1]
        have hch : ((2 * m).factorial : ℚ) =
            (Nat.choose (2 * m) (2 * d) : ℚ) * ((2 * d).factorial : ℚ) *
            ((2 * (m - d)).factorial : ℚ) := by
          have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * d ≤ 2 * m by omega)
          rw [hsub] at hc
          exact_mod_cast hc.symm
        have hpow : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * (m - d)) := by
          rw [← pow_add]; congr 1; omega
        have h1 : ((2 * (m - d)).factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((2 : ℚ) ^ (2 * d)) ≠ 0 := by positivity
        have h3 : ((2 : ℚ) ^ (2 * (m - d))) ≠ 0 := by positivity
        simp only [sc]
        rw [hch, hpow]
        field_simp
  -- Second express Bseq m from vPS_golden (multiplied by ((2*m+1)!)^2 / 2^(2*m)):
  set sc1 : ℚ := (((2 * m + 1).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * m)
  have hsc1_eq : sc1 = ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc := by
    simp only [sc1, sc, Nat.factorial_succ, Nat.cast_mul]
    ring
  have hB_gold :
      Bseq m =
        4 * Wseq (m + 1) + ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m +
        4 * (m : ℚ) * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m +
        (∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (2 * ((m - d : ℕ) : ℚ) + ((2 * d + 1 : ℕ) : ℚ)) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d)) := by
    have h1 := congrArg (sc1 * ·) hv
    have hlhs : sc1 * PowerSeries.coeff (2 * m + 1) vPS = Bseq m := by
      rw [coeff_vPS_eq_Bseq]
      simp only [sc1]
      have h1' : (((2 * m + 1).factorial : ℚ) ^ 2) ≠ 0 := by positivity
      have h2' : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
      field_simp
    rw [hlhs, map_add, map_add, mul_add, mul_add] at h1
    -- Term 1: sc1 * coeff (2m+1) (derivative (X * derivative wPS)) = 4 * Wseq (m+1)
    have ht1 : sc1 * PowerSeries.coeff (2 * m + 1)
        ((PowerSeries.derivative ℚ) (PowerSeries.X * (PowerSeries.derivative ℚ) wPS)) = 4 * Wseq (m + 1) := by
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_wPS_eq_Wseq]
      simp only [sc1, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_add]
      have h1' : (((2 * m + 1).factorial : ℚ) ^ 2) ≠ 0 := by positivity
      have h2' : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
      have h3' : ((2 * m + 1 : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    -- Term 2: sc1 * coeff (2m+1) (2 * X * tanPS * derivative wPS)
    have ht2 : sc1 * PowerSeries.coeff (2 * m + 1)
        ((2 : PowerSeries ℚ) * PowerSeries.X * tanPS * (PowerSeries.derivative ℚ) wPS) =
        4 * (m : ℚ) * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m +
        ∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (2 * ((m - d : ℕ) : ℚ)) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d) := by
      rw [show (2 : PowerSeries ℚ) * PowerSeries.X * tanPS * (PowerSeries.derivative ℚ) wPS =
          PowerSeries.C 2 * (PowerSeries.X * (tanPS * (PowerSeries.derivative ℚ) wPS)) by rw [map_ofNat]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_mul_eq_sum]
      -- Only odd j = 2*d + 1 (0 <= d <= m - 1, wait: j = 2*m + 1 has 2*m - j nonexistent; j <= 2*m so d <= m - 1)
      have hf :
          ∑ j ∈ Finset.range (2 * m + 1),
            PowerSeries.coeff j tanPS * PowerSeries.coeff (2 * m - j) ((PowerSeries.derivative ℚ) wPS) =
          ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 1),
            PowerSeries.coeff j tanPS * PowerSeries.coeff (2 * m - j) ((PowerSeries.derivative ℚ) wPS) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · rw [coeff_tanPS_even (by omega), zero_mul]
      rw [hf, hsc1_eq,
        show ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc * (2 * ∑ x ∈ _, _) =
          ∑ x ∈ _, 2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc * _ by
          rw [← Finset.mul_sum]; ring]
      -- Reindex j = 2*d + 1 for d ∈ range m
      have hre :
          ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 1),
            2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc *
              (PowerSeries.coeff j tanPS * PowerSeries.coeff (2 * m - j) ((PowerSeries.derivative ℚ) wPS)) =
          ∑ d ∈ Finset.range m,
            2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (2 * ((m - d : ℕ) : ℚ)) *
              tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
              (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d) := by
        symm
        refine Finset.sum_bij (fun d _ => 2 * d + 1) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro d1 _ d2 _ heq; omega
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨j / 2, by simp; omega, by omega⟩
        · intro d hd
          simp only [Finset.mem_range] at hd
          have hsub : 2 * m - (2 * d + 1) + 1 = 2 * (m - d) := by omega
          rw [PowerSeries.coeff_derivative, hsub, coeff_wPS_eq_Wseq,
            show 2 * d + 1 = 2 * (d + 1) - 1 by omega, coeff_tanPS_odd (d + 1) (by omega)]
          have hch : ((2 * m).factorial : ℚ) =
              (Nat.choose (2 * m) (2 * d) : ℚ) * ((2 * d).factorial : ℚ) *
              ((2 * (m - d)).factorial : ℚ) := by
            have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * d ≤ 2 * m by omega)
            rw [show 2 * m - 2 * d = 2 * (m - d) by omega] at hc
            exact_mod_cast hc.symm
          have hpow : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * (m - d)) := by
            rw [← pow_add]; congr 1; omega
          have h1' : ((2 * (m - d)).factorial : ℚ) ≠ 0 := by positivity
          have h2' : ((2 : ℚ) ^ (2 * d)) ≠ 0 := by positivity
          have h3' : ((2 : ℚ) ^ (2 * (m - d))) ≠ 0 := by positivity
          have hsub' : ((2 * m - (2 * (d + 1) - 1) : ℕ) : ℚ) + 1 = 2 * ((m - d : ℕ) : ℚ) := by
            exact_mod_cast (show 2 * m - (2 * (d + 1) - 1) + 1 = 2 * (m - d) by omega)
          rw [hsub']
          simp only [sc]
          rw [hch, hpow]
          field_simp
      rw [hre]
      cases m with
      | zero => simp
      | succ m' =>
        rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.factorial_zero, pow_zero, Nat.sub_zero,
          Nat.cast_one, one_pow, mul_one, div_one]
        rw [add_comm]
        congr 1
        · rw [zero_add, tSeq_one]; ring
        · -- extend range m' (shifted by 1 -> Ico 1 (m'+1)) to Ico 1 (m'+2) (last term has m-d = 0)
          rw [show Finset.Ico 1 (m' + 1 + 1) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
          refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Ico]; omega
          · intro x1 _ x2 _ heq; omega
          · intro d hd; simp only [Finset.mem_Ico] at hd
            exact ⟨d - 1, by simp; omega, by omega⟩
          · intro x _; rfl
    -- Term 3: sc1 * coeff (2m+1) (X * (1 + 2 * tanPS ^ 2) * wPS)
    have ht3 : sc1 * PowerSeries.coeff (2 * m + 1)
        (PowerSeries.X * (1 + (2 : PowerSeries ℚ) * tanPS ^ 2) * wPS) =
        ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m +
        ∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * ((2 * d + 1 : ℕ) : ℚ) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d) := by
      rw [show PowerSeries.X * (1 + (2 : PowerSeries ℚ) * tanPS ^ 2) * wPS =
          PowerSeries.X * wPS + PowerSeries.C 2 * (PowerSeries.X * (tanPS ^ 2 * wPS)) by
          rw [map_ofNat]; ring,
        map_add, mul_add, PowerSeries.coeff_succ_X_mul, coeff_wPS_eq_Wseq, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, hsc1_eq]
      congr 1
      · calc ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc *
              ((2 : ℚ) ^ (2 * m) / ((2 * m).factorial : ℚ) ^ 2 * Wseq m)
            = ((2 * m + 1 : ℕ) : ℚ) ^ 2 *
              (sc * ((2 : ℚ) ^ (2 * m) / ((2 * m).factorial : ℚ) ^ 2)) * Wseq m := by ring
          _ = ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m := by rw [hsc_inv, mul_one]
      · rw [coeff_mul_eq_sum,
          show ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc * (2 * ∑ x ∈ _, _) =
            ∑ x ∈ _, 2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc * _ by
            rw [← Finset.mul_sum]; ring]
        have hf :
            ∑ j ∈ Finset.range (2 * m + 1),
              2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc *
                (PowerSeries.coeff j (tanPS ^ 2) * PowerSeries.coeff (2 * m - j) wPS) =
            ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 0 ∧ 0 < j),
              2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * sc *
                (PowerSeries.coeff j (tanPS ^ 2) * PowerSeries.coeff (2 * m - j) wPS) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj_mem => ?_
          have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
          split_ifs with hj
          · rfl
          · by_cases hj0 : j = 0
            · subst hj0
              have h0 : PowerSeries.coeff 0 (tanPS ^ 2) = 0 := by
                rw [sq, coeff_mul_eq_sum]
                simp [coeff_tanPS_even (n := 0) rfl]
              rw [h0, zero_mul, mul_zero]
            · rw [coeff_wPS_odd (by omega), mul_zero, mul_zero]
        rw [hf]
        symm
        refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_Ico] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro d1 _ d2 _ heq; omega
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨j / 2, by simp; omega, by omega⟩
        · intro d hd
          simp only [Finset.mem_Ico] at hd
          have hsub : 2 * m - 2 * d = 2 * (m - d) := by omega
          rw [hsub, coeff_wPS_eq_Wseq, coeff_tanPS_sq_even d hd.1]
          have hch : ((2 * m).factorial : ℚ) =
              (Nat.choose (2 * m) (2 * d) : ℚ) * ((2 * d).factorial : ℚ) *
              ((2 * (m - d)).factorial : ℚ) := by
            have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * d ≤ 2 * m by omega)
            rw [hsub] at hc
            exact_mod_cast hc.symm
          have hpow : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * (m - d)) := by
            rw [← pow_add]; congr 1; omega
          have h1' : ((2 * (m - d)).factorial : ℚ) ≠ 0 := by positivity
          have h2' : ((2 : ℚ) ^ (2 * d)) ≠ 0 := by positivity
          have h3' : ((2 : ℚ) ^ (2 * (m - d))) ≠ 0 := by positivity
          simp only [sc]
          rw [hch, hpow]
          field_simp
    rw [ht1, ht2, ht3] at h1
    have hcomb :
        (∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (2 * ((m - d : ℕ) : ℚ)) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d)) +
        (∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * ((2 * d + 1 : ℕ) : ℚ) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d)) =
        ∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (2 * ((m - d : ℕ) : ℚ) + ((2 * d + 1 : ℕ) : ℚ)) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    linarith
  -- Combine hB_gold and hY_tan (with Bseq m = Wseq m + Yseq m) and divide by 4!
  have hB_split : Bseq m = Wseq m + Yseq m := by unfold Yseq; ring
  have h4W : 4 * Wseq (m + 1) =
      4 * diagW m * Wseq m +
      4 * (∑ d ∈ Finset.Ico 1 (m + 1), (cB4 m d + cW12_4 m d) * Wseq (m - d)) +
      4 * (∑ d ∈ Finset.Ico 1 (m + 1), cB4 m d * Yseq (m - d)) := by
    have hsum_eq :
        (∑ d ∈ Finset.Ico 1 (m + 1), 4 * cB4 m d * Bseq (m - d)) +
        (∑ d ∈ Finset.Ico 1 (m + 1),
          ((2 * d + 1 : ℕ) : ℚ) * tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d)) -
        (∑ d ∈ Finset.Ico 1 (m + 1),
          2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (2 * ((m - d : ℕ) : ℚ) + ((2 * d + 1 : ℕ) : ℚ)) *
            tSeq (d + 1) * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) *
            (((2 * d).factorial : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d) * Wseq (m - d)) =
        4 * (∑ d ∈ Finset.Ico 1 (m + 1), (cB4 m d + cW12_4 m d) * Wseq (m - d)) +
        4 * (∑ d ∈ Finset.Ico 1 (m + 1), cB4 m d * Yseq (m - d)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Ico] at hd
      have hmd : 2 * ((m - d : ℕ) : ℚ) + ((2 * d + 1 : ℕ) : ℚ) = ((2 * m + 1 : ℕ) : ℚ) := by
        have : 2 * (m - d) + (2 * d + 1) = 2 * m + 1 := by omega
        exact_mod_cast this
      have hBmd : Bseq (m - d) = Wseq (m - d) + Yseq (m - d) := by unfold Yseq; ring
      have hpow2 : (2 : ℚ) ^ (2 * d + 2) = 4 * (2 : ℚ) ^ (2 * d) := by
        rw [pow_add]; norm_num; ring
      have h2d0 : ((2 : ℚ) ^ (2 * d)) ≠ 0 := by positivity
      rw [hmd, hBmd]
      simp only [cW12_4, hpow2]
      field_simp
      ring
    have hdiag_eq :
        Wseq m - ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m -
          4 * (m : ℚ) * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * Wseq m =
        4 * diagW m * Wseq m := by
      simp only [diagW]
      push_cast
      ring
    linarith
  linarith

/-! ### 2-adic tail bounds for `y1Coeff`, `y2Coeff`, `cB4`, `cW12_4` -/

private lemma y1Coeff_div2k (m r : ℕ) (hr : 1 ≤ r) :
    Div2k (padicValNat 2 ((2 * r).factorial) - 1) (y1Coeff m r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 1 ≤ padicValNat 2 ((2 * r).factorial) := by
    rw [padicValNat_two_factorial]
    have := s2_le r
    rw [s2_two_mul]
    omega
  have hdvd : 2 ^ (padicValNat 2 ((2 * r).factorial)) ∣ (2 * r).factorial := pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu⟩
  have hsplit : 2 ^ (padicValNat 2 ((2 * r).factorial)) =
      2 * 2 ^ (padicValNat 2 ((2 * r).factorial) - 1) := by
    conv_lhs => rw [show padicValNat 2 ((2 * r).factorial) =
      (padicValNat 2 ((2 * r).factorial) - 1) + 1 by omega, pow_succ]
    ring
  refine ⟨-((-1 : ℤ) ^ r) * (Nat.choose (2 * m) (2 * r) : ℤ) ^ 2 * (u : ℤ), 1, ⟨0, rfl⟩, ?_⟩
  simp only [y1Coeff, Int.cast_one, div_one]
  have hu' : ((2 * r).factorial : ℚ) =
      2 * (2 : ℚ) ^ (padicValNat 2 ((2 * r).factorial) - 1) * (u : ℚ) := by
    have : (2 * r).factorial = 2 * 2 ^ (padicValNat 2 ((2 * r).factorial) - 1) * u := by
      conv_lhs => rw [hu, hsplit]
    exact_mod_cast this
  rw [hu']
  push_cast
  ring

private lemma y1Coeff_tail (m r : ℕ) (hr : 4 ≤ r) : Div2k 4 (y1Coeff m r) := by
  have h := y1Coeff_div2k m r (by omega)
  refine h.mono ?_
  rw [padicValNat_two_factorial, s2_two_mul]
  have := d_sub_s2_ge_three hr
  omega

private lemma y1Coeff_even_div4_tail (q r : ℕ) (hr : 4 ≤ r) :
    Div2k 4 (y1Coeff (2 * q) r / 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : 7 ≤ padicValNat 2 ((2 * r).factorial) := by
    rw [padicValNat_two_factorial, s2_two_mul]
    have := d_sub_s2_ge_three hr
    omega
  have hdvd : 2 ^ 7 ∣ (2 * r).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mpr hval
  rcases hdvd with ⟨u, hu⟩
  refine ⟨-((-1 : ℤ) ^ r) * (Nat.choose (2 * (2 * q)) (2 * r) : ℤ) ^ 2 * (u : ℤ),
    1, ⟨0, rfl⟩, ?_⟩
  simp only [y1Coeff, Int.cast_one, div_one]
  have hu' : ((2 * r).factorial : ℚ) = 128 * (u : ℚ) := by exact_mod_cast hu
  rw [hu']
  push_cast
  ring

private lemma two_dvd_choose_even_odd (m r : ℕ) (hrm : r < m) :
    2 ∣ Nat.choose (2 * m) (2 * r + 1) := by
  have h := two_pow_dvd_choose_odd (m := m) (d := r + 1) (by omega) (by omega)
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at h
  exact dvd_trans ⟨2 ^ padicValNat 2 (r + 1), by rw [pow_succ, mul_comm]⟩ h

private lemma four_dvd_choose_four_odd (q r : ℕ) (hrq : r < 2 * q) :
    4 ∣ Nat.choose (4 * q) (2 * r + 1) := by
  have hmul : (2 * r + 1) * Nat.choose (4 * q) (2 * r + 1) =
      (4 * q) * Nat.choose (4 * q - 1) (2 * r) := by
    have h := Nat.add_one_mul_choose_eq (4 * q - 1) (2 * r)
    have h4q : 4 * q - 1 + 1 = 4 * q := by omega
    rw [h4q] at h
    linarith
  have hdvd : 4 ∣ (2 * r + 1) * Nat.choose (4 * q) (2 * r + 1) :=
    ⟨q * Nat.choose (4 * q - 1) (2 * r), by linarith⟩
  have hcop : Nat.Coprime 4 (2 * r + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma y2Coeff_div2k (m r : ℕ) (hrm : r < m) :
    Div2k (padicValNat 2 ((2 * r + 1).factorial)) (y2Coeff m r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases two_dvd_choose_even_odd m r hrm with ⟨c, hc⟩
  rcases (pow_padicValNat_dvd (p := 2) (n := (2 * r + 1).factorial)) with ⟨u, hu⟩
  refine ⟨((-1 : ℤ) ^ r) * (c : ℤ) ^ 2 * (u : ℤ), 1, ⟨0, rfl⟩, ?_⟩
  simp only [y2Coeff, Int.cast_one, div_one]
  have hc' : (Nat.choose (2 * m) (2 * r + 1) : ℚ) = 2 * (c : ℚ) := by exact_mod_cast hc
  have hu' : ((2 * r + 1).factorial : ℚ) =
      (2 : ℚ) ^ (padicValNat 2 ((2 * r + 1).factorial)) * (u : ℚ) := by exact_mod_cast hu
  rw [hc', hu']
  push_cast
  ring

private lemma y2Coeff_tail (m r : ℕ) (hr : 3 ≤ r) (hrm : r < m) : Div2k 4 (y2Coeff m r) := by
  refine (y2Coeff_div2k m r hrm).mono ?_
  rw [padicValNat_two_factorial, s2_two_mul_add_one]
  have := s2_le r
  by_cases h4 : 4 ≤ r
  · have := d_sub_s2_ge_three h4; omega
  · have hr3 : r = 3 := by omega
    subst hr3; decide

private lemma y2Coeff_even_div4_tail (q r : ℕ) (hr : 3 ≤ r) (hrq : r < 2 * q) :
    Div2k 4 (y2Coeff (2 * q) r / 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases four_dvd_choose_four_odd q r hrq with ⟨c, hc⟩
  have hval : 4 ≤ padicValNat 2 ((2 * r + 1).factorial) := by
    rw [padicValNat_two_factorial, s2_two_mul_add_one]
    by_cases h4 : 4 ≤ r
    · have := d_sub_s2_ge_three h4; omega
    · have hr3 : r = 3 := by omega
      subst hr3; decide
  rcases ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mpr hval) with ⟨u, hu⟩
  refine ⟨((-1 : ℤ) ^ r) * (c : ℤ) ^ 2 * (u : ℤ), 1, ⟨0, rfl⟩, ?_⟩
  simp only [y2Coeff, Int.cast_one, div_one]
  have hc' : (Nat.choose (2 * (2 * q)) (2 * r + 1) : ℚ) = 4 * (c : ℚ) := by
    rw [show 2 * (2 * q) = 4 * q by omega]
    exact_mod_cast hc
  have hu' : ((2 * r + 1).factorial : ℚ) = 16 * (u : ℚ) := by exact_mod_cast hu
  rw [hc', hu']
  push_cast
  ring

private lemma cB4_div2k (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m) :
    Div2k (2 * d - 2 - 2 * s2 d) (cB4 m d) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases two_pow_dvd_choose_odd (by omega : 1 ≤ d) hdm with ⟨c, hc⟩
  rcases two_pow_dvd_factorial (2 * d - 1) with ⟨u, hu⟩
  have hs := s2_two_mul_sub_one (by omega : 1 ≤ d)
  set v := padicValNat 2 d
  have hge : 2 * d + 2 ≤ 2 * (v + 1) + 2 * (2 * d - 1 - s2 (2 * d - 1)) := by
    have hle := s2_le d
    have hds : 1 ≤ d - s2 d := by
      by_cases h4 : 4 ≤ d
      · have := d_sub_s2_ge_three h4; omega
      · interval_cases d <;> decide
    omega
  have hexp : 2 * (v + 1) + 2 * (2 * d - 1 - s2 (2 * d - 1)) - (2 * d + 2) =
      2 * d - 2 - 2 * s2 d := by
    have hle := s2_le d
    have hle' := s2_le (2 * d - 1)
    omega
  have ht := tSeq_div2k0 d (by omega)
  have hfac : Div2k (2 * d - 2 - 2 * s2 d)
      (((Nat.choose (2 * m) (2 * d - 1) : ℚ) ^ 2) * (((2 * d - 1).factorial : ℚ) ^ 2) /
        (2 : ℚ) ^ (2 * d + 2)) := by
    refine ⟨(c : ℤ) ^ 2 * (u : ℤ) ^ 2, 1, ⟨0, rfl⟩, ?_⟩
    have hc' : (Nat.choose (2 * m) (2 * d - 1) : ℚ) = (2 : ℚ) ^ (v + 1) * (c : ℚ) := by
      exact_mod_cast hc
    have hu' : ((2 * d - 1).factorial : ℚ) = (2 : ℚ) ^ (2 * d - 1 - s2 (2 * d - 1)) * (u : ℚ) := by
      exact_mod_cast hu
    rw [hc', hu', Int.cast_one, div_one]
    have hpow :
        ((2 : ℚ) ^ (v + 1)) ^ 2 * ((2 : ℚ) ^ (2 * d - 1 - s2 (2 * d - 1))) ^ 2 =
        (2 : ℚ) ^ (2 * d + 2) * (2 : ℚ) ^ (2 * d - 2 - 2 * s2 d) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have hle' := s2_le (2 * d - 1)
      omega
    have h2ne : ((2 : ℚ) ^ (2 * d + 2)) ≠ 0 := by positivity
    push_cast
    calc ((2 : ℚ) ^ (v + 1) * (c : ℚ)) ^ 2 * ((2 : ℚ) ^ (2 * d - 1 - s2 (2 * d - 1)) * (u : ℚ)) ^ 2 /
            (2 : ℚ) ^ (2 * d + 2)
        = (((2 : ℚ) ^ (v + 1)) ^ 2 * ((2 : ℚ) ^ (2 * d - 1 - s2 (2 * d - 1))) ^ 2) *
            ((c : ℚ) ^ 2 * (u : ℚ) ^ 2) / (2 : ℚ) ^ (2 * d + 2) := by ring
      _ = (2 : ℚ) ^ (2 * d - 2 - 2 * s2 d) * ((c : ℚ) ^ 2 * (u : ℚ) ^ 2) := by
            rw [hpow]; field_simp
  have hmul := ht.mul hfac
  simpa [cB4, mul_div_assoc, mul_assoc] using hmul

private lemma cB4_tail (m d : ℕ) (hd : 4 ≤ d) (hdm : d ≤ m) : Div2k 4 (cB4 m d) := by
  refine (cB4_div2k m d (by omega) hdm).mono ?_
  have := d_sub_s2_ge_three hd
  omega

private lemma cW12_4_div2k (m d : ℕ) (hd : 2 ≤ d) :
    Div2k (2 * d - 2 - 2 * s2 d) (cW12_4 m d) := by
  rcases two_pow_dvd_factorial (2 * d) with ⟨u, hu⟩
  rw [s2_two_mul] at hu
  have hds : 1 ≤ d - s2 d := by
    by_cases h4 : 4 ≤ d
    · have := d_sub_s2_ge_three h4; omega
    · interval_cases d <;> decide
  have ht := tSeq_div2k0 (d + 1) (by omega)
  have hpref : Div2k 0 ((((2 * d + 1 : ℕ) : ℚ) - 2 * ((2 * m + 1 : ℕ) : ℚ) ^ 3)) := by
    have h := Div2k.of_int (((2 * d + 1 : ℕ) : ℤ) - 2 * ((2 * m + 1 : ℕ) : ℤ) ^ (3 : ℕ))
    convert h using 1; push_cast; ring
  have hfac : Div2k (2 * d - 2 - 2 * s2 d)
      (((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2) * (((2 * d).factorial : ℚ) ^ 2) /
        (2 : ℚ) ^ (2 * d + 2)) := by
    refine ⟨(Nat.choose (2 * m) (2 * d) : ℤ) ^ 2 * (u : ℤ) ^ 2, 1, ⟨0, rfl⟩, ?_⟩
    have hu' : ((2 * d).factorial : ℚ) = (2 : ℚ) ^ (2 * d - s2 d) * (u : ℚ) := by
      exact_mod_cast hu
    rw [hu', Int.cast_one, div_one]
    have hpow :
        ((2 : ℚ) ^ (2 * d - s2 d)) ^ 2 =
        (2 : ℚ) ^ (2 * d + 2) * (2 : ℚ) ^ (2 * d - 2 - 2 * s2 d) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := s2_le d
      omega
    have h2ne : ((2 : ℚ) ^ (2 * d + 2)) ≠ 0 := by positivity
    push_cast
    calc (Nat.choose (2 * m) (2 * d) : ℚ) ^ 2 * ((2 : ℚ) ^ (2 * d - s2 d) * (u : ℚ)) ^ 2 /
            (2 : ℚ) ^ (2 * d + 2)
        = ((2 : ℚ) ^ (2 * d - s2 d)) ^ 2 * ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2 * (u : ℚ) ^ 2) /
            (2 : ℚ) ^ (2 * d + 2) := by ring
      _ = (2 : ℚ) ^ (2 * d - 2 - 2 * s2 d) *
            ((Nat.choose (2 * m) (2 * d) : ℚ) ^ 2 * (u : ℚ) ^ 2) := by
            rw [hpow]; field_simp
  have hmul := (hpref.mul ht).mul hfac
  simpa [cW12_4, mul_div_assoc, mul_assoc] using hmul

private lemma cW12_4_tail (m d : ℕ) (hd : 4 ≤ d) : Div2k 4 (cW12_4 m d) := by
  refine (cW12_4_div2k m d (by omega)).mono ?_
  have := d_sub_s2_ge_three hd
  omega

/-! ### Exact odd-denominator polynomial forms and mod-16 periodicity of surviving coefficients -/

private lemma choose_mul_fact_eq_desc (n j : ℕ) :
    (Nat.choose n j : ℚ) * (j.factorial : ℚ) = (Nat.descFactorial n j : ℚ) := by
  exact_mod_cast (mul_comm (Nat.choose n j) j.factorial).trans (Nat.descFactorial_eq_factorial_mul_choose n j).symm

private lemma desc_two_mul_1 (m : ℕ) : (Nat.descFactorial (2 * m) 1 : ℚ) = 2 * (m : ℚ) := by
  simp [Nat.descFactorial]

private lemma desc_two_mul_2 (m : ℕ) :
    (Nat.descFactorial (2 * m) 2 : ℚ) = 2 * (m : ℚ) * (2 * (m : ℚ) - 1) := by
  cases m with
  | zero => simp [Nat.descFactorial]
  | succ m =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1]
    push_cast
    ring

private lemma desc_two_mul_3 (m : ℕ) :
    (Nat.descFactorial (2 * m) 3 : ℚ) =
      4 * (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) := by
  match m with
  | 0 => simp [Nat.descFactorial]
  | 1 => simp [Nat.descFactorial]
  | m + 2 =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    have h2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    rw [h1, h2]
    push_cast
    ring

private lemma desc_two_mul_4 (m : ℕ) :
    (Nat.descFactorial (2 * m) 4 : ℚ) =
      4 * (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3) := by
  match m with
  | 0 => simp [Nat.descFactorial]
  | 1 => simp [Nat.descFactorial]
  | m + 2 =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    have h2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    have h3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    rw [h1, h2, h3]
    push_cast
    ring

private lemma desc_two_mul_5 (m : ℕ) :
    (Nat.descFactorial (2 * m) 5 : ℚ) =
      8 * (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3) := by
  match m with
  | 0 => simp [Nat.descFactorial]
  | 1 => simp [Nat.descFactorial]
  | 2 => simp [Nat.descFactorial]
  | m + 3 =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
    have h2 : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
    have h3 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
    have h4 : 2 * (m + 3) - 4 = 2 * m + 2 := by omega
    rw [h1, h2, h3, h4]
    push_cast
    ring

private lemma desc_two_mul_6 (m : ℕ) :
    (Nat.descFactorial (2 * m) 6 : ℚ) =
      8 * (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) *
        (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3) * (2 * (m : ℚ) - 5) := by
  match m with
  | 0 => simp [Nat.descFactorial]
  | 1 => simp [Nat.descFactorial]
  | 2 => simp [Nat.descFactorial]
  | m + 3 =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
    have h2 : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
    have h3 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
    have h4 : 2 * (m + 3) - 4 = 2 * m + 2 := by omega
    have h5 : 2 * (m + 3) - 5 = 2 * m + 1 := by omega
    rw [h1, h2, h3, h4, h5]
    push_cast
    ring

private lemma choose_sq_mul_fact_eq_desc (n j : ℕ) :
    ((Nat.choose n j : ℚ) ^ 2) * (j.factorial : ℚ) =
      ((Nat.descFactorial n j : ℚ) ^ 2) / (j.factorial : ℚ) := by
  have h := choose_mul_fact_eq_desc n j
  have hne : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [← h]
  field_simp

private lemma choose_sq_mul_fact_sq_eq_desc (n j : ℕ) :
    ((Nat.choose n j : ℚ) ^ 2) * ((j.factorial : ℚ) ^ 2) =
      (Nat.descFactorial n j : ℚ) ^ 2 := by
  have h := choose_mul_fact_eq_desc n j
  rw [← h]
  ring

private def tri (m : ℕ) : ℤ := ((m : ℤ) * ((m : ℤ) - 1)) / 2

private lemma two_mul_tri (m : ℕ) : 2 * tri m = (m : ℤ) * ((m : ℤ) - 1) := by
  unfold tri
  have hev : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 1) := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · refine ⟨(m / 2 : ℕ) * ((m : ℤ) - 1), ?_⟩
      have hm : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by omega
      rw [hm]; ring
    · refine ⟨(m : ℤ) * ((m / 2 : ℕ) : ℤ), ?_⟩
      have hm : (m : ℤ) - 1 = 2 * ((m / 2 : ℕ) : ℤ) := by omega
      rw [hm]; ring
  exact Int.mul_ediv_cancel' hev

private lemma tri_cast (m : ℕ) : (tri m : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  have h : (2 : ℚ) * (tri m : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by exact_mod_cast two_mul_tri m
  linarith

private lemma tri_sq_mod16 (m : ℕ) : (tri m) ^ 2 % 16 = (tri (m % 16)) ^ 2 % 16 := by
  set r := m % 16
  set q := m / 16
  have hm : (m : ℤ) = 16 * (q : ℤ) + (r : ℤ) := by omega
  have h2 : 2 * tri m - 2 * tri r = 16 * ((q : ℤ) * (16 * (q : ℤ) + 2 * (r : ℤ) - 1)) := by
    rw [two_mul_tri, two_mul_tri, hm]; ring
  have hd : tri m = tri r + 8 * ((q : ℤ) * (16 * (q : ℤ) + 2 * (r : ℤ) - 1)) := by linarith
  rw [hd]
  set k := (q : ℤ) * (16 * (q : ℤ) + 2 * (r : ℤ) - 1)
  have hsq : (tri r + 8 * k) ^ 2 = (tri r) ^ 2 + 16 * (k * (tri r + 4 * k)) := by ring
  rw [hsq, Int.add_mul_emod_self_left]

private lemma y1Coeff_1_eq (m : ℕ) : y1Coeff m 1 = (m : ℚ) ^ 2 * (2 * (m : ℚ) - 1) ^ 2 := by
  unfold y1Coeff
  rw [show 2 * 1 = 2 by rfl, mul_assoc (-((-1 : ℚ) ^ 1)), choose_sq_mul_fact_eq_desc, desc_two_mul_2]
  norm_num; ring

private lemma y1Coeff_2_eq (m : ℕ) :
    y1Coeff m 2 = -(((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3)) ^ 2) / 3 := by
  unfold y1Coeff
  rw [show 2 * 2 = 4 by rfl, mul_assoc (-((-1 : ℚ) ^ 2)), choose_sq_mul_fact_eq_desc, desc_two_mul_4]
  norm_num; ring

private lemma y1Coeff_3_eq (m : ℕ) :
    y1Coeff m 3 = 2 * (((m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) *
      (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3) * (2 * (m : ℚ) - 5)) ^ 2) / 45 := by
  unfold y1Coeff
  rw [show 2 * 3 = 6 by rfl, mul_assoc (-((-1 : ℚ) ^ 3)), choose_sq_mul_fact_eq_desc, desc_two_mul_6]
  norm_num; ring

private lemma y2Coeff_0_eq (m : ℕ) : y2Coeff m 0 = (m : ℚ) ^ 2 := by
  unfold y2Coeff
  rw [show 2 * 0 + 1 = 1 by rfl, mul_assoc ((-1 : ℚ) ^ 0), choose_sq_mul_fact_eq_desc, desc_two_mul_1]
  norm_num; ring

private lemma y2Coeff_1_eq (m : ℕ) :
    y2Coeff m 1 = -2 * (((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1)) ^ 2) / 3 := by
  unfold y2Coeff
  rw [show 2 * 1 + 1 = 3 by rfl, mul_assoc ((-1 : ℚ) ^ 1), choose_sq_mul_fact_eq_desc, desc_two_mul_3]
  norm_num; ring

private lemma y2Coeff_2_eq (m : ℕ) :
    y2Coeff m 2 = 2 * (((m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) *
      (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3)) ^ 2) / 15 := by
  unfold y2Coeff
  rw [show 2 * 2 + 1 = 5 by rfl, mul_assoc ((-1 : ℚ) ^ 2), choose_sq_mul_fact_eq_desc, desc_two_mul_5]
  norm_num; ring

private lemma cB4_1_eq (m : ℕ) : cB4 m 1 = (m : ℚ) ^ 2 / 4 := by
  unfold cB4
  rw [show 2 * 1 - 1 = 1 by rfl, mul_assoc (tSeq 1), choose_sq_mul_fact_sq_eq_desc, desc_two_mul_1,
    tSeq_one]
  norm_num; ring

private lemma cWnet_1_eq (m : ℕ) :
    cB4 m 1 + cW12_4 m 1 =
      (m : ℚ) ^ 2 * (1 - 4 * (m : ℚ) + 7 * (m : ℚ) ^ 2 + 8 * (m : ℚ) ^ 3 -
        8 * (m : ℚ) ^ 4 - 16 * (m : ℚ) ^ 5) / 3 := by
  rw [cB4_1_eq]
  unfold cW12_4
  rw [show 2 * 1 = 2 by rfl, show 1 + 1 = 2 by rfl, mul_assoc (_ * tSeq 2),
    choose_sq_mul_fact_sq_eq_desc, desc_two_mul_2, tSeq_two]
  push_cast
  ring

private lemma cB4_2_eq (m : ℕ) :
    cB4 m 2 = ((tri m : ℚ) * (2 * (m : ℚ) - 1)) ^ 2 / 3 := by
  unfold cB4
  rw [show 2 * 2 - 1 = 3 by rfl, mul_assoc (tSeq 2), choose_sq_mul_fact_sq_eq_desc, desc_two_mul_3,
    tSeq_two, tri_cast]
  norm_num; ring

private lemma cW12_4_2_eq (m : ℕ) :
    cW12_4 m 2 = 2 * (5 - 2 * (2 * (m : ℚ) + 1) ^ 3) *
      ((tri m : ℚ) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3)) ^ 2 / 15 := by
  unfold cW12_4
  rw [show 2 * 2 = 4 by rfl, show 2 + 1 = 3 by rfl, mul_assoc (_ * tSeq 3),
    choose_sq_mul_fact_sq_eq_desc, desc_two_mul_4, tSeq_three, tri_cast]
  push_cast
  ring

private lemma cB4_3_eq (m : ℕ) :
    cB4 m 3 = 2 * ((tri m : ℚ) * ((m : ℚ) - 2) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3)) ^ 2 / 15 := by
  unfold cB4
  rw [show 2 * 3 - 1 = 5 by rfl, mul_assoc (tSeq 3), choose_sq_mul_fact_sq_eq_desc, desc_two_mul_5,
    tSeq_three, tri_cast]
  norm_num; ring

private lemma cW12_4_3_eq (m : ℕ) :
    cW12_4 m 3 = 17 * (7 - 2 * (2 * (m : ℚ) + 1) ^ 3) *
      ((tri m : ℚ) * ((m : ℚ) - 2) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3) *
        (2 * (m : ℚ) - 5)) ^ 2 / 315 := by
  unfold cW12_4
  rw [show 2 * 3 = 6 by rfl, show 3 + 1 = 4 by rfl, mul_assoc (_ * tSeq 4),
    choose_sq_mul_fact_sq_eq_desc, desc_two_mul_6, tSeq_four, tri_cast]
  push_cast
  ring

private lemma y1Coeff_even_1_div4 (q : ℕ) :
    y1Coeff (2 * q) 1 / 4 = (q : ℚ) ^ 2 * (4 * (q : ℚ) - 1) ^ 2 := by
  rw [y1Coeff_1_eq]; push_cast; ring

private lemma y1Coeff_even_2_div4 (q : ℕ) :
    y1Coeff (2 * q) 2 / 4 =
      -((q : ℚ) * (2 * (q : ℚ) - 1) * (4 * (q : ℚ) - 1) * (4 * (q : ℚ) - 3)) ^ 2 / 3 := by
  rw [y1Coeff_2_eq]; push_cast; ring

private lemma y1Coeff_even_3_div4_div16 (q : ℕ) : Div2k 4 (y1Coeff (2 * q) 3 / 4) := by
  have heq : y1Coeff (2 * q) 3 / 4 =
      32 * ((tri q : ℚ) * (2 * (q : ℚ) - 1) * (4 * (q : ℚ) - 1) *
        (4 * (q : ℚ) - 3) * (4 * (q : ℚ) - 5)) ^ 2 / 45 := by
    rw [y1Coeff_3_eq, tri_cast]; push_cast; ring
  rw [heq]
  refine ⟨2 * (tri q * (2 * (q : ℤ) - 1) * (4 * (q : ℤ) - 1) *
    (4 * (q : ℤ) - 3) * (4 * (q : ℤ) - 5)) ^ 2, 45, ⟨22, rfl⟩, ?_⟩
  push_cast; ring

private lemma y2Coeff_even_0_div4 (q : ℕ) :
    y2Coeff (2 * q) 0 / 4 = (q : ℚ) ^ 2 := by
  rw [y2Coeff_0_eq]; push_cast; ring

private lemma y2Coeff_even_1_div4 (q : ℕ) :
    y2Coeff (2 * q) 1 / 4 = -2 * ((q : ℚ) * (2 * (q : ℚ) - 1) * (4 * (q : ℚ) - 1)) ^ 2 / 3 := by
  rw [y2Coeff_1_eq]; push_cast; ring

private lemma y2Coeff_even_2_div4_div16 (q : ℕ) : Div2k 4 (y2Coeff (2 * q) 2 / 4) := by
  have heq : y2Coeff (2 * q) 2 / 4 =
      32 * ((tri q : ℚ) * (2 * (q : ℚ) - 1) * (4 * (q : ℚ) - 1) *
        (4 * (q : ℚ) - 3)) ^ 2 / 15 := by
    rw [y2Coeff_2_eq, tri_cast]; push_cast; ring
  rw [heq]
  refine ⟨2 * (tri q * (2 * (q : ℤ) - 1) * (4 * (q : ℤ) - 1) *
    (4 * (q : ℤ) - 3)) ^ 2, 15, ⟨7, rfl⟩, ?_⟩
  push_cast; ring

/-- Helper: if `Odd b` and `16 ∣ (a - b * r)`, then `Div2k 4 ((a : ℚ) / (b : ℚ) - (r : ℚ))`. -/
private lemma div2k4_div_sub (a b r : ℤ) (hb : Odd b) (hdvd : (16 : ℤ) ∣ a - b * r) :
    Div2k 4 ((a : ℚ) / (b : ℚ) - (r : ℚ)) := by
  rcases hdvd with ⟨k, hk⟩
  have hb0 : (b : ℚ) ≠ 0 := by rcases hb with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
  refine ⟨k, b, hb, ?_⟩
  have hk' : (a : ℚ) - (b : ℚ) * (r : ℚ) = 16 * (k : ℚ) := by exact_mod_cast hk
  field_simp
  linarith

private lemma dvd16_of_mod_eq {x y : ℤ} (h : x % 16 = y % 16) : (16 : ℤ) ∣ x - y := by
  omega

/-- Period-16 tables for `Wseq m mod 16` and `Bseq m mod 16`. -/
private def Wtab (m : ℕ) : ℤ :=
  match m % 16 with
  | 0 => 1  | 1 => 0  | 2 => 12 | 3 => 15 | 4 => 9  | 5 => 8  | 6 => 0  | 7 => 7
  | 8 => 9  | 9 => 0  | 10 => 12 | 11 => 15 | 12 => 9 | 13 => 8 | 14 => 0 | _ => 15

private def Btab (m : ℕ) : ℤ :=
  match m % 16 with
  | 0 => 1  | 1 => 2  | 2 => 8  | 3 => 7  | 4 => 9  | 5 => 10 | 6 => 12 | 7 => 7
  | 8 => 9  | 9 => 2  | 10 => 8 | 11 => 7 | 12 => 9 | 13 => 10 | 14 => 12 | _ => 15

private def Ytab (m : ℕ) : ℤ := (Btab m - Wtab m) % 16

-- Mod-16 residue tables for all surviving coefficients:
private def y1t1 (m : ℕ) : ℤ := ((m % 16 : ℕ) : ℤ) ^ 2 * (2 * ((m % 16 : ℕ) : ℤ) - 1) ^ 2 % 16
private def y1t2 (m : ℕ) : ℤ :=
  (-(((m % 16 : ℕ) : ℤ) * (((m % 16 : ℕ) : ℤ) - 1) * (2 * ((m % 16 : ℕ) : ℤ) - 1) *
    (2 * ((m % 16 : ℕ) : ℤ) - 3)) ^ 2 * 11) % 16
private def y1t3 (m : ℕ) : ℤ :=
  (2 * (((m % 16 : ℕ) : ℤ) * (((m % 16 : ℕ) : ℤ) - 1) * (((m % 16 : ℕ) : ℤ) - 2) *
    (2 * ((m % 16 : ℕ) : ℤ) - 1) * (2 * ((m % 16 : ℕ) : ℤ) - 3) *
    (2 * ((m % 16 : ℕ) : ℤ) - 5)) ^ 2 * 5) % 16
private def y2t0 (m : ℕ) : ℤ := ((m % 16 : ℕ) : ℤ) ^ 2 % 16
private def y2t1 (m : ℕ) : ℤ :=
  (-2 * (((m % 16 : ℕ) : ℤ) * (((m % 16 : ℕ) : ℤ) - 1) *
    (2 * ((m % 16 : ℕ) : ℤ) - 1)) ^ 2 * 11) % 16
private def y2t2 (m : ℕ) : ℤ :=
  (2 * (((m % 16 : ℕ) : ℤ) * (((m % 16 : ℕ) : ℤ) - 1) * (((m % 16 : ℕ) : ℤ) - 2) *
    (2 * ((m % 16 : ℕ) : ℤ) - 1) * (2 * ((m % 16 : ℕ) : ℤ) - 3)) ^ 2 * 15) % 16

private def y1et1 (q : ℕ) : ℤ :=
  ((q % 16 : ℕ) : ℤ) ^ 2 * (4 * ((q % 16 : ℕ) : ℤ) - 1) ^ 2 % 16
private def y1et2 (q : ℕ) : ℤ :=
  (-(((q % 16 : ℕ) : ℤ) * (2 * ((q % 16 : ℕ) : ℤ) - 1) * (4 * ((q % 16 : ℕ) : ℤ) - 1) *
    (4 * ((q % 16 : ℕ) : ℤ) - 3)) ^ 2 * 11) % 16
private def y2et0 (q : ℕ) : ℤ := ((q % 16 : ℕ) : ℤ) ^ 2 % 16
private def y2et1 (q : ℕ) : ℤ :=
  (-2 * (((q % 16 : ℕ) : ℤ) * (2 * ((q % 16 : ℕ) : ℤ) - 1) *
    (4 * ((q % 16 : ℕ) : ℤ) - 1)) ^ 2 * 11) % 16

private def diagt (m : ℕ) : ℤ :=
  (-(((m % 16 : ℕ) : ℤ) * (((m % 16 : ℕ) : ℤ) + 1 + (2 * ((m % 16 : ℕ) : ℤ) + 1) ^ 2))) % 16
private def cWn1t (m : ℕ) : ℤ :=
  let r : ℤ := ((m % 16 : ℕ) : ℤ)
  (r ^ 2 * (1 - 4 * r + 7 * r ^ 2 + 8 * r ^ 3 - 8 * r ^ 4) * 11) % 16
private def cB2t (m : ℕ) : ℤ :=
  let r : ℤ := ((m % 16 : ℕ) : ℤ)
  ((tri (m % 16)) ^ 2 * (2 * r - 1) ^ 2 * 11) % 16
private def cW2t (m : ℕ) : ℤ :=
  let r : ℤ := ((m % 16 : ℕ) : ℤ)
  (2 * (5 - 2 * (2 * r + 1) ^ 3) * (tri (m % 16)) ^ 2 * (2 * r - 1) ^ 2 * (2 * r - 3) ^ 2 * 15) % 16
private def cB3t (m : ℕ) : ℤ :=
  let r : ℤ := ((m % 16 : ℕ) : ℤ)
  (2 * (tri (m % 16)) ^ 2 * (r - 2) ^ 2 * (2 * r - 1) ^ 2 * (2 * r - 3) ^ 2 * 15) % 16
private def cW3t (m : ℕ) : ℤ :=
  let r : ℤ := ((m % 16 : ℕ) : ℤ)
  (17 * (7 - 2 * (2 * r + 1) ^ 3) * (tri (m % 16)) ^ 2 * (r - 2) ^ 2 * (2 * r - 1) ^ 2 *
    (2 * r - 3) ^ 2 * (2 * r - 5) ^ 2 * 3) % 16

private lemma int_mod16_congr (m : ℕ) : (m : ℤ) % 16 = ((m % 16 : ℕ) : ℤ) % 16 := by omega

-- Uniform macro-free mod-16 congruence proofs for all 14 surviving coefficients:
private lemma zmod16_eq_of_dvd {x y : ℤ} (h : (16 : ℤ) ∣ x - y) :
    (x : ZMod 16) = (y : ZMod 16) := by
  have h0 : ((x - y : ℤ) : ZMod 16) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) 16).mpr h
  push_cast at h0
  exact sub_eq_zero.mp h0

private lemma dvd16_of_zmod16_eq {x y : ℤ} (h : (x : ZMod 16) = (y : ZMod 16)) :
    (16 : ℤ) ∣ x - y :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) 16).mp (by push_cast; exact sub_eq_zero.mpr h)

private lemma poly_mod16_dvd (P : ℤ → ℤ)
    (hP : ∀ x y : ℤ, (x : ZMod 16) = (y : ZMod 16) → ((P x : ℤ) : ZMod 16) = ((P y : ℤ) : ZMod 16))
    (b inv : ℤ) (hbinv : (16 : ℤ) ∣ b * inv - 1) (m : ℕ) :
    (16 : ℤ) ∣ P (m : ℤ) - b * ((P ((m % 16 : ℕ) : ℤ) * inv) % 16) := by
  have h1 : (16 : ℤ) ∣ P (m : ℤ) - P ((m % 16 : ℕ) : ℤ) :=
    dvd16_of_zmod16_eq (hP _ _ (zmod16_eq_of_dvd ⟨(m / 16 : ℕ), by omega⟩))
  have h2 : (16 : ℤ) ∣ P ((m % 16 : ℕ) : ℤ) - b * (P ((m % 16 : ℕ) : ℤ) * inv) := by
    rcases hbinv with ⟨k, hk⟩
    exact ⟨-P ((m % 16 : ℕ) : ℤ) * k, by linear_combination -P ((m % 16 : ℕ) : ℤ) * hk⟩
  have h3 : (16 : ℤ) ∣ b * (P ((m % 16 : ℕ) : ℤ) * inv) -
      b * ((P ((m % 16 : ℕ) : ℤ) * inv) % 16) := by
    have hdiv : (16 : ℤ) ∣ (P ((m % 16 : ℕ) : ℤ) * inv) - (P ((m % 16 : ℕ) : ℤ) * inv) % 16 := by
      omega
    simpa [mul_sub] using dvd_mul_of_dvd_right hdiv b
  have := dvd_add (dvd_add h1 h2) h3
  simpa [sub_add_sub_cancel] using this

private lemma dvd16_sub_of_poly_tri (P : ℤ → ℤ → ℤ)
    (hP : ∀ x1 x2 y1 y2 : ℤ, (x1 : ZMod 16) = (x2 : ZMod 16) → (y1 : ZMod 16) = (y2 : ZMod 16) →
      ((P x1 y1 : ℤ) : ZMod 16) = ((P x2 y2 : ℤ) : ZMod 16))
    (b inv : ℤ) (hbinv : (16 : ℤ) ∣ b * inv - 1) (m : ℕ) :
    (16 : ℤ) ∣ P (m : ℤ) ((tri m) ^ 2) -
      b * ((P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * inv) % 16) := by
  have hx : ((m : ℤ) : ZMod 16) = (((m % 16 : ℕ) : ℤ) : ZMod 16) :=
    zmod16_eq_of_dvd ⟨(m / 16 : ℕ), by omega⟩
  have hy := zmod16_eq_of_dvd (dvd16_of_mod_eq (tri_sq_mod16 m))
  have h1 : (16 : ℤ) ∣ P (m : ℤ) ((tri m) ^ 2) - P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) :=
    dvd16_of_zmod16_eq (hP _ _ _ _ hx hy)
  have h2 : (16 : ℤ) ∣ P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) -
      b * (P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * inv) := by
    rcases hbinv with ⟨k, hk⟩
    exact ⟨-P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * k,
      by linear_combination -P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * hk⟩
  have h3 : (16 : ℤ) ∣ b * (P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * inv) -
      b * ((P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * inv) % 16) := by
    have hdiv : (16 : ℤ) ∣ (P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * inv) -
        (P ((m % 16 : ℕ) : ℤ) ((tri (m % 16)) ^ 2) * inv) % 16 := by omega
    simpa [mul_sub] using dvd_mul_of_dvd_right hdiv b
  have := dvd_add (dvd_add h1 h2) h3
  simpa [sub_add_sub_cancel] using this

private lemma y1_1_cong (m : ℕ) : Div2k 4 (y1Coeff m 1 - (y1t1 m : ℚ)) := by
  rw [y1Coeff_1_eq]
  have hd := poly_mod16_dvd (fun x => x ^ 2 * (2 * x - 1) ^ 2)
    (fun x y h => by push_cast; rw [h]) 1 1 (by decide) m
  have h := div2k4_div_sub _ 1 (y1t1 m) ⟨0, rfl⟩ (by simpa [y1t1] using hd)
  simpa using h

private lemma y1_2_cong (m : ℕ) : Div2k 4 (y1Coeff m 2 - (y1t2 m : ℚ)) := by
  rw [y1Coeff_2_eq]
  have hd := poly_mod16_dvd (fun x => -(x * (x - 1) * (2 * x - 1) * (2 * x - 3)) ^ 2)
    (fun x y h => by push_cast; rw [h]) 3 11 (by decide) m
  have h := div2k4_div_sub _ 3 (y1t2 m) ⟨1, rfl⟩ hd
  simpa [y1t2] using h

private lemma y1_3_cong (m : ℕ) : Div2k 4 (y1Coeff m 3 - (y1t3 m : ℚ)) := by
  rw [y1Coeff_3_eq]
  have hd := poly_mod16_dvd
    (fun x => 2 * (x * (x - 1) * (x - 2) * (2 * x - 1) * (2 * x - 3) * (2 * x - 5)) ^ 2)
    (fun x y h => by push_cast; rw [h]) 45 5 (by decide) m
  have h := div2k4_div_sub _ 45 (y1t3 m) ⟨22, rfl⟩ hd
  simpa [y1t3] using h

private lemma y2_0_cong (m : ℕ) : Div2k 4 (y2Coeff m 0 - (y2t0 m : ℚ)) := by
  rw [y2Coeff_0_eq]
  have hd := poly_mod16_dvd (fun x => x ^ 2)
    (fun x y h => by push_cast; rw [h]) 1 1 (by decide) m
  have h := div2k4_div_sub _ 1 (y2t0 m) ⟨0, rfl⟩ (by simpa [y2t0] using hd)
  simpa using h

private lemma y2_1_cong (m : ℕ) : Div2k 4 (y2Coeff m 1 - (y2t1 m : ℚ)) := by
  rw [y2Coeff_1_eq]
  have hd := poly_mod16_dvd (fun x => -2 * (x * (x - 1) * (2 * x - 1)) ^ 2)
    (fun x y h => by push_cast; rw [h]) 3 11 (by decide) m
  have h := div2k4_div_sub _ 3 (y2t1 m) ⟨1, rfl⟩ hd
  simpa [y2t1] using h

private lemma y2_2_cong (m : ℕ) : Div2k 4 (y2Coeff m 2 - (y2t2 m : ℚ)) := by
  rw [y2Coeff_2_eq]
  have hd := poly_mod16_dvd
    (fun x => 2 * (x * (x - 1) * (x - 2) * (2 * x - 1) * (2 * x - 3)) ^ 2)
    (fun x y h => by push_cast; rw [h]) 15 15 (by decide) m
  have h := div2k4_div_sub _ 15 (y2t2 m) ⟨7, rfl⟩ hd
  simpa [y2t2] using h

private lemma y1e_1_cong (q : ℕ) : Div2k 4 (y1Coeff (2 * q) 1 / 4 - (y1et1 q : ℚ)) := by
  rw [y1Coeff_even_1_div4]
  have hd := poly_mod16_dvd (fun x => x ^ 2 * (4 * x - 1) ^ 2)
    (fun x y h => by push_cast; rw [h]) 1 1 (by decide) q
  have h := div2k4_div_sub _ 1 (y1et1 q) ⟨0, rfl⟩ (by simpa [y1et1] using hd)
  simpa using h

private lemma y1e_2_cong (q : ℕ) : Div2k 4 (y1Coeff (2 * q) 2 / 4 - (y1et2 q : ℚ)) := by
  rw [y1Coeff_even_2_div4]
  have hd := poly_mod16_dvd (fun x => -(x * (2 * x - 1) * (4 * x - 1) * (4 * x - 3)) ^ 2)
    (fun x y h => by push_cast; rw [h]) 3 11 (by decide) q
  have h := div2k4_div_sub _ 3 (y1et2 q) ⟨1, rfl⟩ hd
  simpa [y1et2] using h

private lemma y2e_0_cong (q : ℕ) : Div2k 4 (y2Coeff (2 * q) 0 / 4 - (y2et0 q : ℚ)) := by
  rw [y2Coeff_even_0_div4]
  have hd := poly_mod16_dvd (fun x => x ^ 2)
    (fun x y h => by push_cast; rw [h]) 1 1 (by decide) q
  have h := div2k4_div_sub _ 1 (y2et0 q) ⟨0, rfl⟩ (by simpa [y2et0] using hd)
  simpa using h

private lemma y2e_1_cong (q : ℕ) : Div2k 4 (y2Coeff (2 * q) 1 / 4 - (y2et1 q : ℚ)) := by
  rw [y2Coeff_even_1_div4]
  have hd := poly_mod16_dvd (fun x => -2 * (x * (2 * x - 1) * (4 * x - 1)) ^ 2)
    (fun x y h => by push_cast; rw [h]) 3 11 (by decide) q
  have h := div2k4_div_sub _ 3 (y2et1 q) ⟨1, rfl⟩ hd
  simpa [y2et1] using h

private lemma diag_cong (m : ℕ) : Div2k 4 (diagW m - (diagt m : ℚ)) := by
  have hd := poly_mod16_dvd (fun x => -(x * (x + 1 + (2 * x + 1) ^ 2)))
    (fun x y h => by push_cast; rw [h]) 1 1 (by decide) m
  have h := div2k4_div_sub _ 1 (diagt m) ⟨0, rfl⟩ (by simpa [diagt] using hd)
  simpa [diagW] using h

private lemma cWn1_cong (m : ℕ) : Div2k 4 ((cB4 m 1 + cW12_4 m 1) - (cWn1t m : ℚ)) := by
  rw [cWnet_1_eq]
  have hd := poly_mod16_dvd
    (fun x => x ^ 2 * (1 - 4 * x + 7 * x ^ 2 + 8 * x ^ 3 - 8 * x ^ 4 - 16 * x ^ 5))
    (fun x y h => by push_cast; rw [h]) 3 11 (by decide) m
  have hmod :
      (((m % 16 : ℕ) : ℤ) ^ 2 *
        (1 - 4 * ((m % 16 : ℕ) : ℤ) + 7 * ((m % 16 : ℕ) : ℤ) ^ 2 +
          8 * ((m % 16 : ℕ) : ℤ) ^ 3 - 8 * ((m % 16 : ℕ) : ℤ) ^ 4 -
          16 * ((m % 16 : ℕ) : ℤ) ^ 5) * 11) % 16 = cWn1t m := by
    unfold cWn1t
    set r : ℤ := ((m % 16 : ℕ) : ℤ)
    have : r ^ 2 * (1 - 4 * r + 7 * r ^ 2 + 8 * r ^ 3 - 8 * r ^ 4 - 16 * r ^ 5) * 11 =
        r ^ 2 * (1 - 4 * r + 7 * r ^ 2 + 8 * r ^ 3 - 8 * r ^ 4) * 11 +
          16 * (-11 * r ^ 7) := by ring
    rw [this, Int.add_mul_emod_self_left]
  rw [hmod] at hd
  have h := div2k4_div_sub _ 3 (cWn1t m) ⟨1, rfl⟩ hd
  simpa using h

private lemma cB2_cong (m : ℕ) : Div2k 4 (cB4 m 2 - (cB2t m : ℚ)) := by
  rw [cB4_2_eq]
  have hd := dvd16_sub_of_poly_tri (fun x t => t * (2 * x - 1) ^ 2)
    (fun x1 x2 y1 y2 hx hy => by push_cast; rw [hx, hy]) 3 11 (by decide) m
  have h := div2k4_div_sub _ 3 (cB2t m) ⟨1, rfl⟩ hd
  convert h using 1
  simp only [cB2t]; push_cast; ring

private lemma cW2_cong (m : ℕ) : Div2k 4 (cW12_4 m 2 - (cW2t m : ℚ)) := by
  rw [cW12_4_2_eq]
  have hd := dvd16_sub_of_poly_tri
    (fun x t => 2 * (5 - 2 * (2 * x + 1) ^ 3) * t * (2 * x - 1) ^ 2 * (2 * x - 3) ^ 2)
    (fun x1 x2 y1 y2 hx hy => by push_cast; rw [hx, hy]) 15 15 (by decide) m
  have h := div2k4_div_sub _ 15 (cW2t m) ⟨7, rfl⟩ hd
  convert h using 1
  simp only [cW2t]; push_cast; ring

private lemma cB3_cong (m : ℕ) : Div2k 4 (cB4 m 3 - (cB3t m : ℚ)) := by
  rw [cB4_3_eq]
  have hd := dvd16_sub_of_poly_tri
    (fun x t => 2 * t * (x - 2) ^ 2 * (2 * x - 1) ^ 2 * (2 * x - 3) ^ 2)
    (fun x1 x2 y1 y2 hx hy => by push_cast; rw [hx, hy]) 15 15 (by decide) m
  have h := div2k4_div_sub _ 15 (cB3t m) ⟨7, rfl⟩ hd
  convert h using 1
  simp only [cB3t]; push_cast; ring

private lemma cW3_cong (m : ℕ) : Div2k 4 (cW12_4 m 3 - (cW3t m : ℚ)) := by
  rw [cW12_4_3_eq]
  have hd := dvd16_sub_of_poly_tri
    (fun x t => 17 * (7 - 2 * (2 * x + 1) ^ 3) * t * (x - 2) ^ 2 * (2 * x - 1) ^ 2 *
      (2 * x - 3) ^ 2 * (2 * x - 5) ^ 2)
    (fun x1 x2 y1 y2 hx hy => by push_cast; rw [hx, hy]) 315 3 (by decide) m
  have h := div2k4_div_sub _ 315 (cW3t m) ⟨157, rfl⟩ hd
  convert h using 1
  simp only [cW3t]; push_cast; ring

private lemma div2k0_of_cong {x : ℚ} {r : ℤ} (h : Div2k 4 (x - (r : ℚ))) : Div2k 0 x := by
  have h1 := (h.mono (by omega : 0 ≤ 4)).add (Div2k.of_int r)
  simpa using h1

private lemma Ytab_check :
    ∀ r < 16,
      (y1t1 r * Btab (r + 15) + y1t2 r * Btab (r + 14) + y1t3 r * Btab (r + 13) +
       y2t0 r * Btab (r + 15) + y2t1 r * Btab (r + 14) + y2t2 r * Btab (r + 13)) % 16 =
      Ytab r := by
  decide

private lemma Wtab_check :
    ∀ r < 16,
      (diagt r * Wtab r +
       cWn1t r * Wtab (r + 15) +
       (cB2t r + cW2t r) * Wtab (r + 14) +
       (cB3t r + cW3t r) * Wtab (r + 13) +
       cB2t r * Ytab (r + 14) +
       cB3t r * Ytab (r + 13) +
       (if r % 2 = 0 then ((r / 2 : ℕ) : ℤ) ^ 2 * Ytab (r + 15)
        else
          let q := (r - 1) / 2
          (r : ℤ) ^ 2 *
            (y1et1 q * Btab (2 * q + 15) + y1et2 q * Btab (2 * q + 14) +
             y2et0 q * Btab (2 * q + 15) + y2et1 q * Btab (2 * q + 14)))) % 16 =
      Wtab (r + 1) := by
  decide

private lemma Btab_mod16_eq (m1 m2 : ℕ) (h : m1 % 16 = m2 % 16) : Btab m1 = Btab m2 := by
  simp [Btab, h]

private lemma Wtab_mod16_eq (m1 m2 : ℕ) (h : m1 % 16 = m2 % 16) : Wtab m1 = Wtab m2 := by
  simp [Wtab, h]

private lemma Ytab_mod16_eq (m1 m2 : ℕ) (h : m1 % 16 = m2 % 16) : Ytab m1 = Ytab m2 := by
  simp [Ytab, Btab_mod16_eq m1 m2 h, Wtab_mod16_eq m1 m2 h]

private lemma y1Coeff_zero_of_lt {m r : ℕ} (h : m < r) : y1Coeff m r = 0 := by
  simp [y1Coeff, Nat.choose_eq_zero_of_lt (show 2 * m < 2 * r by omega)]

private lemma y2Coeff_zero_of_le {m r : ℕ} (h : m ≤ r) : y2Coeff m r = 0 := by
  simp [y2Coeff, Nat.choose_eq_zero_of_lt (show 2 * m < 2 * r + 1 by omega)]

private lemma cB4_zero_of_lt {m d : ℕ} (hd : 1 ≤ d) (h : m < d) : cB4 m d = 0 := by
  simp [cB4, Nat.choose_eq_zero_of_lt (show 2 * m < 2 * d - 1 by omega)]

private lemma cW12_4_zero_of_lt {m d : ℕ} (h : m < d) : cW12_4 m d = 0 := by
  simp [cW12_4, Nat.choose_eq_zero_of_lt (show 2 * m < 2 * d by omega)]

private lemma Yseq_cong_of_ih (m : ℕ)
    (ih : ∀ k < m, Div2k 0 (Bseq k) ∧ Div2k 4 (Bseq k - (Btab k : ℚ))) :
    Div2k 4 (Yseq m - (Ytab m : ℚ)) := by
  rw [Yseq_eq_sum]
  -- Split first sum into {1,2,3} and >=4; second sum into {0,1,2} and >=3
  have htail1 : Div2k 4 (∑ r ∈ (Finset.Ico 1 (m + 1)).filter (fun r => 4 ≤ r),
      y1Coeff m r * Bseq (m - r)) := by
    apply Div2k.sum
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    have h1 := y1Coeff_tail m r hr.2
    have h2 := (ih (m - r) (by omega)).1
    simpa using h1.mul h2
  have htail2 : Div2k 4 (∑ r ∈ (Finset.range m).filter (fun r => 3 ≤ r),
      y2Coeff m r * Bseq (m - 1 - r)) := by
    apply Div2k.sum
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have h1 := y2Coeff_tail m r hr.2 hr.1
    have h2 := (ih (m - 1 - r) (by omega)).1
    simpa using h1.mul h2
  have hsplit1 :
      ∑ r ∈ Finset.Ico 1 (m + 1), y1Coeff m r * Bseq (m - r) =
      (if 1 ≤ m then y1Coeff m 1 * Bseq (m - 1) else 0) +
      (if 2 ≤ m then y1Coeff m 2 * Bseq (m - 2) else 0) +
      (if 3 ≤ m then y1Coeff m 3 * Bseq (m - 3) else 0) +
      ∑ r ∈ (Finset.Ico 1 (m + 1)).filter (fun r => 4 ≤ r), y1Coeff m r * Bseq (m - r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (m + 1)) (fun r => 4 ≤ r), add_comm]
    congr 1
    have hsub : (Finset.Ico 1 (m + 1)).filter (fun r => ¬ 4 ≤ r) =
        ({1, 2, 3} : Finset ℕ).filter (fun r => r ≤ m) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hsub, Finset.sum_filter]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    ring
  have hsplit2 :
      ∑ r ∈ Finset.range m, y2Coeff m r * Bseq (m - 1 - r) =
      (if 1 ≤ m then y2Coeff m 0 * Bseq (m - 1) else 0) +
      (if 2 ≤ m then y2Coeff m 1 * Bseq (m - 2) else 0) +
      (if 3 ≤ m then y2Coeff m 2 * Bseq (m - 3) else 0) +
      ∑ r ∈ (Finset.range m).filter (fun r => 3 ≤ r), y2Coeff m r * Bseq (m - 1 - r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun r => 3 ≤ r), add_comm]
    congr 1
    have hsub : (Finset.range m).filter (fun r => ¬ 3 ≤ r) =
        ({0, 1, 2} : Finset ℕ).filter (fun r => r < m) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hsub, Finset.sum_filter]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true,
      Nat.sub_zero]
    have h1 : (0 < m) ↔ (1 ≤ m) := by omega
    have h2 : (1 < m) ↔ (2 ≤ m) := by omega
    have h3 : (2 < m) ↔ (3 ≤ m) := by omega
    simp only [h1, h2, h3, show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]
    ring
  -- Helper to handle guarded terms uniformly:
  have hterm : ∀ (c : ℚ) (ct : ℤ) (k : ℕ), 1 ≤ k → k ≤ 16 →
      Div2k 4 (c - (ct : ℚ)) → (m < k → c = 0) →
      Div2k 4 ((if k ≤ m then c * Bseq (m - k) else 0) -
        ((ct * Btab (m % 16 + (16 - k))) : ℚ)) := by
    intro c ct k hk1 hk16 hcc hzero
    by_cases hkm : k ≤ m
    · rw [if_pos hkm]
      have hB := ih (m - k) (by omega)
      have hBm : Btab (m - k) = Btab (m % 16 + (16 - k)) := by
        apply Btab_mod16_eq; omega
      rw [← hBm]
      have := Div2k.cong_mul (div2k0_of_cong hcc) (Div2k.of_int (Btab (m - k))) hcc hB.2
      simpa [Int.cast_mul] using this
    · rw [if_neg hkm]
      have hc0 : c = 0 := hzero (by omega)
      rw [hc0, zero_sub] at hcc
      have hneg := hcc.neg
      have hmul := hneg.mul (Div2k.of_int (Btab (m % 16 + (16 - k))))
      simpa [Int.cast_mul] using hmul.neg
  have hA1 := hterm (y1Coeff m 1) (y1t1 m) 1 (by omega) (by omega) (y1_1_cong m) (fun h => y1Coeff_zero_of_lt h)
  have hA2 := hterm (y1Coeff m 2) (y1t2 m) 2 (by omega) (by omega) (y1_2_cong m) (fun h => y1Coeff_zero_of_lt h)
  have hA3 := hterm (y1Coeff m 3) (y1t3 m) 3 (by omega) (by omega) (y1_3_cong m) (fun h => y1Coeff_zero_of_lt h)
  have hB1 := hterm (y2Coeff m 0) (y2t0 m) 1 (by omega) (by omega) (y2_0_cong m) (fun h => y2Coeff_zero_of_le (by omega))
  have hB2 := hterm (y2Coeff m 1) (y2t1 m) 2 (by omega) (by omega) (y2_1_cong m) (fun h => y2Coeff_zero_of_le (by omega))
  have hB3 := hterm (y2Coeff m 2) (y2t2 m) 3 (by omega) (by omega) (y2_2_cong m) (fun h => y2Coeff_zero_of_le (by omega))
  have hchk := Ytab_check (m % 16) (Nat.mod_lt m (by omega))
  have hYt : Ytab (m % 16) = Ytab m := Ytab_mod16_eq _ _ (Nat.mod_mod m 16)
  have hmod : ∀ f : ℕ → ℤ, (∀ n, f (n % 16) = f n) → True := fun _ _ => trivial
  have hy11 : y1t1 (m % 16) = y1t1 m := by simp [y1t1]
  have hy12 : y1t2 (m % 16) = y1t2 m := by simp [y1t2]
  have hy13 : y1t3 (m % 16) = y1t3 m := by simp [y1t3]
  have hy20 : y2t0 (m % 16) = y2t0 m := by simp [y2t0]
  have hy21 : y2t1 (m % 16) = y2t1 m := by simp [y2t1]
  have hy22 : y2t2 (m % 16) = y2t2 m := by simp [y2t2]
  rw [hy11, hy12, hy13, hy20, hy21, hy22, hYt] at hchk
  have hdvd : (16 : ℤ) ∣
      (y1t1 m * Btab (m % 16 + 15) + y1t2 m * Btab (m % 16 + 14) + y1t3 m * Btab (m % 16 + 13) +
       y2t0 m * Btab (m % 16 + 15) + y2t1 m * Btab (m % 16 + 14) + y2t2 m * Btab (m % 16 + 13)) -
      Ytab m := by
    have hYmod : Ytab m % 16 = Ytab m := by
      unfold Ytab; exact Int.emod_emod _ _
    omega
  have hcomb := (((((hA1.add hA2).add hA3).add ((hB1.add hB2).add hB3)).add
    (htail1.add htail2)).add (Div2k.of_dvd_int hdvd))
  rw [hsplit1, hsplit2]
  convert hcomb using 1
  norm_num
  ring

private lemma Yseq_even_div4_cong (q : ℕ)
    (ih : ∀ k < 2 * q, Div2k 0 (Bseq k) ∧ Div2k 4 (Bseq k - (Btab k : ℚ))) :
    Div2k 4 (Yseq (2 * q) / 4 -
      ((y1et1 q * Btab (2 * (q % 8) + 15) + y1et2 q * Btab (2 * (q % 8) + 14) +
        y2et0 q * Btab (2 * (q % 8) + 15) + y2et1 q * Btab (2 * (q % 8) + 14) : ℤ) : ℚ)) := by
  rw [Yseq_eq_sum, add_div, Finset.sum_div, Finset.sum_div]
  have hdiv_mul : ∀ (a b : ℚ), a * b / 4 = (a / 4) * b := fun a b => by ring
  simp only [hdiv_mul]
  have htail1 : Div2k 4 (∑ r ∈ (Finset.Ico 1 (2 * q + 1)).filter (fun r => 3 ≤ r),
      (y1Coeff (2 * q) r / 4) * Bseq (2 * q - r)) := by
    apply Div2k.sum
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    have h1 : Div2k 4 (y1Coeff (2 * q) r / 4) := by
      by_cases h4 : 4 ≤ r
      · exact y1Coeff_even_div4_tail q r h4
      · have hr3 : r = 3 := by omega
        subst hr3; exact y1Coeff_even_3_div4_div16 q
    simpa using h1.mul (ih (2 * q - r) (by omega)).1
  have htail2 : Div2k 4 (∑ r ∈ (Finset.range (2 * q)).filter (fun r => 2 ≤ r),
      (y2Coeff (2 * q) r / 4) * Bseq (2 * q - 1 - r)) := by
    apply Div2k.sum
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have h1 : Div2k 4 (y2Coeff (2 * q) r / 4) := by
      by_cases h3 : 3 ≤ r
      · exact y2Coeff_even_div4_tail q r h3 hr.1
      · have hr2 : r = 2 := by omega
        subst hr2; exact y2Coeff_even_2_div4_div16 q
    simpa using h1.mul (ih (2 * q - 1 - r) (by omega)).1
  have hsplit1 :
      ∑ r ∈ Finset.Ico 1 (2 * q + 1), (y1Coeff (2 * q) r / 4) * Bseq (2 * q - r) =
      (if 1 ≤ 2 * q then (y1Coeff (2 * q) 1 / 4) * Bseq (2 * q - 1) else 0) +
      (if 2 ≤ 2 * q then (y1Coeff (2 * q) 2 / 4) * Bseq (2 * q - 2) else 0) +
      ∑ r ∈ (Finset.Ico 1 (2 * q + 1)).filter (fun r => 3 ≤ r),
        (y1Coeff (2 * q) r / 4) * Bseq (2 * q - r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * q + 1)) (fun r => 3 ≤ r), add_comm]
    congr 1
    have hsub : (Finset.Ico 1 (2 * q + 1)).filter (fun r => ¬ 3 ≤ r) =
        ({1, 2} : Finset ℕ).filter (fun r => r ≤ 2 * q) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hsub, Finset.sum_filter]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true]
  have hsplit2 :
      ∑ r ∈ Finset.range (2 * q), (y2Coeff (2 * q) r / 4) * Bseq (2 * q - 1 - r) =
      (if 1 ≤ 2 * q then (y2Coeff (2 * q) 0 / 4) * Bseq (2 * q - 1) else 0) +
      (if 2 ≤ 2 * q then (y2Coeff (2 * q) 1 / 4) * Bseq (2 * q - 2) else 0) +
      ∑ r ∈ (Finset.range (2 * q)).filter (fun r => 2 ≤ r),
        (y2Coeff (2 * q) r / 4) * Bseq (2 * q - 1 - r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * q)) (fun r => 2 ≤ r), add_comm]
    congr 1
    have hsub : (Finset.range (2 * q)).filter (fun r => ¬ 2 ≤ r) =
        ({0, 1} : Finset ℕ).filter (fun r => r < 2 * q) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hsub, Finset.sum_filter]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.zero_ne_one, not_false_eq_true, Nat.sub_zero]
    have h1 : (0 < 2 * q) ↔ (1 ≤ 2 * q) := by omega
    have h2 : (1 < 2 * q) ↔ (2 ≤ 2 * q) := by omega
    simp only [h1, h2, show 2 * q - 1 - 1 = 2 * q - 2 by omega]
  have hterm : ∀ (c : ℚ) (ct : ℤ) (k : ℕ), 1 ≤ k → k ≤ 16 →
      Div2k 4 (c - (ct : ℚ)) → (2 * q < k → c = 0) →
      Div2k 4 ((if k ≤ 2 * q then c * Bseq (2 * q - k) else 0) -
        ((ct * Btab (2 * (q % 8) + (16 - k))) : ℚ)) := by
    intro c ct k hk1 hk16 hcc hzero
    by_cases hkm : k ≤ 2 * q
    · rw [if_pos hkm]
      have hB := ih (2 * q - k) (by omega)
      have hBm : Btab (2 * q - k) = Btab (2 * (q % 8) + (16 - k)) := by
        apply Btab_mod16_eq; omega
      rw [← hBm]
      simpa [Int.cast_mul] using
        Div2k.cong_mul (div2k0_of_cong hcc) (Div2k.of_int (Btab (2 * q - k))) hcc hB.2
    · rw [if_neg hkm]
      have hc0 : c = 0 := hzero (by omega)
      rw [hc0, zero_sub] at hcc
      have hmul := hcc.neg.mul (Div2k.of_int (Btab (2 * (q % 8) + (16 - k))))
      simpa [Int.cast_mul] using hmul.neg
  have hA1 := hterm (y1Coeff (2 * q) 1 / 4) (y1et1 q) 1 (by omega) (by omega) (y1e_1_cong q)
    (fun h => by rw [y1Coeff_zero_of_lt h, zero_div])
  have hA2 := hterm (y1Coeff (2 * q) 2 / 4) (y1et2 q) 2 (by omega) (by omega) (y1e_2_cong q)
    (fun h => by rw [y1Coeff_zero_of_lt h, zero_div])
  have hB1 := hterm (y2Coeff (2 * q) 0 / 4) (y2et0 q) 1 (by omega) (by omega) (y2e_0_cong q)
    (fun h => by rw [y2Coeff_zero_of_le (by omega), zero_div])
  have hB2 := hterm (y2Coeff (2 * q) 1 / 4) (y2et1 q) 2 (by omega) (by omega) (y2e_1_cong q)
    (fun h => by rw [y2Coeff_zero_of_le (by omega), zero_div])
  have hcomb := ((hA1.add hA2).add (hB1.add hB2)).add (htail1.add htail2)
  rw [hsplit1, hsplit2]
  convert hcomb using 1
  push_cast
  norm_num
  ring

private lemma W_and_B_mod16 :
    ∀ m : ℕ, Div2k 0 (Wseq m) ∧ Div2k 0 (Bseq m) ∧
      Div2k 4 (Wseq m - (Wtab m : ℚ)) ∧ Div2k 4 (Bseq m - (Btab m : ℚ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have hB0 : Bseq 0 = 1 := by simp [Bseq, A386381, T]
      have hW0 : Wseq 0 = 1 := by
        simp only [Wseq, Nat.mul_zero, Nat.factorial_zero, pow_zero, Nat.cast_one, one_pow,
          div_one, one_mul, wPS]
        rw [coeff_mul_eq_sum]
        simp [cosPS_const, uPS, cSeq_zero]
      rw [hW0, hB0]
      exact ⟨Div2k.of_nat 1, Div2k.of_nat 1,
        by simp [Wtab]; exact Div2k.zero 4, by simp [Btab]; exact Div2k.zero 4⟩
    | succ m =>
      -- Step 1: Prove Div2k 4 (Wseq (m + 1) - Wtab (m + 1))
      have hWsucc : Div2k 4 (Wseq (m + 1) - (Wtab (m + 1) : ℚ)) := by
        rw [Wseq_succ_eq]
        -- Helper: Yseq k satisfies Div2k 0 and Div2k 4 (Yseq k - Ytab k) for k <= m
        have hYih : ∀ k ≤ m, Div2k 0 (Yseq k) ∧ Div2k 4 (Yseq k - (Ytab k : ℚ)) := by
          intro k hk
          have hk' := ih k (by omega)
          have hY0 : Div2k 0 (Yseq k) := hk'.2.1.sub hk'.1
          have hY4 : Div2k 4 (Yseq k - (Ytab k : ℚ)) := by
            have hsub := hk'.2.2.2.sub hk'.2.2.1
            have hdvd : (16 : ℤ) ∣ (Btab k - Wtab k) - Ytab k := by
              unfold Ytab; omega
            have := hsub.add (Div2k.of_dvd_int hdvd)
            convert this using 1
            unfold Yseq; push_cast; ring
          exact ⟨hY0, hY4⟩
        -- Tails d >= 4 in both sums:
        have htailW : Div2k 4 (∑ d ∈ (Finset.Ico 1 (m + 1)).filter (fun d => 4 ≤ d),
            (cB4 m d + cW12_4 m d) * Wseq (m - d)) := by
          apply Div2k.sum; intro d hd
          simp only [Finset.mem_filter, Finset.mem_Ico] at hd
          have hc := (cB4_tail m d hd.2 (by omega)).add (cW12_4_tail m d hd.2)
          simpa using hc.mul (ih (m - d) (by omega)).1
        have htailY : Div2k 4 (∑ d ∈ (Finset.Ico 1 (m + 1)).filter (fun d => 4 ≤ d),
            cB4 m d * Yseq (m - d)) := by
          apply Div2k.sum; intro d hd
          simp only [Finset.mem_filter, Finset.mem_Ico] at hd
          simpa using (cB4_tail m d hd.2 (by omega)).mul (hYih (m - d) (by omega)).1
        have hsplitW :
            ∑ d ∈ Finset.Ico 1 (m + 1), (cB4 m d + cW12_4 m d) * Wseq (m - d) =
            (if 1 ≤ m then (cB4 m 1 + cW12_4 m 1) * Wseq (m - 1) else 0) +
            (if 2 ≤ m then (cB4 m 2 + cW12_4 m 2) * Wseq (m - 2) else 0) +
            (if 3 ≤ m then (cB4 m 3 + cW12_4 m 3) * Wseq (m - 3) else 0) +
            ∑ d ∈ (Finset.Ico 1 (m + 1)).filter (fun d => 4 ≤ d),
              (cB4 m d + cW12_4 m d) * Wseq (m - d) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (m + 1)) (fun d => 4 ≤ d), add_comm]
          congr 1
          have hsub : (Finset.Ico 1 (m + 1)).filter (fun d => ¬ 4 ≤ d) =
              ({1, 2, 3} : Finset ℕ).filter (fun d => d ≤ m) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hsub, Finset.sum_filter]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
          ring
        have hsplitY :
            ∑ d ∈ Finset.Ico 1 (m + 1), cB4 m d * Yseq (m - d) =
            (if 1 ≤ m then cB4 m 1 * Yseq (m - 1) else 0) +
            (if 2 ≤ m then cB4 m 2 * Yseq (m - 2) else 0) +
            (if 3 ≤ m then cB4 m 3 * Yseq (m - 3) else 0) +
            ∑ d ∈ (Finset.Ico 1 (m + 1)).filter (fun d => 4 ≤ d), cB4 m d * Yseq (m - d) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (m + 1)) (fun d => 4 ≤ d), add_comm]
          congr 1
          have hsub : (Finset.Ico 1 (m + 1)).filter (fun d => ¬ 4 ≤ d) =
              ({1, 2, 3} : Finset ℕ).filter (fun d => d ≤ m) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hsub, Finset.sum_filter]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
          ring
        -- Diagonal term:
        have hdiag_term : Div2k 4 (diagW m * Wseq m - ((diagt m * Wtab (m % 16)) : ℚ)) := by
          have hWm := ih m (Nat.lt_succ_self m)
          have hWt : Wtab m = Wtab (m % 16) := Wtab_mod16_eq _ _ (Nat.mod_mod m 16).symm
          rw [← hWt]
          simpa [Int.cast_mul] using
            Div2k.cong_mul (div2k0_of_cong (diag_cong m)) (Div2k.of_int (Wtab m))
              (diag_cong m) hWm.2.2.1
        -- Guarded W and Y terms for d = 1, 2, 3:
        have hWterm : ∀ (c : ℚ) (ct : ℤ) (d : ℕ), 1 ≤ d → d ≤ 16 →
            Div2k 4 (c - (ct : ℚ)) → (m < d → c = 0) →
            Div2k 4 ((if d ≤ m then c * Wseq (m - d) else 0) -
              ((ct * Wtab (m % 16 + (16 - d))) : ℚ)) := by
          intro c ct d hd1 hd16 hcc hzero
          by_cases hdm : d ≤ m
          · rw [if_pos hdm]
            have hW := ih (m - d) (by omega)
            have hWm : Wtab (m - d) = Wtab (m % 16 + (16 - d)) := by
              apply Wtab_mod16_eq; omega
            rw [← hWm]
            simpa [Int.cast_mul] using
              Div2k.cong_mul (div2k0_of_cong hcc) (Div2k.of_int (Wtab (m - d))) hcc hW.2.2.1
          · rw [if_neg hdm]
            have hc0 : c = 0 := hzero (by omega)
            rw [hc0, zero_sub] at hcc
            have hmul := hcc.neg.mul (Div2k.of_int (Wtab (m % 16 + (16 - d))))
            simpa [Int.cast_mul] using hmul.neg
        have hYterm : ∀ (c : ℚ) (ct : ℤ) (d : ℕ), 1 ≤ d → d ≤ 16 →
            Div2k 4 (c - (ct : ℚ)) → (m < d → c = 0) →
            Div2k 4 ((if d ≤ m then c * Yseq (m - d) else 0) -
              ((ct * Ytab (m % 16 + (16 - d))) : ℚ)) := by
          intro c ct d hd1 hd16 hcc hzero
          by_cases hdm : d ≤ m
          · rw [if_pos hdm]
            have hY := hYih (m - d) (by omega)
            have hYm : Ytab (m - d) = Ytab (m % 16 + (16 - d)) := by
              apply Ytab_mod16_eq; omega
            rw [← hYm]
            simpa [Int.cast_mul] using
              Div2k.cong_mul (div2k0_of_cong hcc) (Div2k.of_int (Ytab (m - d))) hcc hY.2
          · rw [if_neg hdm]
            have hc0 : c = 0 := hzero (by omega)
            rw [hc0, zero_sub] at hcc
            have hmul := hcc.neg.mul (Div2k.of_int (Ytab (m % 16 + (16 - d))))
            simpa [Int.cast_mul] using hmul.neg
        have hW1 := hWterm (cB4 m 1 + cW12_4 m 1) (cWn1t m) 1 (by omega) (by omega) (cWn1_cong m)
          (fun h => by rw [cB4_zero_of_lt (by omega) h, cW12_4_zero_of_lt h, add_zero])
        have hW2 := hWterm (cB4 m 2 + cW12_4 m 2) (cB2t m + cW2t m) 2 (by omega) (by omega)
          (by convert (cB2_cong m).add (cW2_cong m) using 1; push_cast; ring)
          (fun h => by rw [cB4_zero_of_lt (by omega) h, cW12_4_zero_of_lt h, add_zero])
        have hW3 := hWterm (cB4 m 3 + cW12_4 m 3) (cB3t m + cW3t m) 3 (by omega) (by omega)
          (by convert (cB3_cong m).add (cW3_cong m) using 1; push_cast; ring)
          (fun h => by rw [cB4_zero_of_lt (by omega) h, cW12_4_zero_of_lt h, add_zero])
        have hY2 := hYterm (cB4 m 2) (cB2t m) 2 (by omega) (by omega) (cB2_cong m) (fun h => cB4_zero_of_lt (by omega) h)
        have hY3 := hYterm (cB4 m 3) (cB3t m) 3 (by omega) (by omega) (cB3_cong m) (fun h => cB4_zero_of_lt (by omega) h)
        -- Special d = 1 Y term: (m^2 / 4) * Yseq (m - 1)
        set r := m % 16
        set y1_target : ℤ :=
          if r % 2 = 0 then ((r / 2 : ℕ) : ℤ) ^ 2 * Ytab (r + 15)
          else
            let q := (r - 1) / 2
            (r : ℤ) ^ 2 *
              (y1et1 q * Btab (2 * q + 15) + y1et2 q * Btab (2 * q + 14) +
               y2et0 q * Btab (2 * q + 15) + y2et1 q * Btab (2 * q + 14))
        have hY1 : Div2k 4 ((if 1 ≤ m then cB4 m 1 * Yseq (m - 1) else 0) - (y1_target : ℚ)) := by
          rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
          · have hr0 : r % 2 = 0 := by omega
            have hy1t : y1_target = ((r / 2 : ℕ) : ℤ) ^ 2 * Ytab (r + 15) := by
              simp only [y1_target, hr0, ↓reduceIte]
            rw [hy1t]
            by_cases hmpos : 1 ≤ m
            · rw [if_pos hmpos, cB4_1_eq]
              have hq : (m : ℚ) ^ 2 / 4 = (((m / 2 : ℕ) : ℚ) ^ 2) := by
                have : (m : ℚ) = 2 * ((m / 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : m = 2 * (m / 2))
                rw [this]; ring
              rw [hq]
              have hc : Div2k 4 ((((m / 2 : ℕ) : ℚ) ^ 2) - ((((r / 2 : ℕ) : ℤ) ^ 2 : ℤ) : ℚ)) := by
                have hd : (16 : ℤ) ∣ (((m / 2 : ℕ) : ℤ) ^ 2 - ((r / 2 : ℕ) : ℤ) ^ 2) := by
                  have hdiff : ((m / 2 : ℕ) : ℤ) = ((r / 2 : ℕ) : ℤ) + 8 * ((m / 16 : ℕ) : ℤ) := by omega
                  rw [hdiff]
                  exact ⟨((m / 16 : ℕ) : ℤ) * (((r / 2 : ℕ) : ℤ) + 4 * ((m / 16 : ℕ) : ℤ)), by ring⟩
                convert Div2k.of_dvd_int (k := 4) hd using 1
                simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast]
              have hYm := (hYih (m - 1) (by omega)).2
              have hYt : Ytab (m - 1) = Ytab (r + 15) := by apply Ytab_mod16_eq; omega
              rw [← hYt]
              simpa [Int.cast_mul, Int.cast_pow] using
                Div2k.cong_mul (Div2k.of_nat ((m / 2) ^ 2)) (Div2k.of_int (Ytab (m - 1))) hc hYm
            · have hmzero : m = 0 := by omega
              subst hmzero
              have hrzero : r = 0 := rfl
              simp [hrzero, Div2k.zero]
          · have hmpos : 1 ≤ m := by omega
            have hr1 : r % 2 ≠ 0 := by omega
            have hy1t : y1_target =
                (r : ℤ) ^ 2 *
                  (y1et1 ((r - 1) / 2) * Btab (2 * ((r - 1) / 2) + 15) +
                   y1et2 ((r - 1) / 2) * Btab (2 * ((r - 1) / 2) + 14) +
                   y2et0 ((r - 1) / 2) * Btab (2 * ((r - 1) / 2) + 15) +
                   y2et1 ((r - 1) / 2) * Btab (2 * ((r - 1) / 2) + 14)) := by
              simp only [y1_target, hr1, ↓reduceIte]
            rw [hy1t, if_pos hmpos, cB4_1_eq,
              show (m : ℚ) ^ 2 / 4 * Yseq (m - 1) = (m : ℚ) ^ 2 * (Yseq (m - 1) / 4) by ring]
            set q := (m - 1) / 2
            have hm1_eq : m - 1 = 2 * q := by omega
            rw [hm1_eq]
            have hYdiv := Yseq_even_div4_cong q (fun k hk =>
              ⟨(ih k (by omega)).2.1, (ih k (by omega)).2.2.2⟩)
            have hqmod : q % 8 = (r - 1) / 2 := by omega
            have hy1e1_eq : y1et1 q = y1et1 ((r - 1) / 2) := by
              -- Both depend only on q % 8! Check directly:
              have hq16 : (q % 16 : ℕ) % 8 = (r - 1) / 2 := by omega
              have hr_lt : (r - 1) / 2 < 8 := by omega
              have hq_lt : q % 16 < 16 := Nat.mod_lt q (by omega)
              unfold y1et1
              have hdiff : ((q % 16 : ℕ) : ℤ) = (((r - 1) / 2 : ℕ) : ℤ) +
                  8 * (((q % 16) / 8 : ℕ) : ℤ) := by omega
              have hr_mod : ((r - 1) / 2) % 16 = (r - 1) / 2 := Nat.mod_eq_of_lt (by omega)
              rw [hr_mod, hdiff]
              set a : ℤ := (((r - 1) / 2 : ℕ) : ℤ)
              set t : ℤ := (((q % 16) / 8 : ℕ) : ℤ)
              have : (a + 8 * t) ^ 2 * (4 * (a + 8 * t) - 1) ^ 2 =
                  a ^ 2 * (4 * a - 1) ^ 2 + 16 * (t * (a * (4 * a - 1) ^ 2 +
                    4 * t * (4 * a - 1) ^ 2 + 4 * (a + 8 * t) ^ 2 * (4 * a - 1) +
                    64 * t * (a + 8 * t) ^ 2)) := by ring
              rw [this, Int.add_mul_emod_self_left]
            have hy1e2_eq : y1et2 q = y1et2 ((r - 1) / 2) := by
              have hq16 : (q % 16 : ℕ) % 8 = (r - 1) / 2 := by omega
              have hr_mod : ((r - 1) / 2) % 16 = (r - 1) / 2 := Nat.mod_eq_of_lt (by omega)
              unfold y1et2
              rw [hr_mod]
              have hdiff : ((q % 16 : ℕ) : ℤ) = (((r - 1) / 2 : ℕ) : ℤ) +
                  8 * (((q % 16) / 8 : ℕ) : ℤ) := by omega
              rw [hdiff]
              set a : ℤ := (((r - 1) / 2 : ℕ) : ℤ)
              set t : ℤ := (((q % 16) / 8 : ℕ) : ℤ)
              have hdiv : (16 : ℤ) ∣
                  (-((a + 8 * t) * (2 * (a + 8 * t) - 1) * (4 * (a + 8 * t) - 1) *
                    (4 * (a + 8 * t) - 3)) ^ 2 * 11) -
                  (-(a * (2 * a - 1) * (4 * a - 1) * (4 * a - 3)) ^ 2 * 11) := by
                apply dvd16_of_zmod16_eq
                have h2 : ((2 * (a + 8 * t) : ℤ) : ZMod 16) = ((2 * a : ℤ) : ZMod 16) := by
                  apply zmod16_eq_of_dvd; exact ⟨t, by ring⟩
                have h4 : ((4 * (a + 8 * t) : ℤ) : ZMod 16) = ((4 * a : ℤ) : ZMod 16) := by
                  apply zmod16_eq_of_dvd; exact ⟨2 * t, by ring⟩
                have hsq : (((a + 8 * t) ^ 2 : ℤ) : ZMod 16) = ((a ^ 2 : ℤ) : ZMod 16) := by
                  apply zmod16_eq_of_dvd; exact ⟨t * (a + 4 * t), by ring⟩
                have hrw : (-((a + 8 * t) * (2 * (a + 8 * t) - 1) * (4 * (a + 8 * t) - 1) *
                    (4 * (a + 8 * t) - 3)) ^ 2 * 11) =
                    -((a + 8 * t) ^ 2) * (2 * (a + 8 * t) - 1) ^ 2 * (4 * (a + 8 * t) - 1) ^ 2 *
                      (4 * (a + 8 * t) - 3) ^ 2 * 11 := by ring
                rw [hrw]
                push_cast at h2 h4 hsq ⊢
                rw [hsq, h2, h4]
                ring
              omega
            have hy2e0_eq : y2et0 q = y2et0 ((r - 1) / 2) := by
              have hr_mod : ((r - 1) / 2) % 16 = (r - 1) / 2 := Nat.mod_eq_of_lt (by omega)
              unfold y2et0
              rw [hr_mod]
              have hdiff : ((q % 16 : ℕ) : ℤ) = (((r - 1) / 2 : ℕ) : ℤ) +
                  8 * (((q % 16) / 8 : ℕ) : ℤ) := by omega
              rw [hdiff]
              set a : ℤ := (((r - 1) / 2 : ℕ) : ℤ)
              set t : ℤ := (((q % 16) / 8 : ℕ) : ℤ)
              have : (a + 8 * t) ^ 2 = a ^ 2 + 16 * (t * (a + 4 * t)) := by ring
              rw [this, Int.add_mul_emod_self_left]
            have hy2e1_eq : y2et1 q = y2et1 ((r - 1) / 2) := by
              have hr_mod : ((r - 1) / 2) % 16 = (r - 1) / 2 := Nat.mod_eq_of_lt (by omega)
              unfold y2et1
              rw [hr_mod]
              have hdiff : ((q % 16 : ℕ) : ℤ) = (((r - 1) / 2 : ℕ) : ℤ) +
                  8 * (((q % 16) / 8 : ℕ) : ℤ) := by omega
              rw [hdiff]
              set a : ℤ := (((r - 1) / 2 : ℕ) : ℤ)
              set t : ℤ := (((q % 16) / 8 : ℕ) : ℤ)
              have hdiv : (16 : ℤ) ∣
                  (-2 * ((a + 8 * t) * (2 * (a + 8 * t) - 1) * (4 * (a + 8 * t) - 1)) ^ 2 * 11) -
                  (-2 * (a * (2 * a - 1) * (4 * a - 1)) ^ 2 * 11) := by
                apply dvd16_of_zmod16_eq
                have h2 : ((2 * (a + 8 * t) : ℤ) : ZMod 16) = ((2 * a : ℤ) : ZMod 16) := by
                  apply zmod16_eq_of_dvd; exact ⟨t, by ring⟩
                have h4 : ((4 * (a + 8 * t) : ℤ) : ZMod 16) = ((4 * a : ℤ) : ZMod 16) := by
                  apply zmod16_eq_of_dvd; exact ⟨2 * t, by ring⟩
                have hsq : (((a + 8 * t) ^ 2 : ℤ) : ZMod 16) = ((a ^ 2 : ℤ) : ZMod 16) := by
                  apply zmod16_eq_of_dvd; exact ⟨t * (a + 4 * t), by ring⟩
                have hrw : (-2 * ((a + 8 * t) * (2 * (a + 8 * t) - 1) * (4 * (a + 8 * t) - 1)) ^ 2 * 11) =
                    -2 * ((a + 8 * t) ^ 2) * (2 * (a + 8 * t) - 1) ^ 2 * (4 * (a + 8 * t) - 1) ^ 2 * 11 := by ring
                rw [hrw]
                push_cast at h2 h4 hsq ⊢
                rw [hsq, h2, h4]
                ring
              omega
            rw [hqmod, hy1e1_eq, hy1e2_eq, hy2e0_eq, hy2e1_eq] at hYdiv
            have hm2 : Div2k 4 ((m : ℚ) ^ 2 - (((r : ℤ) ^ 2 : ℤ) : ℚ)) := by
              have hd : (16 : ℤ) ∣ ((m : ℤ) ^ 2 - (r : ℤ) ^ 2) := by
                have hdiff : (m : ℤ) = (r : ℤ) + 16 * ((m / 16 : ℕ) : ℤ) := by omega
                rw [hdiff]
                exact ⟨((m / 16 : ℕ) : ℤ) * (2 * (r : ℤ) + 16 * ((m / 16 : ℕ) : ℤ)), by ring⟩
              convert Div2k.of_dvd_int (k := 4) hd using 1
              push_cast; ring
            simpa [Int.cast_mul, Int.cast_pow] using
              Div2k.cong_mul (Div2k.of_nat (m ^ 2)) (Div2k.of_int _) hm2 hYdiv
        -- Assemble all pieces using Wtab_check:
        have hchk := Wtab_check r (Nat.mod_lt m (by omega))
        have hd_eq : diagt r = diagt m := by simp [diagt, r]
        have hw1_eq : cWn1t r = cWn1t m := by simp [cWn1t, r]
        have hb2_eq : cB2t r = cB2t m := by simp [cB2t, r]
        have hw2_eq : cW2t r = cW2t m := by simp [cW2t, r]
        have hb3_eq : cB3t r = cB3t m := by simp [cB3t, r]
        have hw3_eq : cW3t r = cW3t m := by simp [cW3t, r]
        have hWt1 : Wtab (r + 1) = Wtab (m + 1) := by apply Wtab_mod16_eq; omega
        rw [hd_eq, hw1_eq, hb2_eq, hw2_eq, hb3_eq, hw3_eq, hWt1] at hchk
        have hWt_mod : Wtab (m + 1) % 16 = Wtab (m + 1) := by
          unfold Wtab
          have := Nat.mod_lt (m + 1) (by omega : 0 < 16)
          interval_cases ((m + 1) % 16) <;> decide
        have hdvd : (16 : ℤ) ∣
            (diagt m * Wtab r +
             cWn1t m * Wtab (r + 15) +
             (cB2t m + cW2t m) * Wtab (r + 14) +
             (cB3t m + cW3t m) * Wtab (r + 13) +
             cB2t m * Ytab (r + 14) +
             cB3t m * Ytab (r + 13) +
             y1_target) - Wtab (m + 1) := by
          change (16 : ℤ) ∣ _ - _
          omega
        have hcomb := (((((hdiag_term.add ((hW1.add hW2).add hW3)).add
          ((hY1.add hY2).add hY3)).add (htailW.add htailY))).add (Div2k.of_dvd_int hdvd))
        rw [hsplitW, hsplitY]
        convert hcomb using 1
        push_cast
        norm_num
        ring
      -- Step 2: Deduce Div2k 4 (Bseq (m + 1) - Btab (m + 1)) from Yseq_cong_of_ih!
      have hYsucc : Div2k 4 (Yseq (m + 1) - (Ytab (m + 1) : ℚ)) :=
        Yseq_cong_of_ih (m + 1) (fun k hk => ⟨(ih k hk).2.1, (ih k hk).2.2.2⟩)
      have hBsucc : Div2k 4 (Bseq (m + 1) - (Btab (m + 1) : ℚ)) := by
        have hdvd : (16 : ℤ) ∣ (Wtab (m + 1) + Ytab (m + 1)) - Btab (m + 1) := by
          unfold Ytab; omega
        have hcomb := (hWsucc.add hYsucc).add (Div2k.of_dvd_int hdvd)
        convert hcomb using 1
        unfold Yseq; push_cast; ring
      exact ⟨div2k0_of_cong hWsucc, div2k0_of_cong hBsucc, hWsucc, hBsucc⟩

/-!
## Section 5: Positivity, even and odd cases of `main`, and `OMA.solution`
-/

private lemma T_pos : ∀ n k, 1 ≤ k → k ≤ n → 1 ≤ T n k := by
  intro n
  induction n with
  | zero => intro k hk1 hk2; omega
  | succ n ih =>
    intro k hk1 hk2
    cases n with
    | zero =>
      have hk : k = 1 := by omega
      subst hk; simp [T]
    | succ n =>
      induction k with
      | zero => omega
      | succ k ihk =>
        cases k with
        | zero =>
          rw [T]
          exact ih (n + 1) (by omega) le_rfl
        | succ k =>
          rw [T]
          have := ihk (by omega) (by omega)
          omega

private lemma A386381_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A386381 n := by
  exact T_pos n n hn le_rfl

private lemma A386381_ne_zero (n : ℕ) (hn : 1 ≤ n) : A386381 n ≠ 0 :=
  Nat.ne_of_gt (A386381_pos n hn)

private lemma padicValNat_two_eq {n k : ℕ} (hn : n ≠ 0) (h1 : 2 ^ k ∣ n) (h2 : ¬ 2 ^ (k + 1) ∣ n) :
    padicValNat 2 n = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : k ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn).mp h1
  have hlt : ¬ k + 1 ≤ padicValNat 2 n := fun h => h2 ((padicValNat_dvd_iff_le hn).mpr h)
  omega

private lemma padicValNat_two_of_mod16 {x r : ℕ} (hx : x % 16 = r) (hr : 1 ≤ r) (_hr16 : r < 16) :
    padicValNat 2 x = padicValNat 2 r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : x = 16 * (x / 16) + r := by omega
  have hxr : x ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hlt : padicValNat 2 r < 4 := by
    by_contra hge
    have hd : 2 ^ 4 ∣ r := (padicValNat_dvd_iff_le hr0).mpr (by omega)
    omega
  have hdvd_le : ∀ k ≤ 3, (2 ^ k ∣ x) ↔ (2 ^ k ∣ r) := by
    intro k hk
    have h16 : 2 ^ k ∣ 16 := by interval_cases k <;> decide
    rw [h1]
    constructor
    · intro h
      have h' : 2 ^ k ∣ 16 * (x / 16) := dvd_mul_of_dvd_left h16 _
      exact (Nat.dvd_add_right h').mp h
    · intro h
      exact dvd_add (dvd_mul_of_dvd_left h16 _) h
  have hle : padicValNat 2 r ≤ padicValNat 2 x := by
    rw [← padicValNat_dvd_iff_le hxr]
    exact (hdvd_le (padicValNat 2 r) (by omega)).mpr pow_padicValNat_dvd
  have hge : padicValNat 2 x ≤ padicValNat 2 r := by
    by_contra hgt
    have hsucc : padicValNat 2 r + 1 ≤ padicValNat 2 x := by omega
    have hdx : 2 ^ (padicValNat 2 r + 1) ∣ x := (padicValNat_dvd_iff_le hxr).mpr hsucc
    have h4 : padicValNat 2 r + 1 ≤ 4 := by omega
    by_cases h3 : padicValNat 2 r + 1 ≤ 3
    · have hdr : 2 ^ (padicValNat 2 r + 1) ∣ r := (hdvd_le _ h3).mp hdx
      have := (padicValNat_dvd_iff_le hr0).mp hdr
      omega
    · have h4eq : padicValNat 2 r + 1 = 4 := by omega
      rw [h4eq] at hdx
      have : 16 ∣ x := hdx
      omega
  omega

private lemma main_even (m : ℕ) :
    (a (2 * m + 2) : ℤ) = (2 * m + 2 : ℕ) + 1 - padicValNat 2 (A386381 (2 * m + 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hWB := W_and_B_mod16 m
  have hdvd : 2 ^ (2 * m) ∣ A386381 (2 * m + 2) := Div2k.dvd_nat_of_div hWB.2.1
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : q ≠ 0 := by
    have hne := A386381_ne_zero (2 * m + 2) (by omega)
    intro h0; subst h0; simp at hq; exact hne hq
  have hBq : Bseq m = (q : ℚ) := by
    simp only [Bseq, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : ((2 : ℚ) ^ (2 * m)) ≠ 0 := by positivity
    field_simp
  have hcong := hWB.2.2.2
  rw [hBq] at hcong
  have hmod_int := Div2k.mod_eq_of_sub hcong
  have hBtab_bounds : 1 ≤ Btab m ∧ Btab m < 16 := by
    unfold Btab
    have := Nat.mod_lt m (by omega : 0 < 16)
    interval_cases (m % 16) <;> decide
  have hq_mod : q % 16 = (Btab m).toNat := by
    have h1 : (q : ℤ) % 16 = Btab m := by
      simpa [Int.emod_eq_of_lt (by omega : 0 ≤ Btab m) hBtab_bounds.2] using hmod_int
    omega
  have hvq : padicValNat 2 q = padicValNat 2 (Btab m).toNat :=
    padicValNat_two_of_mod16 hq_mod (by omega) (by omega)
  have hvA : padicValNat 2 (A386381 (2 * m + 2)) = 2 * m + padicValNat 2 (Btab m).toNat := by
    rw [hq, padicValNat.mul (by positivity) hq_pos, padicValNat.prime_pow, hvq]
  rw [hvA]
  have htab_a : padicValNat 2 (Btab m).toNat + a (2 * m + 2) = 3 := by
    have hm16 : (2 * m + 2) % 16 = (2 * (m % 16) + 2) % 16 := by omega
    have hm2 : (2 * m + 2) % 2 ≠ 1 := by omega
    have hne0 : 2 * m + 2 ≠ 0 := by omega
    have ha_eq : a (2 * m + 2) =
        if (2 * (m % 16) + 2) % 16 = 0 ∨ (2 * (m % 16) + 2) % 16 = 2 ∨
           (2 * (m % 16) + 2) % 16 = 8 ∨ (2 * (m % 16) + 2) % 16 = 10 then 3
        else if (2 * (m % 16) + 2) % 16 = 4 ∨ (2 * (m % 16) + 2) % 16 = 12 then 2
        else if (2 * (m % 16) + 2) % 16 = 6 then 0
        else 1 := by
      unfold a
      rw [if_neg hm2, hm16, if_neg hne0]
    rw [ha_eq]
    unfold Btab
    have hlt := Nat.mod_lt m (by omega : 0 < 16)
    interval_cases (m % 16)
    · change padicValNat 2 1 + _ = 3
      rw [show padicValNat 2 1 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 2 + _ = 3
      rw [show padicValNat 2 2 = 1 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 8 + _ = 3
      rw [show padicValNat 2 8 = 3 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 7 + _ = 3
      rw [show padicValNat 2 7 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 9 + _ = 3
      rw [show padicValNat 2 9 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 10 + _ = 3
      rw [show padicValNat 2 10 = 1 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 12 + _ = 3
      rw [show padicValNat 2 12 = 2 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 7 + _ = 3
      rw [show padicValNat 2 7 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 9 + _ = 3
      rw [show padicValNat 2 9 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 2 + _ = 3
      rw [show padicValNat 2 2 = 1 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 8 + _ = 3
      rw [show padicValNat 2 8 = 3 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 7 + _ = 3
      rw [show padicValNat 2 7 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 9 + _ = 3
      rw [show padicValNat 2 9 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 10 + _ = 3
      rw [show padicValNat 2 10 = 1 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 12 + _ = 3
      rw [show padicValNat 2 12 = 2 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
    · change padicValNat 2 15 + _ = 3
      rw [show padicValNat 2 15 = 0 from padicValNat_two_eq (by decide) (by decide) (by decide)]; decide
  omega

private lemma gSeq_even_odd (m : ℕ) : Div2k 1 (gSeq (2 * m) - 1) := by
  have h := congrArg (PowerSeries.coeff (2 * m)) split_ode_cos.1
  rw [map_add, show PowerSeries.coeff (2 * m) uPS = cSeq (2 * m) by simp [uPS],
    coeff_mul_eq_sum, coeff_mul_eq_sum] at h
  have hmul := congrArg (((2 * m).factorial : ℚ) * ·) h
  rw [mul_add, ← show gSeq (2 * m) = ((2 * m).factorial : ℚ) * cSeq (2 * m) from rfl] at hmul
  have hg : gSeq (2 * m) =
      ((2 * m).factorial : ℚ) * (∑ j ∈ Finset.range (2 * m + 1),
        PowerSeries.coeff j cosPS * PowerSeries.coeff (2 * m - j) Hv) -
      ((2 * m).factorial : ℚ) * (∑ j ∈ Finset.range (2 * m + 1),
        PowerSeries.coeff j sinPS * PowerSeries.coeff (2 * m - j) vPS) := by
    linarith
  -- Filter first sum to j = 2*(m - k) (k = 0..m):
  have hs1 :
      ((2 * m).factorial : ℚ) * (∑ j ∈ Finset.range (2 * m + 1),
        PowerSeries.coeff j cosPS * PowerSeries.coeff (2 * m - j) Hv) =
      (-1 : ℚ) ^ m +
      ∑ k ∈ Finset.Ico 1 (m + 1),
        (-1 : ℚ) ^ (m - k) * (Nat.choose (2 * m) (2 * k) : ℚ) *
          ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * Bseq k := by
    rw [Finset.mul_sum]
    have hf :
        ∑ j ∈ Finset.range (2 * m + 1),
          ((2 * m).factorial : ℚ) * (PowerSeries.coeff j cosPS * PowerSeries.coeff (2 * m - j) Hv) =
        ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 0),
          ((2 * m).factorial : ℚ) * (PowerSeries.coeff j cosPS * PowerSeries.coeff (2 * m - j) Hv) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · rw [coeff_cosPS_odd (by omega), zero_mul, mul_zero]
    rw [hf]
    have hre :
        ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 0),
          ((2 * m).factorial : ℚ) * (PowerSeries.coeff j cosPS * PowerSeries.coeff (2 * m - j) Hv) =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ (m - k) * (Nat.choose (2 * m) (2 * k) : ℚ) *
            ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * Bseq k := by
      symm
      refine Finset.sum_bij (fun k _ => 2 * (m - k)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_range] at hk1 hk2; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨m - j / 2, by simp, by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hsub : 2 * m - 2 * (m - k) = 2 * k := by omega
        rw [hsub, coeff_Hv_eq_Bseq]
        have hch : ((2 * m).factorial : ℚ) =
            (Nat.choose (2 * m) (2 * k) : ℚ) * ((2 * k).factorial : ℚ) *
            ((2 * (m - k)).factorial : ℚ) := by
          have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * m by omega)
          rw [show 2 * m - 2 * k = 2 * (m - k) by omega] at hc
          exact_mod_cast hc.symm
        have h1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((2 * (m - k)).factorial : ℚ) ≠ 0 := by positivity
        simp only [cosPS, PowerSeries.coeff_mk, ec, show 2 * (m - k) % 2 = 0 by omega,
          show 2 * (m - k) / 2 = m - k by omega, ↓reduceIte]
        rw [hch]
        field_simp
    rw [hre, Finset.sum_range_succ']
    have hB0 : Bseq 0 = 1 := by simp [Bseq, A386381, T]
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.choose_zero_right, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, hB0]
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Ico]; omega
    · intro x1 _ x2 _ heq; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k - 1, by simp; omega, by omega⟩
    · intro x _; rfl
  -- Filter second sum to j = 2*(m - 1 - k) + 1 (k = 0..m-1):
  have hs2 :
      ((2 * m).factorial : ℚ) * (∑ j ∈ Finset.range (2 * m + 1),
        PowerSeries.coeff j sinPS * PowerSeries.coeff (2 * m - j) vPS) =
      ∑ k ∈ Finset.range m,
        (-1 : ℚ) ^ (m - 1 - k) * (Nat.choose (2 * m) (2 * k + 1) : ℚ) *
          ((2 : ℚ) ^ (2 * k) / ((2 * k + 1).factorial : ℚ)) * Bseq k := by
    rw [Finset.mul_sum]
    have hf :
        ∑ j ∈ Finset.range (2 * m + 1),
          ((2 * m).factorial : ℚ) * (PowerSeries.coeff j sinPS * PowerSeries.coeff (2 * m - j) vPS) =
        ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => j % 2 = 1),
          ((2 * m).factorial : ℚ) * (PowerSeries.coeff j sinPS * PowerSeries.coeff (2 * m - j) vPS) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · rw [coeff_sinPS_even (by omega), zero_mul, mul_zero]
    rw [hf]
    symm
    refine Finset.sum_bij (fun k _ => 2 * (m - 1 - k) + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_range] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨m - 1 - j / 2, by simp; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hsub : 2 * m - (2 * (m - 1 - k) + 1) = 2 * k + 1 := by omega
      rw [hsub, coeff_vPS_eq_Bseq]
      have hch : ((2 * m).factorial : ℚ) =
          (Nat.choose (2 * m) (2 * k + 1) : ℚ) * ((2 * k + 1).factorial : ℚ) *
          ((2 * (m - 1 - k) + 1).factorial : ℚ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * k + 1 ≤ 2 * m by omega)
        rw [show 2 * m - (2 * k + 1) = 2 * (m - 1 - k) + 1 by omega] at hc
        exact_mod_cast hc.symm
      have h1 : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((2 * (m - 1 - k) + 1).factorial : ℚ) ≠ 0 := by positivity
      simp only [sinPS, PowerSeries.coeff_mk, es,
        show (2 * (m - 1 - k) + 1) % 2 = 1 by omega,
        show (2 * (m - 1 - k) + 1) / 2 = m - 1 - k by omega, ↓reduceIte]
      rw [hch]
      field_simp
  -- Every k >= 1 term in hs1 has Div2k 1 (since v2(2^(2k) / (2k)!) = s2(k) >= 1)
  have hpow_div : ∀ k, 1 ≤ k → Div2k 1 ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) := by
    intro k hk
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set v := padicValNat 2 ((2 * k).factorial)
    have hv : v = 2 * k - s2 k := by dsimp only [v]; rw [padicValNat_two_factorial, s2_two_mul]
    rcases pow_padicValNat_dvd (p := 2) (n := (2 * k).factorial) with ⟨u, hu⟩
    have hu_odd : Odd (u : ℤ) := by
      by_contra hev
      have h2u : 2 ∣ u := by
        rw [Int.not_odd_iff_even] at hev
        rcases hev with ⟨t, ht⟩
        exact ⟨t.toNat, by omega⟩
      rcases h2u with ⟨u', rfl⟩
      have hdvd : 2 ^ (v + 1) ∣ (2 * k).factorial := ⟨u', by rw [hu]; ring⟩
      have := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hdvd
      omega
    have hs1' : 1 ≤ s2 k := s2_ge_one hk
    have hs_le : s2 k ≤ 2 * k := by have := s2_le k; omega
    refine ⟨2 ^ (s2 k - 1), (u : ℤ), hu_odd, ?_⟩
    have hu' : ((2 * k).factorial : ℚ) = (2 : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
    have h2pow : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ v * ((2 : ℚ) ^ 1 * (2 : ℚ) ^ (s2 k - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2ne : ((2 : ℚ) ^ v) ≠ 0 := by positivity
    rw [hu', h2pow]
    push_cast
    field_simp
  have hd1 : Div2k 1 (∑ k ∈ Finset.Ico 1 (m + 1),
      (-1 : ℚ) ^ (m - k) * (Nat.choose (2 * m) (2 * k) : ℚ) *
        ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * Bseq k) := by
    apply Div2k.sum; intro k hk
    simp only [Finset.mem_Ico] at hk
    have h1 : Div2k 0 ((-1 : ℚ) ^ (m - k) * (Nat.choose (2 * m) (2 * k) : ℚ)) := by
      exact_mod_cast Div2k.of_int ((-1 : ℤ) ^ (m - k) * (Nat.choose (2 * m) (2 * k) : ℤ))
    have h2 := hpow_div k hk.1
    have h3 := (W_and_B_mod16 k).2.1
    have h123 := (h1.mul h2).mul h3
    simpa [mul_assoc] using h123
  -- Every term in hs2 has Div2k 1 (for k = 0: C(2*m, 1) = 2*m is even; for k >= 1: 2^(2k)/(2k+1)! has Div2k 1)
  have hd2 : Div2k 1 (∑ k ∈ Finset.range m,
      (-1 : ℚ) ^ (m - 1 - k) * (Nat.choose (2 * m) (2 * k + 1) : ℚ) *
        ((2 : ℚ) ^ (2 * k) / ((2 * k + 1).factorial : ℚ)) * Bseq k) := by
    apply Div2k.sum; intro k hk
    simp only [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hch : Nat.choose (2 * m) 1 = 2 * m := Nat.choose_one_right (2 * m)
      have hB0 : Bseq 0 = 1 := by simp [Bseq, A386381, T]
      simp only [Nat.mul_zero, zero_add, Nat.sub_zero, hch, pow_zero, Nat.factorial_one, Nat.cast_one,
        div_one, mul_one, hB0]
      have hd : (2 : ℤ) ^ 1 ∣ ((-1 : ℤ) ^ (m - 1) * (2 * (m : ℤ))) :=
        ⟨(-1 : ℤ) ^ (m - 1) * (m : ℤ), by ring⟩
      convert Div2k.of_dvd_int (k := 1) hd using 1
      push_cast; ring
    · have hk1 : 1 ≤ k := by omega
      have h1 : Div2k 0 ((-1 : ℚ) ^ (m - 1 - k) * (Nat.choose (2 * m) (2 * k + 1) : ℚ)) := by
        exact_mod_cast Div2k.of_int ((-1 : ℤ) ^ (m - 1 - k) * (Nat.choose (2 * m) (2 * k + 1) : ℤ))
      have h2 : Div2k 1 ((2 : ℚ) ^ (2 * k) / ((2 * k + 1).factorial : ℚ)) := by
        have hodd : Odd ((2 * k + 1 : ℕ) : ℤ) := ⟨(k : ℤ), by omega⟩
        have hdiv := (hpow_div k hk1).div_odd_int hodd
        convert hdiv using 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        have h1' : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
        have h2' : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
        field_simp
      have h3 := (W_and_B_mod16 k).2.1
      simpa [mul_assoc] using (h1.mul h2).mul h3
  have hsign : Div2k 1 ((-1 : ℚ) ^ m - 1) := by
    have hd : (2 : ℤ) ^ 1 ∣ ((-1 : ℤ) ^ m - 1) := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
      · rw [show (-1 : ℤ) ^ m = -1 by
          rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]; norm_num]
        norm_num
    convert Div2k.of_dvd_int (k := 1) hd using 1
    push_cast; ring
  rw [hg, hs1, hs2]
  have hcomb := (hsign.add hd1).sub hd2
  convert hcomb using 1
  ring

private lemma main_odd (m : ℕ) :
    (a (2 * m + 1) : ℤ) = (2 * m + 1 : ℕ) + 1 - padicValNat 2 (A386381 (2 * m + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : (A386381 (2 * m + 1) : ℚ) = ((2 * m).factorial : ℚ) * gSeq (2 * m) := by
    rw [A386381_eq_cSeq (2 * m), gSeq]; ring
  rcases gSeq_even_odd m with ⟨k, b, hb, hkb⟩
  have hg : gSeq (2 * m) = ((2 * k + b : ℤ) : ℚ) / (b : ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := by rcases hb with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
    have h1 : gSeq (2 * m) - 1 = 2 * (k : ℚ) / (b : ℚ) := by simpa using hkb
    push_cast
    field_simp
    have := congrArg (· * (b : ℚ)) h1
    field_simp at this
    linarith
  have hb0 : (b : ℚ) ≠ 0 := by rcases hb with ⟨t, rfl⟩; exact_mod_cast (by omega : (2 * t + 1 : ℤ) ≠ 0)
  have hmul_q : ((A386381 (2 * m + 1) : ℤ) * b : ℚ) =
      (((2 * m).factorial : ℤ) * (2 * k + b) : ℚ) := by
    rw [hg] at hA
    have := congrArg (· * (b : ℚ)) hA
    field_simp at this
    push_cast at this ⊢
    linarith
  have hmul_z : (A386381 (2 * m + 1) : ℤ) * b = ((2 * m).factorial : ℤ) * (2 * k + b) := by
    exact_mod_cast hmul_q
  have hmul_nat : A386381 (2 * m + 1) * b.natAbs = (2 * m).factorial * (2 * k + b).natAbs := by
    have := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using this
  have hb_odd : ¬ 2 ∣ b.natAbs := by
    rcases hb with ⟨t, rfl⟩
    omega
  have hkb_odd : ¬ 2 ∣ (2 * k + b).natAbs := by
    rcases hb with ⟨t, rfl⟩
    omega
  have hb_ne : b.natAbs ≠ 0 := by intro h; rw [h] at hb_odd; exact hb_odd (dvd_zero 2)
  have hkb_ne : (2 * k + b).natAbs ≠ 0 := by intro h; rw [h] at hkb_odd; exact hkb_odd (dvd_zero 2)
  have hv := congrArg (padicValNat 2) hmul_nat
  rw [padicValNat.mul (A386381_ne_zero _ (by omega)) hb_ne,
    padicValNat.mul (Nat.factorial_ne_zero _) hkb_ne,
    padicValNat.eq_zero_of_not_dvd hb_odd, padicValNat.eq_zero_of_not_dvd hkb_odd,
    add_zero, add_zero, padicValNat_two_factorial] at hv
  have ha_odd : a (2 * m + 1) = 1 + s2 (2 * m + 1) := by
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp [a, hmod, s2]
  have hs_eq : s2 (2 * m + 1) = s2 (2 * m) + 1 := by
    rw [s2_two_mul_add_one, s2_two_mul]
  have hs_le : s2 (2 * m) ≤ 2 * m := s2_le (2 * m)
  rw [hv, ha_odd, hs_eq]
  omega

private theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = n + 1 - padicValNat 2 (A386381 n) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hne : n = 2 * ((n - 2) / 2) + 2 := by omega
    rw [hne]
    exact main_even ((n - 2) / 2)
  · have hno : n = 2 * (n / 2) + 1 := by omega
    rw [hno]
    exact main_odd (n / 2)

end OMA.S_oeis_a402435

theorem OMA.solution : type_of% @OMA.S_oeis_a402435.main :=
  OMA.S_oeis_a402435.main_proof
