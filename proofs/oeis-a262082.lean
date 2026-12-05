import OMAStatements.S_oeis_a262082

/-!
# OEIS A262082: coefficients of P(n,x) = 1 + x P^n + x^2 P^(2n) + x^3 P^(3n)

Proves the closed formula for `[x^k] P^m` via formal Lagrange inversion in `PowerSeries ℚ`:
setting `u = X * P^n`, the equation becomes `P = 1 + u + u^2 + u^3 = (1 + u)^3 - 2*u*(1 + u)`.
Inverting `X ↦ X * (1 + X + X^2 + X^3)^(-n)` and transporting derivatives yields
`(n*k + m) * [X^k] (P^m) = m * [X^k] ((1 + X + X^2 + X^3)^(n*k + m))`.
Expanding `((1 + X)^3 - 2*X*(1 + X))^N` gives the stated binomial sum.
-/

namespace OMA.P_oeis_a262082

open Finset PowerSeries

section

variable {R : Type*} [CommRing R]

private lemma coeff_subst_X_mul (f u : PowerSeries R) (n : ℕ) :
    coeff n (f.subst (X * u)) =
      ∑ k ∈ range (n + 1), coeff k f * coeff (n - k) (u ^ k) := by
  have hsubst : HasSubst (X * u) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hsubst]
  classical
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_pow, coeff_X_pow_mul', if_pos hkn, smul_eq_mul]
  · intro k hk
    by_contra hm
    have hkn : ¬ k ≤ n := by simpa [mem_range, Nat.lt_succ_iff] using hm
    apply hk
    change coeff k f • coeff n ((X * u) ^ k) = 0
    rw [mul_pow, coeff_X_pow_mul', if_neg hkn, smul_zero]

private lemma coeff_mul_subst_X_mul (P f u : PowerSeries R) (n : ℕ) :
    coeff n (P * f.subst (X * u)) =
      ∑ k ∈ range (n + 1), coeff k f * coeff (n - k) (P * u ^ k) := by
  let G : PowerSeries R := ∑ k ∈ range (n + 1), C (coeff k f) * (X * u) ^ k
  have hG (m : ℕ) (hm : m ≤ n) : coeff m (f.subst (X * u)) = coeff m G := by
    rw [coeff_subst_X_mul, show G = _ from rfl, map_sum]
    rw [← sum_subset (range_mono (Nat.succ_le_succ hm))]
    · apply sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_pos hkm]
    · intro k _ hkm
      have hkn : ¬ k ≤ m := by simpa [mem_range, Nat.lt_succ_iff] using hkm
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_neg hkn, mul_zero]
  have he : coeff n (P * f.subst (X * u)) = coeff n (P * G) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro ij hij
    rw [hG ij.2 ((Nat.le_add_left _ _).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hij))]
  rw [he, show G = _ from rfl, mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hterm : P * (C (coeff k f) * (X * u) ^ k) =
      C (coeff k f) * (X ^ k * (P * u ^ k)) := by rw [mul_pow]; ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', if_pos hkn]

end

private lemma pow_inv_product (f : PowerSeries ℚ) (hf : f.constantCoeff ≠ 0)
    {k j : ℕ} (hj : j ≤ k) :
    f ^ k * (f⁻¹) ^ j = f ^ (k - j) := by
  calc
    _ = f ^ (k - j) * (f ^ j * (f⁻¹) ^ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = _ := by rw [← mul_pow, PowerSeries.mul_inv_cancel f hf, one_pow, mul_one]

private lemma derivative_X_mul_inv (f : PowerSeries ℚ) :
    (PowerSeries.derivative ℚ) (X * f⁻¹) = f⁻¹ - X * (f⁻¹) ^ 2 * (PowerSeries.derivative ℚ) f := by
  rw [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_inv']
  simp only [smul_eq_mul, mul_one]
  ring

private lemma change_of_variable_term (f : PowerSeries ℚ) (hf : f.constantCoeff ≠ 0)
    (a : ℕ) :
    coeff a (f ^ (a + 1) * (PowerSeries.derivative ℚ) (X * f⁻¹)) = if a = 0 then 1 else 0 := by
  rw [derivative_X_mul_inv]
  cases a with
  | zero =>
    simp only [zero_add, pow_one, if_true]
    have he : f * (f⁻¹ - X * (f⁻¹) ^ 2 * (PowerSeries.derivative ℚ) f) =
        1 - X * (f * (f⁻¹) ^ 2 * (PowerSeries.derivative ℚ) f) := by
      rw [mul_sub, PowerSeries.mul_inv_cancel f hf]
      ring
    rw [he, map_sub, coeff_zero_X_mul, sub_zero, coeff_zero_eq_constantCoeff, map_one]
  | succ a =>
    have h1 : f ^ (a + 1 + 1) * f⁻¹ = f ^ (a + 1) := by
      simpa only [pow_one, Nat.add_sub_cancel] using
        (pow_inv_product f hf (k := a + 1 + 1) (j := 1) (by omega))
    have h2 : f ^ (a + 1 + 1) * (f⁻¹) ^ 2 = f ^ a := by
      simpa only [show a + 1 + 1 - 2 = a by omega] using
        (pow_inv_product f hf (k := a + 1 + 1) (j := 2) (by omega))
    have he : f ^ (a + 1 + 1) * (f⁻¹ - X * (f⁻¹) ^ 2 * (PowerSeries.derivative ℚ) f) =
        f ^ (a + 1) - X * (f ^ a * (PowerSeries.derivative ℚ) f) := by
      rw [mul_sub]
      calc
        _ = f ^ (a + 1 + 1) * f⁻¹ -
            X * ((f ^ (a + 1 + 1) * (f⁻¹) ^ 2) * (PowerSeries.derivative ℚ) f) := by ring
        _ = _ := by rw [h1, h2]
    have hd := PowerSeries.coeff_derivative (f ^ (a + 1)) a
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel] at hd
    have hn : ((a + 1 : ℕ) : PowerSeries ℚ) = C (a + 1 : ℚ) := by simp
    rw [hn, mul_assoc, coeff_C_mul] at hd
    have heq : coeff (a + 1) (f ^ (a + 1)) = coeff a (f ^ a * (PowerSeries.derivative ℚ) f) := by
      have hne : (a : ℚ) + 1 ≠ 0 := by positivity
      exact (mul_left_cancel₀ hne (by simpa only [mul_comm] using hd)).symm
    rw [he, map_sub, coeff_succ_X_mul, heq, sub_self, if_neg (Nat.succ_ne_zero a)]

private lemma coefficient_change (f g : PowerSeries ℚ) (hf : f.constantCoeff ≠ 0) (n : ℕ) :
    coeff n (f ^ (n + 1) * (PowerSeries.derivative ℚ) (X * f⁻¹) * g.subst (X * f⁻¹)) =
      coeff n g := by
  classical
  rw [coeff_mul_subst_X_mul]
  rw [sum_eq_single n]
  · have he : f ^ (n + 1) * (PowerSeries.derivative ℚ) (X * f⁻¹) * (f⁻¹) ^ n =
        f ^ (0 + 1) * (PowerSeries.derivative ℚ) (X * f⁻¹) := by
      calc
        _ = (f ^ (n + 1) * (f⁻¹) ^ n) * (PowerSeries.derivative ℚ) (X * f⁻¹) := by ring
        _ = _ := by rw [pow_inv_product f hf (by omega), show n + 1 - n = 0 + 1 by omega]
    rw [he, Nat.sub_self, change_of_variable_term f hf, if_pos rfl, mul_one]
  · intro j hj hne
    have hle : j ≤ n := by have := mem_range.mp hj; omega
    have hn : n - j ≠ 0 := by omega
    have he : f ^ (n + 1) * (PowerSeries.derivative ℚ) (X * f⁻¹) * (f⁻¹) ^ j =
        f ^ (n - j + 1) * (PowerSeries.derivative ℚ) (X * f⁻¹) := by
      calc
        _ = (f ^ (n + 1) * (f⁻¹) ^ j) * (PowerSeries.derivative ℚ) (X * f⁻¹) := by ring
        _ = _ := by rw [pow_inv_product f hf (by omega), show n + 1 - j = n - j + 1 by omega]
    rw [he, change_of_variable_term f hf, if_neg hn, mul_zero]
  · simp

private noncomputable def poly3 (Q : PowerSeries ℚ) : PowerSeries ℚ :=
  1 + Q + Q ^ 2 + Q ^ 3

private noncomputable def Agree (n : ℕ) (P Q : PowerSeries ℚ) : Prop :=
  ∀ k < n, coeff k P = coeff k Q

private lemma agree_refl (n : ℕ) (P : PowerSeries ℚ) : Agree n P P := fun _ _ => rfl

private lemma Agree.add {n : ℕ} {P Q R S : PowerSeries ℚ}
    (h : Agree n P Q) (hh : Agree n R S) : Agree n (P + R) (Q + S) := by
  intro k hk
  rw [map_add, map_add, h _ hk, hh _ hk]

private lemma Agree.mul {n : ℕ} {P Q R S : PowerSeries ℚ}
    (h : Agree n P Q) (hh : Agree n R S) : Agree n (P * R) (Q * S) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro x hx
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega), hh x.2 (by omega)]

private lemma Agree.pow {n : ℕ} {P Q : PowerSeries ℚ} (h : Agree n P Q) (k : ℕ) :
    Agree n (P ^ k) (Q ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact agree_refl _ _
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

private lemma Agree.mulX {n : ℕ} {P Q : PowerSeries ℚ} (h : Agree n P Q) :
    Agree (n + 1) (X * P) (X * Q) := by
  intro k hk
  cases k with
  | zero => simp only [coeff_zero_X_mul]
  | succ k => rw [coeff_succ_X_mul, coeff_succ_X_mul]; exact h k (by omega)

private lemma Agree.poly3 {k : ℕ} {P Q : PowerSeries ℚ} (h : Agree k P Q) :
    Agree k (poly3 P) (poly3 Q) :=
  (((agree_refl _ 1).add h).add (h.pow 2)).add (h.pow 3)

private lemma eq_poly3 {n : ℕ} {P : PowerSeries ℚ}
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)) :
    P = poly3 (X * P ^ n) := by
  unfold poly3
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, Nat.mul_comm n 3]
  exact hP

private noncomputable def f (n : ℕ) : PowerSeries ℚ := (poly3 X) ^ n

private lemma f_constant (n : ℕ) : (f n).constantCoeff = 1 := by
  simp [f, poly3]

private lemma inverse_substitution {n : ℕ} {P : PowerSeries ℚ}
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)) :
    (X * P ^ n).subst (X * (f n)⁻¹) = X := by
  let Y : PowerSeries ℚ := X * P ^ n
  let U : PowerSeries ℚ := X * (f n)⁻¹
  let V := Y.subst U
  have hY : Y = X * (poly3 Y) ^ n := by
    change X * P ^ n = X * (poly3 Y) ^ n
    exact congrArg (fun A : PowerSeries ℚ => X * A ^ n) (eq_poly3 hP)
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have ho : (1 : PowerSeries ℚ).subst U = 1 := by rw [← coe_substAlgHom hU, map_one]
  have hV : V = U * (poly3 V) ^ n := by
    dsimp only [V]
    conv_lhs => rw [hY]
    rw [subst_mul hU, subst_X hU, subst_pow hU]
    unfold poly3
    rw [subst_add hU, subst_add hU, subst_add hU, ho, subst_pow hU, subst_pow hU]
  have hX : (X : PowerSeries ℚ) = U * (poly3 X) ^ n := by
    change X = (X * (f n)⁻¹) * f n
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [f_constant]; exact one_ne_zero), mul_one]
  have ha (k : ℕ) : Agree k V X := by
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      have hh := (agree_refl k ((f n)⁻¹)).mul (ih.poly3.pow n)
      have hz := hh.mulX
      conv_lhs => rw [hV]
      conv_rhs => rw [hX]
      simpa only [U, mul_assoc] using hz
  ext k
  exact ha (k + 1) k (by omega)

private lemma poly3_substitution {n : ℕ} {P : PowerSeries ℚ}
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)) :
    P.subst (X * (f n)⁻¹) = poly3 X := by
  let U : PowerSeries ℚ := X * (f n)⁻¹
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have ho : (1 : PowerSeries ℚ).subst U = 1 := by rw [← coe_substAlgHom hU, map_one]
  have h := inverse_substitution hP
  change (X * P ^ n).subst U = X at h
  change P.subst U = poly3 X
  rw [eq_poly3 hP]
  unfold poly3
  rw [subst_add hU, subst_add hU, subst_add hU, ho, subst_pow hU, subst_pow hU, h]

private lemma eq_constant {n : ℕ} {P : PowerSeries ℚ}
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)) :
    P.constantCoeff = 1 := by
  have h := congrArg (constantCoeff (R := ℚ)) (eq_poly3 hP)
  simpa [poly3] using h

private lemma derivative_transport (n : ℕ) (G : PowerSeries ℚ) (k : ℕ) :
    coeff k ((f n) ^ (k + 1) * (PowerSeries.derivative ℚ) (G.subst (X * (f n)⁻¹))) =
      coeff k ((PowerSeries.derivative ℚ) G) := by
  have hsub : HasSubst (X * (f n)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [derivative_subst hsub]
  have h := coefficient_change (f n) ((PowerSeries.derivative ℚ) G)
    (by rw [f_constant]; exact one_ne_zero) k
  convert h using 1
  congr 1
  ring

private lemma coeff_power_transport {n : ℕ} {P : PowerSeries ℚ}
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n))
    (m k : ℕ) (hm : 0 < m) :
    ((n * k + m : ℕ) : ℚ) * coeff k (P ^ m) =
      (m : ℚ) * coeff k ((poly3 (PowerSeries.X : PowerSeries ℚ)) ^ (n * k + m)) := by
  cases k with
  | zero =>
    simp only [mul_zero, zero_add, coeff_zero_eq_constantCoeff, map_pow, eq_constant hP, one_pow,
      poly3, map_add, map_one, constantCoeff_X, show (3 : ℕ) = 2 + 1 from rfl,
      pow_succ, map_mul, add_zero, mul_zero, mul_one]
  | succ k =>
    let t := n * (k + 1) + m
    let Q : PowerSeries ℚ :=
      (poly3 (PowerSeries.X : PowerSeries ℚ)) ^ (t - 1) *
        (PowerSeries.derivative ℚ) (poly3 (PowerSeries.X : PowerSeries ℚ))
    have hsub : HasSubst (X * (f n)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
    have hA := derivative_transport n (P ^ m) k
    rw [subst_pow hsub, poly3_substitution hP, coeff_derivative] at hA
    have hmul :
        (f n) ^ (k + 1) *
            (PowerSeries.derivative ℚ) ((poly3 (PowerSeries.X : PowerSeries ℚ)) ^ m) =
          (m : PowerSeries ℚ) * Q := by
      rw [derivative_pow]
      dsimp only [Q, t, f]
      rw [← pow_mul]
      calc
        _ = (m : PowerSeries ℚ) *
            ((poly3 (PowerSeries.X : PowerSeries ℚ)) ^ (n * (k + 1)) *
              (poly3 (PowerSeries.X : PowerSeries ℚ)) ^ (m - 1) *
              (PowerSeries.derivative ℚ) (poly3 (PowerSeries.X : PowerSeries ℚ))) := by ring
        _ = _ := by rw [← pow_add, show n * (k + 1) + (m - 1) = n * (k + 1) + m - 1 by omega]
    rw [hmul] at hA
    have hB := PowerSeries.coeff_derivative ((poly3 (PowerSeries.X : PowerSeries ℚ)) ^ t) k
    rw [derivative_pow, mul_assoc] at hB
    change coeff k ((t : PowerSeries ℚ) * Q) = _ at hB
    have hC (r : ℕ) : (r : PowerSeries ℚ) = C (r : ℚ) := by simp
    rw [hC, coeff_C_mul] at hA hB
    have hK : (k : ℚ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hK
    change ((t : ℕ) : ℚ) * coeff (k + 1) (P ^ m) * ((k : ℚ) + 1) =
      (m : ℚ) * coeff (k + 1) ((poly3 (PowerSeries.X : PowerSeries ℚ)) ^ t) * ((k : ℚ) + 1)
    linear_combination -(t : ℚ) * hA + (m : ℚ) * hB

private lemma coeff_one_add_X (N k : ℕ) :
    coeff k ((1 + X : PowerSeries ℚ) ^ N) = (N.choose k : ℚ) := by
  have h : (1 + X : PowerSeries ℚ) ^ N =
      (((1 : Polynomial ℚ) + Polynomial.X) ^ N).toPowerSeries := by simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma coeff_poly3 (N k : ℕ) :
    coeff k ((poly3 (PowerSeries.X : PowerSeries ℚ)) ^ N) =
      ∑ j ∈ Finset.range (k + 1),
        (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) := by
  have hbase : poly3 (PowerSeries.X : PowerSeries ℚ) =
      (1 + (X : PowerSeries ℚ)) ^ 3 + (-2 * X * (1 + X)) := by
    unfold poly3
    ring
  rw [hbase, add_comm, add_pow, map_sum]
  let B : PowerSeries ℚ := 1 + X
  let term (j : ℕ) :=
    coeff k ((-2 * X * B) ^ j * (B ^ 3) ^ (N - j) * ((N.choose j : ℕ) : PowerSeries ℚ))
  change (∑ j ∈ range (N + 1), term j) = _
  let s := range (max N k + 1)
  have hleft (j : ℕ) (hj : j ∉ range (N + 1)) : term j = 0 := by
    have h : N < j := by simpa [mem_range] using hj
    simp [term, Nat.choose_eq_zero_of_lt h]
  have hright (j : ℕ) (hj : j ∉ range (k + 1)) : term j = 0 := by
    have h : k < j := by simpa [mem_range] using hj
    dsimp only [term]
    have hp : (-2 * X * B) ^ j * (B ^ 3) ^ (N - j) * ((N.choose j : ℕ) : PowerSeries ℚ) =
        X ^ j * ((-2 : PowerSeries ℚ) ^ j * B ^ j * (B ^ 3) ^ (N - j) *
          ((N.choose j : ℕ) : PowerSeries ℚ)) := by
      rw [mul_pow, mul_pow]
      ring
    rw [hp, coeff_X_pow_mul', if_neg (not_le.mpr h)]
  have hn : range (N + 1) ⊆ s := range_mono (Nat.succ_le_succ (le_max_left _ _))
  have hk : range (k + 1) ⊆ s := range_mono (Nat.succ_le_succ (le_max_right _ _))
  have hsum : (∑ j ∈ range (N + 1), term j) = (∑ j ∈ range (k + 1), term j) :=
    (sum_subset hn (fun j _ hj => hleft j hj)).trans (sum_subset hk (fun j _ hj => hright j hj)).symm
  rw [hsum]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := mem_range.mp hj; omega
  by_cases hjN : j ≤ N
  · dsimp only [term]
    have hc : ((N.choose j : ℕ) : PowerSeries ℚ) = C (N.choose j : ℚ) := by simp
    have hs : (-2 : PowerSeries ℚ) ^ j = C ((-2 : ℚ) ^ j) := by
      rw [show (-2 : PowerSeries ℚ) = C (-2 : ℚ) by rw [map_neg, map_ofNat], ← map_pow]
    have hpow : (-2 * X * B) ^ j * (B ^ 3) ^ (N - j) * ((N.choose j : ℕ) : PowerSeries ℚ) =
        C ((-2 : ℚ) ^ j) * C (N.choose j : ℚ) * (X ^ j * B ^ (3 * N - 2 * j)) := by
      rw [mul_pow, mul_pow, hs, hc, ← pow_mul]
      calc
        C ((-2 : ℚ) ^ j) * X ^ j * B ^ j * B ^ (3 * (N - j)) * C (N.choose j : ℚ) =
            C ((-2 : ℚ) ^ j) * C (N.choose j : ℚ) * (X ^ j * (B ^ j * B ^ (3 * (N - j)))) := by ring
        _ = _ := by rw [← pow_add, show j + 3 * (N - j) = 3 * N - 2 * j by omega]
    rw [hpow, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_pos hjk]
    dsimp only [B]
    rw [coeff_one_add_X]
    ring
  · have hz := Nat.choose_eq_zero_of_lt (show N < j by omega)
    simp [term, hz]

private lemma coeff_P_pow (n : ℕ) {P : PowerSeries ℚ}
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n))
    (m k : ℕ) (hm : 0 < m) :
    coeff k (P ^ m) = OMA.S_oeis_a262082.B m n k := by
  have h := coeff_power_transport hP m k hm
  rw [coeff_poly3] at h
  have ht : ((n * k + m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n * k + m ≠ 0 by omega)
  unfold OMA.S_oeis_a262082.B
  apply mul_left_cancel₀ ht
  rw [h]
  have hsum : (∑ j ∈ range (k + 1),
      (-2 : ℚ) ^ j * ((n * k + m).choose j : ℚ) * ((3 * (n * k + m) - 2 * j).choose (k - j) : ℚ)) =
      ∑ j ∈ range (k + 1),
        (-2 : ℚ) ^ j * ((n * k + m).choose j : ℚ) * ((3 * n * k + 3 * m - 2 * j).choose (k - j) : ℚ) := by
    apply sum_congr rfl
    intro j _
    rw [show 3 * (n * k + m) - 2 * j = 3 * n * k + 3 * m - 2 * j by rw [mul_add, ← mul_assoc]]
  rw [← hsum]
  push_cast
  field_simp

private lemma main_proof : ∀ n : ℕ, ∀ P : PowerSeries ℚ,
    P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n) →
      (∀ k : ℕ, coeff k P = 1 / ((n * k + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.range (k + 1),
        (-2 : ℚ) ^ j * ((n * k + 1).choose j : ℚ) * ((3 * n * k + 3 - 2 * j).choose (k - j) : ℚ)) ∧
      (0 < n → ∀ m : ℕ, 0 < m → ∀ k : ℕ, coeff k (P ^ m) = OMA.S_oeis_a262082.B m n k) := by
  intro n P hP
  refine ⟨?_, ?_⟩
  · intro k
    have h1 := coeff_P_pow n hP 1 k one_pos
    simp only [pow_one, OMA.S_oeis_a262082.B, Nat.cast_one, mul_one] at h1
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, show (3 : ℕ) * 1 = 3 from rfl] using h1
  · intro _ m hm k
    exact coeff_P_pow n hP m k hm

end OMA.P_oeis_a262082

theorem OMA.solution : type_of% @OMA.S_oeis_a262082.main :=
  OMA.P_oeis_a262082.main_proof
