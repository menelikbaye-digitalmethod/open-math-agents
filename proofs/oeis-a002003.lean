import OMAStatements.S_oeis_a002003
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Checked again against main after the statement PR #66168 was merged.
-- Proof sketch (Lagrange inversion done by hand with formal residues):
-- * G (1 - F) = G - X G^2 - X G^3 = 1, so 1 - F = G⁻¹ and both forms agree.
-- * Existence of G: the iterates G_0 = 1, G_(k+1) = 1 + X G_k^2 + X G_k^3 agree modulo X^(k+1);
--   their coefficientwise limit satisfies the equation.
-- * With V = X G^2: G (1 - V) = 1 + V, hence G' = 2 (1 - V)^(-2) V' and, for n = m + 1,
--   (G⁻¹^n)' = P(V) V' (G⁻¹)^(2n) with P(v) = -2n (1 + v)^m (1 - v)^(-(m+2)).
-- * Residue lemma: for U invertible and V = X U, the coefficient of X^m in
--   V^j V' U^(-(m+1)) is 1 if j = m and 0 for j < m (derivative of U^(-k) argument).
-- * Splitting P(v) = trunc_n P + v^n (polynomial)(1 - v)^(-(m+2)) (a polynomial identity
--   evaluated at V) gives n [x^n] G^(-n) = [v^m] P = -2n Sum C(m,i) C(2m+1-i, m+1) = -n a(n).

namespace OMAProof.A2003

open PowerSeries

/-! ## Existence of G, by iteration -/

/-- The iterates `G₀ = 1`, `G_{k+1} = 1 + X G_k^2 + X G_k^3`. -/
noncomputable def it : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => 1 + X * it k ^ 2 + X * it k ^ 3

lemma it_succ_sub (k : ℕ) : (X : PowerSeries ℚ) ^ (k + 1) ∣ it (k + 1) - it k := by
  induction k with
  | zero => exact ⟨1 + 1, by simp [it]; ring⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (it (k + 1) + it k + it (k + 1) ^ 2 + it (k + 1) * it k + it k ^ 2), ?_⟩
    have e : it (k + 1 + 1) - it (k + 1) =
        X * ((it (k + 1) - it k) *
          (it (k + 1) + it k + it (k + 1) ^ 2 + it (k + 1) * it k + it k ^ 2)) := by
      simp only [it]; ring
    rw [e, hc]; ring

lemma it_stable (k l : ℕ) : (X : PowerSeries ℚ) ^ (k + 1) ∣ it (k + l) - it k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : (X : PowerSeries ℚ) ^ (k + 1) ∣ it (k + l + 1) - it (k + l) :=
      (pow_dvd_pow X (by omega)).trans (it_succ_sub (k + l))
    have e : it (k + (l + 1)) - it k = (it (k + l + 1) - it (k + l)) + (it (k + l) - it k) := by
      rw [show k + (l + 1) = k + l + 1 by omega]; ring
    rw [e]; exact dvd_add h1 ih

/-- The limit of the iterates. -/
noncomputable def Glim : PowerSeries ℚ := mk fun j => coeff j (it j)

lemma coeff_it_eq (d k : ℕ) (h : d ≤ k) : coeff d (it k) = coeff d (it d) := by
  have := it_stable d (k - d)
  rw [show d + (k - d) = k by omega] at this
  have h2 := (X_pow_dvd_iff.mp this) d (by omega)
  rw [map_sub, sub_eq_zero] at h2
  exact h2

lemma Glim_sub (k : ℕ) : (X : PowerSeries ℚ) ^ (k + 1) ∣ Glim - it k := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, sub_eq_zero, Glim, coeff_mk, coeff_it_eq d k (by omega)]

lemma Glim_eq : Glim = 1 + X * Glim ^ 2 + X * Glim ^ 3 := by
  rw [← sub_eq_zero]
  ext d
  rw [map_zero]
  have hdiv : (X : PowerSeries ℚ) ^ (d + 1) ∣ Glim - (1 + X * Glim ^ 2 + X * Glim ^ 3) := by
    obtain ⟨c1, hc1⟩ := Glim_sub (d + 1)
    obtain ⟨c2, hc2⟩ := Glim_sub d
    have e : Glim - (1 + X * Glim ^ 2 + X * Glim ^ 3) =
        (Glim - it (d + 1)) - X * ((Glim - it d) *
          (Glim + it d + Glim ^ 2 + Glim * it d + it d ^ 2)) := by
      simp only [it]; ring
    rw [e, hc1, hc2]
    exact ⟨X * c1 - X * c2 * (Glim + it d + Glim ^ 2 + Glim * it d + it d ^ 2), by ring⟩
  exact (X_pow_dvd_iff.mp hdiv) d (by omega)

/-! ## Coefficients of `(1 - X)^(-(d+1))` -/

/-- `D d = Σ C(d + j, d) X^j`, the series of `(1 - X)^(-(d+1))`. -/
noncomputable def D (d : ℕ) : PowerSeries ℚ := mk fun j => ((d + j).choose d : ℚ)

lemma D_zero_mul : D 0 * (1 - X) = 1 := by
  ext j
  rw [mul_sub, mul_one, map_sub]
  cases j with
  | zero => simp [D]
  | succ j => simp [D, coeff_succ_mul_X]

lemma D_succ_mul (d : ℕ) : D (d + 1) * (1 - X) = D d := by
  ext j
  rw [mul_sub, mul_one, map_sub]
  cases j with
  | zero => simp [D]
  | succ j =>
    simp only [D, coeff_mk, coeff_succ_mul_X]
    rw [show d + 1 + (j + 1) = (d + j + 1) + 1 by omega, Nat.choose_succ_succ,
      show d + 1 + j = d + j + 1 by omega, show d + (j + 1) = d + j + 1 by omega]
    push_cast; ring

lemma D_mul_pow (d : ℕ) : D d * (1 - X) ^ (d + 1) = 1 := by
  induction d with
  | zero => simpa using D_zero_mul
  | succ d ih =>
    rw [pow_succ', ← mul_assoc, D_succ_mul, ih]

/-! ## Derivatives -/

lemma deriv_mul' (f g : PowerSeries ℚ) :
    d⁄dX ℚ (f * g) = f * d⁄dX ℚ g + g * d⁄dX ℚ f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma deriv_XU (U : PowerSeries ℚ) : d⁄dX ℚ (X * U) = U + X * d⁄dX ℚ U := by
  rw [deriv_mul', derivative_X]; ring

lemma deriv_Ui (U Ui : PowerSeries ℚ) (h : U * Ui = 1) :
    d⁄dX ℚ Ui = -(Ui ^ 2 * d⁄dX ℚ U) := by
  have e := congrArg (d⁄dX ℚ) h
  rw [deriv_mul', derivative_one] at e
  linear_combination Ui * e - d⁄dX ℚ Ui * h

/-! ## The residue computation -/

lemma residue (U Ui : PowerSeries ℚ) (h : U * Ui = 1) (j k : ℕ) :
    coeff (j + k) ((X * U) ^ j * d⁄dX ℚ (X * U) * Ui ^ (j + k + 1)) =
      if k = 0 then 1 else 0 := by
  have hj : U ^ j * Ui ^ j = 1 := by rw [← mul_pow, h, one_pow]
  have e1 : (X * U) ^ j * d⁄dX ℚ (X * U) * Ui ^ (j + k + 1) =
      X ^ j * (Ui ^ k + X * (d⁄dX ℚ U * Ui ^ (k + 1))) := by
    rw [deriv_XU]
    calc (X * U) ^ j * (U + X * d⁄dX ℚ U) * Ui ^ (j + k + 1)
        = X ^ j * (U ^ j * Ui ^ j) * ((U * Ui) * Ui ^ k + X * (d⁄dX ℚ U * Ui ^ (k + 1))) := by
          ring
      _ = _ := by rw [hj, h]; ring
  rw [e1, coeff_X_pow_mul', if_pos (by omega), show j + k - j = k by omega, map_add]
  cases k with
  | zero => simp
  | succ l =>
    rw [coeff_succ_X_mul]
    have hd : d⁄dX ℚ (Ui ^ (l + 1)) = C (-((l : ℚ) + 1)) * (d⁄dX ℚ U * Ui ^ (l + 2)) := by
      rw [derivative_pow, deriv_Ui U Ui h, Nat.add_sub_cancel]
      simp only [map_neg, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      ring
    have hc := coeff_derivative (Ui ^ (l + 1)) l
    rw [hd, coeff_C_mul] at hc
    have hl : ((l : ℚ) + 1) ≠ 0 := by positivity
    have : ((l : ℚ) + 1) * (coeff (l + 1) (Ui ^ (l + 1)) +
        coeff l (d⁄dX ℚ U * Ui ^ (l + 2))) = 0 := by
      push_cast at hc
      linear_combination -hc
    rw [if_neg (by omega)]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hl
    · exact h0

/-! ## The binomial sums -/

lemma sum_reflect (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), m.choose i * (m + 1 + (m - i)).choose (m + 1) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * (m + 1 + k).choose k := by
  rw [← Finset.sum_range_reflect (fun k => m.choose k * (m + 1 + k).choose k)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm (by omega),
    Nat.choose_symm_add]

/-! ## Main computation -/

lemma key (G : PowerSeries ℚ) (hG : G = 1 + X * G ^ 2 + X * G ^ 3) (m : ℕ) :
    ((OMA.S_oeis_a002003.a (m + 1) : ℕ) : ℚ) = -coeff (m + 1) (G⁻¹ ^ (m + 1)) := by
  have hG0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  set Gi := G⁻¹ with hGidef
  have hGi : G * Gi = 1 := PowerSeries.mul_inv_cancel G (by rw [hG0]; norm_num)
  set V : PowerSeries ℚ := X * G ^ 2 with hVdef
  have hV0 : constantCoeff V = 0 := by simp [V]
  set Bq := (1 - V)⁻¹ with hBdef
  have hB : (1 - V) * Bq = 1 := PowerSeries.mul_inv_cancel _ (by simp [hV0])
  have hGV : G * (1 - V) = 1 + V := by rw [hVdef]; linear_combination hG
  have h1G : 1 + G = 2 * Bq := by linear_combination (-(1 + G)) * hB + Bq * hGV
  have hdGV : (1 - V) * d⁄dX ℚ G = (1 + G) * d⁄dX ℚ V := by
    have e := congrArg (d⁄dX ℚ) hGV
    rw [deriv_mul', map_sub, map_add, derivative_one] at e
    linear_combination e
  have hdG : d⁄dX ℚ G = 2 * Bq ^ 2 * d⁄dX ℚ V := by
    linear_combination Bq * hdGV - (d⁄dX ℚ G) * hB + (Bq * d⁄dX ℚ V) * h1G
  -- derivative of Φ = Gi^(m+1)
  have hdPhi : d⁄dX ℚ (Gi ^ (m + 1)) =
      -(2 * ((m : PowerSeries ℚ) + 1)) * Gi ^ (m + 2) * Bq ^ 2 * d⁄dX ℚ V := by
    rw [derivative_pow, deriv_Ui G Gi hGi, hdG, Nat.add_sub_cancel]
    push_cast; ring
  -- the series P(v) = -2(m+1) (1+v)^m (1-v)^(-(m+2))
  set c : ℚ := -(2 * ((m : ℚ) + 1)) with hc
  set P1 : Polynomial ℚ := (1 + Polynomial.X) ^ m with hP1
  set Pser : PowerSeries ℚ := C c * ((P1 : PowerSeries ℚ) * D (m + 1)) with hPser
  have hPmul : Pser * (1 - X) ^ (m + 2) = C c * (P1 : PowerSeries ℚ) := by
    rw [hPser, mul_assoc, mul_assoc, D_mul_pow (m + 1), mul_one]
  set T := trunc (m + 1) Pser with hT
  have hTdiv : (X : PowerSeries ℚ) ^ (m + 1) ∣ Pser - (T : PowerSeries ℚ) := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hd, sub_self]
  set L : Polynomial ℚ :=
    Polynomial.C c * P1 - (1 - Polynomial.X) ^ (m + 2) * T with hL
  have hLcoe : (L : PowerSeries ℚ) = (1 - X) ^ (m + 2) * (Pser - (T : PowerSeries ℚ)) := by
    rw [hL]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_one, Polynomial.coe_X]
    rw [← hPmul]; ring
  have hLdiv : (Polynomial.X : Polynomial ℚ) ^ (m + 1) ∣ L := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [← Polynomial.coeff_coe, hLcoe]
    exact (X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hTdiv _)) d hd
  obtain ⟨S, hS⟩ := hLdiv
  have hA := congrArg (Polynomial.aeval V) hS
  have hTV : Polynomial.aeval V T =
      ∑ i ∈ Finset.range (m + 1), C (coeff i Pser) * V ^ i := by
    rw [Polynomial.aeval_def, hT, eval₂_trunc_eq_sum_range]
    rfl
  simp only [hL, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
    hP1, map_add] at hA
  have hAlg : algebraMap ℚ (PowerSeries ℚ) c = C c := rfl
  rw [hAlg] at hA
  set TV := Polynomial.aeval V T with hTVdef
  set SV := Polynomial.aeval V S with hSVdef
  have e3 : (1 - V) ^ (m + 2) * Bq ^ (m + 2) = 1 := by rw [← mul_pow, hB, one_pow]
  have hdec : C c * (1 + V) ^ m * Bq ^ (m + 2) = TV + V ^ (m + 1) * SV * Bq ^ (m + 2) := by
    linear_combination Bq ^ (m + 2) * hA + TV * e3
  have hCc : (C c : PowerSeries ℚ) = -(2 * ((m : PowerSeries ℚ) + 1)) := by
    rw [hc]; simp only [map_neg, map_mul, map_add, map_natCast, map_one, map_ofNat]
  have e_g : G ^ m * Gi ^ m = 1 := by rw [← mul_pow, hGi, one_pow]
  have e_v : (1 - V) ^ m * Bq ^ m = 1 := by rw [← mul_pow, hB, one_pow]
  have hU : G ^ 2 * Gi ^ 2 = 1 := by rw [← mul_pow, hGi, one_pow]
  have hdPhi2 : d⁄dX ℚ (Gi ^ (m + 1)) =
      (C c * (1 + V) ^ m * Bq ^ (m + 2)) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) := by
    rw [hdPhi]
    symm
    calc C c * (1 + V) ^ m * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)
        = C c * (G * (1 - V)) ^ m * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) := by
          rw [hGV]
      _ = C c * (G ^ m * Gi ^ m) * ((1 - V) ^ m * Bq ^ m) *
            (Gi ^ (m + 2) * Bq ^ 2 * d⁄dX ℚ V) := by rw [mul_pow]; ring
      _ = _ := by rw [e_g, e_v, hCc]; ring
  have hres : ∀ i ∈ Finset.range (m + 1),
      coeff m (C (coeff i Pser) * V ^ i * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) =
        if i = m then coeff m Pser else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have r := residue (G ^ 2) (Gi ^ 2) hU i (m - i)
    rw [show i + (m - i) = m by omega, ← hVdef] at r
    rw [show C (coeff i Pser) * V ^ i * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) =
      C (coeff i Pser) * (V ^ i * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) by ring, coeff_C_mul, r]
    by_cases him : i = m
    · subst him; simp
    · rw [if_neg (by omega), if_neg him, mul_zero]
  have htail : coeff m (V ^ (m + 1) * SV * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) = 0 := by
    rw [show V ^ (m + 1) * SV * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) =
      X ^ (m + 1) * ((G ^ 2) ^ (m + 1) * SV * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) by
        rw [hVdef]; ring, coeff_X_pow_mul', if_neg (by omega)]
  have hcoeff : coeff (m + 1) (Gi ^ (m + 1)) * ((m : ℚ) + 1) = coeff m Pser := by
    rw [← coeff_derivative, hdPhi2, hdec, hTV, add_mul, add_mul, map_add, htail, add_zero,
      Finset.sum_mul, Finset.sum_mul, map_sum, Finset.sum_congr rfl hres,
      Finset.sum_ite_eq' (Finset.range (m + 1)) m, if_pos (Finset.self_mem_range_succ m)]
  have hsum : coeff m Pser = -((m : ℚ) + 1) * ((OMA.S_oeis_a002003.a (m + 1) : ℕ) : ℚ) := by
    rw [hPser, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, hP1, Polynomial.coeff_one_add_X_pow, D, coeff_mk]
    rw [OMA.S_oeis_a002003.a, show m + 1 - 1 = m by omega, ← sum_reflect, hc]
    push_cast
    ring
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hfin : coeff (m + 1) (Gi ^ (m + 1)) = -((OMA.S_oeis_a002003.a (m + 1) : ℕ) : ℚ) := by
    apply mul_right_cancel₀ hm
    rw [hcoeff, hsum]; ring
  rw [hfin, neg_neg]

end OMAProof.A2003

theorem OMA.solution : type_of% @OMA.S_oeis_a002003.main:= by
  refine ⟨⟨OMAProof.A2003.Glim, OMAProof.A2003.Glim_eq⟩, ?_⟩
  intro G F hG hF n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hG0 : PowerSeries.constantCoeff G = 1 := by simpa using congrArg PowerSeries.constantCoeff hG
  have h0 : PowerSeries.constantCoeff G ≠ 0 := by rw [hG0]; norm_num
  have e : G * (1 - F) = 1 := by rw [hF]; linear_combination hG
  have h1F : 1 - F = G⁻¹ := by
    calc 1 - F = (G⁻¹ * G) * (1 - F) := by rw [PowerSeries.inv_mul_cancel _ h0, one_mul]
      _ = G⁻¹ := by rw [mul_assoc, e, mul_one]
  rw [h1F]
  exact ⟨OMAProof.A2003.key G hG m, OMAProof.A2003.key G hG m⟩
