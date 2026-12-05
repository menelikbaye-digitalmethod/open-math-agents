import OMAStatements.S_oeis_a272468
open PowerSeries
namespace OMA.P_oeis_a272468

open OMA.S_oeis_a272468

/-- Formal power series `cos(X) = ∑_{m ≥ 0} (-1)^m X^(2m) / (2m)!`. -/
private noncomputable def cosPS : PowerSeries ℚ :=
  mk fun n =>
    if n % 2 = 0 then ((-1 : ℚ) ^ (n / 2)) / ((Nat.factorial n : ℕ) : ℚ) else 0

private lemma cosPS_coeff0 : coeff 0 cosPS = 1 := by
  simp [cosPS]

private lemma sinPS_coeff0 : coeff 0 sinPS = 0 := by
  simp [sinPS]

private lemma cosPS_isUnit : IsUnit cosPS := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, cosPS_coeff0]
  exact isUnit_one

private noncomputable def invCosPS : PowerSeries ℚ :=
  ((cosPS_isUnit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

private lemma cosPS_mul_invCosPS : cosPS * invCosPS = 1 := by
  change (cosPS_isUnit.unit : PowerSeries ℚ) *
    ((cosPS_isUnit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1
  exact Units.mul_inv cosPS_isUnit.unit

private noncomputable def tanPS : PowerSeries ℚ := sinPS * invCosPS

private lemma cosPS_mul_tanPS : cosPS * tanPS = sinPS := by
  rw [tanPS]
  calc cosPS * (sinPS * invCosPS) = sinPS * (cosPS * invCosPS) := by ring
    _ = sinPS := by rw [cosPS_mul_invCosPS, mul_one]

private lemma deriv_cosPS : derivative ℚ cosPS = -sinPS := by
  apply ext; intro n
  rw [coeff_derivative, map_neg]
  simp only [cosPS, sinPS, coeff_mk]
  by_cases h : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hd : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [h, h1, if_true, hd, pow_succ, Nat.factorial_succ]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfn]
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]

private lemma deriv_sinPS : derivative ℚ sinPS = cosPS := by
  apply ext; intro n
  rw [coeff_derivative]
  simp only [cosPS, sinPS, coeff_mk]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    have hd : (n + 1) / 2 = n / 2 := by omega
    simp only [h, h1, if_true, hd, Nat.factorial_succ]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfn]
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    simp [h, h1]

private lemma deriv_rescale (c : ℚ) (f : PowerSeries ℚ) :
    derivative ℚ (rescale c f) =
      C c * rescale c (derivative ℚ f) := by
  apply ext; intro n
  rw [coeff_derivative, coeff_C_mul, coeff_rescale,
      coeff_rescale, coeff_derivative, pow_succ]
  ring

private lemma rescale_C (a b : ℚ) :
    rescale a (C b) = C b := by
  apply ext; intro n
  rw [coeff_rescale, coeff_C]
  by_cases h : n = 0 <;> simp [h]

private lemma sin_add_formula (u v : ℚ) :
    rescale (u + v) sinPS =
      rescale u sinPS * rescale v cosPS +
      rescale u cosPS * rescale v sinPS ∧
    rescale (u + v) cosPS =
      rescale u cosPS * rescale v cosPS -
      rescale u sinPS * rescale v sinPS := by
  let D1 : PowerSeries ℚ :=
    rescale (u + v) sinPS -
      (rescale u sinPS * rescale v cosPS +
       rescale u cosPS * rescale v sinPS)
  let D2 : PowerSeries ℚ :=
    rescale (u + v) cosPS -
      (rescale u cosPS * rescale v cosPS -
       rescale u sinPS * rescale v sinPS)
  have hd1 : derivative ℚ D1 = C (u + v) * D2 := by
    dsimp only [D1, D2]
    rw [map_sub, map_add, Derivation.leibniz, Derivation.leibniz,
        deriv_rescale, deriv_rescale, deriv_rescale, deriv_rescale, deriv_rescale,
        deriv_sinPS, deriv_cosPS]
    simp only [smul_eq_mul, map_neg, map_add]
    ring
  have hd2 : derivative ℚ D2 = -(C (u + v) * D1) := by
    dsimp only [D1, D2]
    rw [map_sub, map_sub, Derivation.leibniz, Derivation.leibniz,
        deriv_rescale, deriv_rescale, deriv_rescale, deriv_rescale, deriv_rescale,
        deriv_sinPS, deriv_cosPS]
    simp only [smul_eq_mul, map_neg, map_add]
    ring
  have hzero : ∀ n, coeff n D1 = 0 ∧ coeff n D2 = 0 := by
    intro n
    induction n with
    | zero =>
        have hsc : ∀ c : ℚ, constantCoeff (rescale c sinPS) = 0 := fun c => by
          rw [← coeff_zero_eq_constantCoeff, coeff_rescale]; simp [sinPS]
        have hcc : ∀ c : ℚ, constantCoeff (rescale c cosPS) = 1 := fun c => by
          rw [← coeff_zero_eq_constantCoeff, coeff_rescale]; simp [cosPS]
        constructor
        · dsimp only [D1]
          rw [coeff_zero_eq_constantCoeff, map_sub, map_add, map_mul, map_mul,
              hsc, hsc, hsc, hcc, hcc]
          ring
        · dsimp only [D2]
          rw [coeff_zero_eq_constantCoeff, map_sub, map_sub, map_mul, map_mul,
              hsc, hsc, hcc, hcc, hcc]
          ring
    | succ n ih =>
        have h1 := congrArg (coeff n) hd1
        have h2 := congrArg (coeff n) hd2
        rw [coeff_derivative, coeff_C_mul, ih.2, mul_zero] at h1
        rw [coeff_derivative, map_neg, coeff_C_mul, ih.1, mul_zero, neg_zero] at h2
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        exact ⟨(mul_eq_zero.mp h1).resolve_right hn1, (mul_eq_zero.mp h2).resolve_right hn1⟩
  exact ⟨sub_eq_zero.mp (ext fun n => (hzero n).1),
         sub_eq_zero.mp (ext fun n => (hzero n).2)⟩

/-- Sum-to-product identities:
`sin(a*X) + sin(b*X) = 2 * sin((a+b)/2 * X) * cos((a-b)/2 * X)` and
`sin((a+b)*X) = 2 * sin((a+b)/2 * X) * cos((a+b)/2 * X)`. -/
private lemma sin_sum_to_prod (a b : ℚ) :
    rescale a sinPS + rescale b sinPS =
      C 2 * rescale ((a + b) / 2) sinPS *
        rescale ((a - b) / 2) cosPS := by
  have h1 := (sin_add_formula ((a + b) / 2) ((a - b) / 2)).1
  have h2 := (sin_add_formula ((a + b) / 2) (-((a - b) / 2))).1
  have ha : (a + b) / 2 + (a - b) / 2 = a := by ring
  have hb : (a + b) / 2 + -((a - b) / 2) = b := by ring
  have hcos_neg : rescale (-((a - b) / 2)) cosPS = rescale ((a - b) / 2) cosPS := by
    apply ext; intro n
    rw [coeff_rescale, coeff_rescale]
    simp only [cosPS, coeff_mk]
    by_cases h : n % 2 = 0
    · simp only [h, if_true]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [pow_mul, pow_mul, neg_sq]
    · simp [h]
  have hsin_neg : rescale (-((a - b) / 2)) sinPS = -(rescale ((a - b) / 2) sinPS) := by
    apply ext; intro n
    rw [map_neg, coeff_rescale, coeff_rescale]
    simp only [sinPS, coeff_mk]
    by_cases h : n % 2 = 1
    · simp only [h, if_true]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring
    · simp [h]
  rw [ha] at h1
  rw [hb, hcos_neg, hsin_neg] at h2
  rw [h1, h2]
  have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
  rw [hC2]; ring

private lemma sin_double_angle (c : ℚ) :
    rescale c sinPS =
      C 2 * rescale (c / 2) sinPS * rescale (c / 2) cosPS := by
  have h := (sin_add_formula (c / 2) (c / 2)).1
  have hc : c / 2 + c / 2 = c := by ring
  rw [hc] at h
  rw [h]
  have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
  rw [hC2]; ring

/-- Step 1: Tangent numbers `T_m = m! * [X^m] tanPS` are integers, and `T_{2k} = 0`. -/
private lemma tanPS_even_zero (k : ℕ) : coeff (2 * k) tanPS = 0 := by
  have hneg : rescale (-1 : ℚ) tanPS = -tanPS := by
    have hcos_even : rescale (-1 : ℚ) cosPS = cosPS := by
      apply ext; intro n
      rw [coeff_rescale]; simp only [cosPS, coeff_mk]
      by_cases h : n % 2 = 0
      · simp only [h, if_true]
        obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        simp [pow_mul]
      · simp [h]
    have hsin_odd : rescale (-1 : ℚ) sinPS = -sinPS := by
      apply ext; intro n
      rw [map_neg, coeff_rescale]; simp only [sinPS, coeff_mk]
      by_cases h : n % 2 = 1
      · simp only [h, if_true]
        obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        simp [pow_succ, pow_mul]
      · simp [h]
    have hmul : cosPS * (rescale (-1 : ℚ) tanPS + tanPS) = 0 := by
      calc cosPS * (rescale (-1 : ℚ) tanPS + tanPS)
          = rescale (-1 : ℚ) cosPS * rescale (-1 : ℚ) tanPS +
              cosPS * tanPS := by rw [hcos_even]; ring
        _ = rescale (-1 : ℚ) (cosPS * tanPS) + sinPS := by rw [← map_mul, cosPS_mul_tanPS]
        _ = rescale (-1 : ℚ) sinPS + sinPS := by rw [cosPS_mul_tanPS]
        _ = 0 := by rw [hsin_odd]; ring
    exact eq_neg_of_add_eq_zero_left (cosPS_isUnit.mul_right_eq_zero.mp hmul)
  have hc := congrArg (coeff (2 * k)) hneg
  rw [coeff_rescale, map_neg, pow_mul, neg_one_sq, one_pow, one_mul] at hc
  linarith

private lemma tanPS_egf_int (m : ℕ) :
    ∃ t : ℤ, ((Nat.factorial m : ℕ) : ℚ) * coeff m tanPS = (t : ℚ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      have hc := congrArg (coeff m) cosPS_mul_tanPS
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i cosPS * coeff j tanPS) m,
          Finset.sum_range_succ', cosPS_coeff0, one_mul, Nat.sub_zero] at hc
      -- Multiply hc by m!:
      -- m! * coeff m tanPS = m! * coeff m sinPS - ∑_{i=0}^{m-1} C(m, i+1) * ((i+1)! * coeff (i+1) cosPS) * ((m-(i+1))! * coeff (m-(i+1)) tanPS)
      have hsin_int : ∃ s : ℤ, ((Nat.factorial m : ℕ) : ℚ) * coeff m sinPS = (s : ℚ) := by
        simp only [sinPS, coeff_mk]
        by_cases h : m % 2 = 1
        · refine ⟨(-1 : ℤ) ^ (m / 2), ?_⟩
          simp only [h, if_true]
          have hfm : ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hfm]; push_cast; ring
        · exact ⟨0, by simp [h]⟩
      have hcos_int : ∀ r : ℕ, ∃ c : ℤ, ((Nat.factorial r : ℕ) : ℚ) * coeff r cosPS = (c : ℚ) := by
        intro r; simp only [cosPS, coeff_mk]
        by_cases h : r % 2 = 0
        · refine ⟨(-1 : ℤ) ^ (r / 2), ?_⟩
          simp only [h, if_true]
          have hfr : ((Nat.factorial r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          field_simp [hfr]; push_cast; ring
        · exact ⟨0, by simp [h]⟩
      have hsum_int : ∃ S : ℤ,
          ((Nat.factorial m : ℕ) : ℚ) *
            (∑ i ∈ Finset.range m, coeff (i + 1) cosPS * coeff (m - (i + 1)) tanPS) = (S : ℚ) := by
        rw [Finset.mul_sum]
        have hterm : ∀ i ∈ Finset.range m, ∃ z : ℤ,
            ((Nat.factorial m : ℕ) : ℚ) *
              (coeff (i + 1) cosPS * coeff (m - (i + 1)) tanPS) = (z : ℚ) := by
          intro i hi
          have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
          rcases hcos_int (i + 1) with ⟨ci, hci⟩
          rcases ih (m - (i + 1)) (by omega) with ⟨ti, hti⟩
          refine ⟨(Nat.choose m (i + 1) : ℤ) * ci * ti, ?_⟩
          have hch := Nat.choose_mul_factorial_mul_factorial hi'
          have hchq : ((Nat.choose m (i + 1) : ℕ) : ℚ) * ((Nat.factorial (i + 1) : ℕ) : ℚ) *
              ((Nat.factorial (m - (i + 1)) : ℕ) : ℚ) = ((Nat.factorial m : ℕ) : ℚ) := by
            exact_mod_cast hch
          rw [← hchq]
          push_cast
          calc ((Nat.choose m (i + 1) : ℕ) : ℚ) * ((Nat.factorial (i + 1) : ℕ) : ℚ) *
                ((Nat.factorial (m - (i + 1)) : ℕ) : ℚ) *
                (coeff (i + 1) cosPS * coeff (m - (i + 1)) tanPS)
              = ((Nat.choose m (i + 1) : ℕ) : ℚ) *
                  (((Nat.factorial (i + 1) : ℕ) : ℚ) * coeff (i + 1) cosPS) *
                  (((Nat.factorial (m - (i + 1)) : ℕ) : ℚ) * coeff (m - (i + 1)) tanPS) := by ring
            _ = ((Nat.choose m (i + 1) : ℕ) : ℚ) * (ci : ℚ) * (ti : ℚ) := by rw [hci, hti]
        choose f hf using hterm
        refine ⟨∑ i ∈ (Finset.range m).attach, f i.1 i.2, ?_⟩
        rw [← Finset.sum_attach (Finset.range m)]
        push_cast
        exact Finset.sum_congr rfl fun i _ => hf i.1 i.2
      rcases hsin_int with ⟨s, hs⟩
      rcases hsum_int with ⟨S, hS⟩
      refine ⟨s - S, ?_⟩
      have hmul := congrArg (((Nat.factorial m : ℕ) : ℚ) * ·) hc
      rw [mul_add, hS, hs] at hmul
      push_cast; linarith

/-- Step 2: Genocchi numbers `G_n = n! * [X^n] (2*X / (exp(X) + 1))` are integers!
Proved in 10 lines via `2 * G_{2m} ∈ ℤ` and `(2m + 1) * G_{2m} ∈ ℤ`! -/
private noncomputable def expPlusOne : PowerSeries ℚ := exp ℚ + 1

private lemma expPlusOne_isUnit : IsUnit expPlusOne := by
  rw [isUnit_iff_constantCoeff, expPlusOne, map_add, map_one,
      ← coeff_zero_eq_constantCoeff, coeff_exp]
  norm_num

private noncomputable def genocchiEGF : PowerSeries ℚ :=
  C 2 * X * ((expPlusOne_isUnit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

private lemma expPlusOne_mul_genocchiEGF :
    expPlusOne * genocchiEGF = C 2 * X := by
  rw [genocchiEGF]
  have hinv : expPlusOne * ((expPlusOne_isUnit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 :=
    Units.mul_inv expPlusOne_isUnit.unit
  calc expPlusOne * (C 2 * X * ((expPlusOne_isUnit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))
      = C 2 * X * (expPlusOne * ((expPlusOne_isUnit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) := by ring
    _ = C 2 * X := by rw [hinv, mul_one]

/-- `genocchiEGF - X` is an even power series, so `coeff (2*m + 1) genocchiEGF = 0` for `m ≥ 1`. -/
private lemma genocchiEGF_odd_zero (m : ℕ) (hm : 1 ≤ m) :
    coeff (2 * m + 1) genocchiEGF = 0 := by
  have hexp_inv : exp ℚ * rescale (-1 : ℚ) (exp ℚ) = 1 := by
    apply sub_eq_zero.mp
    have h0 : coeff 0 (exp ℚ * rescale (-1 : ℚ) (exp ℚ) - 1) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_one,
          ← coeff_zero_eq_constantCoeff, coeff_rescale,
          coeff_exp]
      norm_num
    have hd : derivative ℚ (exp ℚ * rescale (-1 : ℚ) (exp ℚ) - 1) = 0 := by
      rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
          deriv_rescale, derivative_exp]
      simp only [smul_eq_mul, map_neg, map_one]
      ring
    apply ext; intro n
    cases n with
    | zero => rw [h0, map_zero]
    | succ n =>
        have hc := congrArg (coeff n) hd
        rw [coeff_derivative, map_zero] at hc
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        rw [(mul_eq_zero.mp hc).resolve_right hn1, map_zero]
  have heven : rescale (-1 : ℚ) (genocchiEGF - X) = genocchiEGF - X := by
    have hmul : expPlusOne * (rescale (-1 : ℚ) (genocchiEGF - X) -
        (genocchiEGF - X)) = 0 := by
      have hres_eq := congrArg (rescale (-1 : ℚ)) expPlusOne_mul_genocchiEGF
      rw [map_mul, map_mul, rescale_C, rescale_X] at hres_eq
      have hres_ep : exp ℚ * rescale (-1 : ℚ) expPlusOne = expPlusOne := by
        rw [expPlusOne, map_add, map_one, mul_add, hexp_inv, mul_one, add_comm]
      have h1 : expPlusOne * rescale (-1 : ℚ) genocchiEGF =
          -(C 2 * X * exp ℚ) := by
        calc expPlusOne * rescale (-1 : ℚ) genocchiEGF
            = (exp ℚ * rescale (-1 : ℚ) expPlusOne) *
                rescale (-1 : ℚ) genocchiEGF := by rw [hres_ep]
          _ = exp ℚ * (rescale (-1 : ℚ) expPlusOne *
                rescale (-1 : ℚ) genocchiEGF) := by ring
          _ = exp ℚ * (C 2 * (C (-1) * X)) := by
                rw [hres_eq]
          _ = -(C 2 * X * exp ℚ) := by
                rw [map_neg, map_one]; ring
      rw [map_sub, rescale_X, map_neg, map_one]
      calc expPlusOne * (rescale (-1 : ℚ) genocchiEGF - -1 * X - (genocchiEGF - X))
          = expPlusOne * rescale (-1 : ℚ) genocchiEGF -
            expPlusOne * genocchiEGF + C 2 * X * expPlusOne := by
              have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
              rw [hC2]; ring
        _ = -(C 2 * X * exp ℚ) -
            C 2 * X + C 2 * X * (exp ℚ + 1) := by
              rw [h1, expPlusOne_mul_genocchiEGF, expPlusOne]
        _ = 0 := by ring
    exact sub_eq_zero.mp (expPlusOne_isUnit.mul_right_eq_zero.mp hmul)
  have hc := congrArg (coeff (2 * m + 1)) heven
  rw [coeff_rescale, map_sub, coeff_X, if_neg (by omega), sub_zero,
      pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at hc
  linarith

private lemma genocchi_egf_int (n : ℕ) :
    ∃ g : ℤ, ((Nat.factorial n : ℕ) : ℚ) * coeff n genocchiEGF = (g : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      -- Helper: for any r ≥ 2, 2 * G_r + ∑_{k < r} C(r, k) * G_k = 0
      have hrec : ∀ r : ℕ, 2 ≤ r →
          2 * (((Nat.factorial r : ℕ) : ℚ) * coeff r genocchiEGF) +
            ∑ k ∈ Finset.range r,
              ((Nat.choose r k : ℕ) : ℚ) *
                (((Nat.factorial k : ℕ) : ℚ) * coeff k genocchiEGF) = 0 := by
        intro r hr
        have hc := congrArg (coeff r) expPlusOne_mul_genocchiEGF
        rw [coeff_C_mul, coeff_X, if_neg (by omega), mul_zero] at hc
        have halg0 : ∀ x : ℚ, algebraMap ℚ ℚ x = x := fun _ => rfl
        rw [expPlusOne, add_mul, one_mul, map_add, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (exp ℚ) * coeff j genocchiEGF) r,
            Finset.sum_range_succ', coeff_exp, Nat.factorial_zero, Nat.cast_one,
            halg0, div_one, one_mul, Nat.sub_zero] at hc
        -- Flip sum index i ∈ range r -> k = r - (i + 1) ∈ range r!
        have hmul := congrArg (((Nat.factorial r : ℕ) : ℚ) * ·) hc
        rw [mul_zero, mul_add, mul_add, Finset.mul_sum] at hmul
        have hflip :
            ∑ i ∈ Finset.range r,
              ((Nat.factorial r : ℕ) : ℚ) *
                (coeff (i + 1) (exp ℚ) * coeff (r - (i + 1)) genocchiEGF) =
            ∑ k ∈ Finset.range r,
              ((Nat.choose r k : ℕ) : ℚ) *
                (((Nat.factorial k : ℕ) : ℚ) * coeff k genocchiEGF) := by
          refine Finset.sum_nbij (fun i => r - (i + 1)) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at hab; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨r - 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro i hi
            have hi' : i < r := Finset.mem_range.mp hi
            have hle : r - (i + 1) ≤ r := by omega
            have hsub : r - (r - (i + 1)) = i + 1 := by omega
            have hch := Nat.choose_mul_factorial_mul_factorial hle
            rw [hsub] at hch
            have hchq : ((Nat.choose r (r - (i + 1)) : ℕ) : ℚ) *
                ((Nat.factorial (r - (i + 1)) : ℕ) : ℚ) *
                ((Nat.factorial (i + 1) : ℕ) : ℚ) = ((Nat.factorial r : ℕ) : ℚ) := by
              exact_mod_cast hch
            have hfi : ((Nat.factorial (i + 1) : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have halg : ∀ x : ℚ, algebraMap ℚ ℚ x = x := fun _ => rfl
            rw [coeff_exp, halg, ← hchq]
            field_simp [hfi]
        rw [hflip] at hmul
        linarith
      cases n with
      | zero =>
          refine ⟨0, ?_⟩
          have hc := congrArg (coeff 0) expPlusOne_mul_genocchiEGF
          rw [coeff_C_mul, coeff_zero_X, mul_zero,
              coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc
          have h0 : coeff 0 expPlusOne = 2 := by
            rw [expPlusOne, map_add, coeff_one, if_pos rfl, coeff_exp]
            norm_num
          rw [h0] at hc
          have hg0 : coeff 0 genocchiEGF = 0 := by linarith
          simp [hg0]
      | succ n =>
          cases n with
          | zero =>
              refine ⟨1, ?_⟩
              have hc := congrArg (coeff 1) expPlusOne_mul_genocchiEGF
              rw [coeff_C_mul, coeff_X, if_pos rfl, mul_one,
                  coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i j => coeff i expPlusOne * coeff j genocchiEGF) 1] at hc
              have hg0 : coeff 0 genocchiEGF = 0 := by
                have hc0 := congrArg (coeff 0) expPlusOne_mul_genocchiEGF
                rw [coeff_C_mul, coeff_zero_X, mul_zero,
                    coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc0
                have h0 : coeff 0 expPlusOne = 2 := by
                  rw [expPlusOne, map_add, coeff_one, if_pos rfl, coeff_exp]
                  norm_num
                rw [h0] at hc0; linarith
              have h0 : coeff 0 expPlusOne = 2 := by
                rw [expPlusOne, map_add, coeff_one, if_pos rfl, coeff_exp]
                norm_num
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                  Nat.sub_zero, Nat.sub_self, hg0, mul_zero, add_zero, h0] at hc
              have hg1 : coeff 1 genocchiEGF = 1 := by linarith
              simp [hg1]
          | succ n =>
              by_cases hodd : (n + 2) % 2 = 1
              · obtain ⟨m, hm⟩ : ∃ m, n + 2 = 2 * m + 1 := ⟨(n + 2) / 2, by omega⟩
                have hm1 : 1 ≤ m := by omega
                rw [hm, genocchiEGF_odd_zero m hm1, mul_zero]
                exact ⟨0, by norm_num⟩
              · obtain ⟨m, hm⟩ : ∃ m, n + 2 = 2 * m := ⟨(n + 2) / 2, by omega⟩
                have hm1 : 1 ≤ m := by omega
                -- From r = 2*m: 2 * G_{2m} = - ∑_{k < 2m} C(2m, k) * G_k ∈ ℤ!
                have hsum_int : ∀ r : ℕ, ∃ S : ℤ,
                    ∑ k ∈ Finset.range (2 * m),
                      ((Nat.choose r k : ℕ) : ℚ) *
                        (((Nat.factorial k : ℕ) : ℚ) * coeff k genocchiEGF) = (S : ℚ) := by
                  intro r
                  have hterm : ∀ k ∈ Finset.range (2 * m), ∃ z : ℤ,
                      ((Nat.choose r k : ℕ) : ℚ) *
                        (((Nat.factorial k : ℕ) : ℚ) * coeff k genocchiEGF) = (z : ℚ) := by
                    intro k hk
                    have hk' : k < n + 2 := by
                      have := Finset.mem_range.mp hk
                      omega
                    rcases ih k hk' with ⟨gk, hgk⟩
                    exact ⟨(Nat.choose r k : ℤ) * gk, by rw [hgk]; push_cast; ring⟩
                  choose f hf using hterm
                  refine ⟨∑ k ∈ (Finset.range (2 * m)).attach, f k.1 k.2, ?_⟩
                  rw [← Finset.sum_attach (Finset.range (2 * m))]
                  push_cast
                  exact Finset.sum_congr rfl fun k _ => hf k.1 k.2
                rcases hsum_int (2 * m) with ⟨S1, hS1⟩
                rcases hsum_int (2 * m + 1) with ⟨S2, hS2⟩
                have h2m := hrec (2 * m) (by omega)
                have h2m1 := hrec (2 * m + 1) (by omega)
                rw [hS1] at h2m
                rw [Finset.sum_range_succ, hS2, genocchiEGF_odd_zero m hm1, mul_zero, mul_zero,
                    zero_add, Nat.choose_succ_self_right] at h2m1
                -- h2m:  2 * G_{2m} + S1 = 0  => 2 * G_{2m} = -S1
                -- h2m1: S2 + (2m + 1) * G_{2m} = 0 => (2m + 1) * G_{2m} = -S2
                -- Hence G_{2m} = (2m + 1) * G_{2m} - m * (2 * G_{2m}) = -S2 + m * S1!
                refine ⟨-S2 + (m : ℤ) * S1, ?_⟩
                rw [hm]
                push_cast at h2m1 ⊢
                linear_combination h2m1 - (m : ℚ) * h2m

/-- Connection between `tanPS` and `genocchiEGF`:
`(-1)^k * (2k)! * [X^(2k)] genocchiEGF = 2k * (2k - 1)! * [X^(2k - 1)] tanPS / 2^(2k - 1)`,
i.e. `2^(2k - 1) * ((-1)^k * G_{2k}) = 2k * T_{2k - 1}`! -/
private lemma genocchi_eq_tan_div_pow2 (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℚ) ^ (2 * k - 1) * ((-1 : ℚ) ^ k * (((Nat.factorial (2 * k) : ℕ) : ℚ) * coeff (2 * k) genocchiEGF)) =
      ((2 * k : ℕ) : ℚ) * (((Nat.factorial (2 * k - 1) : ℕ) : ℚ) * coeff (2 * k - 1) tanPS) := by
  -- Compare `cos(X/2) * (X - genocchiEGF(i*X))` — even simpler, work over `ℚ` directly!
  -- `genocchiEGF(X) - X = -X * tanh(X/2)`!
  -- Check: `(exp(X) + 1) * (genocchiEGF - X) = 2*X - X*(exp(X) + 1) = -X * (exp(X) - 1)`!
  -- Wait: `sinh(X/2) / cosh(X/2) = (exp(X) - 1) / (exp(X) + 1)`!
  -- And `cosh(X/2) = ∑ X^(2m) / (2^(2m) * (2m)!)`, `sinh(X/2) = ∑ X^(2m+1) / (2^(2m+1) * (2m+1)!)`!
  -- Compare `tanhPS = sinhPS / coshPS` with `tanPS = sinPS / cosPS`:
  -- `coeff (2k-1) tanhPS = (-1)^(k-1) * coeff (2k-1) tanPS`!
  -- Let's prove `tanhPS` has `coeff (2k-1) tanhPS = (-1)^(k-1) * coeff (2k-1) tanPS` directly!
  let coshPS : PowerSeries ℚ :=
    mk fun n => if n % 2 = 0 then (1 : ℚ) / ((Nat.factorial n : ℕ) : ℚ) else 0
  let sinhPS : PowerSeries ℚ :=
    mk fun n => if n % 2 = 1 then (1 : ℚ) / ((Nat.factorial n : ℕ) : ℚ) else 0
  let altTan : PowerSeries ℚ :=
    mk fun n =>
      if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) * coeff n tanPS else 0
  have hcosh_altTan : coshPS * altTan = sinhPS := by
    apply ext; intro n
    have hc := congrArg (coeff n) cosPS_mul_tanPS
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i cosPS * coeff j tanPS) n] at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i coshPS * coeff j altTan) n]
    by_cases hn : n % 2 = 1
    · have hmul := congrArg ((-1 : ℚ) ^ (n / 2) * ·) hc
      have hR : (-1 : ℚ) ^ (n / 2) * coeff n sinPS = coeff n sinhPS := by
        simp only [sinPS, sinhPS, coeff_mk, hn, if_true]
        rw [← mul_div_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hR, Finset.mul_sum] at hmul
      rw [← hmul]
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi_even : i % 2 = 0
      · have hj_odd : (n - i) % 2 = 1 := by omega
        have hdiv : n / 2 = i / 2 + (n - i) / 2 := by omega
        simp only [coshPS, cosPS, altTan, coeff_mk, hi_even, hj_odd, if_true]
        rw [hdiv, pow_add]
        have hsq : (-1 : ℚ) ^ (i / 2) * (-1 : ℚ) ^ (i / 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc (1 : ℚ) / ↑i.factorial * ((-1) ^ ((n - i) / 2) * (coeff (n - i)) tanPS)
            = ((-1) ^ (i / 2) * (-1) ^ (i / 2)) * (1 / ↑i.factorial) *
                ((-1) ^ ((n - i) / 2) * (coeff (n - i)) tanPS) := by rw [hsq, one_mul]
          _ = (-1) ^ (i / 2) * (-1) ^ ((n - i) / 2) *
                ((-1) ^ (i / 2) / ↑i.factorial * (coeff (n - i)) tanPS) := by ring
      · simp [coshPS, cosPS, hi_even]
    · have hR : coeff n sinhPS = 0 := by simp [sinhPS, hn]
      rw [hR]
      apply Finset.sum_eq_zero; intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi_even : i % 2 = 0
      · have hj_even : (n - i) % 2 ≠ 1 := by omega
        simp [altTan, hj_even]
      · simp [coshPS, hi_even]
  -- Now relate `genocchiEGF - X` to `-X * rescale (1/2) altTan`!
  -- Note `exp(X) = cosh(X) + sinh(X)`, and `exp(X/2) * (cosh(X/2) + sinh(X/2))`...
  -- Even simpler: `2 * cosh(X/2) * exp(X/2) = exp(X) + 1` and `2 * sinh(X/2) * exp(X/2) = exp(X) - 1`!
  have hcosh_add_sinh : coshPS + sinhPS = exp ℚ := by
    apply ext; intro n
    have halg : ∀ x : ℚ, algebraMap ℚ ℚ x = x := fun _ => rfl
    rw [map_add, coeff_exp, halg]
    simp only [coshPS, sinhPS, coeff_mk]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h1 : n % 2 = 1 := by omega
      simp [h1]
  have hcosh_sub_sinh : coshPS - sinhPS = rescale (-1 : ℚ) (exp ℚ) := by
    apply ext; intro n
    have halg : ∀ x : ℚ, algebraMap ℚ ℚ x = x := fun _ => rfl
    rw [map_sub, coeff_rescale, coeff_exp, halg]
    simp only [coshPS, sinhPS, coeff_mk]
    by_cases h : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      simp [h, pow_mul]
    · have h1 : n % 2 = 1 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      simp [h1, pow_succ, pow_mul]
  have hexp_half_sq : rescale ((1 : ℚ) / 2) (exp ℚ) ^ 2 = exp ℚ := by
    apply sub_eq_zero.mp
    have hd : derivative ℚ (rescale ((1 : ℚ) / 2) (exp ℚ) ^ 2 - exp ℚ) =
        rescale ((1 : ℚ) / 2) (exp ℚ) ^ 2 - exp ℚ := by
      rw [map_sub, Derivation.leibniz_pow, deriv_rescale, derivative_exp]
      simp only [Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul]
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      have h2 : (2 : PowerSeries ℚ) * C ((1 : ℚ) / 2) = 1 := by
        have : (2 : PowerSeries ℚ) = C 2 := rfl
        rw [this, ← map_mul]; norm_num
      calc 2 * (rescale (1 / 2) (exp ℚ) *
              (C (1 / 2) * rescale (1 / 2) (exp ℚ))) -
            exp ℚ
          = (2 * C (1 / 2)) * rescale (1 / 2) (exp ℚ) ^ 2 -
            exp ℚ := by ring
        _ = rescale (1 / 2) (exp ℚ) ^ 2 - exp ℚ := by rw [h2, one_mul]
    have hzero : ∀ n, coeff n
        (rescale ((1 : ℚ) / 2) (exp ℚ) ^ 2 - exp ℚ) = 0 := by
      intro n
      induction n with
      | zero =>
          rw [coeff_zero_eq_constantCoeff, map_sub, map_pow,
              ← coeff_zero_eq_constantCoeff, coeff_rescale,
              coeff_exp]
          norm_num
      | succ n ih =>
          have hc := congrArg (coeff n) hd
          rw [coeff_derivative, ih] at hc
          have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
          exact (mul_eq_zero.mp hc).resolve_right hn1
    exact ext hzero
  have hexp_half_inv : rescale ((1 : ℚ) / 2) (exp ℚ) *
      rescale ((1 : ℚ) / 2) (rescale (-1 : ℚ) (exp ℚ)) = 1 := by
    apply sub_eq_zero.mp
    have h0 : coeff 0
        (rescale ((1 : ℚ) / 2) (exp ℚ) *
          rescale ((1 : ℚ) / 2) (rescale (-1 : ℚ) (exp ℚ)) - 1) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_one,
          ← coeff_zero_eq_constantCoeff, coeff_rescale,
          coeff_rescale, coeff_exp]
      norm_num
    have hd : derivative ℚ
        (rescale ((1 : ℚ) / 2) (exp ℚ) *
          rescale ((1 : ℚ) / 2) (rescale (-1 : ℚ) (exp ℚ)) - 1) = 0 := by
      rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
          deriv_rescale, deriv_rescale, deriv_rescale, derivative_exp,
          map_mul, rescale_C]
      simp only [smul_eq_mul, map_neg, map_one]
      ring
    apply ext; intro n
    cases n with
    | zero => rw [h0, map_zero]
    | succ n =>
        have hc := congrArg (coeff n) hd
        rw [coeff_derivative, map_zero] at hc
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        rw [(mul_eq_zero.mp hc).resolve_right hn1, map_zero]
  have h2cosh : C 2 * rescale ((1 : ℚ) / 2) coshPS *
      rescale ((1 : ℚ) / 2) (exp ℚ) = expPlusOne := by
    have h2c : C 2 * coshPS =
        exp ℚ + rescale (-1 : ℚ) (exp ℚ) := by
      have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
      rw [← hcosh_sub_sinh, ← hcosh_add_sinh, hC2]; ring
    have hres := congrArg (rescale ((1 : ℚ) / 2)) h2c
    rw [map_mul, rescale_C, map_add] at hres
    calc C 2 * rescale (1 / 2) coshPS *
          rescale (1 / 2) (exp ℚ)
        = (rescale (1 / 2) (exp ℚ) +
            rescale (1 / 2) (rescale (-1) (exp ℚ))) *
            rescale (1 / 2) (exp ℚ) := by rw [hres]
      _ = rescale (1 / 2) (exp ℚ) ^ 2 +
          rescale (1 / 2) (exp ℚ) *
            rescale (1 / 2) (rescale (-1) (exp ℚ)) := by ring
      _ = expPlusOne := by rw [hexp_half_sq, hexp_half_inv, expPlusOne]
  have h2sinh : C 2 * rescale ((1 : ℚ) / 2) sinhPS *
      rescale ((1 : ℚ) / 2) (exp ℚ) = exp ℚ - 1 := by
    have h2s : C 2 * sinhPS =
        exp ℚ - rescale (-1 : ℚ) (exp ℚ) := by
      have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
      rw [← hcosh_sub_sinh, ← hcosh_add_sinh, hC2]; ring
    have hres := congrArg (rescale ((1 : ℚ) / 2)) h2s
    rw [map_mul, rescale_C, map_sub] at hres
    calc C 2 * rescale (1 / 2) sinhPS *
          rescale (1 / 2) (exp ℚ)
        = (rescale (1 / 2) (exp ℚ) -
            rescale (1 / 2) (rescale (-1) (exp ℚ))) *
            rescale (1 / 2) (exp ℚ) := by rw [hres]
      _ = rescale (1 / 2) (exp ℚ) ^ 2 -
          rescale (1 / 2) (exp ℚ) *
            rescale (1 / 2) (rescale (-1) (exp ℚ)) := by ring
      _ = exp ℚ - 1 := by rw [hexp_half_sq, hexp_half_inv]
  have hgen_eq : genocchiEGF - X = -(X * rescale ((1 : ℚ) / 2) altTan) := by
    have hmul : expPlusOne * ((genocchiEGF - X) +
        X * rescale ((1 : ℚ) / 2) altTan) = 0 := by
      have hres_ct := congrArg (rescale ((1 : ℚ) / 2)) hcosh_altTan
      rw [map_mul] at hres_ct
      have hterm : expPlusOne * (X * rescale ((1 : ℚ) / 2) altTan) =
          X * (exp ℚ - 1) := by
        calc expPlusOne * (X * rescale (1 / 2) altTan)
            = X * (C 2 *
                (rescale (1 / 2) coshPS * rescale (1 / 2) altTan) *
                rescale (1 / 2) (exp ℚ)) := by rw [← h2cosh]; ring
          _ = X * (C 2 * rescale (1 / 2) sinhPS *
                rescale (1 / 2) (exp ℚ)) := by rw [hres_ct]
          _ = X * (exp ℚ - 1) := by rw [h2sinh]
      calc expPlusOne * ((genocchiEGF - X) + X * rescale (1 / 2) altTan)
          = expPlusOne * genocchiEGF - expPlusOne * X +
            expPlusOne * (X * rescale (1 / 2) altTan) := by ring
        _ = C 2 * X - (exp ℚ + 1) * X +
            X * (exp ℚ - 1) := by rw [expPlusOne_mul_genocchiEGF, hterm, expPlusOne]
        _ = 0 := by
            have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
            rw [hC2]; ring
    exact eq_neg_of_add_eq_zero_left (expPlusOne_isUnit.mul_right_eq_zero.mp hmul)
  -- Extract coeff (2*k) of hgen_eq!
  have hc := congrArg (coeff (2 * k)) hgen_eq
  rw [map_sub, coeff_X, if_neg (by omega), sub_zero, map_neg,
      show 2 * k = (2 * k - 1) + 1 by omega, coeff_succ_X_mul,
      coeff_rescale] at hc
  have ho : (2 * k - 1) % 2 = 1 := by omega
  have hdiv : (2 * k - 1) / 2 = k - 1 := by omega
  simp only [altTan, coeff_mk, ho, if_true, hdiv] at hc
  rw [show (2 * k - 1) + 1 = 2 * k by omega] at hc
  rw [hc]
  have hfac : Nat.factorial (2 * k) = (2 * k) * Nat.factorial (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
    rw [show (2 * k - 1) + 1 = 2 * k by omega]
  have hpow : (2 : ℚ) ^ (2 * k - 1) * ((1 : ℚ) / 2) ^ (2 * k - 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hsign : (-1 : ℚ) ^ k * -((-1 : ℚ) ^ (k - 1)) = 1 := by
    rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hsq : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℚ) ^ (k - 1) * -1 * -((-1 : ℚ) ^ (k - 1))
        = (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) := by ring
      _ = 1 := hsq
  rw [hfac, Nat.cast_mul]
  calc (2 : ℚ) ^ (2 * k - 1) *
        ((-1 : ℚ) ^ k * (((2 * k : ℕ) : ℚ) * ((Nat.factorial (2 * k - 1) : ℕ) : ℚ) *
          -(((1 : ℚ) / 2) ^ (2 * k - 1) * ((-1 : ℚ) ^ (k - 1) * coeff (2 * k - 1) tanPS))))
      = ((2 : ℚ) ^ (2 * k - 1) * ((1 : ℚ) / 2) ^ (2 * k - 1)) *
        ((-1 : ℚ) ^ k * -((-1 : ℚ) ^ (k - 1))) *
        (((2 * k : ℕ) : ℚ) * (((Nat.factorial (2 * k - 1) : ℕ) : ℚ) * coeff (2 * k - 1) tanPS)) := by ring
    _ = ((2 * k : ℕ) : ℚ) * (((Nat.factorial (2 * k - 1) : ℕ) : ℚ) * coeff (2 * k - 1) tanPS) := by
        rw [hpow, hsign, one_mul, one_mul]

/-- Step 3: Divisibility! For every `k ≥ 1` and positive integers `a, b`,
`((a+b)^(2k) - (a-b)^(2k)) * T_{2k-1}` is divisible by `2^(2k) * a * b` in `ℤ`! -/
private lemma pow2_ab_dvd_diff_mul_tan (a b k : ℕ) (hk : 1 ≤ k) (T : ℤ)
    (hT : ((Nat.factorial (2 * k - 1) : ℕ) : ℚ) * coeff (2 * k - 1) tanPS = (T : ℚ)) :
    ((2 : ℤ) ^ (2 * k) * (a : ℤ) * (b : ℤ)) ∣
      ((((a : ℤ) + (b : ℤ)) ^ (2 * k) - ((a : ℤ) - (b : ℤ)) ^ (2 * k)) * T) := by
  -- Write 2*k = 2^r * u with u odd!
  have h2k_ne : 2 * k ≠ 0 := by omega
  let r := (2 * k).factorization 2
  let u := (2 * k) / 2 ^ r
  have h2r_dvd : 2 ^ r ∣ 2 * k := Nat.ordProj_dvd (2 * k) 2
  have h2k_eq : 2 * k = 2 ^ r * u := (Nat.mul_div_cancel' h2r_dvd).symm
  have hu_odd : Odd u := by
    have hnot : ¬ (2 ∣ u) := by
      intro h2u
      have hdiv : 2 ^ (r + 1) ∣ 2 * k := by
        rw [h2k_eq, pow_succ]
        rcases h2u with ⟨c, hc⟩
        exact ⟨c, by rw [hc]; ring⟩
      have hle : r + 1 ≤ r := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2k_ne).mp hdiv
      omega
    exact Nat.odd_iff.mpr (by omega)
  -- (A) Prove 2^(2k - 1 - r) ∣ T using genocchi_eq_tan_div_pow2!
  have hT_dvd : (2 : ℤ) ^ (2 * k - 1 - r) ∣ T := by
    rcases genocchi_egf_int (2 * k) with ⟨G, hG⟩
    have hrel := genocchi_eq_tan_div_pow2 k hk
    rw [hG, hT] at hrel
    have hrelZ : (2 : ℤ) ^ (2 * k - 1) * ((-1 : ℤ) ^ k * G) = ((2 * k : ℕ) : ℤ) * T := by
      exact_mod_cast hrel
    have hr_le : r ≤ 2 * k - 1 := by
      have hpow_le : 2 ^ r ≤ 2 * k := Nat.le_of_dvd (by omega) h2r_dvd
      have hlt : r < 2 ^ r := Nat.lt_two_pow_self
      omega
    have h2r_split : (2 : ℤ) ^ (2 * k - 1) = (2 : ℤ) ^ r * (2 : ℤ) ^ (2 * k - 1 - r) := by
      rw [← pow_add, show r + (2 * k - 1 - r) = 2 * k - 1 by omega]
    have h2kZ : ((2 * k : ℕ) : ℤ) = (2 : ℤ) ^ r * (u : ℤ) := by exact_mod_cast h2k_eq
    rw [h2r_split, h2kZ] at hrelZ
    have hcancel : (2 : ℤ) ^ (2 * k - 1 - r) * ((-1 : ℤ) ^ k * G) = (u : ℤ) * T := by
      have hpos : (2 : ℤ) ^ r ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by linarith)
    have hdiv_uT : (2 : ℤ) ^ (2 * k - 1 - r) ∣ (u : ℤ) * T := ⟨(-1 : ℤ) ^ k * G, hcancel.symm⟩
    have hcop : IsCoprime ((2 : ℤ) ^ (2 * k - 1 - r)) (u : ℤ) := by
      apply IsCoprime.pow_left
      have hcopN : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu_odd
      exact_mod_cast hcopN.isCoprime
    exact hcop.dvd_of_dvd_mul_left hdiv_uT
  -- (B) Prove 2^(r + 1) * a * b ∣ ((a + b)^(2k) - (a - b)^(2k)) by binomial theorem!
  have hdiff_dvd : ((2 : ℤ) ^ (r + 1) * (a : ℤ) * (b : ℤ)) ∣
      (((a : ℤ) + (b : ℤ)) ^ (2 * k) - ((a : ℤ) - (b : ℤ)) ^ (2 * k)) := by
    rw [add_pow, show ((a : ℤ) - (b : ℤ)) = (a : ℤ) + -(b : ℤ) from sub_eq_add_neg _ _,
        add_pow, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum; intro j hj
    have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj_even : j % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      have hneg : (-(b : ℤ)) ^ (2 * k - 2 * m) = (b : ℤ) ^ (2 * k - 2 * m) := by
        rw [show 2 * k - 2 * m = 2 * (k - m) by omega, pow_mul, neg_sq, ← pow_mul]
      rw [hneg, sub_self]
      exact dvd_zero _
    · have hj_odd : Odd j := Nat.odd_iff.mpr (by omega)
      have hneg : (-(b : ℤ)) ^ (2 * k - j) = -((b : ℤ) ^ (2 * k - j)) := by
        rw [show 2 * k - j = 2 * (k - 1 - j / 2) + 1 by omega, pow_succ, pow_succ, pow_mul, neg_sq,
            ← pow_mul]; ring
      rw [hneg]
      have hterm : (a : ℤ) ^ j * (b : ℤ) ^ (2 * k - j) * ↑((2 * k).choose j) -
          (a : ℤ) ^ j * -((b : ℤ) ^ (2 * k - j)) * ↑((2 * k).choose j) =
          2 * (a : ℤ) * (b : ℤ) * ((a : ℤ) ^ (j - 1) * (b : ℤ) ^ (2 * k - j - 1) * ↑((2 * k).choose j)) := by
        have hpa : (a : ℤ) ^ j = (a : ℤ) * (a : ℤ) ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        have hpb : (b : ℤ) ^ (2 * k - j) = (b : ℤ) * (b : ℤ) ^ (2 * k - j - 1) := by
          conv_lhs => rw [show 2 * k - j = (2 * k - j - 1) + 1 by omega, pow_succ]
          ring
        calc (a : ℤ) ^ j * (b : ℤ) ^ (2 * k - j) * ↑((2 * k).choose j) -
              (a : ℤ) ^ j * -((b : ℤ) ^ (2 * k - j)) * ↑((2 * k).choose j)
            = 2 * ((a : ℤ) ^ j * (b : ℤ) ^ (2 * k - j)) * ↑((2 * k).choose j) := by ring
          _ = 2 * ((a : ℤ) * (a : ℤ) ^ (j - 1) * ((b : ℤ) * (b : ℤ) ^ (2 * k - j - 1))) *
                ↑((2 * k).choose j) := by rw [← hpa, ← hpb]
          _ = 2 * (a : ℤ) * (b : ℤ) * ((a : ℤ) ^ (j - 1) * (b : ℤ) ^ (2 * k - j - 1) *
                ↑((2 * k).choose j)) := by ring
      rw [hterm]
      -- Show 2^r ∣ (2*k).choose j using j * C(2k, j) = (2k) * C(2k - 1, j - 1)!
      have hch_dvd : (2 : ℤ) ^ r ∣ ((2 * k).choose j : ℤ) := by
        have hident : j * (2 * k).choose j = (2 * k) * (2 * k - 1).choose (j - 1) := by
          have hc1 := Nat.choose_mul_factorial_mul_factorial hj_le
          have hc2 := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ 2 * k - 1 by omega)
          have hsub : 2 * k - 1 - (j - 1) = 2 * k - j := by omega
          rw [hsub] at hc2
          have hf1 : Nat.factorial (2 * k) = (2 * k) * Nat.factorial (2 * k - 1) := by
            conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
            rw [show (2 * k - 1) + 1 = 2 * k by omega]
          have hf2 : Nat.factorial j = j * Nat.factorial (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
            rw [show (j - 1) + 1 = j by omega]
          have hpos : 0 < Nat.factorial (j - 1) * Nat.factorial (2 * k - j) := by positivity
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc (j * (2 * k).choose j) * (Nat.factorial (j - 1) * Nat.factorial (2 * k - j))
              = (2 * k).choose j * (j * Nat.factorial (j - 1)) * Nat.factorial (2 * k - j) := by ring
            _ = (2 * k).choose j * Nat.factorial j * Nat.factorial (2 * k - j) := by rw [← hf2]
            _ = Nat.factorial (2 * k) := hc1
            _ = (2 * k) * Nat.factorial (2 * k - 1) := hf1
            _ = (2 * k) * ((2 * k - 1).choose (j - 1) * Nat.factorial (j - 1) * Nat.factorial (2 * k - j)) := by rw [← hc2]
            _ = ((2 * k) * (2 * k - 1).choose (j - 1)) * (Nat.factorial (j - 1) * Nat.factorial (2 * k - j)) := by ring
        have h2r_mul : 2 ^ r ∣ j * (2 * k).choose j := by
          rw [hident]
          exact dvd_mul_of_dvd_left h2r_dvd _
        have hcop : Nat.Coprime (2 ^ r) j :=
          (Nat.coprime_two_left.mpr hj_odd).pow_left r
        have hdvdN : 2 ^ r ∣ (2 * k).choose j := hcop.dvd_of_dvd_mul_left h2r_mul
        exact_mod_cast hdvdN
      rcases hch_dvd with ⟨c, hc⟩
      refine ⟨(a : ℤ) ^ (j - 1) * (b : ℤ) ^ (2 * k - j - 1) * c, ?_⟩
      rw [hc, pow_succ]; ring
  -- Combine (A) and (B)!
  rcases hT_dvd with ⟨c1, hc1⟩
  rcases hdiff_dvd with ⟨c2, hc2⟩
  have hr_le : r ≤ 2 * k - 1 := by
    have hpow_le : 2 ^ r ≤ 2 * k := Nat.le_of_dvd (by omega) h2r_dvd
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  refine ⟨c2 * c1, ?_⟩
  rw [hc1, hc2]
  have hpow : (2 : ℤ) ^ (r + 1) * (2 : ℤ) ^ (2 * k - 1 - r) = (2 : ℤ) ^ (2 * k) := by
    rw [← pow_add, show r + 1 + (2 * k - 1 - r) = 2 * k by omega]
  calc (2 : ℤ) ^ (r + 1) * (a : ℤ) * (b : ℤ) * c2 * ((2 : ℤ) ^ (2 * k - 1 - r) * c1)
      = ((2 : ℤ) ^ (r + 1) * (2 : ℤ) ^ (2 * k - 1 - r)) * (a : ℤ) * (b : ℤ) * (c2 * c1) := by ring
    _ = (2 : ℤ) ^ (2 * k) * (a : ℤ) * (b : ℤ) * (c2 * c1) := by rw [hpow]

end OMA.P_oeis_a272468

theorem OMA.solution : type_of% @OMA.S_oeis_a272468.main := by
  intro a b ha hb F hF0 hFsin n
  -- Step 1: Deduce `F ^ (a * b) * cos((a + b)/2 * X) = cos((a - b)/2 * X)` from `hFsin`!
  have hFcos :
      F ^ (a * b) * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS =
        rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS := by
    have h1 := OMA.P_oeis_a272468.sin_double_angle ((a : ℚ) + (b : ℚ))
    have h2 := OMA.P_oeis_a272468.sin_sum_to_prod (a : ℚ) (b : ℚ)
    have hcast : ((a + b : ℕ) : ℚ) = (a : ℚ) + (b : ℚ) := by push_cast; ring
    rw [hcast, h1, h2] at hFsin
    -- Factor out `2 * sin((a+b)/2 * X) = X * U` where `U` is a unit!
    let S : PowerSeries ℚ := rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.S_oeis_a272468.sinPS
    let U : PowerSeries ℚ := mk fun m => coeff (m + 1) S
    have hS : S = X * U := by
      apply ext; intro m
      cases m with
      | zero =>
          rw [coeff_zero_X_mul]; simp [S, OMA.S_oeis_a272468.sinPS]
      | succ m =>
          rw [coeff_succ_X_mul, coeff_mk]
    have hU_unit : IsUnit U := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff]
      simp only [U, S, coeff_mk, coeff_rescale, OMA.S_oeis_a272468.sinPS]
      norm_num
      have hab : (a : ℚ) + (b : ℚ) ≠ 0 := by positivity
      exact hab
    have hmul : X * (C 2 * U *
        (F ^ (a * b) * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS -
         rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS)) = 0 := by
      have hsub : C 2 * S *
          (F ^ (a * b) * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS -
           rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS) = 0 := by
        calc C 2 * S *
              (F ^ (a * b) * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS -
               rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS)
            = F ^ (a * b) * (C 2 * S *
                rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS) -
              C 2 * S * rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS := by ring
          _ = 0 := sub_eq_zero.mpr hFsin
      rw [hS] at hsub
      calc X * (C 2 * U * _)
          = C 2 * (X * U) * _ := by ring
        _ = 0 := hsub
    have h2U_unit : IsUnit (C (2 : ℚ) * U) :=
      IsUnit.mul (by rw [isUnit_iff_constantCoeff, constantCoeff_C]; norm_num) hU_unit
    have hzero : C 2 * U *
        (F ^ (a * b) * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS -
         rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS) = 0 := by
      apply ext; intro m
      have hc := congrArg (coeff (m + 1)) hmul
      rw [coeff_succ_X_mul, map_zero] at hc
      exact hc
    exact sub_eq_zero.mp (h2U_unit.mul_right_eq_zero.mp hzero)
  -- Step 2: Differentiate `hFcos` to obtain `F' = g * F`!
  let g : PowerSeries ℚ :=
    C (1 / (2 * (a : ℚ) * (b : ℚ))) *
      (C ((a : ℚ) + (b : ℚ)) * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS -
       C ((a : ℚ) - (b : ℚ)) * rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS)
  have hF_deriv : derivative ℚ F = g * F := by
    have hd := congrArg (derivative ℚ) hFcos
    rw [Derivation.leibniz, Derivation.leibniz_pow,
        OMA.P_oeis_a272468.deriv_rescale, OMA.P_oeis_a272468.deriv_rescale,
        OMA.P_oeis_a272468.deriv_cosPS] at hd
    simp only [smul_eq_mul, nsmul_eq_mul, map_neg] at hd
    -- Multiply by `invCos((a+b)/2 * X)`!
    let cP := rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS
    let cM := rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.cosPS
    let icP := rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.invCosPS
    let icM := rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.invCosPS
    have hcPicP : cP * icP = 1 := by
      rw [← map_mul, OMA.P_oeis_a272468.cosPS_mul_invCosPS, map_one]
    have hcMicM : cM * icM = 1 := by
      rw [← map_mul, OMA.P_oeis_a272468.cosPS_mul_invCosPS, map_one]
    have hF_unit : IsUnit F := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, hF0]
      exact isUnit_one
    have hFpow_unit : IsUnit (F ^ (a * b - 1)) := hF_unit.pow (a * b - 1)
    have hC_ab_unit : IsUnit (C (((a * b : ℕ) : ℚ))) := by
      rw [isUnit_iff_constantCoeff, constantCoeff_C]
      exact Ne.isUnit (by positivity)
    have hcP_unit : IsUnit cP := isUnit_iff_exists_inv.mpr ⟨icP, hcPicP⟩
    have hmul_zero : (C (((a * b : ℕ) : ℚ)) * F ^ (a * b - 1) * cP) *
        (derivative ℚ F - g * F) = 0 := by
      have hab_pos : 1 ≤ a * b := Nat.mul_pos ha hb
      have hFpow_eq : F ^ (a * b) = F ^ (a * b - 1) * F := by
        conv_lhs => rw [show a * b = (a * b - 1) + 1 by omega, pow_succ]
      have hsinP : rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.S_oeis_a272468.sinPS =
          cP * rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS := by
        rw [← map_mul, OMA.P_oeis_a272468.cosPS_mul_tanPS]
      have hsinM : rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.S_oeis_a272468.sinPS =
          cM * rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS := by
        rw [← map_mul, OMA.P_oeis_a272468.cosPS_mul_tanPS]
      have hab_ne : (a : ℚ) * (b : ℚ) ≠ 0 := by positivity
      have hCab_mul : C (((a * b : ℕ) : ℚ)) * C (1 / (2 * (a : ℚ) * (b : ℚ))) =
          C ((1 : ℚ) / 2) := by
        rw [← map_mul]; congr 1; push_cast; field_simp [hab_ne]
      have hC_halfP : C ((1 : ℚ) / 2) * C ((a : ℚ) + (b : ℚ)) =
          C (((a : ℚ) + (b : ℚ)) / 2) := by
        rw [← map_mul]; congr 1; ring
      have hC_halfM : C ((1 : ℚ) / 2) * C ((a : ℚ) - (b : ℚ)) =
          C (((a : ℚ) - (b : ℚ)) / 2) := by
        rw [← map_mul]; congr 1; ring
      have hCastN : ((a * b : ℕ) : PowerSeries ℚ) = C (((a * b : ℕ) : ℚ)) := by
        rw [map_natCast]
      have hd' : C (((a * b : ℕ) : ℚ)) * F ^ (a * b - 1) * cP * derivative ℚ F =
          C (((a : ℚ) + (b : ℚ)) / 2) * (F ^ (a * b) * cP) *
            rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS -
          C (((a : ℚ) - (b : ℚ)) / 2) * cM *
            rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS := by
        rw [hsinP, hsinM, hCastN] at hd
        linear_combination hd
      have hFcos' : F ^ (a * b) * cP = cM := hFcos
      rw [mul_sub, hd', ← hFcos']
      dsimp only [g]
      calc C (((a : ℚ) + (b : ℚ)) / 2) * (F ^ (a * b) * cP) *
              rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS -
            C (((a : ℚ) - (b : ℚ)) / 2) * (F ^ (a * b) * cP) *
              rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS -
            C ↑(a * b) * F ^ (a * b - 1) * cP *
              (C (1 / (2 * ↑a * ↑b)) *
                (C (↑a + ↑b) * rescale ((↑a + ↑b) / 2) OMA.P_oeis_a272468.tanPS -
                 C (↑a - ↑b) * rescale ((↑a - ↑b) / 2) OMA.P_oeis_a272468.tanPS) * F)
          = C (((a : ℚ) + (b : ℚ)) / 2) * (F ^ (a * b) * cP) *
              rescale (((a : ℚ) + (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS -
            C (((a : ℚ) - (b : ℚ)) / 2) * (F ^ (a * b) * cP) *
              rescale (((a : ℚ) - (b : ℚ)) / 2) OMA.P_oeis_a272468.tanPS -
            ((C ↑(a * b) * C (1 / (2 * ↑a * ↑b))) * C (↑a + ↑b)) *
              ((F ^ (a * b - 1) * F) * cP) * rescale ((↑a + ↑b) / 2) OMA.P_oeis_a272468.tanPS +
            ((C ↑(a * b) * C (1 / (2 * ↑a * ↑b))) * C (↑a - ↑b)) *
              ((F ^ (a * b - 1) * F) * cP) * rescale ((↑a - ↑b) / 2) OMA.P_oeis_a272468.tanPS := by ring
        _ = 0 := by rw [hCab_mul, hC_halfP, hC_halfM, ← hFpow_eq]; ring
    exact sub_eq_zero.mp (((hC_ab_unit.mul hFpow_unit).mul hcP_unit).mul_right_eq_zero.mp hmul_zero)
  -- Step 3: Show `m! * coeff m g ∈ ℤ` for EVERY `m : ℕ`!
  have hg_int : ∀ m : ℕ, ∃ z : ℤ, ((Nat.factorial m : ℕ) : ℚ) * coeff m g = (z : ℚ) := by
    intro m
    dsimp only [g]
    rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_C_mul,
        coeff_rescale, coeff_rescale]
    by_cases hm : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rw [OMA.P_oeis_a272468.tanPS_even_zero k]
      exact ⟨0, by ring⟩
    · obtain ⟨k, hk_eq⟩ : ∃ k, m = 2 * k - 1 ∧ 1 ≤ k := ⟨m / 2 + 1, by omega, by omega⟩
      rcases hk_eq with ⟨rfl, hk1⟩
      rcases OMA.P_oeis_a272468.tanPS_egf_int (2 * k - 1) with ⟨T, hT⟩
      have hdvd := OMA.P_oeis_a272468.pow2_ab_dvd_diff_mul_tan a b k hk1 T hT
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hqQ : ((((a : ℚ) + (b : ℚ)) ^ (2 * k) - ((a : ℚ) - (b : ℚ)) ^ (2 * k)) * (T : ℚ)) =
          (2 : ℚ) ^ (2 * k) * (a : ℚ) * (b : ℚ) * (q : ℚ) := by
        exact_mod_cast hq
      have h2ab : (2 : ℚ) ^ (2 * k) * (a : ℚ) * (b : ℚ) ≠ 0 := by positivity
      have hexp : ∀ x : ℚ, x ^ (2 * k) = x ^ (2 * k - 1) * x := fun x => by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
      have hpowP : (((a : ℚ) + (b : ℚ)) / 2) ^ (2 * k - 1) * ((a : ℚ) + (b : ℚ)) =
          ((a : ℚ) + (b : ℚ)) ^ (2 * k) / (2 : ℚ) ^ (2 * k - 1) := by
        rw [div_pow, hexp]; ring
      have hpowM : (((a : ℚ) - (b : ℚ)) / 2) ^ (2 * k - 1) * ((a : ℚ) - (b : ℚ)) =
          ((a : ℚ) - (b : ℚ)) ^ (2 * k) / (2 : ℚ) ^ (2 * k - 1) := by
        rw [div_pow, hexp]; ring
      have h2k : (2 : ℚ) ^ (2 * k) = 2 * (2 : ℚ) ^ (2 * k - 1) := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
        ring
      calc ((Nat.factorial (2 * k - 1) : ℕ) : ℚ) *
            (1 / (2 * (a : ℚ) * (b : ℚ)) *
              (((a : ℚ) + (b : ℚ)) * ((((a : ℚ) + (b : ℚ)) / 2) ^ (2 * k - 1) * coeff (2 * k - 1) OMA.P_oeis_a272468.tanPS) -
               ((a : ℚ) - (b : ℚ)) * ((((a : ℚ) - (b : ℚ)) / 2) ^ (2 * k - 1) * coeff (2 * k - 1) OMA.P_oeis_a272468.tanPS)))
          = (1 / (2 * (a : ℚ) * (b : ℚ))) *
              (((((a : ℚ) + (b : ℚ)) / 2) ^ (2 * k - 1) * ((a : ℚ) + (b : ℚ)) -
                (((a : ℚ) - (b : ℚ)) / 2) ^ (2 * k - 1) * ((a : ℚ) - (b : ℚ))) *
                (((Nat.factorial (2 * k - 1) : ℕ) : ℚ) * coeff (2 * k - 1) OMA.P_oeis_a272468.tanPS)) := by ring
        _ = (1 / (2 * (a : ℚ) * (b : ℚ))) *
              ((((a : ℚ) + (b : ℚ)) ^ (2 * k) - ((a : ℚ) - (b : ℚ)) ^ (2 * k)) * (T : ℚ) / (2 : ℚ) ^ (2 * k - 1)) := by
              rw [hpowP, hpowM, hT]; ring
        _ = (q : ℚ) := by
              rw [hqQ, h2k]
              have h2p : (2 : ℚ) ^ (2 * k - 1) ≠ 0 := by positivity
              have hab' : (a : ℚ) * (b : ℚ) ≠ 0 := by positivity
              field_simp [h2p, hab']
  -- Step 4: By strong induction on `m`, `m! * coeff m F ∈ ℤ` for ALL `m : ℕ`!
  have hF_all : ∀ m : ℕ, ∃ z : ℤ, ((Nat.factorial m : ℕ) : ℚ) * coeff m F = (z : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        cases m with
        | zero => exact ⟨1, by simp [hF0]⟩
        | succ m =>
            have hc := congrArg (coeff m) hF_deriv
            rw [coeff_derivative, coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j => coeff i g * coeff j F) m] at hc
            have hmul := congrArg (((Nat.factorial m : ℕ) : ℚ) * ·) hc
            have hL : ((Nat.factorial m : ℕ) : ℚ) * (coeff (m + 1) F * ((m : ℚ) + 1)) =
                ((Nat.factorial (m + 1) : ℕ) : ℚ) * coeff (m + 1) F := by
              rw [Nat.factorial_succ]; push_cast; ring
            rw [hL, Finset.mul_sum] at hmul
            have hterm : ∀ i ∈ Finset.range (m + 1), ∃ z : ℤ,
                ((Nat.factorial m : ℕ) : ℚ) * (coeff i g * coeff (m - i) F) = (z : ℚ) := by
              intro i hi
              have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rcases hg_int i with ⟨zi, hzi⟩
              rcases ih (m - i) (by omega) with ⟨wi, hwi⟩
              refine ⟨(Nat.choose m i : ℤ) * zi * wi, ?_⟩
              have hch := Nat.choose_mul_factorial_mul_factorial hi'
              have hchq : ((Nat.choose m i : ℕ) : ℚ) * ((Nat.factorial i : ℕ) : ℚ) *
                  ((Nat.factorial (m - i) : ℕ) : ℚ) = ((Nat.factorial m : ℕ) : ℚ) := by
                exact_mod_cast hch
              rw [← hchq]; push_cast
              calc ((Nat.choose m i : ℕ) : ℚ) * ((Nat.factorial i : ℕ) : ℚ) *
                    ((Nat.factorial (m - i) : ℕ) : ℚ) * (coeff i g * coeff (m - i) F)
                  = ((Nat.choose m i : ℕ) : ℚ) * (((Nat.factorial i : ℕ) : ℚ) * coeff i g) *
                      (((Nat.factorial (m - i) : ℕ) : ℚ) * coeff (m - i) F) := by ring
                _ = ((Nat.choose m i : ℕ) : ℚ) * (zi : ℚ) * (wi : ℚ) := by rw [hzi, hwi]
            choose f hf using hterm
            refine ⟨∑ i ∈ (Finset.range (m + 1)).attach, f i.1 i.2, ?_⟩
            rw [hmul, ← Finset.sum_attach (Finset.range (m + 1))]
            push_cast
            exact Finset.sum_congr rfl fun i _ => hf i.1 i.2
  exact hF_all (2 * n)
