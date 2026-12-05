import OMAStatements.S_oeis_a211193

/-!
# Proof of OEIS A211193 (Tebni's congruence conjecture)

We prove that for the formal power series
`egf = exp ((1 + X)^(1 + X) - 1)` over `ℚ` and `a n = n! * coeff n egf`,
every `n > 1` satisfies `a n = 1 + n * k` for some integer `k : ℤ`.

## Proof outline
1. Define `HasDivProp F` to mean `constantCoeff F = 1` and for every `n ≥ 1`,
   `n! * coeff n F = n * k` for some `k : ℤ`. This property is closed under
   power series multiplication because `C(n, j) * j = n * C(n - 1, j - 1)`.
2. For any `r ≥ 2`, `a ≥ 1`, and `c : ℤ`, the wreath-product factorial divisibility
   `a! * ((r - 1)!)^a ∣ (a * (r - 1))! ∣ (a * r - 1)!` shows that each single-term
   exponential `exp (c / (r - 1)! * X^r)` satisfies `HasDivProp`.
3. Truncating any `G = ∑_{r ≥ 2} (c_r / (r - 1)!) X^r` at degree `N` and factoring
   `exp G = (∏_{r=2}^N exp (c_r / (r - 1)! * X^r)) * exp G_tail` proves the universal
   exponential divisibility lemma: `HasDivProp (exp G)`.
4. Applying this lemma first to `G₁ = X * log (1 + X)` gives `HasDivProp W` for
   `W = exp (X * log (1 + X))`, hence `powSelf = (1 + X) * W` has `powSelf - 1 = X + G₂`
   with `G₂` also of the same form. Applying the lemma a second time to `G₂` gives
   `HasDivProp (exp G₂)`, and multiplying by `exp X` yields `a n ≡ 1 (mod n)`.
-/

namespace OMA.P_oeis_a211193

open PowerSeries
open OMA.S_oeis_a211193

/-! ## Section 1: Basic `exp` and `subst` identities -/

private lemma constantCoeff_exp_subst {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    constantCoeff ((exp ℚ).subst g) = 1 := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' hsub]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro d hd
    have h0 : coeff 0 (g ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_pow, hg, zero_pow hd]
    simp [h0]

private lemma derivative_exp_subst {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    d⁄dX ℚ ((exp ℚ).subst g) = (exp ℚ).subst g * d⁄dX ℚ g := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hg), derivative_exp]

private lemma exp_subst_neg_mul {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    (exp ℚ).subst (-g) * (exp ℚ).subst g = 1 := by
  have hng : constantCoeff (-g) = 0 := by simp [hg]
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_exp_subst hng, derivative_exp_subst hg,
        map_neg, derivative_one]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_exp_subst hng, constantCoeff_exp_subst hg, map_one, mul_one]

private lemma exp_subst_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f + g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hnfg : constantCoeff (-(f + g)) = 0 := by rw [map_neg, hfg, neg_zero]
  have h1 : (exp ℚ).subst (-(f + g)) * ((exp ℚ).subst f * (exp ℚ).subst g) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, Derivation.leibniz, derivative_exp_subst hnfg,
          derivative_exp_subst hf, derivative_exp_subst hg, map_neg, map_add, derivative_one]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, map_mul, constantCoeff_exp_subst hnfg, constantCoeff_exp_subst hf,
          constantCoeff_exp_subst hg, map_one]
      ring
  have h2 : (exp ℚ).subst (-(f + g)) * (exp ℚ).subst (f + g) = 1 := exp_subst_neg_mul hfg
  calc (exp ℚ).subst (f + g)
      = 1 * (exp ℚ).subst (f + g) := (one_mul _).symm
    _ = ((exp ℚ).subst (-(f + g)) * ((exp ℚ).subst f * (exp ℚ).subst g)) *
          (exp ℚ).subst (f + g) := by rw [h1]
    _ = ((exp ℚ).subst f * (exp ℚ).subst g) *
          ((exp ℚ).subst (-(f + g)) * (exp ℚ).subst (f + g)) := by ring
    _ = (exp ℚ).subst f * (exp ℚ).subst g := by rw [h2, mul_one]

private lemma exp_subst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    (exp ℚ).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (exp ℚ).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    rw [subst_zero_eq_C_constantCoeff, constantCoeff_exp]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : constantCoeff (f a) = 0 := hf a (Finset.mem_insert_self a s)
    have hfs : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [exp_subst_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma logOnePlus_eq_log : logOnePlus = PowerSeries.log ℚ := by
  ext n
  simp [logOnePlus, PowerSeries.coeff_log]

private lemma constantCoeff_logOnePlus : constantCoeff logOnePlus = 0 := by
  rw [logOnePlus_eq_log, constantCoeff_log]

private lemma coeff_X_mul_eq (f : ℚ⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (X * f) = coeff (n - 1) f := by
  cases n with
  | zero => omega
  | succ k => simp [coeff_succ_X_mul]

private lemma one_add_X_mul_deriv_logOnePlus : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ logOnePlus = 1 := by
  rw [logOnePlus_eq_log, deriv_log]
  ext n
  cases n with
  | zero =>
    simp [coeff_mul]
  | succ k =>
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one]
    simp [pow_succ]

private lemma exp_subst_logOnePlus : (exp ℚ).subst logOnePlus = 1 + X := by
  have hl : constantCoeff logOnePlus = 0 := constantCoeff_logOnePlus
  have hnl : constantCoeff (-logOnePlus) = 0 := by simp [hl]
  have h1 : (exp ℚ).subst (-logOnePlus) * (1 + X) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, derivative_exp_subst hnl, map_neg, map_add, derivative_one,
          derivative_X, zero_add]
      simp only [smul_eq_mul]
      calc (exp ℚ).subst (-logOnePlus) * 1 +
            (1 + X) * ((exp ℚ).subst (-logOnePlus) * -d⁄dX ℚ logOnePlus)
          = (exp ℚ).subst (-logOnePlus) * (1 - (1 + X) * d⁄dX ℚ logOnePlus) := by ring
        _ = (exp ℚ).subst (-logOnePlus) * (1 - 1) := by rw [one_add_X_mul_deriv_logOnePlus]
        _ = 0 := by ring
    · rw [map_mul, constantCoeff_exp_subst hnl, map_add, map_one, constantCoeff_X, add_zero,
          mul_one]
  have h2 : (exp ℚ).subst (-logOnePlus) * (exp ℚ).subst logOnePlus = 1 := exp_subst_neg_mul hl
  calc (exp ℚ).subst logOnePlus
      = 1 * (exp ℚ).subst logOnePlus := (one_mul _).symm
    _ = ((exp ℚ).subst (-logOnePlus) * (1 + X)) * (exp ℚ).subst logOnePlus := by rw [h1]
    _ = (1 + X) * ((exp ℚ).subst (-logOnePlus) * (exp ℚ).subst logOnePlus) := by ring
    _ = 1 + X := by rw [h2, mul_one]

/-! ## Section 2: Vanishing of low coefficients under powers and `exp` -/

private lemma coeff_pow_eq_zero_of_coeff_le_zero {H : ℚ⟦X⟧} {M : ℕ}
    (hH : ∀ k ≤ M, coeff k H = 0) :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {k : ℕ}, k ≤ M → coeff k (H ^ d) = 0 := by
  intro d hd
  induction d with
  | zero => omega
  | succ m ih =>
    intro k hk
    cases m with
    | zero =>
      simpa using hH k hk
    | succ m' =>
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : coeff j (H ^ (m' + 1)) = 0 := ih (by omega) (by omega)
      rw [h1, zero_mul]

private lemma coeff_exp_subst_eq_zero_of_coeff_le_zero {H : ℚ⟦X⟧} {M : ℕ}
    (hH : ∀ k ≤ M, coeff k H = 0) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    coeff k ((exp ℚ).subst H) = 0 := by
  have h0 : constantCoeff H = 0 := by rw [← coeff_zero_eq_constantCoeff]; exact hH 0 (by omega)
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  cases d with
  | zero =>
    have : coeff k (1 : ℚ⟦X⟧) = 0 := by rw [coeff_one, if_neg (by omega)]
    simp [this]
  | succ m =>
    rw [coeff_pow_eq_zero_of_coeff_le_zero hH (by omega) hkM, smul_zero]

/-! ## Section 3: The divisibility property `HasDivProp` -/

private def HasDivProp (F : ℚ⟦X⟧) : Prop :=
  constantCoeff F = 1 ∧
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, (n.factorial : ℚ) * coeff n F = (n : ℚ) * k

private lemma hasDivProp_one : HasDivProp (1 : ℚ⟦X⟧) := by
  refine ⟨map_one _, fun n hn => ⟨0, ?_⟩⟩
  rw [coeff_one, if_neg (by omega)]
  simp

private lemma choose_mul_eq_mul_choose {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    n.choose j * j = n * (n - 1).choose (j - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases j with
    | zero => omega
    | succ i =>
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq m i).symm

private lemma factorial_mul_coeff_mul (F H : ℚ⟦X⟧) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (F * H) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) * ((j.factorial : ℚ) * coeff j F) *
          (((n - j).factorial : ℚ) * coeff (n - j) H) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  calc (n.factorial : ℚ) * (coeff j F * coeff (n - j) H)
      = ((n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) *
          (coeff j F * coeff (n - j) H) := by rw [hch]
    _ = (n.choose j : ℚ) * ((j.factorial : ℚ) * coeff j F) *
          (((n - j).factorial : ℚ) * coeff (n - j) H) := by ring

private lemma hasDivProp_mul {F H : ℚ⟦X⟧} (hF : HasDivProp F) (hH : HasDivProp H) :
    HasDivProp (F * H) := by
  refine ⟨by rw [map_mul, hF.1, hH.1, mul_one], fun n hn => ?_⟩
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ∃ c : ℤ,
        (n.choose j : ℚ) * ((j.factorial : ℚ) * coeff j F) *
          (((n - j).factorial : ℚ) * coeff (n - j) H) = (n : ℚ) * c := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0
      rcases hH.2 n hn with ⟨kH, hkH⟩
      refine ⟨kH, ?_⟩
      simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.sub_zero, Nat.cast_one,
        coeff_zero_eq_constantCoeff, hF.1, mul_one, one_mul, hkH]
    · by_cases hjn' : j = n
      · subst hjn'
        rcases hF.2 j hn with ⟨kF, hkF⟩
        refine ⟨kF, ?_⟩
        simp only [Nat.choose_self, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
          coeff_zero_eq_constantCoeff, hH.1, mul_one, one_mul, hkF]
      · have hj1 : 1 ≤ j := by omega
        have hnj1 : 1 ≤ n - j := by omega
        rcases hF.2 j hj1 with ⟨kF, hkF⟩
        rcases hH.2 (n - j) hnj1 with ⟨kH, hkH⟩
        have hch : ((n.choose j : ℚ) * (j : ℚ)) = (n : ℚ) * ((n - 1).choose (j - 1) : ℚ) := by
          exact_mod_cast choose_mul_eq_mul_choose hj1 hjn
        refine ⟨(((n - 1).choose (j - 1) : ℤ) * kF) * (((n - j : ℕ) : ℤ) * kH), ?_⟩
        rw [hkF, hkH]
        push_cast
        calc (n.choose j : ℚ) * ((j : ℚ) * (kF : ℚ)) * (((n - j : ℕ) : ℚ) * (kH : ℚ))
            = ((n.choose j : ℚ) * (j : ℚ)) * ((kF : ℚ) * (((n - j : ℕ) : ℚ) * (kH : ℚ))) := by
                ring
          _ = ((n : ℚ) * ((n - 1).choose (j - 1) : ℚ)) *
                ((kF : ℚ) * (((n - j : ℕ) : ℚ) * (kH : ℚ))) := by rw [hch]
          _ = (n : ℚ) * (((n - 1).choose (j - 1) : ℚ) * (kF : ℚ) *
                (((n - j : ℕ) : ℚ) * (kH : ℚ))) := by ring
  classical
  choose cf hcf using fun j (hj : j ∈ Finset.range (n + 1)) => hterm j hj
  refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, cf j.1 j.2, ?_⟩
  rw [factorial_mul_coeff_mul, ← Finset.sum_attach (Finset.range (n + 1))]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hcf j.1 j.2)

private lemma hasDivProp_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, HasDivProp (f i)) :
    HasDivProp (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDivProp_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasDivProp_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ## Section 4: Wreath-product factorial divisibility and monomial exponentials -/

private lemma wreath_factorial_dvd (k : ℕ) (hk : 1 ≤ k) :
    ∀ a : ℕ, a.factorial * k.factorial ^ a ∣ (a * k).factorial := by
  intro a
  induction a with
  | zero => simp
  | succ m ih =>
    have hstep : (m + 1) * k.factorial * (m * k).factorial ∣ ((m + 1) * k).factorial := by
      have h1 : k - 1 ≤ (m + 1) * k - 1 := by
        have : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos m)
        omega
      have hsub : (m + 1) * k - 1 - (k - 1) = m * k := by
        have : (m + 1) * k = m * k + k := by ring
        omega
      have hch := Nat.choose_mul_factorial_mul_factorial h1
      rw [hsub] at hch
      have hmul : ((m + 1) * k) * ((m + 1) * k - 1).factorial = ((m + 1) * k).factorial := by
        have hpos : 0 < (m + 1) * k := Nat.mul_pos (Nat.succ_pos m) (by omega)
        exact Nat.mul_factorial_pred hpos.ne'
      have hkfac : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
      refine ⟨((m + 1) * k - 1).choose (k - 1), ?_⟩
      calc ((m + 1) * k).factorial
          = ((m + 1) * k) * ((m + 1) * k - 1).factorial := hmul.symm
        _ = ((m + 1) * k) *
              ((((m + 1) * k - 1).choose (k - 1)) * (k - 1).factorial * (m * k).factorial) := by
              rw [hch]
        _ = (m + 1) * (k * (k - 1).factorial) * (m * k).factorial *
              (((m + 1) * k - 1).choose (k - 1)) := by ring
        _ = (m + 1) * k.factorial * (m * k).factorial *
              (((m + 1) * k - 1).choose (k - 1)) := by rw [hkfac]
    have hmul_ih : (m + 1) * k.factorial * (m.factorial * k.factorial ^ m) ∣
        (m + 1) * k.factorial * (m * k).factorial :=
      Nat.mul_dvd_mul_left _ ih
    have heq : (m + 1).factorial * k.factorial ^ (m + 1) =
        (m + 1) * k.factorial * (m.factorial * k.factorial ^ m) := by
      rw [Nat.factorial_succ, pow_succ]
      ring
    rw [heq]
    exact dvd_trans hmul_ih hstep

private lemma monomial_exp_dvd {r a : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) :
    a.factorial * (r - 1).factorial ^ a ∣ (a * r - 1).factorial := by
  have hle : a * (r - 1) ≤ a * r - 1 := by
    have h1 : a * (r - 1) + a = a * r := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  exact dvd_trans (wreath_factorial_dvd (r - 1) (by omega) a) (Nat.factorial_dvd_factorial hle)

private lemma hasDivProp_exp_monomial {r : ℕ} (hr : 2 ≤ r) (c : ℤ) :
    HasDivProp ((exp ℚ).subst (C ((c : ℚ) / ((r - 1).factorial : ℚ)) * X ^ r)) := by
  set q : ℚ := (c : ℚ) / ((r - 1).factorial : ℚ)
  have h0 : constantCoeff (C q * X ^ r) = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  have hsub : HasSubst (C q * X ^ r) := HasSubst.of_constantCoeff_zero' h0
  refine ⟨constantCoeff_exp_subst h0, fun n hn => ?_⟩
  rw [coeff_subst' hsub]
  have hpow_coeff : ∀ d : ℕ, coeff n ((C q * X ^ r) ^ d) = if n = d * r then q ^ d else 0 := by
    intro d
    rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow, mul_comm r d]
    split_ifs <;> simp
  by_cases hdiv : r ∣ n
  · rcases hdiv with ⟨a, ha_eq⟩
    have ha_pos : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      rw [ha0, mul_zero] at ha_eq
      omega
    have hsingle : finsum (fun d => coeff d (exp ℚ) • coeff n ((C q * X ^ r) ^ d)) =
        (1 / (a.factorial : ℚ)) * q ^ a := by
      rw [finsum_eq_single _ a]
      · rw [hpow_coeff a, if_pos (by rw [ha_eq, mul_comm]), coeff_exp, Algebra.algebraMap_self,
            RingHom.id_apply, smul_eq_mul]
      · intro d hd
        rw [hpow_coeff d, if_neg, smul_zero]
        intro hnd
        apply hd
        have : d * r = a * r := by rw [← hnd, ha_eq, mul_comm]
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) this
    rw [hsingle]
    rcases monomial_exp_dvd hr ha_pos with ⟨m, hm⟩
    have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((a * r - 1).factorial : ℚ) := by
      have hn_ar : n = a * r := by rw [ha_eq, mul_comm]
      have hnat : n.factorial = n * (a * r - 1).factorial := by
        rw [← hn_ar]; exact (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      exact_mod_cast hnat
    have hhm : ((a * r - 1).factorial : ℚ) =
        ((a.factorial : ℚ) * (((r - 1).factorial : ℚ) ^ a)) * (m : ℚ) := by
      exact_mod_cast hm
    have haf_ne : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hrf_ne : (((r - 1).factorial : ℚ) ^ a) ≠ 0 :=
      pow_ne_zero a (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1)))
    refine ⟨(m : ℤ) * c ^ a, ?_⟩
    rw [hfac_n, hhm]
    dsimp only [q]
    rw [div_pow]
    push_cast
    field_simp [haf_ne, hrf_ne]
  · have hzero : finsum (fun d => coeff d (exp ℚ) • coeff n ((C q * X ^ r) ^ d)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      rw [hpow_coeff d, if_neg, smul_zero]
      intro hnd
      exact hdiv ⟨d, by rw [hnd, mul_comm]⟩
    refine ⟨0, ?_⟩
    rw [hzero]
    simp

/-! ## Section 5: Universal exponential divisibility lemma -/

private lemma hasDivProp_exp_subst {G : ℚ⟦X⟧}
    (hG0 : coeff 0 G = 0) (hG1 : coeff 1 G = 0)
    (hGr : ∀ r : ℕ, 2 ≤ r → ∃ c : ℤ, coeff r G = (c : ℚ) / ((r - 1).factorial : ℚ)) :
    HasDivProp ((exp ℚ).subst G) := by
  have hG_const : constantCoeff G = 0 := by rw [← coeff_zero_eq_constantCoeff]; exact hG0
  refine ⟨constantCoeff_exp_subst hG_const, fun N hN => ?_⟩
  let G_trunc : ℚ⟦X⟧ := ∑ r ∈ Finset.Icc 2 N, C (coeff r G) * X ^ r
  let G_tail : ℚ⟦X⟧ := G - G_trunc
  have hGt_coeff : ∀ k ≤ N, coeff k G_trunc = coeff k G := by
    intro k hk
    dsimp only [G_trunc]
    rw [map_sum]
    by_cases hk2 : 2 ≤ k
    · rw [Finset.sum_eq_single k]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro r _ hrk
        rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hrk), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hk2, hk⟩) hnot
    · have hk01 : k = 0 ∨ k = 1 := by omega
      have hsum0 : ∑ r ∈ Finset.Icc 2 N, coeff k (C (coeff r G) * X ^ r) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
      rw [hsum0]
      rcases hk01 with rfl | rfl
      · exact hG0.symm
      · exact hG1.symm
  have htail_le : ∀ k ≤ N, coeff k G_tail = 0 := by
    intro k hk
    dsimp only [G_tail]
    rw [map_sub, hGt_coeff k hk, sub_self]
  have hGt_const : constantCoeff G_trunc = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hGt_coeff 0 (by omega), hG0]
  have htail_const : constantCoeff G_tail = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; exact htail_le 0 (by omega)
  have hsplit : G = G_trunc + G_tail := by dsimp only [G_tail]; ring
  have hexp_eq : coeff N ((exp ℚ).subst G) = coeff N ((exp ℚ).subst G_trunc) := by
    rw [hsplit, exp_subst_add hGt_const htail_const, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single N]
    · simp [coeff_zero_eq_constantCoeff, constantCoeff_exp_subst htail_const]
    · intro j hj hjN
      have hjlt : j < N := by have := Finset.mem_range.mp hj; omega
      have htail0 : coeff (N - j) ((exp ℚ).subst G_tail) = 0 :=
        coeff_exp_subst_eq_zero_of_coeff_le_zero htail_le (by omega) (by omega)
      rw [htail0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot
  have htrunc_prod : (exp ℚ).subst G_trunc =
      ∏ r ∈ Finset.Icc 2 N, (exp ℚ).subst (C (coeff r G) * X ^ r) := by
    dsimp only [G_trunc]
    apply exp_subst_finset_sum
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  have htrunc_div : HasDivProp ((exp ℚ).subst G_trunc) := by
    rw [htrunc_prod]
    apply hasDivProp_finset_prod
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    rcases hGr r hr2 with ⟨c, hc⟩
    rw [hc]
    exact hasDivProp_exp_monomial hr2 c
  rw [hexp_eq]
  exact htrunc_div.2 N hN

/-! ## Section 6: Proof of OEIS A211193 -/

private lemma hasDivProp_W : HasDivProp ((exp ℚ).subst (X * logOnePlus)) := by
  apply hasDivProp_exp_subst
  · simp
  · rw [coeff_X_mul_eq _ le_rfl, coeff_zero_eq_constantCoeff, constantCoeff_logOnePlus]
  · intro r hr
    rw [coeff_X_mul_eq _ (by omega)]
    have hcoeff : coeff (r - 1) logOnePlus = (-1 : ℚ) ^ r / ((r - 1 : ℕ) : ℚ) := by
      simp only [logOnePlus, coeff_mk, if_neg (by omega : r - 1 ≠ 0)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [hcoeff]
    refine ⟨(-1 : ℤ) ^ r * ((r - 2).factorial : ℤ), ?_⟩
    have hfac : ((r - 1).factorial : ℚ) = ((r - 1 : ℕ) : ℚ) * ((r - 2).factorial : ℚ) := by
      have hnat : (r - 1).factorial = (r - 1) * (r - 2).factorial := by
        have : r - 1 = (r - 2) + 1 := by omega
        rw [this, Nat.factorial_succ]
      exact_mod_cast hnat
    have hrm1_ne : ((r - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrm2_ne : ((r - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    push_cast
    field_simp [hrm1_ne, hrm2_ne]

private lemma powSelf_eq : powSelf = (1 + X) * (exp ℚ).subst (X * logOnePlus) := by
  unfold powSelf
  have hsum : (1 + X) * logOnePlus = logOnePlus + X * logOnePlus := by ring
  have h1 : constantCoeff logOnePlus = 0 := constantCoeff_logOnePlus
  have h2 : constantCoeff (X * logOnePlus) = 0 := by simp
  rw [hsum, exp_subst_add h1 h2, exp_subst_logOnePlus]

private lemma coeff_one_W : coeff 1 ((exp ℚ).subst (X * logOnePlus)) = 0 := by
  apply coeff_exp_subst_eq_zero_of_coeff_le_zero (M := 1) _ le_rfl le_rfl
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp
  · rw [coeff_X_mul_eq _ le_rfl, coeff_zero_eq_constantCoeff, constantCoeff_logOnePlus]

private lemma hasDivProp_D : HasDivProp ((exp ℚ).subst (powSelf - 1 - X)) := by
  set W := (exp ℚ).subst (X * logOnePlus)
  have hW : HasDivProp W := hasDivProp_W
  have hW1 : coeff 1 W = 0 := coeff_one_W
  apply hasDivProp_exp_subst
  · rw [powSelf_eq]
    simp only [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, constantCoeff_X,
      add_zero, one_mul, sub_zero]
    change constantCoeff W - 1 = 0
    rw [hW.1, sub_self]
  · rw [powSelf_eq, map_sub, map_sub, add_mul, one_mul, map_add, coeff_X_mul_eq _ le_rfl,
        coeff_zero_eq_constantCoeff, coeff_one, coeff_X]
    change coeff 1 W + constantCoeff W - 0 - 1 = 0
    rw [hW1, hW.1]
    norm_num
  · intro r hr
    have hcoeff : coeff r (powSelf - 1 - X) = coeff r W + coeff (r - 1) W := by
      rw [powSelf_eq, map_sub, map_sub, add_mul, one_mul, map_add, coeff_X_mul_eq _ (by omega),
          coeff_one, if_neg (by omega), coeff_X, if_neg (by omega)]
      change coeff r W + coeff (r - 1) W - 0 - 0 = coeff r W + coeff (r - 1) W
      ring
    rw [hcoeff]
    rcases hW.2 r (by omega) with ⟨kr, hkr⟩
    rcases hW.2 (r - 1) (by omega) with ⟨krm1, hkrm1⟩
    refine ⟨kr + ((r - 1 : ℕ) : ℤ) * krm1, ?_⟩
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrm1f_ne : ((r - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
    have h1 : ((r - 1).factorial : ℚ) * coeff r W = (kr : ℚ) := by
      have h2 : (r : ℚ) * (((r - 1).factorial : ℚ) * coeff r W) = (r : ℚ) * (kr : ℚ) := by
        rw [← mul_assoc, ← hfac, hkr]
      exact mul_left_cancel₀ hr_ne h2
    rw [eq_div_iff hrm1f_ne]
    push_cast
    calc (coeff r W + coeff (r - 1) W) * ((r - 1).factorial : ℚ)
        = ((r - 1).factorial : ℚ) * coeff r W + ((r - 1).factorial : ℚ) * coeff (r - 1) W := by
            ring
      _ = (kr : ℚ) + ((r - 1 : ℕ) : ℚ) * (krm1 : ℚ) := by rw [h1, hkrm1]

private lemma egf_eq : egf = exp ℚ * (exp ℚ).subst (powSelf - 1 - X) := by
  unfold egf
  have hsplit : powSelf - 1 = X + (powSelf - 1 - X) := by ring
  have h1 : constantCoeff (X : ℚ⟦X⟧) = 0 := constantCoeff_X
  have h2 : constantCoeff (powSelf - 1 - X) = 0 := by
    rw [powSelf_eq]
    simp [hasDivProp_W.1]
  conv_lhs => rw [hsplit]
  rw [exp_subst_add h1 h2, X_subst]

private theorem main_proved : ∀ n : ℕ, 1 < n → ∃ k : ℤ, a n = 1 + (n : ℚ) * k := by
  intro n hn
  set D := (exp ℚ).subst (powSelf - 1 - X)
  have hD : HasDivProp D := hasDivProp_D
  have ha_eq : a n = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℚ) * ((j.factorial : ℚ) * coeff j D) := by
    unfold a
    rw [egf_eq, mul_comm (exp ℚ), factorial_mul_coeff_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    have hne : (((n - j).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [D]
    field_simp [hne]
  rw [ha_eq, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, coeff_zero_eq_constantCoeff,
    hD.1, mul_one, add_comm _ (1 : ℚ)]
  have hterm : ∀ i ∈ Finset.range n,
      ∃ c : ℤ, (n.choose (i + 1) : ℚ) * (((i + 1).factorial : ℚ) * coeff (i + 1) D) =
        (n : ℚ) * c := by
    intro i hi
    have hil : i + 1 ≤ n := Finset.mem_range.mp hi
    rcases hD.2 (i + 1) (Nat.succ_pos i) with ⟨ki, hki⟩
    have hch : ((n.choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) =
        (n : ℚ) * ((n - 1).choose i : ℚ) := by
      exact_mod_cast choose_mul_eq_mul_choose (Nat.succ_pos i) hil
    refine ⟨((n - 1).choose i : ℤ) * ki, ?_⟩
    rw [hki, Int.cast_mul, Int.cast_natCast]
    calc (n.choose (i + 1) : ℚ) * (((i + 1 : ℕ) : ℚ) * (ki : ℚ))
        = ((n.choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) * (ki : ℚ) := by ring
      _ = ((n : ℚ) * ((n - 1).choose i : ℚ)) * (ki : ℚ) := by rw [hch]
      _ = (n : ℚ) * (((n - 1).choose i : ℚ) * (ki : ℚ)) := by ring
  classical
  choose cf hcf using fun i (hi : i ∈ Finset.range n) => hterm i hi
  refine ⟨∑ i ∈ (Finset.range n).attach, cf i.1 i.2, ?_⟩
  congr 1
  rw [← Finset.sum_attach (Finset.range n)]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hcf i.1 i.2)

end OMA.P_oeis_a211193

theorem OMA.solution : type_of% @OMA.S_oeis_a211193.main :=
  OMA.P_oeis_a211193.main_proved
