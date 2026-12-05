import OMAStatements.S_oeis_a226158

/-!
# A226158: the continued fraction of Gladkovskii for the signed Genocchi numbers

Source: https://oeis.org/A226158. Credit: @timlantin (AI-assisted: written with Claude Code)

Write `c = k + 1`. One period of the continued fraction is a Möbius map,

    Q(k) = (Q(k+1) (1 - c x + c² x²) + c x) / (Q(k+1) + c x + c² x²).

Let `σ` be the substitution `x ↦ x/(1+x)`. The proof rests on one identity: with

    R_k(q) = σ(q) (2q - 1) (1+x)² - q + k x (2+x) (2q - 1),

the Möbius map above sends `R_{k+1}(q)` to `(c x)⁴ R_k(Q)`, up to a unit factor. Since
`R_k(1)` is divisible by `x`, the `d`-th truncation `Q_d(k)` satisfies `x^(d+1) ∣ R_k(Q_d(k))`.
For `k = 0` this says that `A = -x/Q_d(0)` solves

    A(x) + A(x/(1+x))/(1+x) = -2x     modulo x^(d+2),

which is the ordinary-generating-function form of `E(t) (1 + exp(-t)) = -2t` for the
exponential generating function `E` of A226158. That equation determines the coefficients one at a
time, and `2 (1 - 2^n) B_n` (Bernoulli numbers with `B_1 = 1/2`) satisfies it by the
generating function of the Bernoulli numbers in Mathlib. The values of zeta at the nonpositive
integers are in Mathlib as well.

The classical route goes through the S-fraction of the Genocchi numbers (Dumont; Viennot 1981;
Flajolet's theory of continued fractions), of which this fraction is an odd contraction; the
argument here does not use it.
-/

open PowerSeries

namespace OMA.A226158

open OMA.S_oeis_a226158

private abbrev S := PowerSeries ℚ

/-- `1/(1+x)`. -/
private noncomputable def ι : S := rescale (-1 : ℚ) (mk 1)

private lemma ι_mul : ι * (1 + X) = 1 := by
  have h := congrArg (rescale (-1 : ℚ)) (mk_one_mul_one_sub_eq_one (S := ℚ))
  rw [map_mul, map_sub, map_one, rescale_X] at h
  have e : (1 : S) - C (-1 : ℚ) * X = 1 + X := by
    rw [map_neg, map_one]; ring
  rw [e] at h
  exact h

/-- `x/(1+x)`. -/
private noncomputable def Y : S := X * ι

private lemma Y_mul : Y * (1 + X) = X := by
  rw [Y, mul_assoc, ι_mul, mul_one]

private lemma hasSubst_Y : HasSubst Y :=
  HasSubst.of_constantCoeff_zero' (by simp [Y])

/-- The substitution `x ↦ x/(1+x)`. -/
private noncomputable def σ : S →ₐ[ℚ] S := substAlgHom hasSubst_Y

private lemma σ_X : σ X = Y := substAlgHom_X hasSubst_Y

private lemma σ_C (r : ℚ) : σ (C r) = C r := by
  have h : (C r : S) = algebraMap ℚ S r := rfl
  rw [h, AlgHom.commutes]

private lemma coeff_ι_pow (i n : ℕ) :
    coeff n (ι ^ (i + 1)) = (-1 : ℚ) ^ n * ((i + n).choose i : ℚ) := by
  rw [ι, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk]

private lemma split (f : S) (n : ℕ) :
    f = (∑ i ∈ Finset.range n, C (coeff i f) * X ^ i) + X ^ n * mk (fun j => coeff (j + n) f) := by
  ext j
  simp only [map_add, map_sum, coeff_C_mul_X_pow, coeff_X_pow_mul', coeff_mk]
  rw [Finset.sum_ite_eq]
  by_cases h : j < n
  · simp [h, Nat.not_le.mpr h]
  · have h' : n ≤ j := Nat.le_of_not_lt h
    simp [h, h', Nat.sub_add_cancel h']

/-- The coefficients of `σ(f)/(1+x)`: the inverse binomial transform. -/
private lemma coeff_ι_σ (f : S) (m : ℕ) :
    coeff m (ι * σ f) =
      ∑ i ∈ Finset.range (m + 1), coeff i f * ((-1 : ℚ) ^ (m - i) * (m.choose i : ℚ)) := by
  conv_lhs => rw [split f (m + 1)]
  rw [map_add, map_sum, mul_add, Finset.mul_sum, map_add, map_sum]
  have htail : coeff m (ι * σ (X ^ (m + 1) * mk (fun j => coeff (j + (m + 1)) f))) = 0 := by
    have : ι * σ (X ^ (m + 1) * mk (fun j => coeff (j + (m + 1)) f)) =
        X ^ (m + 1) * (ι ^ (m + 2) * σ (mk (fun j => coeff (j + (m + 1)) f))) := by
      rw [map_mul, map_pow, σ_X, Y]; ring
    rw [this, coeff_X_pow_mul']
    simp
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : ι * σ (C (coeff i f) * X ^ i) = C (coeff i f) * (X ^ i * ι ^ (i + 1)) := by
    rw [map_mul, map_pow, σ_X, σ_C, Y]; ring
  rw [this, coeff_C_mul, coeff_X_pow_mul', if_pos hi', coeff_ι_pow, Nat.add_sub_cancel' hi']

/-! ### The Möbius identities -/

private lemma block {R : Type*} [CommRing R] (cx q qi u1 u1i u2 u2i u3 u3i T : R)
    (hq : q * qi = 1) (h1 : u1 = 1 + cx * qi) (hu1 : u1 * u1i = 1)
    (h2 : u2 = 1 - cx * u1i) (hu2 : u2 * u2i = 1)
    (h3 : u3 = 1 + cx * u2i) (hu3 : u3 * u3i = 1)
    (h4 : T = 1 - cx * u3i) :
    T * (q + cx + cx ^ 2) = q * (1 - cx + cx ^ 2) + cx := by
  subst h1 h2 h3 h4
  have e1 : (1 + cx * qi) * q = q + cx := by linear_combination cx * hq
  have e2 : (1 - cx * u1i) * (1 + cx * qi) = (1 + cx * qi) - cx := by linear_combination (-cx) * hu1
  have e3 : (1 + cx * u2i) * (1 - cx * u1i) = (1 - cx * u1i) + cx := by linear_combination cx * hu2
  have e4 : (1 - cx * u3i) * (1 + cx * u2i) = (1 + cx * u2i) - cx := by linear_combination (-cx) * hu3
  have hD : (1 + cx * u2i) * (1 - cx * u1i) * (1 + cx * qi) * q = q + cx + cx ^ 2 := by
    linear_combination ((1 + cx * qi) * q) * e3 + q * e2 + (1 + cx) * e1
  have hN : ((1 + cx * u2i) - cx) * (1 - cx * u1i) * (1 + cx * qi) * q
      = q * (1 - cx + cx ^ 2) + cx := by
    linear_combination ((1 + cx * qi) * q) * e3 + ((1 - cx) * q) * e2 + e1
  rw [← hD, ← hN]
  linear_combination ((1 - cx * u1i) * (1 + cx * qi) * q) * e4

private lemma key {R : Type*} [CommRing R] (X Y c s q T t : R)
    (hY : Y * (1 + X) = X)
    (hT : T * (q + c * X + (c * X) ^ 2) = q * (1 - c * X + (c * X) ^ 2) + c * X)
    (hσ : t * (s + c * Y + (c * Y) ^ 2) = s * (1 - c * Y + (c * Y) ^ 2) + c * Y) :
    (t * (2 * T - 1) * (1 + X) ^ 2 - T + (c - 1) * X * (2 + X) * (2 * T - 1)) *
        ((s + c * Y + (c * Y) ^ 2) * (1 + X) ^ 2 * (q + c * X + (c * X) ^ 2)) =
      (c * X) ^ 4 * (s * (2 * q - 1) * (1 + X) ^ 2 - q + c * X * (2 + X) * (2 * q - 1)) := by
  have hD : (s + c * Y + (c * Y) ^ 2) * (1 + X) ^ 2 =
      s * (1 + X) ^ 2 + c * X * (1 + X) + (c * X) ^ 2 := by
    linear_combination (c * (1 + X) + c ^ 2 * (Y * (1 + X) + X)) * hY
  have hN : (s * (1 - c * Y + (c * Y) ^ 2) + c * Y) * (1 + X) ^ 2 =
      s * ((1 + X) ^ 2 - c * X * (1 + X) + (c * X) ^ 2) + c * X * (1 + X) := by
    linear_combination ((c - s * c) * (1 + X) + s * c ^ 2 * (Y * (1 + X) + X)) * hY
  have hσ' : t * (s * (1 + X) ^ 2 + c * X * (1 + X) + (c * X) ^ 2) =
      s * ((1 + X) ^ 2 - c * X * (1 + X) + (c * X) ^ 2) + c * X * (1 + X) := by
    linear_combination (1 + X) ^ 2 * hσ - t * hD + hN
  rw [hD]
  linear_combination
    ((2 * T * (q + c * X + (c * X) ^ 2) - (q + c * X + (c * X) ^ 2)) * (1 + X) ^ 2) * hσ' +
    (2 * (s * ((1 + X) ^ 2 - c * X * (1 + X) + (c * X) ^ 2) + c * X * (1 + X)) * (1 + X) ^ 2
      - (s * (1 + X) ^ 2 + c * X * (1 + X) + (c * X) ^ 2)
      + 2 * (c - 1) * X * (2 + X) * (s * (1 + X) ^ 2 + c * X * (1 + X) + (c * X) ^ 2)) * hT

/-! ### The truncations -/

private lemma cc_Qt (d k : ℕ) : constantCoeff (Qt d k) = 1 := by
  cases d with
  | zero => simp [Qt]
  | succ d => simp [Qt]

private lemma inv_cancel (f : S) (h : constantCoeff f = 1) : f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rw [h]; exact one_ne_zero)

private lemma isUnit_of_cc (f : S) (h : constantCoeff f = 1) : IsUnit f :=
  isUnit_iff_constantCoeff.mpr (by rw [h]; exact isUnit_one)

private lemma block' (cx q : S) (hcx : constantCoeff cx = 0) (hq : constantCoeff q = 1) :
    (1 - cx * (1 + cx * (1 - cx * (1 + cx * q⁻¹)⁻¹)⁻¹)⁻¹) * (q + cx + cx ^ 2) =
      q * (1 - cx + cx ^ 2) + cx := by
  have h1 : constantCoeff (1 + cx * q⁻¹) = 1 := by simp [hcx]
  have h2 : constantCoeff (1 - cx * (1 + cx * q⁻¹)⁻¹) = 1 := by simp [hcx]
  have h3 : constantCoeff (1 + cx * (1 - cx * (1 + cx * q⁻¹)⁻¹)⁻¹) = 1 := by simp [hcx]
  exact block cx q q⁻¹ (1 + cx * q⁻¹) (1 + cx * q⁻¹)⁻¹ (1 - cx * (1 + cx * q⁻¹)⁻¹)
    (1 - cx * (1 + cx * q⁻¹)⁻¹)⁻¹ (1 + cx * (1 - cx * (1 + cx * q⁻¹)⁻¹)⁻¹)
    (1 + cx * (1 - cx * (1 + cx * q⁻¹)⁻¹)⁻¹)⁻¹ _ (inv_cancel q hq) rfl (inv_cancel _ h1) rfl
    (inv_cancel _ h2) rfl (inv_cancel _ h3) rfl

private lemma Qt_succ (d k : ℕ) :
    Qt (d + 1) k * (Qt d (k + 1) + C ((k : ℚ) + 1) * X + (C ((k : ℚ) + 1) * X) ^ 2) =
      Qt d (k + 1) * (1 - C ((k : ℚ) + 1) * X + (C ((k : ℚ) + 1) * X) ^ 2)
        + C ((k : ℚ) + 1) * X := by
  have e : Qt (d + 1) k = 1 - C ((k : ℚ) + 1) * X *
        (1 + C ((k : ℚ) + 1) * X *
          (1 - C ((k : ℚ) + 1) * X *
            (1 + C ((k : ℚ) + 1) * X * (Qt d (k + 1))⁻¹)⁻¹)⁻¹)⁻¹ := by
    rw [Qt]
  rw [e]
  exact block' (C ((k : ℚ) + 1) * X) (Qt d (k + 1)) (by simp) (cc_Qt d (k + 1))

/-- The residual `R_k(q)`. -/
private noncomputable def Rk (κ : ℚ) (q : S) : S :=
  σ q * (2 * q - 1) * (1 + X) ^ 2 - q + C κ * X * (2 + X) * (2 * q - 1)

private lemma step (c : ℚ) (q T : S)
    (hT : T * (q + C c * X + (C c * X) ^ 2) = q * (1 - C c * X + (C c * X) ^ 2) + C c * X) :
    Rk (c - 1) T * (σ (q + C c * X + (C c * X) ^ 2) * (1 + X) ^ 2 *
        (q + C c * X + (C c * X) ^ 2)) = (C c * X) ^ 4 * Rk c q := by
  have hσ : σ T * (σ q + C c * Y + (C c * Y) ^ 2) =
      σ q * (1 - C c * Y + (C c * Y) ^ 2) + C c * Y := by
    have h := congrArg σ hT
    simpa only [map_add, map_mul, map_sub, map_pow, map_one, σ_X, σ_C] using h
  have hk := key (R := S) X Y (C c) (σ q) q T (σ T) Y_mul hT hσ
  have hc : (C (c - 1) : S) = C c - 1 := by rw [map_sub, map_one]
  have hD : σ (q + C c * X + (C c * X) ^ 2) = σ q + C c * Y + (C c * Y) ^ 2 := by
    simp only [map_add, map_mul, map_pow, σ_X, σ_C]
  rw [Rk, Rk, hc, hD]
  exact hk

private lemma dvd_Rk (d : ℕ) : ∀ k : ℕ, (X : S) ^ (d + 1) ∣ Rk (k : ℚ) (Qt d k) := by
  induction d with
  | zero =>
    intro k
    refine ⟨(2 + X) * (1 + C (k : ℚ)), ?_⟩
    simp only [Rk, Qt, map_one]
    ring
  | succ d ih =>
    intro k
    obtain ⟨w, hw⟩ := ih (k + 1)
    have hw' : Rk ((k : ℚ) + 1) (Qt d (k + 1)) = X ^ (d + 1) * w := by
      rw [← hw]; push_cast; rfl
    have hs := step ((k : ℚ) + 1) (Qt d (k + 1)) (Qt (d + 1) k) (Qt_succ d k)
    rw [add_sub_cancel_right, hw'] at hs
    have hD : IsUnit (Qt d (k + 1) + C ((k : ℚ) + 1) * X + (C ((k : ℚ) + 1) * X) ^ 2) :=
      isUnit_of_cc _ (by simp [cc_Qt])
    have hU := ((hD.map σ).mul ((isUnit_of_cc (1 + X) (by simp)).pow 2)).mul hD
    refine (hU.dvd_mul_right).mp ⟨C ((k : ℚ) + 1) ^ 4 * X ^ 3 * w, ?_⟩
    rw [hs]
    ring

/-- The functional equation of `-x/Q_N(0)`, modulo `x^(N+2)`. -/
private lemma functional (N : ℕ) :
    (X : S) ^ (N + 2) ∣ -X * (Qt N 0)⁻¹ + ι * σ (-X * (Qt N 0)⁻¹) + C 2 * X := by
  obtain ⟨w, hw⟩ := dvd_Rk N 0
  have h1 := inv_cancel (Qt N 0) (cc_Qt N 0)
  have h2 := congrArg σ h1
  rw [map_mul, map_one] at h2
  have hU : IsUnit (Qt N 0 * σ (Qt N 0) * (1 + X) ^ 2) :=
    ((isUnit_of_cc _ (cc_Qt N 0)).mul ((isUnit_of_cc _ (cc_Qt N 0)).map σ)).mul
      ((isUnit_of_cc (1 + X) (by simp)).pow 2)
  refine (hU.dvd_mul_right).mp ⟨w, ?_⟩
  have hw' : σ (Qt N 0) * (2 * Qt N 0 - 1) * (1 + X) ^ 2 - Qt N 0 = X ^ (N + 1) * w := by
    rw [← hw, Rk]; simp
  have h2c : (C (2 : ℚ) : S) = 2 := map_ofNat C 2
  rw [map_mul, map_neg, σ_X, h2c]
  have e : X ^ (N + 2) * w = X * (X ^ (N + 1) * w) := by ring
  rw [e, ← hw']
  linear_combination (-X * σ (Qt N 0) * (1 + X) ^ 2) * h1
    - (Qt N 0 * (Y * (1 + X) * (σ (Qt N 0) * σ (Qt N 0)⁻¹))) * ι_mul
    - (Qt N 0 * (σ (Qt N 0) * σ (Qt N 0)⁻¹)) * Y_mul
    - (Qt N 0 * X) * h2

/-! ### The Bernoulli side -/

/-- `2 (1 - 2^n) B_n` with `B_1 = 1/2`. -/
private def b (n : ℕ) : ℚ := 2 * (1 - 2 ^ n) * bernoulli' n

private lemma egf : (mk fun n => b n / (n.factorial : ℚ) : S) * (1 + rescale (-1 : ℚ) (exp ℚ))
    = -(2 * X) := by
  have h1 := bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have h2 := congrArg (rescale (2 : ℚ)) h1
  have he : rescale (2 : ℚ) (exp ℚ) = exp ℚ ^ 2 := by
    rw [exp_pow_eq_rescale_exp]; norm_num
  have h2c : (C (2 : ℚ) : S) = 2 := map_ofNat C 2
  rw [map_mul, map_mul, map_sub, map_one, rescale_X, he, h2c] at h2
  have h3 : exp ℚ * rescale (-1 : ℚ) (exp ℚ) = 1 := exp_mul_exp_neg_eq_one
  have hE : (mk fun n => b n / (n.factorial : ℚ) : S) =
      2 * bernoulli'PowerSeries ℚ - 2 * rescale (2 : ℚ) (bernoulli'PowerSeries ℚ) := by
    ext n
    rw [map_sub, ← h2c, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_mk, bernoulli'PowerSeries,
      coeff_mk, b]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hne : (exp ℚ ^ 2 - 1 : S) ≠ 0 := by
    intro h
    have := congrArg (coeff 1) h
    rw [← he, map_sub, coeff_rescale, coeff_exp] at this
    simp at this
  apply mul_right_cancel₀ hne
  rw [hE]
  linear_combination (2 * (exp ℚ + 1) * (1 + rescale (-1 : ℚ) (exp ℚ))) * h1
    - (2 * (1 + rescale (-1 : ℚ) (exp ℚ))) * h2
    + (2 * X * (exp ℚ + 1) - 4 * X * exp ℚ) * h3

private lemma b_rec (m : ℕ) :
    b m + ∑ i ∈ Finset.range (m + 1), b i * ((-1 : ℚ) ^ (m - i) * (m.choose i : ℚ)) =
      if m = 1 then -2 else 0 := by
  have h := congrArg (coeff m) egf
  have h2c : (C (2 : ℚ) : S) = 2 := map_ofNat C 2
  rw [mul_add, mul_one, map_add, coeff_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h2c, map_neg, coeff_C_mul, coeff_X] at h
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have h' := congrArg (fun z => (m.factorial : ℚ) * z) h
  simp only [mul_add, Finset.mul_sum] at h'
  have e1 : (m.factorial : ℚ) * (b m / (m.factorial : ℚ)) = b m := by field_simp
  have e2 : ∀ i ∈ Finset.range (m + 1),
      (m.factorial : ℚ) * (coeff i (mk fun n => b n / (n.factorial : ℚ) : S) *
        coeff (m - i) (rescale (-1 : ℚ) (exp ℚ))) =
      b i * ((-1 : ℚ) ^ (m - i) * (m.choose i : ℚ)) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
    have hi2 : ((m - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    rw [coeff_mk, coeff_rescale, coeff_exp, Nat.cast_choose ℚ hi']
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  rw [e1, Finset.sum_congr rfl e2] at h'
  rw [h']
  by_cases h1 : m = 1
  · subst h1; simp
  · simp [h1]

/-! ### Conclusion -/

private lemma coeff_eq (N : ℕ) : ∀ m : ℕ, m ≤ N + 1 → coeff m (-X * (Qt N 0)⁻¹) = b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have h := X_pow_dvd_iff.mp (functional N) m (by omega)
    have h2c : (C (2 : ℚ) : S) = 2 := map_ofNat C 2
    rw [map_add, map_add, coeff_ι_σ, coeff_C_mul, coeff_X, Finset.sum_range_succ] at h
    have hb := b_rec m
    rw [Finset.sum_range_succ] at hb
    have hs : ∑ i ∈ Finset.range m, coeff i (-X * (Qt N 0)⁻¹) *
          ((-1 : ℚ) ^ (m - i) * (m.choose i : ℚ)) =
        ∑ i ∈ Finset.range m, b i * ((-1 : ℚ) ^ (m - i) * (m.choose i : ℚ)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (by omega)]
    rw [hs] at h
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at h hb
    by_cases h1 : m = 1
    · rw [if_pos h1] at h hb; linarith
    · rw [if_neg h1] at h hb; linarith

private lemma a_eq (n : ℕ) : a n = ((b n : ℚ) : ℂ) := by
  cases n with
  | zero => simp [a, b]
  | succ k =>
    have hz : (1 : ℂ) - ((k + 1 : ℕ) : ℂ) = -(k : ℂ) := by push_cast; ring
    have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [a, if_neg (Nat.succ_ne_zero k), hz, riemannZeta_neg_nat_eq_bernoulli', b]
    push_cast
    field_simp
    ring

end OMA.A226158

theorem OMA.solution : type_of% @OMA.S_oeis_a226158.main := by
  intro n N hn
  rw [OMA.A226158.coeff_eq N n (by omega), OMA.A226158.a_eq]
