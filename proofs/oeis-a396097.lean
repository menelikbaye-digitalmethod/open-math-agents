import OMAStatements.S_oeis_a396097
import Mathlib

/-!
# Proof of OEIS A396097: Growth constant of the series matched to Catalan powers

Let `A(x) = ∑ a_n x^n` satisfy `a_0 = 1` and `∑_{k ≤ n} [x^k] A(x)^n = ∑_{k ≤ 2n} [x^k] C(x)^n`
where `C(x) = 1 + x C(x)^2` is the Catalan generating function, and assume
`a_n ~ c d^n / n^(3/2)` with `c > 0`.

## Proof outline
1. **Formal Lagrange inversion** (pure `PowerSeries ℚ`, zero complex analysis):
   For `U(t) = t A(U(t))` and `V(z) = z S(V(z))` (where `S^2 = C`),
   `[t^n] (t U'/(U(1-U))) = ∑_{k ≤ n} [x^k] A^n = ∑_{k ≤ 2n} [x^k] C^n = [z^{2n}] (z V'/(V(1-V)))`.
   Integrating the logarithmic derivative gives `U(t)/(1-U(t)) = -H_V(√t) H_V(-√t)`.
2. **Symmetric parametrization**: Writing `W = 1 - C(V)⁻¹` gives `V = W(1-W)` and
   `W^2 (1-W)^3 = z^2`. Setting `s = W(z) + W(-z)` and `p = W(z) W(-z)` eliminates `W` completely:
   `p(s) = (1-s)(3(1-s) - √((1-s)(9-5s)))/2`,
   `t(s) = s(1-s)^3(3-2s) + (1-s)^2(8-5s) p(s)`,
   `u(s) = p(s)(1-s+p(s)) / (2 p(s) - (1-s+s^2))`.
3. **Real-analytic identity**: On the open interval `I = {s ∈ (-0.2, 0.4) | |u(s)| < R}`,
   `t(s) f(u(s)) = u(s)` where `f(x) = ∑ a_n x^n`.
4. **Critical point determines `d`**: `u'(s) > 0` on `[-0.15, s*)` and `u'(s*) = 0` at the unique
   root `s* ∈ (0.3082, 0.3083)` of `P_7(s) = 20 s^7 - 146 s^6 + ... - 134`.
   - If `R > u(s*)` (including `d = 0`), differentiating `t(s) f(u(s)) = u(s)` at `s*` yields
     `t'(s*) f(u(s*)) = 0`, contradicting `t'(s*) < 0` and `f(u(s*)) > 0`.
   - If `d < 0`, `u` hits `-R` at `s_R ∈ (-0.15, 0)` with `u'(s_R) > 0, t(s_R) < 0`, making `f'(x)`
     bounded as `x → (-R)^+`, contradicting `a_n ~ c d^n / n^(3/2)`.
   - If `d > 1/u(s*)`, `u` hits `R` at `s_R ∈ (0, s*)` with `u'(s_R) > 0, t(s_R) > 0`, making `f'(x)`
     bounded as `x → R^-`, contradicting `a_n ~ c d^n / n^(3/2)`.
   Hence `d = 1 / u(s*)`.
5. **Algebraic elimination & maximality**: Eliminating `p(s*)` and `s*` via an explicit integer
   polynomial cofactor proves `poly d = 0`. Since `d ≥ 21.78` and `poly'(21.78 + y) > 0` for `y ≥ 0`,
   `d` is the greatest real root of `poly`.
-/

namespace OMA.A396097Proof

open OMA.S_oeis_a396097 PowerSeries Filter Topology BigOperators

/-! ## Section 1: Formal Power Series Helpers & Lagrange Inversion -/

/-- Convenience: `X * F` has constant coeff `0` and shifted coefficients. -/
lemma coeff_X_mul_eq {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (X * F) = if n = 0 then 0 else coeff (n - 1) F := by
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul]

lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (F : PowerSeries R) (k n : ℕ) :
    coeff n (X ^ k * F) = if k ≤ n then coeff (n - k) F else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, coeff_X_mul_eq]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih n]
      by_cases h : k ≤ n
      · rw [if_pos h, if_pos (by omega), Nat.succ_sub_succ_eq_sub]
      · rw [if_neg h, if_neg (by omega)]

lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : constantCoeff g = 0) :
    ∀ k n : ℕ, n < k → coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

lemma coeff_subst_eq_sum {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : constantCoeff g = 0) (f : PowerSeries R) (n : ℕ) :
    coeff n (PowerSeries.subst g f) =
      ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (g ^ d) := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have h := PowerSeries.coeff_subst hsub f (Finsupp.single () n)
  change coeff n (PowerSeries.subst g f) = ∑ᶠ d : ℕ, coeff d f * coeff n (g ^ d) at h
  rw [h]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  push Not at hlt
  apply hd
  rw [coeff_pow_eq_zero_of_constantCoeff_zero hg d n (by omega), mul_zero]

lemma coeff_subst_zero {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : constantCoeff g = 0) (f : PowerSeries R) :
    coeff 0 (PowerSeries.subst g f) = coeff 0 f := by
  rw [coeff_subst_eq_sum hg f 0]; simp

lemma constantCoeff_subst {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : constantCoeff g = 0) (f : PowerSeries R) :
    constantCoeff (PowerSeries.subst g f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff]
  exact coeff_subst_zero hg f

lemma subst_C_eq {R : Type*} [CommRing R] {g : PowerSeries R} (hg : constantCoeff g = 0) (c : R) :
    PowerSeries.subst g (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [coeff_subst_eq_sum hg]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_C]
    · intro d _ hd0; simp [PowerSeries.coeff_C, hd0]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim

lemma subst_one_eq {R : Type*} [CommRing R] {g : PowerSeries R} (hg : constantCoeff g = 0) :
    PowerSeries.subst g (1 : PowerSeries R) = 1 := by
  simpa using subst_C_eq hg (1 : R)

lemma subst_zero_eq {R : Type*} [CommRing R] {g : PowerSeries R} (hg : constantCoeff g = 0) :
    PowerSeries.subst g (0 : PowerSeries R) = 0 := by
  simpa using subst_C_eq hg (0 : R)

lemma subst_ofNat_eq {R : Type*} [CommRing R] {g : PowerSeries R} (hg : constantCoeff g = 0) (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.subst g (OfNat.ofNat n : PowerSeries R) = OfNat.ofNat n := by
  have h : (OfNat.ofNat n : PowerSeries R) = PowerSeries.C (OfNat.ofNat n : R) := by
    rw [map_ofNat]
  rw [h, subst_C_eq hg]

lemma subst_neg_eq {R : Type*} [CommRing R] {g : PowerSeries R} (hg : constantCoeff g = 0) (f : PowerSeries R) :
    PowerSeries.subst g (-f) = -PowerSeries.subst g f := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have h : PowerSeries.subst g (-f) + PowerSeries.subst g f = 0 := by
    rw [← PowerSeries.subst_add hs, neg_add_cancel, subst_zero_eq hg]
  exact eq_neg_of_add_eq_zero_left h

lemma subst_self_X {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.subst (X : PowerSeries R) f = f := by
  have h0 : constantCoeff (X : PowerSeries R) = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp
  ext n
  rw [coeff_subst_eq_sum h0]
  rw [Finset.sum_eq_single n]
  · simp [PowerSeries.coeff_X_pow]
  · intro d _ hd; simp [PowerSeries.coeff_X_pow, Ne.symm hd]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Inverse of a power series over a field with `coeff 0 ≠ 0`. -/
lemma isUnit_of_coeff_zero_ne_zero {K : Type*} [Field K] {f : PowerSeries K}
    (hf : coeff 0 f ≠ 0) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff]
  exact isUnit_iff_ne_zero.mpr hf

/-- Extract the unique formal series `Q` with `X * Q = F` when `coeff 0 F = 0`. -/
noncomputable def divX {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (n + 1) F

lemma X_mul_divX {R : Type*} [CommRing R] {F : PowerSeries R} (hF : coeff 0 F = 0) :
    X * divX F = F := by
  ext n
  rw [coeff_X_mul_eq]
  cases n with
  | zero => simp [hF]
  | succ n => simp [divX]

lemma coeff_divX {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (divX F) = coeff (n + 1) F := by simp [divX]

lemma X_mul_cancel {R : Type*} [CommRing R] {F G : PowerSeries R} (h : X * F = X * G) : F = G := by
  ext n
  have := congrArg (coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using this

/-- Derivative of `X` is `1`. -/
lemma derivative_X_eq {R : Type*} [CommRing R] : PowerSeries.derivative R (X : PowerSeries R) = 1 := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp

lemma derivative_one_eq {R : Type*} [CommRing R] : PowerSeries.derivative R (1 : PowerSeries R) = 0 := by
  ext n; simp

lemma derivative_pow_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.derivative R (f ^ n) = (n : R) • (f ^ (n - 1) * PowerSeries.derivative R f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, Derivation.leibniz, ih]
      simp only [Nat.add_sub_cancel, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hC : ∀ (c : R) (p : PowerSeries R), c • p = PowerSeries.C c * p := fun c p => by
        ext k; simp
      simp only [hC, map_add, map_one, pow_succ]
      ring

/-- Core identity of Lagrange inversion: if `B * A = X` with `coeff 0 A = 1`, then
    for all `m ≥ 1`, `coeff m (A ^ (m + 1) * derivative B) = 0`. -/
lemma coeff_pow_mul_derivative_eq_zero {K : Type*} [Field K] [CharZero K]
    {A B : PowerSeries K} (hBA : B * A = X) (hA0 : coeff 0 A = 1) (m : ℕ) (hm : 1 ≤ m) :
    coeff m (A ^ (m + 1) * PowerSeries.derivative K B) = 0 := by
  have hderiv : PowerSeries.derivative K B * A + B * PowerSeries.derivative K A = 1 := by
    have h := congrArg (PowerSeries.derivative K) hBA
    rw [Derivation.leibniz, derivative_X_eq] at h
    simpa [smul_eq_mul, mul_comm, add_comm] using h
  have hmul : A ^ (m + 1) * PowerSeries.derivative K B =
      A ^ m - X * (A ^ (m - 1) * PowerSeries.derivative K A) := by
    have h1 : A ^ m * (PowerSeries.derivative K B * A + B * PowerSeries.derivative K A) = A ^ m := by
      rw [hderiv, mul_one]
    have h2 : A ^ m * (B * PowerSeries.derivative K A) = X * (A ^ (m - 1) * PowerSeries.derivative K A) := by
      have hAm : A ^ m = A ^ (m - 1) * A := by rw [← pow_succ, show m - 1 + 1 = m by omega]
      calc A ^ m * (B * PowerSeries.derivative K A)
          = (B * A) * (A ^ (m - 1) * PowerSeries.derivative K A) := by rw [hAm]; ring
        _ = X * (A ^ (m - 1) * PowerSeries.derivative K A) := by rw [hBA]
    have h3 : A ^ m * (PowerSeries.derivative K B * A) = A ^ (m + 1) * PowerSeries.derivative K B := by
      rw [pow_succ]; ring
    rw [mul_add, h2, h3] at h1
    exact eq_sub_of_add_eq h1
  rw [hmul, map_sub]
  have hpow_d := derivative_pow_eq A m
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff_rhs : coeff m (X * (A ^ (m - 1) * PowerSeries.derivative K A)) = coeff m (A ^ m) := by
    have hsmul : (m : K) * coeff m (X * (A ^ (m - 1) * PowerSeries.derivative K A)) =
        (m : K) * coeff m (A ^ m) := by
      have h1 : coeff m (X * PowerSeries.derivative K (A ^ m)) = (m : K) * coeff m (A ^ m) := by
        rw [coeff_X_mul_eq, if_neg (by omega), PowerSeries.coeff_derivative,
            show m - 1 + 1 = m by omega]
        have hmcast : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
          exact_mod_cast (show m - 1 + 1 = m by omega)
        rw [hmcast]; ring
      rw [← h1, hpow_d]
      have h2 : X * ((m : K) • (A ^ (m - 1) * PowerSeries.derivative K A)) =
          (m : K) • (X * (A ^ (m - 1) * PowerSeries.derivative K A)) := by
        rw [mul_smul_comm]
      rw [h2, map_smul, smul_eq_mul]
    exact mul_left_cancel₀ hm0 hsmul
  rw [hcoeff_rhs, sub_self]

/-- Formal compositional inverse `G` of `F` with `coeff 0 F = 0, coeff 1 F = c ≠ 0`. -/
noncomputable def compInvCoeff {K : Type*} [Field K] (F : PowerSeries K) (c : K) : ℕ → K
  | 0 => 0
  | 1 => c⁻¹
  | n + 2 =>
    -- Want coeff (n + 2) (subst G F) = 0
    -- coeff (n + 2) (subst G F) = coeff 1 F * g_{n+2} + ∑_{d=2}^{n+2} coeff d F * coeff (n+2) (G_{≤n+1}^d)
    -(c⁻¹ * ∑ d ∈ Finset.Icc 2 (n + 2),
      coeff d F * coeff (n + 2) ((PowerSeries.mk fun k =>
        if hk : k < n + 2 then compInvCoeff F c k else 0) ^ d))
termination_by n => n

/-- Existence of formal compositional inverse for any `F` with `coeff 0 F = 0` and `coeff 1 F ≠ 0`. -/
lemma exists_comp_inv {K : Type*} [Field K] (F : PowerSeries K)
    (hF0 : coeff 0 F = 0) (hF1 : coeff 1 F ≠ 0) :
    ∃ G : PowerSeries K, coeff 0 G = 0 ∧ coeff 1 G = (coeff 1 F)⁻¹ ∧
      PowerSeries.subst G F = X := by
  let g := compInvCoeff F (coeff 1 F)
  let G := PowerSeries.mk g
  have hg0 : g 0 = 0 := by simp [g, compInvCoeff]
  have hg1 : g 1 = (coeff 1 F)⁻¹ := by simp [g, compInvCoeff]
  have hG0 : constantCoeff G = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp [G, hg0]
  refine ⟨G, by simpa [G] using hg0, by simpa [G] using hg1, ?_⟩
  ext n
  rw [coeff_subst_eq_sum hG0 F n, PowerSeries.coeff_X]
  cases n with
  | zero => simp [hF0]
  | succ n =>
    cases n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, PowerSeries.coeff_one, Nat.one_ne_zero, ↓reduceIte, mul_zero,
        pow_one, G, PowerSeries.coeff_mk, hg1, mul_inv_cancel₀ hF1]
    | succ n =>
      rw [if_neg (by omega)]
      have hsplit : Finset.range (n + 2 + 1) =
          insert 0 (insert 1 (Finset.Icc 2 (n + 2))) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_zero,
        zero_add, pow_one]
      have htrunc : ∀ d ∈ Finset.Icc 2 (n + 2),
          coeff (n + 2) (G ^ d) =
          coeff (n + 2) ((PowerSeries.mk fun k => if k < n + 2 then g k else 0) ^ d) := by
        intro d hd
        have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
        -- Since constantCoeff G = 0 and d ≥ 2, coeff (n+2) (G^d) only depends on coeffs < n+2!
        have hgen : ∀ (P Q : PowerSeries K), constantCoeff P = 0 → constantCoeff Q = 0 →
            (∀ k < n + 2, coeff k P = coeff k Q) →
            ∀ (e : ℕ) (m : ℕ), 2 ≤ e → m ≤ n + 2 → coeff m (P ^ e) = coeff m (Q ^ e) := by
          intro P Q hP0 hQ0 hPQ e
          induction e with
          | zero => intro m hm; omega
          | succ e ihe =>
            intro m he hm
            rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            apply Finset.sum_congr rfl
            intro p hp
            have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            by_cases hp1 : p.1 = 0
            · rw [hp1, coeff_pow_eq_zero_of_constantCoeff_zero hP0 e 0 (by omega),
                  coeff_pow_eq_zero_of_constantCoeff_zero hQ0 e 0 (by omega), zero_mul, zero_mul]
            · by_cases hp2 : p.2 = 0
              · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hP0, hQ0, mul_zero, mul_zero]
              · have hp1_lt : p.1 < n + 2 := by omega
                have hp2_lt : p.2 < n + 2 := by omega
                rw [hPQ p.2 hp2_lt]
                congr 1
                by_cases he1 : e = 1
                · subst he1; simp [hPQ p.1 hp1_lt]
                · exact ihe p.1 (by omega) (by omega)
        exact hgen G (PowerSeries.mk fun k => if k < n + 2 then g k else 0) hG0
          (by rw [← coeff_zero_eq_constantCoeff]; simp [hg0])
          (fun k hk => by simp [G, hk]) d (n + 2) hd2 le_rfl
      have hsum_eq : ∑ d ∈ Finset.Icc 2 (n + 2), coeff d F * coeff (n + 2) (G ^ d) =
          ∑ d ∈ Finset.Icc 2 (n + 2),
            coeff d F * coeff (n + 2) ((PowerSeries.mk fun k => if k < n + 2 then g k else 0) ^ d) :=
        Finset.sum_congr rfl fun d hd => by rw [htrunc d hd]
      rw [show n + 1 + 1 = n + 2 by omega, hsum_eq]
      have hgn2 : coeff (n + 2) G = -( (coeff 1 F)⁻¹ * ∑ d ∈ Finset.Icc 2 (n + 2),
          coeff d F * coeff (n + 2) ((PowerSeries.mk fun k => if k < n + 2 then g k else 0) ^ d)) := by
        simp [G, g, compInvCoeff]
      rw [hgn2]
      field_simp [hF1]
      ring

/-- Existence of the Lagrange fixed-point series `U = X * subst U F` when `coeff 0 F = 1`. -/
lemma exists_lagrange_series {K : Type*} [Field K] (F : PowerSeries K) (hF0 : coeff 0 F = 1) :
    ∃ U B : PowerSeries K,
      coeff 0 U = 0 ∧ coeff 1 U = 1 ∧
      coeff 0 B = 0 ∧ coeff 1 B = 1 ∧
      B * F = X ∧
      PowerSeries.subst B U = X ∧
      PowerSeries.subst U B = X ∧
      U = X * PowerSeries.subst U F := by
  have hFunit : IsUnit F := isUnit_of_coeff_zero_ne_zero (by rw [hF0]; exact one_ne_zero)
  obtain ⟨Finv, hFinv⟩ := hFunit.exists_left_inv
  let B : PowerSeries K := X * Finv
  have hBF : B * F = X := by rw [show B = X * Finv from rfl, mul_assoc, hFinv, mul_one]
  have hFinv0 : coeff 0 Finv = 1 := by
    have := congrArg (coeff 0) hFinv
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at this
    simp only [hF0, mul_one, PowerSeries.coeff_one, ↓reduceIte] at this
    exact this
  have hB0 : coeff 0 B = 0 := by simp [B]
  have hB1 : coeff 1 B = 1 := by simp [B, PowerSeries.coeff_succ_X_mul, hFinv0]
  obtain ⟨U, hU0, hU1, hBU⟩ := exists_comp_inv B hB0 (by rw [hB1]; exact one_ne_zero)
  rw [hB1, inv_one] at hU1
  have hU0' : constantCoeff U = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hB0' : constantCoeff B = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  -- Also prove subst B U = X by composing with left inverse of U!
  obtain ⟨B', hB'0, _, hUB'⟩ := exists_comp_inv U hU0 (by rw [hU1]; exact one_ne_zero)
  have hB'0' : constantCoeff B' = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hBeq : B' = B := by
    have h1 := congrArg (PowerSeries.subst B') hBU
    have hcomp := congrFun (PowerSeries.subst_comp_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero' hU0')
      (PowerSeries.HasSubst.of_constantCoeff_zero' hB'0')) B
    simp only [Function.comp_apply] at hcomp
    rw [hcomp, hUB', PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hB'0'),
        subst_self_X] at h1
    exact h1.symm
  rw [hBeq] at hUB'
  -- Deduce U = X * subst U F from subst U (B * F) = subst U X
  have hUeq : U = X * PowerSeries.subst U F := by
    have h1 := congrArg (PowerSeries.subst U) hBF
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hU0'),
        hBU, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hU0')] at h1
    exact h1.symm
  exact ⟨U, B, hU0, hU1, hB0, hB1, hBF, hUB', hBU, hUeq⟩

/-- **Lagrange Inversion Coefficient Theorem** for `1 / (1 - x)`:
    If `U = X * subst U F` (with `coeff 0 F = 1`), let `H_raw` satisfy
    `X * derivative U = H_raw * U * (1 - U)`. Then for every `n : ℕ`,
    `coeff n H_raw = ∑ k ∈ Finset.range (n + 1), coeff k (F ^ n)`. -/
lemma lagrange_log_deriv_coeff {K : Type*} [Field K] [CharZero K]
    {F U B H_raw : PowerSeries K}
    (hF0 : coeff 0 F = 1) (hU0 : coeff 0 U = 0) (hU1 : coeff 1 U = 1)
    (hB0 : coeff 0 B = 0) (hBF : B * F = X)
    (hUB : PowerSeries.subst B U = X)
    (hODE : X * PowerSeries.derivative K U = H_raw * U * (1 - U)) :
    ∀ n : ℕ, coeff n H_raw = ∑ k ∈ Finset.range (n + 1), coeff k (F ^ n) := by
  have hB0' : constantCoeff B = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hBsub : PowerSeries.HasSubst B := PowerSeries.HasSubst.of_constantCoeff_zero' hB0'
  -- Step 1: Differentiate subst B U = X to get subst B (derivative U) * derivative B = 1
  have hchain : PowerSeries.subst B (PowerSeries.derivative K U) * PowerSeries.derivative K B = 1 := by
    have h := congrArg (PowerSeries.derivative K) hUB
    rw [PowerSeries.derivative_subst hBsub, derivative_X_eq] at h
    exact h
  -- Step 2: Apply subst B to hODE and multiply by derivative B:
  --   B = subst B H_raw * X * (1 - X) * derivative B
  have hsubODE : B = PowerSeries.subst B H_raw * X * (1 - X) * PowerSeries.derivative K B := by
    have h1 := congrArg (PowerSeries.subst B) hODE
    rw [PowerSeries.subst_mul hBsub, PowerSeries.subst_mul hBsub, PowerSeries.subst_mul hBsub,
        PowerSeries.subst_X hBsub, hUB, PowerSeries.subst_sub hBsub, subst_one_eq hB0', hUB] at h1
    have h2 := congrArg (· * PowerSeries.derivative K B) h1
    calc B = B * (PowerSeries.subst B (PowerSeries.derivative K U) * PowerSeries.derivative K B) := by
            rw [hchain, mul_one]
      _ = B * PowerSeries.subst B (PowerSeries.derivative K U) * PowerSeries.derivative K B := by ring
      _ = PowerSeries.subst B H_raw * X * (1 - X) * PowerSeries.derivative K B := h2
  -- Multiply by F and cancel X: subst B H_raw * (1 - X) * F * derivative B = 1
  have hkey : PowerSeries.subst B H_raw * (F * PowerSeries.derivative K B) * (1 - X) = 1 := by
    apply X_mul_cancel
    calc X * (PowerSeries.subst B H_raw * (F * PowerSeries.derivative K B) * (1 - X))
        = (PowerSeries.subst B H_raw * X * (1 - X) * PowerSeries.derivative K B) * F := by ring
      _ = B * F := by rw [← hsubODE]
      _ = X := hBF
      _ = X * 1 := (mul_one X).symm
  -- Note (1 - X) * mk (fun _ => 1) = 1
  let geom : PowerSeries K := PowerSeries.mk fun _ => (1 : K)
  have hgeom : (1 - X) * geom = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_eq, PowerSeries.coeff_one]
    cases n with
    | zero => simp [geom]
    | succ n => simp [geom]
  have hkey2 : PowerSeries.subst B H_raw * (F * PowerSeries.derivative K B) = geom := by
    calc PowerSeries.subst B H_raw * (F * PowerSeries.derivative K B)
        = PowerSeries.subst B H_raw * (F * PowerSeries.derivative K B) * ((1 - X) * geom) := by
          rw [hgeom, mul_one]
      _ = (PowerSeries.subst B H_raw * (F * PowerSeries.derivative K B) * (1 - X)) * geom := by ring
      _ = 1 * geom := by rw [hkey]
      _ = geom := one_mul _
  -- Evaluate coeff n on both sides of F^n * hkey2
  intro n
  cases n with
  | zero =>
    -- From coeff 1 of hODE: 1 = coeff 0 H_raw * 1 * 1
    have h1 := congrArg (coeff 1) hODE
    rw [coeff_X_mul_eq, if_neg one_ne_zero, show 1 - 1 = 0 by rfl, PowerSeries.coeff_derivative] at h1
    simp only [zero_add, Nat.cast_zero, mul_one, hU1] at h1
    have hU1m : coeff 1 (U * (1 - U)) = 1 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hU0, hU1]
    have hU0m : coeff 0 (U * (1 - U)) = 0 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; simp [hU0]
    rw [mul_assoc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp [Finset.sum_range_succ, hU0m, hU1m] at h1
    simp [h1.symm]
  | succ n =>
    set N := n + 1
    have hmul_eq : F ^ N * geom = PowerSeries.subst B H_raw * (F ^ (N + 1) * PowerSeries.derivative K B) := by
      rw [← hkey2, pow_succ]; ring
    have hcoeff_eq := congrArg (coeff N) hmul_eq
    -- LHS = ∑ k ∈ range (N + 1), coeff k (F ^ N)
    have hLHS : coeff N (F ^ N * geom) = ∑ k ∈ Finset.range (N + 1), coeff k (F ^ N) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro k _; simp [geom]
    -- RHS = coeff N H_raw
    have hRHS : coeff N (PowerSeries.subst B H_raw * (F ^ (N + 1) * PowerSeries.derivative K B)) =
        coeff N H_raw := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      -- Expand coeff i (subst B H_raw) = ∑ d ∈ range (i + 1), coeff d H_raw * coeff i (B ^ d)
      have hre : ∑ i ∈ Finset.range (N + 1),
            coeff i (PowerSeries.subst B H_raw) *
              coeff (N - i) (F ^ (N + 1) * PowerSeries.derivative K B) =
          ∑ d ∈ Finset.range (N + 1),
            coeff d H_raw * coeff N (B ^ d * (F ^ (N + 1) * PowerSeries.derivative K B)) := by
        simp_rw [coeff_subst_eq_sum hB0' H_raw, Finset.sum_mul]
        -- Swap sums by extending inner sum to range (N + 1)
        have hext : ∀ i ∈ Finset.range (N + 1),
            ∑ d ∈ Finset.range (i + 1),
              coeff d H_raw * coeff i (B ^ d) *
                coeff (N - i) (F ^ (N + 1) * PowerSeries.derivative K B) =
            ∑ d ∈ Finset.range (N + 1),
              coeff d H_raw * (coeff i (B ^ d) *
                coeff (N - i) (F ^ (N + 1) * PowerSeries.derivative K B)) := by
          intro i hi
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hiN))]
          · exact Finset.sum_congr rfl fun d _ => by ring
          · intro d hd hnot
            simp only [Finset.mem_range, not_lt] at hd hnot
            rw [coeff_pow_eq_zero_of_constantCoeff_zero hB0' d i (by omega), zero_mul, mul_zero]
        rw [Finset.sum_congr rfl hext, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [← Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [hre, Finset.sum_eq_single N]
      · -- d = N: B^N * F^(N+1) * B' = X^N * (F * B') -> coeff N = coeff 0 (F * B') = 1
        have hBN : B ^ N * (F ^ (N + 1) * PowerSeries.derivative K B) =
            X ^ N * (F * PowerSeries.derivative K B) := by
          calc B ^ N * (F ^ (N + 1) * PowerSeries.derivative K B)
              = (B * F) ^ N * (F * PowerSeries.derivative K B) := by rw [mul_pow, pow_succ]; ring
            _ = X ^ N * (F * PowerSeries.derivative K B) := by rw [hBF]
        rw [hBN, coeff_X_pow_mul_eq, if_pos le_rfl, Nat.sub_self]
        have hB1 : coeff 0 (F * PowerSeries.derivative K B) = 1 := by
          have h1 := congrArg (PowerSeries.derivative K) hBF
          rw [Derivation.leibniz, derivative_X_eq] at h1
          have h0 := congrArg (coeff 0) h1
          simp only [map_add, smul_eq_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
            Finset.sum_singleton, hB0, zero_mul, add_zero, PowerSeries.coeff_one, ↓reduceIte] at h0
          rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          simpa [mul_comm] using h0
        rw [hB1, mul_one]
      · intro d hd hdN
        have hdlt : d < N := by have := Finset.mem_range.mp hd; omega
        have hBd : B ^ d * (F ^ (N + 1) * PowerSeries.derivative K B) =
            X ^ d * (F ^ ((N - d) + 1) * PowerSeries.derivative K B) := by
          have hexp : F ^ (N + 1) = F ^ d * F ^ ((N - d) + 1) := by
            rw [← pow_add, show d + ((N - d) + 1) = N + 1 by omega]
          calc B ^ d * (F ^ (N + 1) * PowerSeries.derivative K B)
              = B ^ d * (F ^ d * F ^ ((N - d) + 1) * PowerSeries.derivative K B) := by rw [hexp]
            _ = (B * F) ^ d * (F ^ ((N - d) + 1) * PowerSeries.derivative K B) := by rw [mul_pow]; ring
            _ = X ^ d * (F ^ ((N - d) + 1) * PowerSeries.derivative K B) := by rw [hBF]
        rw [hBd, coeff_X_pow_mul_eq, if_pos hdlt.le,
            coeff_pow_mul_derivative_eq_zero hBF hF0 (N - d) (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self N))).elim
    rw [hLHS, hRHS] at hcoeff_eq
    exact hcoeff_eq.symm

/-! ## Section 2: Catalan Series, Even-Part Matching, and Formal `(S_ser, P_ser)` Identity -/

/-- The Catalan generating function `C` satisfies `C = 1 + X * C ^ 2`. -/
lemma catalan_gf_eq' : OMA.S_oeis_a396097.C = 1 + X * OMA.S_oeis_a396097.C ^ 2 := by
  ext n
  cases n with
  | zero => simp [OMA.S_oeis_a396097.C]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
        PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [OMA.S_oeis_a396097.C, PowerSeries.coeff_mk]
    rw [catalan_succ, Nat.cast_sum,
        Fin.sum_univ_eq_sum_range (fun i => ((catalan i * catalan (n - i) : ℕ) : ℚ))]
    exact Finset.sum_congr rfl fun i _ => by push_cast; rfl

/-- Recursive square root of a power series over `ℚ` with `coeff 0 = 1`. -/
noncomputable def sqrtSeriesCoeff (F : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (coeff (n + 1) F - ∑ i ∈ (Finset.Icc 1 n).attach,
      sqrtSeriesCoeff F i.1 * sqrtSeriesCoeff F (n + 1 - i.1)) / 2
termination_by n => n
decreasing_by
  all_goals
    have hmem := Finset.mem_Icc.mp i.2
    omega

lemma exists_sqrt_series (F : PowerSeries ℚ) (hF0 : coeff 0 F = 1) :
    ∃ S : PowerSeries ℚ, coeff 0 S = 1 ∧ S ^ 2 = F := by
  let s := sqrtSeriesCoeff F
  have hs0 : s 0 = 1 := by simp [s, sqrtSeriesCoeff]
  refine ⟨PowerSeries.mk s, by simp [hs0], ?_⟩
  ext n
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases n with
  | zero => simp [hs0, hF0]
  | succ n =>
    have hsplit : Finset.range (n + 1 + 1) = insert 0 (insert (n + 1) (Finset.Icc 1 n)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [PowerSeries.coeff_mk, Nat.sub_zero, Nat.sub_self]
    have hsn : s (n + 1) = (coeff (n + 1) F - ∑ i ∈ Finset.Icc 1 n, s i * s (n + 1 - i)) / 2 := by
      dsimp [s]
      rw [sqrtSeriesCoeff]
      congr 2
      exact Finset.sum_attach (Finset.Icc 1 n) (fun i => sqrtSeriesCoeff F i * sqrtSeriesCoeff F (n + 1 - i))
    rw [hs0, hsn]
    ring

/-- Uniqueness of formal power series solving `X * Y' = G * Y` with `coeff 0 Y = 0, coeff 1 Y = 1`. -/
lemma eq_of_log_deriv_eq {K : Type*} [Field K] [CharZero K]
    {G Y₁ Y₂ : PowerSeries K} (hG0 : coeff 0 G = 1)
    (h10 : coeff 0 Y₁ = 0) (h11 : coeff 1 Y₁ = 1)
    (h20 : coeff 0 Y₂ = 0) (h21 : coeff 1 Y₂ = 1)
    (hODE1 : X * PowerSeries.derivative K Y₁ = G * Y₁)
    (hODE2 : X * PowerSeries.derivative K Y₂ = G * Y₂) :
    Y₁ = Y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h10, h20]
    | succ n =>
      cases n with
      | zero => rw [h11, h21]
      | succ n =>
        -- Compare coeff (n + 2) of both ODEs: (n + 2) * y_{n+2} = y_{n+2} + ∑_{k=1}^{n+1} g_{n+2-k} y_k
        have hstep : ∀ Y : PowerSeries K, coeff 0 Y = 0 → X * PowerSeries.derivative K Y = G * Y →
            ((n + 1 : ℕ) : K) * coeff (n + 2) Y =
              ∑ i ∈ Finset.Icc 1 (n + 1), coeff (n + 2 - i) G * coeff i Y := by
          intro Y hY0 hODE
          have hc := congrArg (coeff (n + 2)) hODE
          rw [coeff_X_mul_eq, if_neg (by omega), show n + 2 - 1 = n + 1 by rfl,
              PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
          have hsplit : Finset.range (n + 2 + 1) =
              insert 0 (insert (n + 2) (Finset.Icc 1 (n + 1))) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hc
          simp only [Nat.sub_zero, Nat.sub_self, hG0, hY0, one_mul, mul_zero, zero_add] at hc
          have hcomm : ∑ x ∈ Finset.Icc 1 (n + 1), coeff x G * coeff (n + 2 - x) Y =
              ∑ i ∈ Finset.Icc 1 (n + 1), coeff (n + 2 - i) G * coeff i Y := by
            refine Finset.sum_bij (fun x _ => n + 2 - x) ?_ ?_ ?_ ?_
            · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
            · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
            · intro i hi
              have hi' := Finset.mem_Icc.mp hi
              refine ⟨n + 2 - i, ?_, by omega⟩
              simp only [Finset.mem_Icc]; omega
            · intro x hx; have hx1 := (Finset.mem_Icc.mp hx).2; rw [show n + 2 - (n + 2 - x) = x by omega]
          rw [hcomm, show n + 1 + 1 = n + 2 by omega] at hc
          have hcast : ((n + 1 : ℕ) : K) + 1 = ((n + 1 : ℕ) : K) + 1 := rfl
          push_cast at hc ⊢
          linear_combination hc
        have e1 := hstep Y₁ h10 hODE1
        have e2 := hstep Y₂ h20 hODE2
        have hsum : ∑ i ∈ Finset.Icc 1 (n + 1), coeff (n + 2 - i) G * coeff i Y₁ =
            ∑ i ∈ Finset.Icc 1 (n + 1), coeff (n + 2 - i) G * coeff i Y₂ :=
          Finset.sum_congr rfl fun i hi => by
            rw [ih i (by have := (Finset.mem_Icc.mp hi).2; omega)]
        have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_left_cancel₀ hne (by rw [e1, e2, hsum])

/-- Extract the even-indexed coefficients as a power series in `t = z^2`. -/
noncomputable def evenPart {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (2 * n) F

/-- Substitute `X^2` into a power series. -/
noncomputable def substXSq {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.subst (X ^ 2 : PowerSeries R) F

lemma coeff_substXSq {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (substXSq F) = if n % 2 = 0 then coeff (n / 2) F else 0 := by
  have hX2 : constantCoeff (X ^ 2 : PowerSeries R) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; simp
  rw [substXSq, coeff_subst_eq_sum hX2 F n]
  have hpow : ∀ d : ℕ, coeff n (((X ^ 2 : PowerSeries R)) ^ d) = if n = 2 * d then 1 else 0 := by
    intro d
    rw [← pow_mul, PowerSeries.coeff_X_pow]
  simp_rw [hpow]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev, Finset.sum_eq_single (n / 2)]
    · rw [if_pos (by omega), mul_one]
    · intro d _ hd; rw [if_neg (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hev]
    apply Finset.sum_eq_zero
    intro d _; rw [if_neg (by omega), mul_zero]

lemma substXSq_evenPart_of_even {R : Type*} [CommRing R] {F : PowerSeries R}
    (heven : ∀ n, n % 2 = 1 → coeff n F = 0) :
    substXSq (evenPart F) = F := by
  ext n
  rw [coeff_substXSq]
  by_cases h : n % 2 = 0
  · rw [if_pos h, evenPart, PowerSeries.coeff_mk, show 2 * (n / 2) = n by omega]
  · rw [if_neg h, heven n (by omega)]

lemma even_of_subst_neg_X {K : Type*} [Field K] [CharZero K] {F : PowerSeries K}
    (h : PowerSeries.subst (-X : PowerSeries K) F = F) :
    ∀ n, n % 2 = 1 → coeff n F = 0 := by
  have hneg : constantCoeff (-X : PowerSeries K) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; simp
  intro n hn
  have hc := congrArg (coeff n) h
  rw [coeff_subst_eq_sum hneg F n] at hc
  have hpow : ∀ d : ℕ, coeff n ((-X : PowerSeries K) ^ d) = if n = d then (-1 : K) ^ d else 0 := by
    intro d
    rw [neg_eq_neg_one_mul, mul_pow, show ((-1 : PowerSeries K) ^ d) = PowerSeries.C ((-1 : K) ^ d) by
      simp [map_pow], PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hpow] at hc
  rw [Finset.sum_eq_single n] at hc
  · rw [if_pos rfl] at hc
    have hodd : (-1 : K) ^ n = -1 := by
      have : Odd n := Nat.odd_iff.mpr hn
      exact this.neg_one_pow
    rw [hodd] at hc
    have h2 : (2 : K) * coeff n F = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro d _ hd; rw [if_neg (Ne.symm hd), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

lemma subst_neg_X_invol {R : Type*} [CommRing R] (F : PowerSeries R) :
    PowerSeries.subst (-X : PowerSeries R) (PowerSeries.subst (-X : PowerSeries R) F) = F := by
  have h0 : constantCoeff (-X : PowerSeries R) = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hcomp := congrFun (PowerSeries.subst_comp_subst hs hs) F
  simp only [Function.comp_apply] at hcomp
  rw [hcomp, subst_neg_eq h0, PowerSeries.subst_X hs, neg_neg, subst_self_X]

lemma coeff_subst_neg_X {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (PowerSeries.subst (-X : PowerSeries R) F) = (-1 : R) ^ n * coeff n F := by
  have h0 : constantCoeff (-X : PowerSeries R) = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp
  rw [coeff_subst_eq_sum h0 F n]
  have hpow : ∀ d : ℕ, coeff n ((-X : PowerSeries R) ^ d) = if n = d then (-1 : R) ^ d else 0 := by
    intro d
    rw [neg_eq_neg_one_mul, mul_pow, show ((-1 : PowerSeries R) ^ d) = PowerSeries.C ((-1 : R) ^ d) by
      simp [map_pow], PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hpow]
  rw [Finset.sum_eq_single n]
  · rw [if_pos rfl, mul_comm]
  · intro d _ hd; rw [if_neg (Ne.symm hd), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Main formal power series theorem: from `IsA A`, construct `P_s, T_s, U_s : PowerSeries ℝ`
    giving the formal parametrization `U_s = T_s * subst U_s A_ℝ`. -/
theorem formal_parametrization {A : PowerSeries ℚ} (hA : IsA A) :
    ∃ (P_s T_s U_s : PowerSeries ℝ),
      coeff 0 P_s = 0 ∧
      -P_s ^ 2 + 3 * (1 - X) ^ 2 * P_s + X * (1 - X) ^ 3 = 0 ∧
      T_s = X * (1 - X) ^ 3 * (3 - 2 * X) + (1 - X) ^ 2 * (8 - 5 * X) * P_s ∧
      U_s * (2 * P_s - (1 - X + X ^ 2)) = P_s * (1 - X + P_s) ∧
      coeff 0 U_s = 0 ∧
      U_s = T_s * PowerSeries.subst U_s (A.map (algebraMap ℚ ℝ)) := by
  -- 1. Build U (from A) and V (from S where S^2 = C)
  obtain ⟨U, B_A, hU0, hU1, hBA0, _, hBFA, hUBA, _, hU_eq⟩ := exists_lagrange_series A hA.1
  have hC0 : coeff 0 OMA.S_oeis_a396097.C = 1 := by simp [OMA.S_oeis_a396097.C]
  obtain ⟨S, hS0, hS2⟩ := exists_sqrt_series OMA.S_oeis_a396097.C hC0
  obtain ⟨V, B_S, hV0, hV1, hBS0, _, hBFS, hVBS, _, hV_eq⟩ := exists_lagrange_series S hS0
  -- 2. Construct H_U = U * (1 - U)⁻¹ and H_V = V * (1 - V)⁻¹ and their log-derivatives
  have h1U_unit : IsUnit (1 - U) := isUnit_of_coeff_zero_ne_zero (by rw [map_sub, PowerSeries.coeff_one, if_pos rfl, hU0]; norm_num)
  obtain ⟨inv1U, hinv1U⟩ := h1U_unit.exists_right_inv
  have h1V_unit : IsUnit (1 - V) := isUnit_of_coeff_zero_ne_zero (by rw [map_sub, PowerSeries.coeff_one, if_pos rfl, hV0]; norm_num)
  obtain ⟨inv1V, hinv1V⟩ := h1V_unit.exists_right_inv
  let H_U : PowerSeries ℚ := U * inv1U
  let H_V : PowerSeries ℚ := V * inv1V
  have hU1_unit : IsUnit (divX U) := isUnit_of_coeff_zero_ne_zero (by rw [coeff_divX, hU1]; exact one_ne_zero)
  obtain ⟨invU1, hinvU1⟩ := hU1_unit.exists_right_inv
  have hV1_unit : IsUnit (divX V) := isUnit_of_coeff_zero_ne_zero (by rw [coeff_divX, hV1]; exact one_ne_zero)
  obtain ⟨invV1, hinvV1⟩ := hV1_unit.exists_right_inv
  let G_U : PowerSeries ℚ := PowerSeries.derivative ℚ U * invU1 * inv1U
  let G_V : PowerSeries ℚ := PowerSeries.derivative ℚ V * invV1 * inv1V
  have hODE_U : X * PowerSeries.derivative ℚ U = G_U * U * (1 - U) := by
    have hXU : X * divX U = U := X_mul_divX hU0
    calc X * PowerSeries.derivative ℚ U
        = PowerSeries.derivative ℚ U * (X * (divX U * invU1)) * ((1 - U) * inv1U) := by
          rw [hinvU1, hinv1U]; ring
      _ = (PowerSeries.derivative ℚ U * invU1 * inv1U) * (X * divX U) * (1 - U) := by ring
      _ = G_U * U * (1 - U) := by rw [hXU]
  have hODE_V : X * PowerSeries.derivative ℚ V = G_V * V * (1 - V) := by
    have hXV : X * divX V = V := X_mul_divX hV0
    calc X * PowerSeries.derivative ℚ V
        = PowerSeries.derivative ℚ V * (X * (divX V * invV1)) * ((1 - V) * inv1V) := by
          rw [hinvV1, hinv1V]; ring
      _ = (PowerSeries.derivative ℚ V * invV1 * inv1V) * (X * divX V) * (1 - V) := by ring
      _ = G_V * V * (1 - V) := by rw [hXV]
  -- 3. Apply Lagrange Inversion to both A and S: coeff n G_U = coeff (2*n) G_V!
  have hGU_coeff := lagrange_log_deriv_coeff hA.1 hU0 hU1 hBA0 hBFA hUBA hODE_U
  have hGV_coeff := lagrange_log_deriv_coeff hS0 hV0 hV1 hBS0 hBFS hVBS hODE_V
  have hGU_eq_even_GV : G_U = evenPart G_V := by
    ext n
    rw [evenPart, PowerSeries.coeff_mk, hGU_coeff n, hGV_coeff (2 * n), hA.2 n]
    rw [pow_mul, hS2]
  -- 4. Verify X * derivative H_U = G_U * H_U and X * derivative H_V = G_V * H_V
  have hHU_ode : X * PowerSeries.derivative ℚ H_U = G_U * H_U := by
    have h1 : H_U * (1 - U) = U := by rw [show H_U = U * inv1U from rfl, mul_assoc, mul_comm inv1U, hinv1U, mul_one]
    have hd := congrArg (PowerSeries.derivative ℚ) h1
    rw [Derivation.leibniz, map_sub, derivative_one_eq, zero_sub] at hd
    simp only [smul_eq_mul] at hd
    -- H_U' * (1 - U) - H_U * U' = U' => H_U' * (1 - U) = (1 + H_U) * U' = inv1U * U'
    have h1pHU : 1 + H_U = inv1U := by
      calc 1 + H_U = (1 - U) * inv1U + U * inv1U := by rw [hinv1U]
        _ = inv1U := by ring
    have h2 : X * PowerSeries.derivative ℚ H_U * (1 - U) = (G_U * H_U) * (1 - U) := by
      calc X * PowerSeries.derivative ℚ H_U * (1 - U)
          = X * (PowerSeries.derivative ℚ H_U * (1 - U)) := by ring
        _ = X * (PowerSeries.derivative ℚ U + H_U * PowerSeries.derivative ℚ U) := by
            congr 1; linear_combination hd
        _ = (1 + H_U) * (X * PowerSeries.derivative ℚ U) := by ring
        _ = inv1U * (G_U * U * (1 - U)) := by rw [h1pHU, hODE_U]
        _ = (G_U * (U * inv1U)) * (1 - U) := by ring
    calc X * PowerSeries.derivative ℚ H_U
        = X * PowerSeries.derivative ℚ H_U * ((1 - U) * inv1U) := by rw [hinv1U, mul_one]
      _ = (X * PowerSeries.derivative ℚ H_U * (1 - U)) * inv1U := by ring
      _ = (G_U * H_U) * ((1 - U) * inv1U) := by rw [h2]; ring
      _ = G_U * H_U := by rw [hinv1U, mul_one]
  have hHV_ode : X * PowerSeries.derivative ℚ H_V = G_V * H_V := by
    have h1 : H_V * (1 - V) = V := by rw [show H_V = V * inv1V from rfl, mul_assoc, mul_comm inv1V, hinv1V, mul_one]
    have hd := congrArg (PowerSeries.derivative ℚ) h1
    rw [Derivation.leibniz, map_sub, derivative_one_eq, zero_sub] at hd
    simp only [smul_eq_mul] at hd
    have h1pHV : 1 + H_V = inv1V := by
      calc 1 + H_V = (1 - V) * inv1V + V * inv1V := by rw [hinv1V]
        _ = inv1V := by ring
    have h2 : X * PowerSeries.derivative ℚ H_V * (1 - V) = (G_V * H_V) * (1 - V) := by
      calc X * PowerSeries.derivative ℚ H_V * (1 - V)
          = X * (PowerSeries.derivative ℚ H_V * (1 - V)) := by ring
        _ = X * (PowerSeries.derivative ℚ V + H_V * PowerSeries.derivative ℚ V) := by
            congr 1; linear_combination hd
        _ = (1 + H_V) * (X * PowerSeries.derivative ℚ V) := by ring
        _ = inv1V * (G_V * V * (1 - V)) := by rw [h1pHV, hODE_V]
        _ = (G_V * (V * inv1V)) * (1 - V) := by ring
    calc X * PowerSeries.derivative ℚ H_V
        = X * PowerSeries.derivative ℚ H_V * ((1 - V) * inv1V) := by rw [hinv1V, mul_one]
      _ = (X * PowerSeries.derivative ℚ H_V * (1 - V)) * inv1V := by ring
      _ = (G_V * H_V) * ((1 - V) * inv1V) := by rw [h2]; ring
      _ = G_V * H_V := by rw [hinv1V, mul_one]
  -- 5. Form K = evenPart (-(H_V * subst (-X) H_V)) and prove H_U = K!
  have hneg0 : constantCoeff (-X : PowerSeries ℚ) = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp
  have hnegs : PowerSeries.HasSubst (-X : PowerSeries ℚ) := PowerSeries.HasSubst.of_constantCoeff_zero' hneg0
  let HV_neg : PowerSeries ℚ := PowerSeries.subst (-X) H_V
  let K2 : PowerSeries ℚ := -(H_V * HV_neg)
  have hK2_even : PowerSeries.subst (-X) K2 = K2 := by
    simp only [K2, HV_neg, subst_neg_eq hneg0, PowerSeries.subst_mul hnegs,
      subst_neg_X_invol, mul_comm]
  let K : PowerSeries ℚ := evenPart K2
  have hK_sq : substXSq K = K2 := substXSq_evenPart_of_even (even_of_subst_neg_X hK2_even)
  -- Check ODE for K2: X * derivative K2 = (G_V + subst (-X) G_V) * K2 = 2 * substXSq G_U * K2
  have hHV_neg_ode : X * PowerSeries.derivative ℚ HV_neg = PowerSeries.subst (-X) G_V * HV_neg := by
    have h1 := congrArg (PowerSeries.subst (-X : PowerSeries ℚ)) hHV_ode
    rw [PowerSeries.subst_mul hnegs, PowerSeries.subst_mul hnegs, PowerSeries.subst_X hnegs] at h1
    have h2 : PowerSeries.derivative ℚ HV_neg = -PowerSeries.subst (-X) (PowerSeries.derivative ℚ H_V) := by
      rw [show HV_neg = PowerSeries.subst (-X) H_V from rfl, PowerSeries.derivative_subst hnegs,
          map_neg, derivative_X_eq, mul_neg_one]
    rw [h2]; linear_combination h1
  have hK2_ode : X * PowerSeries.derivative ℚ K2 = (2 * substXSq G_U) * K2 := by
    have hGV_sum : G_V + PowerSeries.subst (-X) G_V = 2 * substXSq G_U := by
      ext n
      have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm
      rw [map_add, coeff_subst_neg_X, h2C,
          PowerSeries.coeff_C_mul, coeff_substXSq, hGU_eq_even_GV]
      by_cases h : n % 2 = 0
      · rw [if_pos h, evenPart, PowerSeries.coeff_mk, show 2 * (n / 2) = n by omega]
        have hev : Even n := Nat.even_iff.mpr h
        rw [hev.neg_one_pow, one_mul]; ring
      · rw [if_neg h, mul_zero]
        have hodd : Odd n := Nat.odd_iff.mpr (by omega)
        rw [hodd.neg_one_pow]; ring
    rw [← hGV_sum]
    calc X * PowerSeries.derivative ℚ K2
        = -(X * PowerSeries.derivative ℚ H_V * HV_neg + H_V * (X * PowerSeries.derivative ℚ HV_neg)) := by
          simp only [K2, map_neg, Derivation.leibniz, smul_eq_mul]; ring
      _ = -(G_V * H_V * HV_neg + H_V * (PowerSeries.subst (-X) G_V * HV_neg)) := by
          rw [hHV_ode, hHV_neg_ode]
      _ = (G_V + PowerSeries.subst (-X) G_V) * K2 := by simp only [K2]; ring
  have hK_ode : X * PowerSeries.derivative ℚ K = G_U * K := by
    ext n
    have h2n := congrArg (coeff (2 * n)) hK2_ode
    rw [← hK_sq] at h2n
    -- LHS: coeff (2*n) (X * derivative (substXSq K)) = 2 * n * coeff n K = 2 * coeff n (X * derivative K)
    have hLHS : coeff (2 * n) (X * PowerSeries.derivative ℚ (substXSq K)) =
        2 * coeff n (X * PowerSeries.derivative ℚ K) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_X_mul_eq, if_neg (by omega), PowerSeries.coeff_derivative,
            show 2 * (n + 1) - 1 + 1 = 2 * (n + 1) by omega, coeff_substXSq, if_pos (by omega),
            show 2 * (n + 1) / 2 = n + 1 by omega]
        rw [coeff_X_mul_eq, if_neg (by omega), PowerSeries.coeff_derivative,
            show n + 1 - 1 + 1 = n + 1 by omega]
        have h1 : ((2 * (n + 1) - 1 : ℕ) : ℚ) + 1 = 2 * ((n + 1 : ℕ) : ℚ) := by
          exact_mod_cast (show 2 * (n + 1) - 1 + 1 = 2 * (n + 1) by omega)
        have h2 : ((n + 1 - 1 : ℕ) : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) := by
          exact_mod_cast (show n + 1 - 1 + 1 = n + 1 by omega)
        rw [h1, h2]; ring
    have hRHS : coeff (2 * n) (2 * substXSq G_U * substXSq K) = 2 * coeff n (G_U * K) := by
      have hX2s' : PowerSeries.HasSubst (X ^ 2 : PowerSeries ℚ) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff]; simp)
      have hmul2 : substXSq G_U * substXSq K = substXSq (G_U * K) :=
        (PowerSeries.subst_mul hX2s' G_U K).symm
      have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm
      rw [mul_assoc, hmul2, h2C, PowerSeries.coeff_C_mul, coeff_substXSq, if_pos (by omega),
          show 2 * n / 2 = n by omega]
    rw [hLHS, hRHS] at h2n
    exact mul_left_cancel₀ two_ne_zero h2n
  have hinv1U0 : coeff 0 inv1U = 1 := by
    have := congrArg (coeff 0) hinv1U
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        map_sub, PowerSeries.coeff_one, if_pos rfl, hU0, sub_zero, one_mul] at this
    exact this
  have hinv1V0 : coeff 0 inv1V = 1 := by
    have := congrArg (coeff 0) hinv1V
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        map_sub, PowerSeries.coeff_one, if_pos rfl, hV0, sub_zero, one_mul] at this
    exact this
  have hHU0 : coeff 0 H_U = 0 := by
    rw [show H_U = U * inv1U from rfl, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hU0, zero_mul]
  have hHU1 : coeff 1 H_U = 1 := by
    rw [show H_U = U * inv1U from rfl, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.sub_self, hU0, hU1, hinv1U0, zero_mul, one_mul]
  have hHV0 : coeff 0 H_V = 0 := by
    rw [show H_V = V * inv1V from rfl, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hV0, zero_mul]
  have hHV1 : coeff 1 H_V = 1 := by
    rw [show H_V = V * inv1V from rfl, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.sub_self, hV0, hV1, hinv1V0, zero_mul, one_mul]
  have hK0 : coeff 0 K = 0 := by
    change coeff 0 (evenPart K2) = 0
    rw [evenPart, PowerSeries.coeff_mk, mul_zero]
    simp only [K2, map_neg, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hHV0, zero_mul, neg_zero]
  have hK1 : coeff 1 K = 1 := by
    change coeff 1 (evenPart K2) = 1
    rw [evenPart, PowerSeries.coeff_mk, mul_one]
    simp only [K2, map_neg, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      HV_neg, coeff_subst_neg_X, hHV0, hHV1]
    norm_num
  have hGU0 : coeff 0 G_U = 1 := by rw [hGU_coeff 0]; simp
  have hHU_eq_K : H_U = K := eq_of_log_deriv_eq hGU0 hHU0 hHU1 hK0 hK1 hHU_ode hK_ode
  -- 6. Connect V to W := 1 - (subst V C)⁻¹: V = W * (1 - W) and W^2 * (1 - W)^3 = X^2!
  have hV0' : constantCoeff V = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hVs : PowerSeries.HasSubst V := PowerSeries.HasSubst.of_constantCoeff_zero' hV0'
  let CV : PowerSeries ℚ := PowerSeries.subst V OMA.S_oeis_a396097.C
  have hCV0 : coeff 0 CV = 1 := by rw [coeff_subst_zero hV0', hC0]
  obtain ⟨invCV, hinvCV⟩ := (isUnit_of_coeff_zero_ne_zero (by rw [hCV0]; exact one_ne_zero)).exists_right_inv
  let W : PowerSeries ℚ := 1 - invCV
  have h1mW : 1 - W = invCV := by simp [W]
  have hCV_eq : CV = 1 + V * CV ^ 2 := by
    have h := congrArg (PowerSeries.subst V) catalan_gf_eq'
    rw [PowerSeries.subst_add hVs, subst_one_eq hV0', PowerSeries.subst_mul hVs,
        PowerSeries.subst_X hVs, PowerSeries.subst_pow hVs] at h
    exact h
  have hV_eq_W : V = W * (1 - W) := by
    calc V = V * (CV * invCV) ^ 2 := by rw [hinvCV, one_pow, mul_one]
      _ = (V * CV ^ 2) * invCV ^ 2 := by ring
      _ = (CV - 1) * invCV ^ 2 := by rw [show V * CV ^ 2 = CV - 1 by linear_combination -hCV_eq]
      _ = (CV * invCV - invCV) * invCV := by ring
      _ = (1 - invCV) * invCV := by rw [hinvCV]
      _ = W * (1 - W) := by rw [h1mW]
  have hV2_eq : V ^ 2 = X ^ 2 * CV := by
    have h1 : PowerSeries.subst V S ^ 2 = CV := by
      rw [← PowerSeries.subst_pow hVs, hS2]
    calc V ^ 2 = (X * PowerSeries.subst V S) ^ 2 := by rw [← hV_eq]
      _ = X ^ 2 * PowerSeries.subst V S ^ 2 := mul_pow _ _ _
      _ = X ^ 2 * CV := by rw [h1]
  have hW_poly : W ^ 2 * (1 - W) ^ 3 = X ^ 2 := by
    calc W ^ 2 * (1 - W) ^ 3
        = (W * (1 - W)) ^ 2 * invCV := by rw [h1mW]; ring
      _ = V ^ 2 * invCV := by rw [← hV_eq_W]
      _ = X ^ 2 * (CV * invCV) := by rw [hV2_eq]; ring
      _ = X ^ 2 := by rw [hinvCV, mul_one]
  -- Compute coeff 0 W = 0, coeff 1 W = 1, coeff 2 W = 3 / 2
  have hW0 : coeff 0 W = 0 := by
    have hinv0 : coeff 0 invCV = 1 := by
      have := congrArg (coeff 0) hinvCV
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          hCV0, one_mul, PowerSeries.coeff_one, if_pos rfl] at this
      exact this
    rw [show W = 1 - invCV from rfl, map_sub, PowerSeries.coeff_one, if_pos rfl, hinv0, sub_self]
  have hW1 : coeff 1 W = 1 := by
    have := congrArg (coeff 1) hV_eq_W
    rw [hV1, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.sub_self, hW0, zero_mul, mul_zero, sub_zero] at this
    exact this.symm
  have hW2 : coeff 2 W = 3 / 2 := by
    have h3 := congrArg (coeff 3) hW_poly
    have h1mW0 : coeff 0 (1 - W) = 1 := by rw [map_sub, PowerSeries.coeff_one, if_pos rfl, hW0, sub_zero]
    have h1mW1 : coeff 1 (1 - W) = -1 := by rw [map_sub, PowerSeries.coeff_one, if_neg one_ne_zero, hW1]; norm_num
    have hW2_2 : coeff 2 (W ^ 2) = 1 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
        Nat.sub_self, hW0, hW1]; norm_num
    have hW2_3 : coeff 3 (W ^ 2) = 2 * coeff 2 W := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
        Nat.sub_self, hW0, hW1]; ring
    have hW2_0 : coeff 0 (W ^ 2) = 0 := coeff_pow_eq_zero_of_constantCoeff_zero
      (by rwa [← coeff_zero_eq_constantCoeff]) 2 0 (by omega)
    have hW2_1 : coeff 1 (W ^ 2) = 0 := coeff_pow_eq_zero_of_constantCoeff_zero
      (by rwa [← coeff_zero_eq_constantCoeff]) 2 1 (by omega)
    have h1mW3_0 : coeff 0 ((1 - W) ^ 3) = 1 := by
      rw [pow_succ, pow_succ, pow_one, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          h1mW0]; norm_num
    have h1mW3_1 : coeff 1 ((1 - W) ^ 3) = -3 := by
      have hsq0 : coeff 0 ((1 - W) ^ 2) = 1 := by
        rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1mW0]; norm_num
      have hsq1 : coeff 1 ((1 - W) ^ 2) = -2 := by
        rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
          Nat.sub_self, h1mW0, h1mW1]; norm_num
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
        Nat.sub_self, hsq0, hsq1, h1mW0, h1mW1]; norm_num
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hW2_0, hW2_1, hW2_2, hW2_3, h1mW3_0, h1mW3_1, PowerSeries.coeff_X_pow] at h3
    norm_num at h3
    linarith
  -- 7. Symmetric series S_ser = evenPart (W + W_neg), P_ser = evenPart (W * W_neg)
  let W_neg : PowerSeries ℚ := PowerSeries.subst (-X) W
  have hWneg_poly : W_neg ^ 2 * (1 - W_neg) ^ 3 = X ^ 2 := by
    have h := congrArg (PowerSeries.subst (-X : PowerSeries ℚ)) hW_poly
    rw [PowerSeries.subst_mul hnegs, PowerSeries.subst_pow hnegs, PowerSeries.subst_pow hnegs,
        PowerSeries.subst_sub hnegs 1 W, subst_one_eq hneg0, PowerSeries.subst_pow hnegs,
        PowerSeries.subst_X hnegs, neg_sq] at h
    exact h
  let S2 : PowerSeries ℚ := W + W_neg
  let P2 : PowerSeries ℚ := W * W_neg
  have hS2_even : PowerSeries.subst (-X) S2 = S2 := by
    simp only [S2, W_neg, PowerSeries.subst_add hnegs, subst_neg_X_invol, add_comm]
  have hP2_even : PowerSeries.subst (-X) P2 = P2 := by
    simp only [P2, W_neg, PowerSeries.subst_mul hnegs, subst_neg_X_invol, mul_comm]
  let S_ser : PowerSeries ℚ := evenPart S2
  let P_ser : PowerSeries ℚ := evenPart P2
  have hS_sq : substXSq S_ser = S2 := substXSq_evenPart_of_even (even_of_subst_neg_X hS2_even)
  have hP_sq : substXSq P_ser = P2 := substXSq_evenPart_of_even (even_of_subst_neg_X hP2_even)
  -- E1 for (S2, P2): (W - W_neg) * (-P2^2 + 3(1-S2)^2 P2 + S2(1-S2)^3) = 0
  have hE1_2 : -P2 ^ 2 + 3 * (1 - S2) ^ 2 * P2 + S2 * (1 - S2) ^ 3 = 0 := by
    have hdiff : W ^ 2 * (1 - W) ^ 3 - W_neg ^ 2 * (1 - W_neg) ^ 3 = 0 := by
      rw [hW_poly, hWneg_poly, sub_self]
    have hfac : (W - W_neg) * (-P2 ^ 2 + 3 * (1 - S2) ^ 2 * P2 + S2 * (1 - S2) ^ 3) =
        W ^ 2 * (1 - W) ^ 3 - W_neg ^ 2 * (1 - W_neg) ^ 3 := by
      simp only [S2, P2]; ring
    rw [hdiff] at hfac
    have hWne : W - W_neg ≠ 0 := by
      intro h0
      have hc := congrArg (coeff 1) h0
      simp only [map_sub, W_neg, coeff_subst_neg_X, pow_one, hW1, map_zero] at hc
      norm_num at hc
    exact (mul_eq_zero.mp hfac).resolve_left hWne
  -- t-poly for (S2, P2): 2*X^2 = 2*(S2(1-S2)^3(3-2S2) + (1-S2)^2(8-5S2) P2)
  have ht_2 : X ^ 2 = S2 * (1 - S2) ^ 3 * (3 - 2 * S2) + (1 - S2) ^ 2 * (8 - 5 * S2) * P2 := by
    have hadd : W ^ 2 * (1 - W) ^ 3 + W_neg ^ 2 * (1 - W_neg) ^ 3 = 2 * X ^ 2 := by
      rw [hW_poly, hWneg_poly]; ring
    have hid : 2 * (S2 * (1 - S2) ^ 3 * (3 - 2 * S2) + (1 - S2) ^ 2 * (8 - 5 * S2) * P2) =
        W ^ 2 * (1 - W) ^ 3 + W_neg ^ 2 * (1 - W_neg) ^ 3 +
        (6 - 5 * S2) * (-P2 ^ 2 + 3 * (1 - S2) ^ 2 * P2 + S2 * (1 - S2) ^ 3) := by
      simp only [S2, P2]; ring
    rw [hadd, hE1_2, mul_zero, add_zero] at hid
    have h2 : (2 : PowerSeries ℚ) * (X ^ 2 - (S2 * (1 - S2) ^ 3 * (3 - 2 * S2) +
        (1 - S2) ^ 2 * (8 - 5 * S2) * P2)) = 0 := by linear_combination -hid
    have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h0
      have hc := congrArg (coeff 0) h0
      have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm
      rw [h2C, PowerSeries.coeff_zero_C, map_zero] at hc
      norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
  -- U-relation for (K2, S2, P2):
  -- Since K2 = -H_V * HV_neg, H_V*(1-V) = V, HV_neg*(1-V_neg) = V_neg, V = W(1-W), V_neg = W_neg(1-W_neg):
  -- K2 * (1 - V) * (1 - V_neg) = -V * V_neg = -P2 * (1 - S2 + P2)
  -- And U = H_U / (1 + H_U) = K / (1 + K) => substXSq U = K2 / (1 + K2):
  --   substXSq U * (2*P2 - (1 - S2 + S2^2)) = P2 * (1 - S2 + P2)!
  have hU_rel_2 : substXSq U * (2 * P2 - (1 - S2 + S2 ^ 2)) = P2 * (1 - S2 + P2) := by
    let V_neg : PowerSeries ℚ := PowerSeries.subst (-X) V
    have hVneg_W : V_neg = W_neg * (1 - W_neg) := by
      have h := congrArg (PowerSeries.subst (-X : PowerSeries ℚ)) hV_eq_W
      rw [PowerSeries.subst_mul hnegs, PowerSeries.subst_sub hnegs 1 W, subst_one_eq hneg0] at h
      exact h
    have hHV_rel : H_V * (1 - V) = V := by
      rw [show H_V = V * inv1V from rfl, mul_assoc, mul_comm inv1V, hinv1V, mul_one]
    have hHVneg_rel : HV_neg * (1 - V_neg) = V_neg := by
      have h := congrArg (PowerSeries.subst (-X : PowerSeries ℚ)) hHV_rel
      rw [PowerSeries.subst_mul hnegs, PowerSeries.subst_sub hnegs, subst_one_eq hneg0] at h
      exact h
    have hK2_rel : K2 * ((1 - V) * (1 - V_neg)) = -(V * V_neg) := by
      calc K2 * ((1 - V) * (1 - V_neg))
          = -((H_V * (1 - V)) * (HV_neg * (1 - V_neg))) := by simp only [K2]; ring
        _ = -(V * V_neg) := by rw [hHV_rel, hHVneg_rel]
    have hVV : V * V_neg = P2 * (1 - S2 + P2) := by
      rw [hV_eq_W, hVneg_W]; simp only [S2, P2]; ring
    have h1V1V : (1 - V) * (1 - V_neg) = (1 - S2 + S2 ^ 2) - P2 * (1 + S2) + P2 ^ 2 := by
      rw [hV_eq_W, hVneg_W]; simp only [S2, P2]; ring
    have h1pK2 : (1 + K2) * ((1 - V) * (1 - V_neg)) = -(2 * P2 - (1 - S2 + S2 ^ 2)) := by
      rw [add_mul, one_mul, hK2_rel, hVV, h1V1V]; ring
    have hU_K2 : substXSq U * (1 + K2) = K2 := by
      have hUK : U * (1 + K) = K := by
        rw [← hHU_eq_K]
        calc U * (1 + H_U) = U * ((1 - U) * inv1U + U * inv1U) := by rw [hinv1U]
          _ = U * inv1U := by ring
          _ = H_U := rfl
      have h := congrArg substXSq hUK
      have hX2s : PowerSeries.HasSubst (X ^ 2 : PowerSeries ℚ) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff]; simp)
      rw [substXSq, PowerSeries.subst_mul hX2s, PowerSeries.subst_add hX2s,
          subst_one_eq (by rw [← coeff_zero_eq_constantCoeff]; simp)] at h
      change substXSq U * (1 + substXSq K) = substXSq K at h
      rwa [hK_sq] at h
    have hmul := congrArg (· * ((1 - V) * (1 - V_neg))) hU_K2
    rw [mul_assoc, h1pK2, hK2_rel, hVV] at hmul
    linear_combination -hmul
  -- Pull back E1, t-poly, U-rel from substXSq to PowerSeries ℚ via evenPart (since substXSq is injective!)
  have hX20 : constantCoeff (X ^ 2 : PowerSeries ℚ) = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp
  have hX2s : PowerSeries.HasSubst (X ^ 2 : PowerSeries ℚ) := PowerSeries.HasSubst.of_constantCoeff_zero' hX20
  have hsubstXSq_inj : ∀ F G : PowerSeries ℚ, substXSq F = substXSq G → F = G := by
    intro F G h; ext n
    have hc := congrArg (coeff (2 * n)) h
    rw [coeff_substXSq, coeff_substXSq, if_pos (by omega), if_pos (by omega),
        show 2 * n / 2 = n by omega] at hc
    exact hc
  have hsubstXSq_add : ∀ F G : PowerSeries ℚ, substXSq (F + G) = substXSq F + substXSq G :=
    fun F G => PowerSeries.subst_add hX2s F G
  have hsubstXSq_sub : ∀ F G : PowerSeries ℚ, substXSq (F - G) = substXSq F - substXSq G :=
    fun F G => PowerSeries.subst_sub hX2s F G
  have hsubstXSq_neg : ∀ F : PowerSeries ℚ, substXSq (-F) = -substXSq F :=
    fun F => subst_neg_eq hX20 F
  have hsubstXSq_mul : ∀ F G : PowerSeries ℚ, substXSq (F * G) = substXSq F * substXSq G :=
    fun F G => PowerSeries.subst_mul hX2s F G
  have hsubstXSq_pow : ∀ (F : PowerSeries ℚ) (k : ℕ), substXSq (F ^ k) = substXSq F ^ k :=
    fun F k => PowerSeries.subst_pow hX2s F k
  have hsubstXSq_0 : substXSq (0 : PowerSeries ℚ) = 0 := subst_zero_eq hX20
  have hsubstXSq_1 : substXSq (1 : PowerSeries ℚ) = 1 := subst_one_eq hX20
  have hsubstXSq_ofNat : ∀ (n : ℕ) [n.AtLeastTwo], substXSq (OfNat.ofNat n : PowerSeries ℚ) = OfNat.ofNat n :=
    fun n _ => subst_ofNat_eq hX20 n
  have hsubstXSq_X : substXSq (X : PowerSeries ℚ) = X ^ 2 := PowerSeries.subst_X hX2s
  have hE1_ser : -P_ser ^ 2 + 3 * (1 - S_ser) ^ 2 * P_ser + S_ser * (1 - S_ser) ^ 3 = 0 := by
    apply hsubstXSq_inj
    rw [hsubstXSq_0]
    simp only [hsubstXSq_add, hsubstXSq_sub, hsubstXSq_mul, hsubstXSq_pow,
      hsubstXSq_neg, hsubstXSq_1, hsubstXSq_ofNat, hS_sq, hP_sq]
    exact hE1_2
  have ht_ser : X = S_ser * (1 - S_ser) ^ 3 * (3 - 2 * S_ser) +
      (1 - S_ser) ^ 2 * (8 - 5 * S_ser) * P_ser := by
    apply hsubstXSq_inj
    simp only [hsubstXSq_X, hsubstXSq_add, hsubstXSq_sub, hsubstXSq_mul, hsubstXSq_pow,
      hsubstXSq_1, hsubstXSq_ofNat, hS_sq, hP_sq]
    exact ht_2
  have hU_rel_ser : U * (2 * P_ser - (1 - S_ser + S_ser ^ 2)) = P_ser * (1 - S_ser + P_ser) := by
    apply hsubstXSq_inj
    simp only [hsubstXSq_add, hsubstXSq_sub, hsubstXSq_mul, hsubstXSq_pow,
      hsubstXSq_1, hsubstXSq_ofNat, hS_sq, hP_sq]
    exact hU_rel_2
  -- 8. Invert S_ser (coeff 0 S_ser = 0, coeff 1 S_ser = 3 ≠ 0) and push to PowerSeries ℝ!
  have hS_ser0 : coeff 0 S_ser = 0 := by
    change coeff 0 (evenPart S2) = 0
    rw [evenPart, PowerSeries.coeff_mk, mul_zero]
    simp only [S2, map_add, W_neg, coeff_subst_neg_X, hW0, pow_zero, one_mul, add_zero]
  have hS_ser1 : coeff 1 S_ser = 3 := by
    change coeff 1 (evenPart S2) = 3
    rw [evenPart, PowerSeries.coeff_mk, mul_one]
    simp only [S2, map_add, W_neg, coeff_subst_neg_X, hW2]; norm_num
  have hP_ser0 : coeff 0 P_ser = 0 := by
    change coeff 0 (evenPart P2) = 0
    rw [evenPart, PowerSeries.coeff_mk, mul_zero]
    simp only [P2, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hW0, zero_mul]
  obtain ⟨T_inv, hT0, _, hS_T⟩ := exists_comp_inv S_ser hS_ser0 (by rw [hS_ser1]; norm_num)
  have hT0' : constantCoeff T_inv = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hTs : PowerSeries.HasSubst T_inv := PowerSeries.HasSubst.of_constantCoeff_zero' hT0'
  let P_q : PowerSeries ℚ := PowerSeries.subst T_inv P_ser
  let U_q : PowerSeries ℚ := PowerSeries.subst T_inv U
  have hPq0 : coeff 0 P_q = 0 := by rw [coeff_subst_zero hT0', hP_ser0]
  have hUq0 : coeff 0 U_q = 0 := by rw [coeff_subst_zero hT0', hU0]
  have hE1_q : -P_q ^ 2 + 3 * (1 - X) ^ 2 * P_q + X * (1 - X) ^ 3 = 0 := by
    have h := congrArg (PowerSeries.subst T_inv) hE1_ser
    simp only [PowerSeries.subst_add hTs, PowerSeries.subst_sub hTs, PowerSeries.subst_mul hTs,
      PowerSeries.subst_pow hTs, subst_neg_eq hT0', subst_zero_eq hT0', subst_one_eq hT0',
      subst_ofNat_eq hT0', hS_T] at h
    exact h
  have hT_q : T_inv = X * (1 - X) ^ 3 * (3 - 2 * X) + (1 - X) ^ 2 * (8 - 5 * X) * P_q := by
    have h := congrArg (PowerSeries.subst T_inv) ht_ser
    simp only [PowerSeries.subst_X hTs, PowerSeries.subst_add hTs, PowerSeries.subst_sub hTs,
      PowerSeries.subst_mul hTs, PowerSeries.subst_pow hTs, subst_one_eq hT0',
      subst_ofNat_eq hT0', hS_T] at h
    exact h
  have hU_rel_q : U_q * (2 * P_q - (1 - X + X ^ 2)) = P_q * (1 - X + P_q) := by
    have h := congrArg (PowerSeries.subst T_inv) hU_rel_ser
    simp only [PowerSeries.subst_add hTs, PowerSeries.subst_sub hTs, PowerSeries.subst_mul hTs,
      PowerSeries.subst_pow hTs, subst_one_eq hT0', subst_ofNat_eq hT0', hS_T] at h
    exact h
  have hUq_eq : U_q = T_inv * PowerSeries.subst U_q A := by
    have h := congrArg (PowerSeries.subst T_inv) hU_eq
    have hU0' : constantCoeff U = 0 := by rwa [← coeff_zero_eq_constantCoeff]
    have hcomp := congrFun (PowerSeries.subst_comp_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero' hU0') hTs) A
    simp only [Function.comp_apply] at hcomp
    rw [PowerSeries.subst_mul hTs, PowerSeries.subst_X hTs, hcomp] at h
    exact h
  -- Map everything from PowerSeries ℚ to PowerSeries ℝ
  let φ := PowerSeries.map (algebraMap ℚ ℝ)
  refine ⟨φ P_q, φ T_inv, φ U_q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [φ, hPq0]
  · have h := congrArg φ hE1_q
    simpa [φ, map_ofNat] using h
  · have h := congrArg φ hT_q
    simpa [φ, map_ofNat] using h
  · have h := congrArg φ hU_rel_q
    simpa [φ, map_ofNat] using h
  · simp [φ, hUq0]
  · have h := congrArg φ hUq_eq
    rw [map_mul] at h
    refine h.trans ?_
    congr 1
    ext n
    have hUq0' : constantCoeff U_q = 0 := by rwa [← coeff_zero_eq_constantCoeff]
    have hφUq0' : constantCoeff (φ U_q) = 0 := by
      rw [← coeff_zero_eq_constantCoeff]; simp [φ, hUq0]
    rw [PowerSeries.coeff_map, coeff_subst_eq_sum hUq0', coeff_subst_eq_sum hφUq0', map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [map_mul, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_map]

/-! ## Section 3: Explicit Real Analytic Parametrization `(pFn, tFn, uFn)` -/

noncomputable def radFn (s : ℝ) : ℝ := Real.sqrt ((1 - s) * (9 - 5 * s))
noncomputable def pFn (s : ℝ) : ℝ := (1 - s) * (3 * (1 - s) - radFn s) / 2
noncomputable def tFn (s : ℝ) : ℝ := s * (1 - s) ^ 3 * (3 - 2 * s) + (1 - s) ^ 2 * (8 - 5 * s) * pFn s
noncomputable def uDen (s : ℝ) : ℝ := 2 * pFn s - (1 - s + s ^ 2)
noncomputable def uFn (s : ℝ) : ℝ := pFn s * (1 - s + pFn s) / uDen s

def g0Poly (s : ℝ) : ℝ := 1 + 26 * s - 95 * s ^ 2 + 85 * s ^ 3 - 22 * s ^ 4
def g1Poly (s : ℝ) : ℝ := 89 - 280 * s + 234 * s ^ 2 - 58 * s ^ 3
def MPoly (s : ℝ) : ℝ := 269 - 1055 * s + 1352 * s ^ 2 - 706 * s ^ 3 + 130 * s ^ 4
def P7Poly (s : ℝ) : ℝ :=
  -134 + 950 * s - 2346 * s ^ 2 + 2620 * s ^ 3 - 1568 * s ^ 4 + 579 * s ^ 5 - 146 * s ^ 6 + 20 * s ^ 7
def P7Deriv (s : ℝ) : ℝ :=
  950 - 4692 * s + 7860 * s ^ 2 - 6272 * s ^ 3 + 2895 * s ^ 4 - 876 * s ^ 5 + 140 * s ^ 6

lemma radFn_sq (s : ℝ) (hs : s ≤ 0.4) : radFn s ^ 2 = (1 - s) * (9 - 5 * s) :=
  Real.sq_sqrt (by nlinarith)

lemma radFn_pos (s : ℝ) (hs : s ≤ 0.4) : 0 < radFn s :=
  Real.sqrt_pos.mpr (by nlinarith)

lemma pFn_quad (s : ℝ) (hs : s ≤ 0.4) :
    -pFn s ^ 2 + 3 * (1 - s) ^ 2 * pFn s + s * (1 - s) ^ 3 = 0 := by
  unfold pFn
  have hsq := radFn_sq s hs
  nlinarith

lemma pFn_deriv_denom_pos (s : ℝ) (hs : s ≤ 0.4) : 0 < 3 * (1 - s) ^ 2 - 2 * pFn s := by
  have heq : 3 * (1 - s) ^ 2 - 2 * pFn s = (1 - s) * radFn s := by unfold pFn; ring
  rw [heq]; exact mul_pos (by linarith) (radFn_pos s hs)

lemma g1Poly_pos (s : ℝ) (hs : s ≤ 0.35) : 0 < g1Poly s := by
  set y := 0.35 - s
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hid : g1Poly s = (68713 / 4000 : ℝ) + (27503 / 200 : ℝ) * y + (1731 / 10 : ℝ) * y ^ 2 + 58 * y ^ 3 := by
    unfold g1Poly; dsimp [y]; ring
  rw [hid]; positivity

lemma MPoly_pos (s : ℝ) (hs : s ≤ 0.35) : 0 < MPoly s := by
  set y := 0.35 - s
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hid : MPoly s = (592817 / 16000 : ℝ) + (8644 / 25 : ℝ) * y + (2825 / 4 : ℝ) * y ^ 2 +
      524 * y ^ 3 + 130 * y ^ 4 := by
    unfold MPoly; dsimp [y]; ring
  rw [hid]; positivity

lemma P7Deriv_pos (s : ℝ) (hs : s ≤ 0.35) : 0 < P7Deriv s := by
  set y := 0.35 - s
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hid : P7Deriv s =
      (130680111 / 3200000 : ℝ) + (84782643 / 80000 : ℝ) * y + (978609 / 320 : ℝ) * y ^ 2 +
      (63441 / 20 : ℝ) * y ^ 3 + (6477 / 4 : ℝ) * y ^ 4 + 582 * y ^ 5 + 140 * y ^ 6 := by
    unfold P7Deriv; dsimp [y]; ring
  rw [hid]; positivity

lemma uDen_neg (s : ℝ) (_hs1 : -0.2 ≤ s) (hs2 : s ≤ 0.4) : uDen s < 0 := by
  have heq : uDen s = (2 - 5 * s + 2 * s ^ 2) - (1 - s) * radFn s := by unfold uDen pFn; ring
  rw [heq]
  have hrpos : 0 < (1 - s) * radFn s := mul_pos (by linarith) (radFn_pos s hs2)
  have hsq : ((1 - s) * radFn s) ^ 2 - (2 - 5 * s + 2 * s ^ 2) ^ 2 =
      (1 - s) ^ 4 + 3 * (1 - s) ^ 2 + (1 - 2 * s) := by
    have hr2 := radFn_sq s hs2
    nlinarith
  have hpos : 0 < (1 - s) ^ 4 + 3 * (1 - s) ^ 2 + (1 - 2 * s) := by
    have h1 : 0 ≤ (1 - s) ^ 4 := by positivity
    have h2 : 0 ≤ (1 - s) ^ 2 := by positivity
    linarith
  nlinarith

lemma pFn_zero : pFn 0 = 0 := by
  unfold pFn radFn
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [h9]

lemma tFn_zero : tFn 0 = 0 := by simp [tFn, pFn_zero]
lemma uFn_zero : uFn 0 = 0 := by simp [uFn, pFn_zero]

lemma tFn_pos_of_pos (s : ℝ) (hs0 : 0 < s) (hs2 : s ≤ 0.35) : 0 < tFn s := by
  have heq : tFn s = (1 - s) ^ 3 / 2 * ((24 - 33 * s + 11 * s ^ 2) - (8 - 5 * s) * radFn s) := by
    unfold tFn pFn; ring
  rw [heq]
  have h1s : 0 < 1 - s := by linarith
  have hpos1 : 0 < (1 - s) ^ 3 / 2 := by positivity
  have hpos2 : 0 < (24 - 33 * s + 11 * s ^ 2) + (8 - 5 * s) * radFn s := by
    have hr := radFn_pos s (by linarith)
    nlinarith [sq_nonneg (s - 1.5)]
  have hprod : ((24 - 33 * s + 11 * s ^ 2) - (8 - 5 * s) * radFn s) *
      ((24 - 33 * s + 11 * s ^ 2) + (8 - 5 * s) * radFn s) = 4 * s * (2 - s) ^ 3 := by
    have hsq := radFn_sq s (by linarith)
    nlinarith
  have hdiff : 0 < (24 - 33 * s + 11 * s ^ 2) - (8 - 5 * s) * radFn s := by
    have h2s : 0 < 2 - s := by linarith
    have h4 : 0 < 4 * s * (2 - s) ^ 3 := by positivity
    nlinarith
  exact mul_pos hpos1 hdiff

lemma tFn_neg_of_neg (s : ℝ) (hs1 : -0.2 ≤ s) (hs0 : s < 0) : tFn s < 0 := by
  have heq : tFn s = (1 - s) ^ 3 / 2 * ((24 - 33 * s + 11 * s ^ 2) - (8 - 5 * s) * radFn s) := by
    unfold tFn pFn; ring
  rw [heq]
  have h1s : 0 < 1 - s := by linarith
  have hpos1 : 0 < (1 - s) ^ 3 / 2 := by positivity
  have hpos2 : 0 < (24 - 33 * s + 11 * s ^ 2) + (8 - 5 * s) * radFn s := by
    have hr := radFn_pos s (by linarith)
    nlinarith [sq_nonneg s]
  have hprod : ((24 - 33 * s + 11 * s ^ 2) - (8 - 5 * s) * radFn s) *
      ((24 - 33 * s + 11 * s ^ 2) + (8 - 5 * s) * radFn s) = 4 * s * (2 - s) ^ 3 := by
    have hsq := radFn_sq s (by linarith)
    nlinarith
  have hdiff : (24 - 33 * s + 11 * s ^ 2) - (8 - 5 * s) * radFn s < 0 := by
    have h2s : 0 < (2 - s) ^ 3 := pow_pos (by linarith) 3
    have h4 : 4 * s * (2 - s) ^ 3 < 0 := by nlinarith
    nlinarith
  nlinarith

/-- Explicit derivative of `radFn`, `pFn`, `tFn`, `uFn` on `(-0.2, 0.4)`. -/
lemma hasDerivAt_radFn (s : ℝ) (hs : s < 0.4) :
    HasDerivAt radFn ((5 * s - 7) / radFn s) s := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) * (9 - 5 * x)) (10 * s - 14) s := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have hb : HasDerivAt (fun x : ℝ => 9 - 5 * x) (-5) s := by
      simpa using ((hasDerivAt_id s).const_mul (5 : ℝ)).const_sub 9
    have hm := ha.mul hb
    have hEq : (-1) * (9 - 5 * s) + (1 - s) * (-5) = 10 * s - 14 := by ring
    rwa [hEq] at hm
  have hpos : 0 < (1 - s) * (9 - 5 * s) := by nlinarith
  have h2 := h1.sqrt hpos.ne'
  have hEq : (10 * s - 14) / (2 * Real.sqrt ((1 - s) * (9 - 5 * s))) = (5 * s - 7) / radFn s := by
    unfold radFn; field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring
  rwa [hEq] at h2

lemma hasDerivAt_pFn (s : ℝ) (hs : s < 0.4) :
    HasDerivAt pFn ((6 * pFn s - 1 + 5 * s - 4 * s ^ 2) / radFn s) s := by
  have hrad := hasDerivAt_radFn s hs
  have h1ms : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  have hinner : HasDerivAt (fun x : ℝ => 3 * (1 - x) - radFn x) (-3 - (5 * s - 7) / radFn s) s := by
    have h := (h1ms.const_mul 3).sub hrad
    have hEq : 3 * (-1 : ℝ) - (5 * s - 7) / radFn s = -3 - (5 * s - 7) / radFn s := by ring
    rwa [hEq] at h
  have hmul := (h1ms.mul hinner).div_const 2
  have hEq : ((-1) * (3 * (1 - s) - radFn s) + (1 - s) * (-3 - (5 * s - 7) / radFn s)) / 2 =
      (6 * pFn s - 1 + 5 * s - 4 * s ^ 2) / radFn s := by
    have hsq := radFn_sq s hs.le
    have hrne := (radFn_pos s hs.le).ne'
    unfold pFn
    field_simp [hrne]
    nlinarith [hsq]
  rwa [hEq] at hmul

noncomputable def pFn' (s : ℝ) : ℝ := (6 * pFn s - 1 + 5 * s - 4 * s ^ 2) / radFn s

noncomputable def tFn' (s : ℝ) : ℝ :=
  ((1 - s) ^ 3 * (3 - 2 * s) - 3 * s * (1 - s) ^ 2 * (3 - 2 * s) - 2 * s * (1 - s) ^ 3) +
  ((-2 * (1 - s) * (8 - 5 * s) - 5 * (1 - s) ^ 2) * pFn s + (1 - s) ^ 2 * (8 - 5 * s) * pFn' s)

lemma hasDerivAt_tFn (s : ℝ) (hs : s < 0.4) : HasDerivAt tFn (tFn' s) s := by
  have hp := hasDerivAt_pFn s hs
  have hpoly1 : HasDerivAt (fun x : ℝ => x * (1 - x) ^ 3 * (3 - 2 * x))
      ((1 - s) ^ 3 * (3 - 2 * s) - 3 * s * (1 - s) ^ 2 * (3 - 2 * s) - 2 * s * (1 - s) ^ 3) s := by
    have h1ms : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - s) ^ 2 * (-1)) s := h1ms.pow 3
    have h2x : HasDerivAt (fun x : ℝ => 3 - 2 * x) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 3
    have h := ((hasDerivAt_id s).mul h3).mul h2x
    dsimp only [Pi.mul_apply, id_eq] at h
    have hEq : (1 * (1 - s) ^ 3 + s * (3 * (1 - s) ^ 2 * (-1))) * (3 - 2 * s) +
        s * (1 - s) ^ 3 * (-2) =
        (1 - s) ^ 3 * (3 - 2 * s) - 3 * s * (1 - s) ^ 2 * (3 - 2 * s) - 2 * s * (1 - s) ^ 3 := by ring
    rwa [hEq] at h
  have hpoly2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 * (8 - 5 * x))
      (-2 * (1 - s) * (8 - 5 * s) - 5 * (1 - s) ^ 2) s := by
    have h1ms : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s := h1ms.pow 2
    have h5x : HasDerivAt (fun x : ℝ => 8 - 5 * x) (-5) s := by
      simpa using ((hasDerivAt_id s).const_mul (5 : ℝ)).const_sub 8
    have h := h2.mul h5x
    have hEq : 2 * (1 - s) ^ 1 * (-1) * (8 - 5 * s) + (1 - s) ^ 2 * (-5) =
        -2 * (1 - s) * (8 - 5 * s) - 5 * (1 - s) ^ 2 := by ring
    rwa [hEq] at h
  exact hpoly1.add (hpoly2.mul hp)

noncomputable def uFn' (s : ℝ) : ℝ :=
  ((pFn' s * (1 - s + 2 * pFn s) - pFn s) * uDen s -
    (pFn s * (1 - s + pFn s)) * (2 * pFn' s + 1 - 2 * s)) / (uDen s) ^ 2

lemma hasDerivAt_uFn (s : ℝ) (hs1 : -0.2 ≤ s) (hs2 : s < 0.4) : HasDerivAt uFn (uFn' s) s := by
  have hp := hasDerivAt_pFn s hs2
  have h1ms : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  have hnum : HasDerivAt (fun x : ℝ => pFn x * (1 - x + pFn x)) (pFn' s * (1 - s + 2 * pFn s) - pFn s) s := by
    have h := hp.mul (h1ms.add hp)
    have hEq : pFn' s * (1 - s + pFn s) + pFn s * (-1 + pFn' s) =
        pFn' s * (1 - s + 2 * pFn s) - pFn s := by ring
    simpa [pFn'] using hEq ▸ h
  have hden : HasDerivAt uDen (2 * pFn' s + 1 - 2 * s) s := by
    have hq : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2) (-1 + 2 * s) s := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact h1ms.add hsq
    have h := (hp.const_mul 2).sub hq
    have hEq : 2 * pFn' s - (-1 + 2 * s) = 2 * pFn' s + 1 - 2 * s := by ring
    simpa [pFn', uDen] using hEq ▸ h
  exact hnum.div hden (uDen_neg s hs1 hs2.le).ne

/-- Exact algebraic sign formula for `uFn' s`: on `[-0.2, 0.35]`,
    `uFn' s` has the EXACT SAME sign as `-P7Poly s`! -/
lemma uFn'_formula (s : ℝ) (hs1 : -0.2 ≤ s) (hs2 : s ≤ 0.35) :
    uFn' s * (uDen s) ^ 2 * (3 * (1 - s) ^ 2 - 2 * pFn s) =
      (1 - s) ^ 2 * ((1 - s) * g0Poly s + g1Poly s * pFn s) := by
  have hq := pFn_quad s (by linarith)
  have hr : 3 * (1 - s) ^ 2 - 2 * pFn s = (1 - s) * radFn s := by unfold pFn; ring
  have hrne := (radFn_pos s (by linarith)).ne'
  have hdne := (uDen_neg s hs1 (by linarith)).ne
  have hp' : pFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s) =
      (1 - s) * (6 * pFn s - 1 + 5 * s - 4 * s ^ 2) := by
    rw [pFn', hr]; field_simp [hrne]
  have hstep1 : uFn' s * (uDen s) ^ 2 * (3 * (1 - s) ^ 2 - 2 * pFn s) =
      (pFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s) * (1 - s + 2 * pFn s) -
        pFn s * (3 * (1 - s) ^ 2 - 2 * pFn s)) * uDen s -
      pFn s * (1 - s + pFn s) * (2 * (pFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s)) +
        (1 - 2 * s) * (3 * (1 - s) ^ 2 - 2 * pFn s)) := by
    unfold uFn'; field_simp [hdne]; ring
  rw [hstep1, hp']
  unfold uDen g0Poly g1Poly
  linear_combination
    (-31 - 18 * pFn s + 100 * s + 16 * s * pFn s - 89 * s ^ 2 + 22 * s ^ 3) * hq

lemma uFn'_norm_identity (s : ℝ) :
    MPoly s ^ 2 - g1Poly s ^ 2 * ((1 - s) * (9 - 5 * s)) = 4 * (s - 2) * P7Poly s := by
  unfold MPoly g1Poly P7Poly; ring

lemma MPoly_sub_g1_eq (s : ℝ) :
    (1 - s) * g0Poly s + g1Poly s * pFn s =
      (1 - s) / 2 * (MPoly s - g1Poly s * radFn s) := by
  unfold g0Poly g1Poly MPoly pFn; ring

lemma uFn'_sign_pos (s : ℝ) (hs1 : -0.2 ≤ s) (hs2 : s ≤ 0.35) (hP7 : P7Poly s < 0) :
    0 < uFn' s := by
  have hform := uFn'_formula s hs1 hs2
  rw [MPoly_sub_g1_eq] at hform
  have hM := MPoly_pos s hs2
  have hg1 := g1Poly_pos s hs2
  have hr := radFn_pos s (by linarith)
  have hsum_pos : 0 < MPoly s + g1Poly s * radFn s := by positivity
  have hprod : (MPoly s - g1Poly s * radFn s) * (MPoly s + g1Poly s * radFn s) =
      4 * (s - 2) * P7Poly s := by
    have hsq := radFn_sq s (by linarith)
    have hid := uFn'_norm_identity s
    nlinarith
  have hdiff_pos : 0 < MPoly s - g1Poly s * radFn s := by
    have h4 : 0 < 4 * (s - 2) * P7Poly s := by nlinarith
    nlinarith
  have hRHS_pos : 0 < (1 - s) ^ 2 * ((1 - s) / 2 * (MPoly s - g1Poly s * radFn s)) := by
    have h1s : 0 < 1 - s := by linarith
    positivity
  have hden_pos : 0 < (uDen s) ^ 2 * (3 * (1 - s) ^ 2 - 2 * pFn s) :=
    mul_pos (sq_pos_of_ne_zero (uDen_neg s hs1 (by linarith)).ne) (pFn_deriv_denom_pos s (by linarith))
  nlinarith

lemma uFn'_eq_zero_of_P7 (s : ℝ) (hs1 : -0.2 ≤ s) (hs2 : s ≤ 0.35) (hP7 : P7Poly s = 0) :
    uFn' s = 0 ∧ (1 - s) * g0Poly s + g1Poly s * pFn s = 0 := by
  have hform := uFn'_formula s hs1 hs2
  have hM := MPoly_pos s hs2
  have hg1 := g1Poly_pos s hs2
  have hr := radFn_pos s (by linarith)
  have hsum_pos : 0 < MPoly s + g1Poly s * radFn s := by positivity
  have hprod : (MPoly s - g1Poly s * radFn s) * (MPoly s + g1Poly s * radFn s) = 0 := by
    have hsq := radFn_sq s (by linarith)
    have hid := uFn'_norm_identity s
    rw [hP7, mul_zero] at hid
    nlinarith
  have hdiff0 : MPoly s - g1Poly s * radFn s = 0 := (mul_eq_zero.mp hprod).resolve_right hsum_pos.ne'
  have hg0 : (1 - s) * g0Poly s + g1Poly s * pFn s = 0 := by
    rw [MPoly_sub_g1_eq, hdiff0, mul_zero]
  rw [hg0, mul_zero] at hform
  have hden_ne : (uDen s) ^ 2 * (3 * (1 - s) ^ 2 - 2 * pFn s) ≠ 0 :=
    (mul_pos (sq_pos_of_ne_zero (uDen_neg s hs1 (by linarith)).ne)
      (pFn_deriv_denom_pos s (by linarith))).ne'
  exact ⟨(mul_eq_zero.mp (by rwa [mul_assoc] at hform)).resolve_right hden_ne, hg0⟩

/-- Existence and localization of the unique root `sStar ∈ (0.3082, 0.3083)` of `P7Poly`. -/
lemma exists_sStar :
    ∃ sStar : ℝ, 0.3082 < sStar ∧ sStar < 0.3083 ∧ P7Poly sStar = 0 ∧
      ∀ s ∈ Set.Icc (-0.2 : ℝ) sStar, s < sStar → P7Poly s < 0 := by
  have hderiv : ∀ s : ℝ, HasDerivAt P7Poly (P7Deriv s) s := by
    intro s; unfold P7Poly P7Deriv
    have h := (((((((hasDerivAt_const s (-134 : ℝ)).add ((hasDerivAt_id s).const_mul 950)).sub
      ((hasDerivAt_pow 2 s).const_mul 2346)).add ((hasDerivAt_pow 3 s).const_mul 2620)).sub
      ((hasDerivAt_pow 4 s).const_mul 1568)).add ((hasDerivAt_pow 5 s).const_mul 579)).sub
      ((hasDerivAt_pow 6 s).const_mul 146)).add ((hasDerivAt_pow 7 s).const_mul 20)
    simp only [Nat.cast_ofNat] at h
    have hEq : 0 + 950 * 1 - 2346 * (2 * s ^ (2 - 1)) + 2620 * (3 * s ^ (3 - 1)) -
        1568 * (4 * s ^ (4 - 1)) + 579 * (5 * s ^ (5 - 1)) - 146 * (6 * s ^ (6 - 1)) +
        20 * (7 * s ^ (7 - 1)) =
        950 - 4692 * s + 7860 * s ^ 2 - 6272 * s ^ 3 + 2895 * s ^ 4 - 876 * s ^ 5 + 140 * s ^ 6 := by
      ring
    rwa [hEq] at h
  have hstrict : StrictMonoOn P7Poly (Set.Iic 0.35) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0.35)
    · exact fun s _ => (hderiv s).continuousAt.continuousWithinAt
    · intro s hs
      rw [(hderiv s).deriv]
      have hs' : s ≤ 0.35 := interior_subset (s := Set.Iic (0.35 : ℝ)) hs
      exact P7Deriv_pos s hs'
  have hlo : P7Poly 0.3082 < 0 := by unfold P7Poly; norm_num
  have hhi : 0 < P7Poly 0.3083 := by unfold P7Poly; norm_num
  have hcont : ContinuousOn P7Poly (Set.Icc 0.3082 0.3083) :=
    fun s _ => (hderiv s).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (P7Poly 0.3082) (P7Poly 0.3083) := ⟨hlo.le, hhi.le⟩
  obtain ⟨sStar, hsIcc, hP7⟩ := intermediate_value_Icc (by norm_num : (0.3082 : ℝ) ≤ 0.3083) hcont hmem
  have hs_gt : 0.3082 < sStar := lt_of_le_of_ne hsIcc.1 (fun h => by rw [← h] at hP7; linarith)
  have hs_lt : sStar < 0.3083 := lt_of_le_of_ne hsIcc.2 (fun h => by rw [h] at hP7; linarith)
  refine ⟨sStar, hs_gt, hs_lt, hP7, fun s hs hlt => ?_⟩
  rw [← hP7]
  exact hstrict (show s ≤ 0.35 by linarith [hs.2]) (show sStar ≤ 0.35 by linarith) hlt

lemma tFn'_neg_near_sStar (s : ℝ) (hs1 : 0.308 ≤ s) (hs2 : s ≤ 0.309) : tFn' s < 0 := by
  have hq := pFn_quad s (by linarith)
  have hr : 3 * (1 - s) ^ 2 - 2 * pFn s = (1 - s) * radFn s := by unfold pFn; ring
  have hrne := (radFn_pos s (by linarith)).ne'
  have hp' : pFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s) =
      (1 - s) * (6 * pFn s - 1 + 5 * s - 4 * s ^ 2) := by
    rw [pFn', hr]; field_simp [hrne]
  have hid : 2 * tFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s) =
      (2 + 54 * s - 276 * s ^ 2 + 524 * s ^ 3 - 486 * s ^ 4 + 222 * s ^ 5 - 40 * s ^ 6) +
      (210 - 728 * s + 936 * s ^ 2 - 528 * s ^ 3 + 110 * s ^ 4) * pFn s := by
    have hstep : 2 * tFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s) =
        2 * (((1 - s) ^ 3 * (3 - 2 * s) - 3 * s * (1 - s) ^ 2 * (3 - 2 * s) - 2 * s * (1 - s) ^ 3) +
          (-2 * (1 - s) * (8 - 5 * s) - 5 * (1 - s) ^ 2) * pFn s) * (3 * (1 - s) ^ 2 - 2 * pFn s) +
        2 * (1 - s) ^ 2 * (8 - 5 * s) * (pFn' s * (3 * (1 - s) ^ 2 - 2 * pFn s)) := by
      unfold tFn'; ring
    rw [hstep, hp']
    linear_combination (-84 + 144 * s - 60 * s ^ 2) * hq
  -- Bound radFn s > 2.269, hence pFn s < -0.0666
  have hr_lo : 2.269 < radFn s := by
    have h1 : (2.269 : ℝ) ^ 2 < (1 - s) * (9 - 5 * s) := by nlinarith
    have := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hp_hi : pFn s < -0.0666 := by
    unfold pFn; nlinarith
  set δ := s - 0.308
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 / 1000 := by dsimp [δ]; linarith
  have hδ2_nn : 0 ≤ δ ^ 2 := pow_nonneg hδ0 2
  have hδ3_le : δ ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0 hδ1 3
  have hδ4_nn : 0 ≤ δ ^ 4 := pow_nonneg hδ0 4
  have hδ5_le : δ ^ 5 ≤ (1 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ hδ0 hδ1 5
  have hδ6_nn : 0 ≤ δ ^ 6 := pow_nonneg hδ0 6
  have htd0_hi : 2 + 54 * s - 276 * s ^ 2 + 524 * s ^ 3 - 486 * s ^ 4 + 222 * s ^ 5 - 40 * s ^ 6 < 3.97 := by
    have hrew : 2 + 54 * s - 276 * s ^ 2 + 524 * s ^ 3 - 486 * s ^ 4 + 222 * s ^ 5 - 40 * s ^ 6 =
        (48430247131747 / 12207031250000 : ℝ) - (701461566009 / 48828125000 : ℝ) * δ -
        (87721899 / 9765625 : ℝ) * δ ^ 2 + (8786843 / 78125 : ℝ) * δ ^ 3 -
        (125649 / 625 : ℝ) * δ ^ 4 + (3702 / 25 : ℝ) * δ ^ 5 - 40 * δ ^ 6 := by
      dsimp [δ]; ring
    rw [hrew]; linarith
  have htd1_lo : 59.8 < 210 - 728 * s + 936 * s ^ 2 - 528 * s ^ 3 + 110 * s ^ 4 := by
    have hrew : 210 - 728 * s + 936 * s ^ 2 - 528 * s ^ 3 + 110 * s ^ 4 =
        (23488847851 / 390625000 : ℝ) - (112825237 / 390625 : ℝ) * δ +
        (1596057 / 3125 : ℝ) * δ ^ 2 - (9812 / 25 : ℝ) * δ ^ 3 + 110 * δ ^ 4 := by
      dsimp [δ]; ring
    rw [hrew]; linarith
  have hden := pFn_deriv_denom_pos s (by linarith : s ≤ 0.4)
  nlinarith

/-- Numerical bounds on `uFn (-0.15)` and `uFn s` for `s ∈ [0.3082, 0.3083]`. -/
lemma uFn_neg_point_lt : uFn (-0.15) < -0.06 := by
  have hr_lo : 3.348 < radFn (-0.15) := by
    have h : (3.348 : ℝ) ^ 2 < (1 - (-0.15)) * (9 - 5 * (-0.15)) := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hr_hi : radFn (-0.15) < 3.349 := by
    have h : (1 - (-0.15)) * (9 - 5 * (-0.15)) < (3.349 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hp_lo : 0.058 < pFn (-0.15) := by unfold pFn; linarith
  have hp_hi : pFn (-0.15) < 0.059 := by unfold pFn; linarith
  have hden : uDen (-0.15) < 0 := uDen_neg (-0.15) (by norm_num) (by norm_num)
  unfold uFn
  rw [div_lt_iff_of_neg hden]
  unfold uDen
  nlinarith

lemma uFn_bounds_near_sStar (s : ℝ) (hs1 : 0.3082 ≤ s) (hs2 : s ≤ 0.3083) :
    0.045 < uFn s ∧ uFn s < 1 / 20 := by
  have hr_lo : 2.271 < radFn s := by
    have h : (2.271 : ℝ) ^ 2 < (1 - s) * (9 - 5 * s) := by nlinarith
    have := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hr_hi : radFn s < 2.272 := by
    have h : (1 - s) * (9 - 5 * s) < (2.272 : ℝ) ^ 2 := by nlinarith
    have := Real.sqrt_lt_sqrt (by nlinarith) h
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hp_lo : -0.0681 < pFn s := by unfold pFn; nlinarith
  have hp_hi : pFn s < -0.0676 := by unfold pFn; nlinarith
  have hden : uDen s < 0 := uDen_neg s (by linarith) (by linarith)
  constructor
  · unfold uFn
    rw [lt_div_iff_of_neg hden]
    unfold uDen; nlinarith
  · unfold uFn
    rw [div_lt_iff_of_neg hden]
    unfold uDen; nlinarith

/-! ## Section 4: Real Analyticity and `taylorPS` Bridge to `tFn s * f (uFn s) = uFn s` -/

lemma analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hlog : AnalyticAt ℝ Real.log x := analyticAt_log hx
  have hhalf : AnalyticAt ℝ (fun y : ℝ => (1 / 2 : ℝ) * Real.log y) x :=
    analyticAt_const.fun_mul hlog
  have hexp : AnalyticAt ℝ (fun y : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log y)) x :=
    AnalyticAt.comp (g := Real.exp) (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log y)
      (analyticAt_rexp (x := (1 / 2 : ℝ) * Real.log x)) hhalf
  refine hexp.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf

lemma analyticOnNhd_pFn : AnalyticOnNhd ℝ pFn (Set.Ioo (-0.2) 0.4) := by
  intro s hs
  have hpos : 0 < (1 - s) * (9 - 5 * s) := by nlinarith [hs.1, hs.2]
  have hpoly : AnalyticAt ℝ (fun x : ℝ => (1 - x) * (9 - 5 * x)) s :=
    (analyticAt_const.sub analyticAt_id).mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hrad : AnalyticAt ℝ radFn s :=
    AnalyticAt.comp (g := Real.sqrt) (f := fun x : ℝ => (1 - x) * (9 - 5 * x))
      (analyticAt_sqrt_of_pos hpos) hpoly
  have h1ms : AnalyticAt ℝ (fun x : ℝ => 1 - x) s := analyticAt_const.sub analyticAt_id
  exact ((h1ms.mul ((analyticAt_const.mul h1ms).sub hrad)).div analyticAt_const two_ne_zero)

lemma analyticOnNhd_tFn : AnalyticOnNhd ℝ tFn (Set.Ioo (-0.2) 0.4) := by
  intro s hs
  have hp := analyticOnNhd_pFn s hs
  have h1ms : AnalyticAt ℝ (fun x : ℝ => 1 - x) s := analyticAt_const.sub analyticAt_id
  have h1 : AnalyticAt ℝ (fun x : ℝ => x * (1 - x) ^ 3 * (3 - 2 * x)) s :=
    (analyticAt_id.mul (h1ms.pow 3)).mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have h2 : AnalyticAt ℝ (fun x : ℝ => (1 - x) ^ 2 * (8 - 5 * x) * pFn x) s :=
    ((h1ms.pow 2).mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul hp
  exact h1.add h2

lemma analyticOnNhd_uFn : AnalyticOnNhd ℝ uFn (Set.Ioo (-0.2) 0.4) := by
  intro s hs
  have hp := analyticOnNhd_pFn s hs
  have h1ms : AnalyticAt ℝ (fun x : ℝ => 1 - x) s := analyticAt_const.sub analyticAt_id
  have hnum : AnalyticAt ℝ (fun x : ℝ => pFn x * (1 - x + pFn x)) s :=
    hp.mul (h1ms.add hp)
  have hden : AnalyticAt ℝ uDen s :=
    (analyticAt_const.mul hp).sub (h1ms.add (analyticAt_id.pow 2))
  exact hnum.div hden (uDen_neg s hs.1.le hs.2.le).ne

/-- Taylor formal power series of a real function at `0`. -/
noncomputable def taylorPS (g : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => iteratedDeriv n g 0 / (n.factorial : ℝ)

lemma taylorPS_const (c : ℝ) : taylorPS (fun _ => c) = PowerSeries.C c := by
  ext n
  rw [taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_const]

lemma taylorPS_id : taylorPS (fun x : ℝ => x) = X := by
  ext n
  rw [taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [iteratedDeriv_succ']
    | succ n =>
      rw [if_neg (by omega), iteratedDeriv_succ', iteratedDeriv_succ']
      have h1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := by ext x; simp
      rw [h1]
      have h2 : deriv (fun _ : ℝ => (1 : ℝ)) = (0 : ℝ → ℝ) := by ext x; simp
      rw [h2, iteratedDeriv_const_zero]; simp

lemma taylorPS_add {g h : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) :
    taylorPS (fun x => g x + h x) = taylorPS g + taylorPS h := by
  ext n
  simp only [taylorPS, map_add, PowerSeries.coeff_mk]
  change iteratedDeriv n (g + h) 0 / (n.factorial : ℝ) = _
  rw [iteratedDeriv_add (hg.contDiffAt.of_le le_top) (hh.contDiffAt.of_le le_top), add_div]

lemma taylorPS_sub {g h : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) :
    taylorPS (fun x => g x - h x) = taylorPS g - taylorPS h := by
  ext n
  simp only [taylorPS, map_sub, PowerSeries.coeff_mk]
  change iteratedDeriv n (g - h) 0 / (n.factorial : ℝ) = _
  rw [iteratedDeriv_sub (hg.contDiffAt.of_le le_top) (hh.contDiffAt.of_le le_top), sub_div]

lemma taylorPS_neg {g : ℝ → ℝ} :
    taylorPS (fun x => -g x) = -taylorPS g := by
  ext n
  simp only [taylorPS, map_neg, PowerSeries.coeff_mk]
  change iteratedDeriv n (-g) 0 / (n.factorial : ℝ) = _
  rw [iteratedDeriv_neg, neg_div]

lemma taylorPS_mul {g h : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) :
    taylorPS (fun x => g x * h x) = taylorPS g * taylorPS h := by
  ext n
  simp only [taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change iteratedDeriv n (g * h) 0 / (n.factorial : ℝ) = _
  rw [iteratedDeriv_mul (hg.contDiffAt.of_le le_top) (hh.contDiffAt.of_le le_top), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfni : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hfn, hfi, hfni]
  rw [← hch]; ring

lemma taylorPS_pow {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (k : ℕ) :
    taylorPS (fun x => g x ^ k) = taylorPS g ^ k := by
  induction k with
  | zero => simpa using taylorPS_const (1 : ℝ)
  | succ k ih =>
    have hpow : (fun x => g x ^ (k + 1)) = fun x => g x ^ k * g x := by ext x; rw [pow_succ]
    rw [hpow, taylorPS_mul (g := fun x => g x ^ k) (hg.pow k) hg, ih, pow_succ]

lemma taylorPS_const_mul {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (c : ℝ) :
    taylorPS (fun x => c * g x) = PowerSeries.C c * taylorPS g := by
  rw [taylorPS_mul analyticAt_const hg, taylorPS_const]

lemma eventuallyEq_of_taylorPS_eq {g h : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) (heq : taylorPS g = taylorPS h) :
    g =ᶠ[nhds 0] h := by
  have hp1 := hg.hasFPowerSeriesAt
  have hp2 := hh.hasFPowerSeriesAt
  have hser : (FormalMultilinearSeries.ofScalars ℝ fun n => iteratedDeriv n g 0 / (n.factorial : ℝ)) =
      FormalMultilinearSeries.ofScalars ℝ fun n => iteratedDeriv n h 0 / (n.factorial : ℝ) := by
    congr 1; ext n
    have := congrArg (coeff n) heq
    simpa [taylorPS] using this
  rw [hser] at hp1
  obtain ⟨r₁, hr₁⟩ := hp1
  obtain ⟨r₂, hr₂⟩ := hp2
  have hmin : (0 : ENNReal) < min r₁ r₂ := lt_min hr₁.r_pos hr₂.r_pos
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hmin] with x hx
  have hx1 : x ∈ Metric.eball (0 : ℝ) r₁ := Metric.eball_subset_eball (min_le_left _ _) hx
  have hx2 : x ∈ Metric.eball (0 : ℝ) r₂ := Metric.eball_subset_eball (min_le_right _ _) hx
  have hs1 := hr₁.hasSum hx1
  have hs2 := hr₂.hasSum hx2
  simpa using hs1.unique hs2

/-- For a convergent power series `f(x) = ∑' k, a k * x^k`, `f` is analytic on `(-R, R)`
    and `taylorPS (f ∘ u) = subst (taylorPS u) (mk a)` whenever `u 0 = 0` and `u` is analytic at `0`. -/
lemma powerSeries_analyticOnNhd_and_taylorPS {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ r, 0 ≤ r → r < R → Summable fun n => ‖a n‖ * r ^ n) :
    AnalyticOnNhd ℝ (fun x => ∑' n, a n * x ^ n) (Set.Ioo (-R) R) ∧
    ∀ {u : ℝ → ℝ}, AnalyticAt ℝ u 0 → u 0 = 0 →
      taylorPS (fun s => ∑' n, a n * u s ^ n) = PowerSeries.subst (taylorPS u) (PowerSeries.mk a) := by
  -- Build HasFPowerSeriesOnBall at 0 with radius ENNReal.ofReal R
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    have hr_ne : r ≠ ⊤ := ne_top_of_lt hr
    have hlt : r.toReal < R := ENNReal.toReal_lt_of_lt_ofReal hr
    have hnn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
    have hsm : Summable fun n => ‖p n‖ * r.toReal ^ n := by
      have hnorm : ∀ n, ‖p n‖ = ‖a n‖ := fun n => by
        simp [p, FormalMultilinearSeries.ofScalars_norm]
      simp_rw [hnorm]; exact hsumm r.toReal hnn hlt
    have hsm_nn : Summable fun n => ‖p n‖ * (r.toNNReal : ℝ) ^ n := hsm
    have hle := p.le_radius_of_summable_norm hsm_nn
    simpa [ENNReal.coe_toNNReal hr_ne] using hle
  have hfps : HasFPowerSeriesOnBall (fun x => ∑' n, a n * x ^ n) p 0 (ENNReal.ofReal R) :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.mpr hR
      hasSum := fun {y} hy => by
        rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, Real.enorm_eq_ofReal_abs] at hy
        have hylt : |y| < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hy
        have hsm : Summable fun n => a n * y ^ n := by
          apply Summable.of_norm
          have h := hsumm |y| (abs_nonneg y) hylt
          simpa [norm_mul, norm_pow, Real.norm_eq_abs] using h
        have heq : (fun n => p n (fun _ => y)) = (fun n => a n * y ^ n) := by
          ext n; simp [p, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
        rw [heq, zero_add]
        exact hsm.hasSum }
  have han : AnalyticOnNhd ℝ (fun x => ∑' n, a n * x ^ n) (Set.Ioo (-R) R) := by
    intro x hx
    have hball : x ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal R) := by
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, Real.enorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (abs_lt.mpr ⟨hx.1, hx.2⟩)
    exact hfps.analyticAt_of_mem hball
  refine ⟨han, fun {u} hu hu0 => ?_⟩
  -- For each n, truncate f(x) = (∑_{k ≤ n} a_k x^k) + x^(n+1) * r_n(x)
  ext n
  have hu_t0 : constantCoeff (taylorPS u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, taylorPS, PowerSeries.coeff_mk]; simp [hu0]
  rw [coeff_subst_eq_sum hu_t0]
  -- Define shifted tail function g_tail x = ∑' m, a (n + 1 + m) * x^m, analytic on (-R, R)
  have htail_summ : ∀ r, 0 ≤ r → r < R → Summable fun m => ‖a (n + 1 + m)‖ * r ^ m := by
    intro r hr0 hrR
    by_cases hr : r = 0
    · subst hr
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      have hm0 : m ≠ 0 := by simpa using hm
      simp [zero_pow hm0]
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have h1 := (hsumm r hr0 hrR).comp_injective (add_right_injective (n + 1))
      have h2 := h1.mul_right ((r ^ (n + 1))⁻¹)
      refine h2.congr fun m => ?_
      simp only [Function.comp_apply, pow_add]
      field_simp [(pow_pos hrpos (n + 1)).ne']
  let pTail : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun m => a (n + 1 + m))
  have hrad_tail : ENNReal.ofReal R ≤ pTail.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    have hr_ne : r ≠ ⊤ := ne_top_of_lt hr
    have hlt : r.toReal < R := ENNReal.toReal_lt_of_lt_ofReal hr
    have hsm : Summable fun m => ‖pTail m‖ * (r.toNNReal : ℝ) ^ m := by
      have hnorm : ∀ m, ‖pTail m‖ = ‖a (n + 1 + m)‖ := fun m => by
        simp [pTail, FormalMultilinearSeries.ofScalars_norm]
      simp_rw [hnorm]
      exact htail_summ r.toReal ENNReal.toReal_nonneg hlt
    simpa [ENNReal.coe_toNNReal hr_ne] using pTail.le_radius_of_summable_norm hsm
  have htail_an : AnalyticAt ℝ (fun x => ∑' m, a (n + 1 + m) * x ^ m) 0 := by
    refine ⟨pTail, ENNReal.ofReal R, ⟨hrad_tail, ENNReal.ofReal_pos.mpr hR, fun {y} hy => ?_⟩⟩
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, Real.enorm_eq_ofReal_abs] at hy
    have hylt : |y| < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hy
    have hsm : Summable fun m => a (n + 1 + m) * y ^ m :=
      Summable.of_norm (by simpa [norm_mul, norm_pow, Real.norm_eq_abs] using htail_summ |y| (abs_nonneg y) hylt)
    have heq : (fun m => pTail m (fun _ => y)) = (fun m => a (n + 1 + m) * y ^ m) := by
      ext m; simp [pTail, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
    rw [heq, zero_add]
    exact hsm.hasSum
  -- On a neighborhood of 0, f(u s) = (∑_{d ≤ n} a d * u s ^ d) + u s ^ (n + 1) * tail(u s)
  have hdecomp : (fun s => ∑' k, a k * u s ^ k) =ᶠ[nhds 0]
      (fun s => (∑ d ∈ Finset.range (n + 1), a d * u s ^ d) +
        u s ^ (n + 1) * (∑' m, a (n + 1 + m) * u s ^ m)) := by
    have hu_small : ∀ᶠ s in nhds 0, |u s| < R := by
      have hcont : ContinuousAt u 0 := hu.continuousAt
      have hmem : Set.Ioo (-R) R ∈ nhds (u 0) := by rw [hu0]; exact Ioo_mem_nhds (by linarith) hR
      filter_upwards [hcont hmem] with s hs using abs_lt.mpr hs
    filter_upwards [hu_small] with s hs
    have hsm : Summable fun k => a k * u s ^ k :=
      Summable.of_norm (by simpa [norm_mul, norm_pow, Real.norm_eq_abs] using hsumm |u s| (abs_nonneg _) hs)
    rw [← hsm.sum_add_tsum_nat_add (n + 1)]
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr; intro m
    rw [pow_add]; ring
  have hiter_eq : iteratedDeriv n (fun s => ∑' k, a k * u s ^ k) 0 =
      iteratedDeriv n (fun s => (∑ d ∈ Finset.range (n + 1), a d * u s ^ d) +
        u s ^ (n + 1) * (∑' m, a (n + 1 + m) * u s ^ m)) 0 :=
    hdecomp.iteratedDeriv_eq n
  have hsum_an : AnalyticAt ℝ (fun s => ∑ d ∈ Finset.range (n + 1), a d * u s ^ d) 0 :=
    Finset.analyticAt_fun_sum _ fun d _ => analyticAt_const.mul (hu.fun_pow d)
  have htail_u : AnalyticAt ℝ (fun s => ∑' m, a (n + 1 + m) * u s ^ m) 0 := by
    have h1 : AnalyticAt ℝ (fun x => ∑' m, a (n + 1 + m) * x ^ m) (u 0) := by rwa [hu0]
    exact h1.comp hu
  have htail_u_an : AnalyticAt ℝ (fun s => u s ^ (n + 1) * (∑' m, a (n + 1 + m) * u s ^ m)) 0 :=
    (hu.fun_pow (n + 1)).mul htail_u
  -- Show coeff n of taylorPS (u^(n+1) * tail(u)) is 0!
  have htail_zero : coeff n (taylorPS (fun s => u s ^ (n + 1) * (∑' m, a (n + 1 + m) * u s ^ m))) = 0 := by
    rw [taylorPS_mul (hu.fun_pow (n + 1)) htail_u, taylorPS_pow hu]
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero; intro p hp
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hu_t0 (n + 1) p.1 (by omega), zero_mul]
  -- Show coeff n of taylorPS (∑_{d ≤ n} a d * u^d) = ∑_{d ≤ n} a d * coeff n (taylorPS u ^ d)
  have hpoly_coeff : coeff n (taylorPS (fun s => ∑ d ∈ Finset.range (n + 1), a d * u s ^ d)) =
      ∑ d ∈ Finset.range (n + 1), a d * coeff n (taylorPS u ^ d) := by
    have hgen : ∀ m : ℕ, taylorPS (fun s => ∑ d ∈ Finset.range m, a d * u s ^ d) =
        ∑ d ∈ Finset.range m, PowerSeries.C (a d) * taylorPS u ^ d := by
      intro m
      induction m with
      | zero => simpa using taylorPS_const (0 : ℝ)
      | succ m ihm =>
        have hfun : (fun s => ∑ d ∈ Finset.range (m + 1), a d * u s ^ d) =
            (fun s => (∑ d ∈ Finset.range m, a d * u s ^ d) + a m * u s ^ m) := by
          ext s; exact Finset.sum_range_succ _ m
        have hm_an : AnalyticAt ℝ (fun s => ∑ d ∈ Finset.range m, a d * u s ^ d) 0 :=
          Finset.analyticAt_fun_sum _ fun d _ => analyticAt_const.mul (hu.fun_pow d)
        have hterm_an : AnalyticAt ℝ (fun s => a m * u s ^ m) 0 :=
          analyticAt_const.mul (hu.fun_pow m)
        rw [hfun, taylorPS_add hm_an hterm_an, ihm,
            taylorPS_const_mul (hu.fun_pow m), taylorPS_pow hu, Finset.sum_range_succ]
    rw [hgen (n + 1), map_sum]
    apply Finset.sum_congr rfl; intro d _; simp
  -- Combine!
  have hadd := congrArg (coeff n) (taylorPS_add hsum_an htail_u_an)
  rw [map_add, hpoly_coeff, htail_zero, add_zero, taylorPS, PowerSeries.coeff_mk] at hadd
  rw [taylorPS, PowerSeries.coeff_mk, hiter_eq, hadd]
  exact Finset.sum_congr rfl fun d _ => by simp

/-- Uniqueness of formal power series `P` with `coeff 0 P = 0` solving
    `-P^2 + 3(1-X)^2 P + X(1-X)^3 = 0`. -/
lemma eq_of_pQuad_eq {P₁ P₂ : PowerSeries ℝ}
    (h10 : coeff 0 P₁ = 0) (h20 : coeff 0 P₂ = 0)
    (h1 : -P₁ ^ 2 + 3 * (1 - X) ^ 2 * P₁ + X * (1 - X) ^ 3 = 0)
    (h2 : -P₂ ^ 2 + 3 * (1 - X) ^ 2 * P₂ + X * (1 - X) ^ 3 = 0) :
    P₁ = P₂ := by
  have hfac : (P₁ - P₂) * (3 * (1 - X) ^ 2 - (P₁ + P₂)) = 0 := by linear_combination h1 - h2
  have hne : 3 * (1 - X) ^ 2 - (P₁ + P₂) ≠ 0 := by
    intro h0
    have hc := congrArg (coeff 0) h0
    have h3C : (3 : PowerSeries ℝ) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
    rw [h3C] at hc
    simp only [map_sub, map_add, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_one,
      PowerSeries.coeff_X, PowerSeries.coeff_zero_C, h10, h20, map_zero] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

/-- Main real-analytic functional equation: on `{s ∈ (-0.2, 0.4) | |uFn s| < R}`,
    `tFn s * f (uFn s) = uFn s`. -/
theorem analytic_functional_eq {A : PowerSeries ℚ} (hA : IsA A) {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ r, 0 ≤ r → r < R → Summable fun n => ‖((coeff n A : ℚ) : ℝ)‖ * r ^ n)
    {s₁ s₂ : ℝ} (hs1 : -0.2 < s₁) (hs2 : s₂ < 0.4) (h0 : 0 ∈ Set.Ioo s₁ s₂)
    (hbound : ∀ s ∈ Set.Ioo s₁ s₂, |uFn s| < R) :
    ∀ s ∈ Set.Ioo s₁ s₂, tFn s * (∑' n, ((coeff n A : ℚ) : ℝ) * uFn s ^ n) = uFn s := by
  let aR : ℕ → ℝ := fun n => ((coeff n A : ℚ) : ℝ)
  let f : ℝ → ℝ := fun x => ∑' n, aR n * x ^ n
  obtain ⟨hf_an, hcomp_taylor⟩ := powerSeries_analyticOnNhd_and_taylorPS hR hsumm
  obtain ⟨P_s, T_s, U_s, hPs0, hE1s, hTs, hUs_rel, hUs0, hUs_eq⟩ := formal_parametrization hA
  -- Match taylorPS pFn = P_s, taylorPS tFn = T_s, taylorPS uFn = U_s
  have hp_an0 : AnalyticAt ℝ pFn 0 := analyticOnNhd_pFn 0 ⟨by norm_num, by norm_num⟩
  have ht_an0 : AnalyticAt ℝ tFn 0 := analyticOnNhd_tFn 0 ⟨by norm_num, by norm_num⟩
  have hu_an0 : AnalyticAt ℝ uFn 0 := analyticOnNhd_uFn 0 ⟨by norm_num, by norm_num⟩
  have h1ms_an : AnalyticAt ℝ (fun x : ℝ => 1 - x) 0 := analyticAt_const.sub analyticAt_id
  have hp_quad_ev : (fun s => -pFn s ^ 2 + 3 * (1 - s) ^ 2 * pFn s + s * (1 - s) ^ 3) =ᶠ[nhds 0] 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 0.4)] with s hs using pFn_quad s hs.le
  have htp_quad : -(taylorPS pFn) ^ 2 + 3 * (1 - X) ^ 2 * taylorPS pFn + X * (1 - X) ^ 3 = 0 := by
    have h0 : taylorPS (fun s => -pFn s ^ 2 + 3 * (1 - s) ^ 2 * pFn s + s * (1 - s) ^ 3) = 0 := by
      ext n; simp only [taylorPS, PowerSeries.coeff_mk, map_zero]
      rw [hp_quad_ev.iteratedDeriv_eq n]; simp [iteratedDeriv_const_zero]
    have ha1 : AnalyticAt ℝ (fun s : ℝ => -pFn s ^ 2) 0 := (hp_an0.fun_pow 2).fun_neg
    have ha2 : AnalyticAt ℝ (fun s : ℝ => 3 * (1 - s) ^ 2 * pFn s) 0 :=
      (analyticAt_const.fun_mul (h1ms_an.fun_pow 2)).fun_mul hp_an0
    have ha3 : AnalyticAt ℝ (fun s : ℝ => s * (1 - s) ^ 3) 0 := analyticAt_id.fun_mul (h1ms_an.fun_pow 3)
    have h1 : taylorPS (fun s => -pFn s ^ 2 + 3 * (1 - s) ^ 2 * pFn s + s * (1 - s) ^ 3) =
        -(taylorPS pFn) ^ 2 + 3 * (1 - X) ^ 2 * taylorPS pFn + X * (1 - X) ^ 3 := by
      rw [taylorPS_add (ha1.fun_add ha2) ha3,
          taylorPS_add ha1 ha2,
          taylorPS_neg (g := fun s => pFn s ^ 2), taylorPS_pow hp_an0 2,
          taylorPS_mul (analyticAt_const.fun_mul (h1ms_an.fun_pow 2)) hp_an0,
          taylorPS_const_mul (h1ms_an.fun_pow 2) 3,
          taylorPS_mul (g := fun s : ℝ => s) analyticAt_id (h1ms_an.fun_pow 3),
          taylorPS_pow h1ms_an 2, taylorPS_pow h1ms_an 3,
          taylorPS_sub (g := fun _ => (1 : ℝ)) (h := fun s => s) analyticAt_const analyticAt_id,
          taylorPS_const, taylorPS_id]
      have h3C : PowerSeries.C (3 : ℝ) = (3 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 3
      rw [h3C, map_one]
    rw [← h1]; exact h0
  have htp0 : coeff 0 (taylorPS pFn) = 0 := by simp [taylorPS, pFn_zero]
  have htp_eq : taylorPS pFn = P_s := eq_of_pQuad_eq htp0 hPs0 htp_quad hE1s
  have htt_eq : taylorPS tFn = T_s := by
    have hfun : tFn = fun s => s * (1 - s) ^ 3 * (3 - 2 * s) + (1 - s) ^ 2 * (8 - 5 * s) * pFn s := rfl
    have ha32 : AnalyticAt ℝ (fun s : ℝ => 3 - 2 * s) 0 :=
      analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)
    have ha85 : AnalyticAt ℝ (fun s : ℝ => 8 - 5 * s) 0 :=
      analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)
    have ht1 : AnalyticAt ℝ (fun s : ℝ => s * (1 - s) ^ 3) 0 := analyticAt_id.fun_mul (h1ms_an.fun_pow 3)
    have ht2 : AnalyticAt ℝ (fun s : ℝ => (1 - s) ^ 2 * (8 - 5 * s)) 0 := (h1ms_an.fun_pow 2).fun_mul ha85
    rw [hfun,
        taylorPS_add (ht1.fun_mul ha32) (ht2.fun_mul hp_an0),
        taylorPS_mul ht1 ha32,
        taylorPS_mul (g := fun s : ℝ => s) analyticAt_id (h1ms_an.fun_pow 3),
        taylorPS_mul ht2 hp_an0,
        taylorPS_mul (h1ms_an.fun_pow 2) ha85,
        taylorPS_pow h1ms_an 3, taylorPS_pow h1ms_an 2,
        taylorPS_sub (g := fun _ => (1 : ℝ)) (h := fun s => s) analyticAt_const analyticAt_id,
        taylorPS_sub (g := fun _ => (3 : ℝ)) (h := fun s => 2 * s) analyticAt_const (analyticAt_const.fun_mul analyticAt_id),
        taylorPS_sub (g := fun _ => (8 : ℝ)) (h := fun s => 5 * s) analyticAt_const (analyticAt_const.fun_mul analyticAt_id),
        taylorPS_const_mul (g := fun s : ℝ => s) analyticAt_id 2,
        taylorPS_const_mul (g := fun s : ℝ => s) analyticAt_id 5,
        taylorPS_const, taylorPS_const, taylorPS_const, taylorPS_id, htp_eq]
    have h2C : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
    have h3C : PowerSeries.C (3 : ℝ) = (3 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 3
    have h5C : PowerSeries.C (5 : ℝ) = (5 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 5
    have h8C : PowerSeries.C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 8
    rw [h2C, h3C, h5C, h8C, map_one, ← hTs]
  have htu_eq : taylorPS uFn = U_s := by
    have hmul_ev : (fun s => uFn s * uDen s) =ᶠ[nhds 0] (fun s => pFn s * (1 - s + pFn s)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-0.2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 0.4)] with s hs
      unfold uFn; exact div_mul_cancel₀ _ (uDen_neg s hs.1.le hs.2.le).ne
    have hden_an : AnalyticAt ℝ uDen 0 :=
      (analyticAt_const.mul hp_an0).sub (h1ms_an.add (analyticAt_id.pow 2))
    have hrel_t : taylorPS uFn * (2 * P_s - (1 - X + X ^ 2)) = P_s * (1 - X + P_s) := by
      have h1 : taylorPS (fun s => uFn s * uDen s) = taylorPS (fun s => pFn s * (1 - s + pFn s)) := by
        ext n; simp only [taylorPS, PowerSeries.coeff_mk]; rw [hmul_ev.iteratedDeriv_eq n]
      have h1mp_an : AnalyticAt ℝ (fun s => 1 - s + pFn s) 0 := h1ms_an.add hp_an0
      rw [taylorPS_mul hu_an0 hden_an, taylorPS_mul hp_an0 h1mp_an] at h1
      have hden_t : taylorPS uDen = 2 * P_s - (1 - X + X ^ 2) := by
        unfold uDen
        have hq_an : AnalyticAt ℝ (fun s : ℝ => 1 - s + s ^ 2) 0 := h1ms_an.add (analyticAt_id.pow 2)
        rw [taylorPS_sub (g := fun s => 2 * pFn s) (analyticAt_const.mul hp_an0) hq_an,
            taylorPS_const_mul hp_an0 2,
            taylorPS_add h1ms_an (g := fun s : ℝ => 1 - s) (h := fun s : ℝ => s ^ 2) (analyticAt_id.pow 2),
            taylorPS_sub (g := fun _ => (1 : ℝ)) (h := fun s => s) analyticAt_const analyticAt_id,
            taylorPS_pow (g := fun s : ℝ => s) analyticAt_id 2,
            taylorPS_const, taylorPS_id, htp_eq]
        have h2C : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
        rw [h2C, map_one]
      have hrhs_t : taylorPS (fun s => 1 - s + pFn s) = 1 - X + P_s := by
        rw [taylorPS_add h1ms_an hp_an0,
            taylorPS_sub (g := fun _ => (1 : ℝ)) (h := fun s => s) analyticAt_const analyticAt_id,
            taylorPS_const, taylorPS_id, htp_eq, map_one]
      rw [hden_t, hrhs_t, htp_eq] at h1
      exact h1
    have hdiff : (taylorPS uFn - U_s) * (2 * P_s - (1 - X + X ^ 2)) = 0 := by
      linear_combination hrel_t - hUs_rel
    have hne : 2 * P_s - (1 - X + X ^ 2) ≠ 0 := by
      intro h0
      have hc := congrArg (coeff 0) h0
      simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
        pow_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hPs0, map_zero] at hc
      norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  -- Now compare taylorPS (fun s => tFn s * f (uFn s)) with taylorPS uFn!
  have hf_u_an0 : AnalyticAt ℝ (fun s => f (uFn s)) 0 :=
    (hf_an (uFn 0) (by rw [uFn_zero]; exact ⟨by linarith, hR⟩)).comp hu_an0
  have hLHS_taylor : taylorPS (fun s => tFn s * f (uFn s)) = taylorPS uFn := by
    rw [taylorPS_mul ht_an0 hf_u_an0, htt_eq, hcomp_taylor hu_an0 uFn_zero, htu_eq]
    have hAmap : PowerSeries.mk aR = A.map (algebraMap ℚ ℝ) := by
      ext n; simp [aR]
    rw [hAmap, ← hUs_eq]
  have hev : (fun s => tFn s * f (uFn s)) =ᶠ[nhds 0] uFn :=
    eventuallyEq_of_taylorPS_eq (ht_an0.mul hf_u_an0) hu_an0 hLHS_taylor
  -- AnalyticOnNhd on Set.Ioo s₁ s₂
  have hsub : Set.Ioo s₁ s₂ ⊆ Set.Ioo (-0.2) 0.4 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hAn1 : AnalyticOnNhd ℝ (fun s => tFn s * f (uFn s)) (Set.Ioo s₁ s₂) := by
    intro s hs
    have hts := analyticOnNhd_tFn s (hsub hs)
    have hus := analyticOnNhd_uFn s (hsub hs)
    have hfs := hf_an (uFn s) (abs_lt.mp (hbound s hs))
    exact hts.mul (hfs.comp hus)
  have hAn2 : AnalyticOnNhd ℝ uFn (Set.Ioo s₁ s₂) :=
    analyticOnNhd_uFn.mono hsub
  exact hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 isPreconnected_Ioo h0 hev

/-! ## Section 5: Asymptotic Consequences (`f` Continuous at `±R`, `f'` Blows Up) -/

lemma summable_mul_pow_of_asymp {a : ℕ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hasym : Asymptotics.IsEquivalent atTop a (fun n : ℕ => c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2))) :
    ∀ r : ℝ, 0 ≤ r → |d| * r ≤ 1 → Summable fun n : ℕ => ‖a n‖ * r ^ n := by
  intro r hr0 hdr
  have hev : ∀ᶠ n : ℕ in atTop, ‖‖a n‖ * r ^ n‖ ≤ 2 * c * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    have h1 := hasym.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
    have htri : ‖a n‖ ≤ 2 * ‖c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)‖ := by
      dsimp only [Pi.sub_apply] at hn
      have := norm_sub_norm_le (a n) (c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2))
      linarith
    rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hrpow_pos.le,
        Real.norm_eq_abs] at htri
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))]
    have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hr0 n)
    have hpow_le : |d| ^ n * r ^ n ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (abs_nonneg d) hr0) hdr
    calc ‖a n‖ * r ^ n
        ≤ 2 * (c * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) * r ^ n := hmul
      _ = 2 * c * (|d| ^ n * r ^ n) * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by ring
      _ ≤ 2 * c * 1 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hrpow_pos.le)
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 2 * c * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by ring
  have hp : Summable fun n : ℕ => 2 * c * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (2 * c)
  exact Summable.of_norm_bounded_eventually hp (Nat.cofinite_eq_atTop.symm ▸ hev)

/-- Termwise derivative of `f(x) = ∑' n, a n * x^n` on `(-R, R)`. -/
lemma hasDerivAt_powerSeries_real {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ r, 0 ≤ r → r < R → Summable fun n => ‖a n‖ * r ^ n)
    {x : ℝ} (hx : |x| < R) :
    HasDerivAt (fun y => ∑' n : ℕ, a n * y ^ n) (∑' n : ℕ, (n : ℝ) * a n * x ^ (n - 1)) x := by
  -- Pick r ∈ (|x|, R) and r2 ∈ (r, R) as opaque variables so kernel whnf stays instant!
  obtain ⟨r, hxr, hrR⟩ : ∃ r : ℝ, |x| < r ∧ r < R := ⟨(|x| + R) / 2, by linarith, by linarith⟩
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  obtain ⟨r2, hrr2, hr2R⟩ : ∃ r2 : ℝ, r < r2 ∧ r2 < R := ⟨(r + R) / 2, by linarith, by linarith⟩
  have hM_summ : Summable fun n : ℕ => (n : ℝ) * ‖a n‖ * r ^ (n - 1) := by
    have hq_lt : r / r2 < 1 := (div_lt_one (by linarith)).mpr hrr2
    have hq_nn : 0 ≤ r / r2 := div_nonneg hr0.le (by linarith)
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (r / r2) ^ n) atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one hq_nn hq_lt
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
    have hbase := (hsumm r2 (by linarith) hr2R).mul_left (1 / r)
    refine Summable.of_norm_bounded_eventually hbase (Nat.cofinite_eq_atTop.symm ▸ ?_)
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hbd : (n : ℝ) * (r / r2) ^ n ≤ 1 := by
      have h := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
    have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg (norm_nonneg (a n)) (pow_nonneg (by linarith : (0 : ℝ) ≤ r2) n))
    have hcalc : ‖a n‖ * r2 ^ n * ((n : ℝ) * (r / r2) ^ n) = (n : ℝ) * ‖a n‖ * r ^ n := by
      have hr2ne : r2 ^ n ≠ 0 := pow_ne_zero n (by linarith : r2 ≠ 0)
      rw [div_pow r r2 n]
      calc ‖a n‖ * r2 ^ n * ((n : ℝ) * (r ^ n / r2 ^ n))
          = (n : ℝ) * ‖a n‖ * (r ^ n * (r2 ^ n / r2 ^ n)) := by ring
        _ = (n : ℝ) * ‖a n‖ * r ^ n := by rw [div_self hr2ne, mul_one]
    rw [hcalc, hpow] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul hr0.le
    refine le_trans (le_of_eq ?_) (le_trans hdiv (le_of_eq ?_))
    · field_simp [hr0.ne']
    · ring
  have h0_summ : Summable fun n : ℕ => a n * (0 : ℝ) ^ n := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  exact hasDerivAt_tsum_of_isPreconnected (g := fun n y => a n * y ^ n)
    (g' := fun n y => (n : ℝ) * a n * y ^ (n - 1)) (t := Set.Ioo (-r) r) (y₀ := 0)
    hM_summ isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      have hEq : a n * ((n : ℝ) * y ^ (n - 1)) = (n : ℝ) * a n * y ^ (n - 1) := by ring
      exact hEq ▸ (hasDerivAt_pow n y).const_mul (a n))
    (fun n y hy => by
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have hyle : |y| ≤ r := (abs_lt.mpr hy).le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyle _) (by positivity))
    ⟨by linarith, hr0⟩ h0_summ (abs_lt.mp hxr)

/-- Continuity of `f(x) = ∑' n, a n * x^n` on `[-R, R]` when `∑ ‖a n‖ * R^n < ∞`. -/
lemma continuousOn_powerSeries_Icc {a : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hSR : Summable fun n => ‖a n‖ * R ^ n) :
    ContinuousOn (fun x => ∑' n, a n * x ^ n) (Set.Icc (-R) R) := by
  have hcont : Continuous fun x : Set.Icc (-R) R => ∑' n, a n * (x : ℝ) ^ n := by
    apply continuous_tsum (fun n => continuous_const.mul (continuous_subtype_val.pow n)) hSR
    intro n x
    change ‖a n * (x : ℝ) ^ n‖ ≤ ‖a n‖ * R ^ n
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    have hxle : |(x : ℝ)| ≤ R := abs_le.mpr x.2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxle n) (abs_nonneg (a n))
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

/-- If `a_n ~ c * d^n / n^(3/2)` with `c > 0` and `d ≠ 0`, then `|f'(x)|` is unbounded as
    `x → (1/d)` from inside `(-1/|d|, 1/|d|)`. -/
lemma deriv_unbounded_at_singularity {a : ℕ → ℝ} {c d : ℝ} (hc : 0 < c) (hd : d ≠ 0)
    (hasym : Asymptotics.IsEquivalent atTop a (fun n : ℕ => c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)))
    (B : ℝ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / |d|),
      B < |∑' n : ℕ, (n : ℝ) * a n * (if 0 < d then r else -r) ^ (n - 1)| := by
  set R := 1 / |d|
  have hR : 0 < R := div_pos one_pos (abs_pos.mpr hd)
  -- Eventually a n * (sgn d)^n ≥ (c/2) * |d|^n / n^(3/2)
  let sgn : ℝ := if 0 < d then 1 else -1
  have hsgn_mul : sgn * d = |d| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h
      have hneg : d < 0 := lt_of_le_of_ne h hd
      rw [abs_of_neg hneg]; ring
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hlow_ev : ∀ᶠ n : ℕ in atTop,
      (c / 2) * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2) ≤ sgn ^ n * a n := by
    have h1 := hasym.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrp : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
    have hmul : ‖sgn ^ n * (a n - c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2))‖ ≤
        (1 / 2) * ‖c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)‖ := by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, hsgn_abs, one_pow, one_mul]; exact hn
    have hnorm : ‖c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)‖ = c * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg hc.le,
          Real.norm_of_nonneg hrp.le, Real.norm_eq_abs]
    have hprod : sgn ^ n * (c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) =
        c * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [mul_div_assoc', ← mul_assoc, mul_comm (sgn ^ n), mul_assoc, ← mul_pow, hsgn_mul]
    rw [mul_sub, hprod, hnorm, Real.norm_eq_abs] at hmul
    have hlow1 := (abs_le.mp hmul).1
    have heq1 : (c / 2) * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2) =
        c * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2) * (c * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
      ring
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlow_ev
  set N1 := max N₀ 1
  -- Since ∑_{n ≥ N1} 1 / √n diverges, pick M ≥ N1 so that (c / (4 * R)) * ∑_{n=N1}^{M-1} 1/√n > |B| + tail_prefix + 1
  have hdiv : ¬ Summable (fun n : ℕ => ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
    rw [Real.summable_nat_rpow_inv]; norm_num
  have hprefix_bd : ∃ P : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) R,
      |∑ n ∈ Finset.range N1, (n : ℝ) * a n * (sgn * r) ^ (n - 1)| ≤ P := by
    refine ⟨∑ n ∈ Finset.range N1, (n : ℝ) * |a n| * R ^ (n - 1), fun r hr => ?_⟩
    calc |∑ n ∈ Finset.range N1, (n : ℝ) * a n * (sgn * r) ^ (n - 1)|
        ≤ ∑ n ∈ Finset.range N1, |(n : ℝ) * a n * (sgn * r) ^ (n - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N1, (n : ℝ) * |a n| * R ^ (n - 1) := by
          apply Finset.sum_le_sum; intro n _
          rw [abs_mul, abs_mul, abs_pow, abs_mul, hsgn_abs, one_mul,
              abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hr.1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le _) (by positivity)
  obtain ⟨P, hP⟩ := hprefix_bd
  -- Choose M > N1 such that ∑_{n ∈ Ico N1 M} (c/2) * |d| / √n > 2 * (|B| + P + 1)
  have hbig_sum : ∃ M : ℕ, N1 < M ∧
      2 * (|B| + P + 1) < ∑ n ∈ Finset.Ico N1 M, (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    have hnot : ¬ Summable (fun n : ℕ => (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
      intro hs
      have := hs.mul_left (((c / 2) * |d|)⁻¹)
      have hne : (c / 2) * |d| ≠ 0 := mul_ne_zero (by positivity) (abs_pos.mpr hd).ne'
      apply hdiv
      exact this.congr fun n => by field_simp [hne]
    have hnn : ∀ n : ℕ, 0 ≤ (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := fun n => by positivity
    have hnot_bdd : ¬ BddAbove (Set.range fun M : ℕ =>
        ∑ n ∈ Finset.range M, (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
      intro hb
      obtain ⟨U, hU⟩ := hb
      exact hnot (summable_of_sum_range_le (c := U) hnn (fun n => hU ⟨n, rfl⟩))
    rw [not_bddAbove_iff] at hnot_bdd
    obtain ⟨_, ⟨M, rfl⟩, hMgt⟩ := hnot_bdd (2 * (|B| + P + 1) +
      ∑ n ∈ Finset.range N1, (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹)
    dsimp only at hMgt
    by_cases hMN : N1 < M
    · refine ⟨M, hMN, ?_⟩
      have hU : Finset.range M = Finset.range N1 ∪ Finset.Ico N1 M := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD : Disjoint (Finset.range N1) (Finset.Ico N1 M) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hU, Finset.sum_union hD] at hMgt
      linarith
    · exfalso
      have hle : ∑ n ∈ Finset.range M, (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
          ∑ n ∈ Finset.range N1, (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => hnn _)
      have hPnn : 0 ≤ P := le_trans (abs_nonneg _) (hP (R / 2) ⟨by linarith, by linarith⟩)
      linarith [abs_nonneg B]
  obtain ⟨M, hMN1, hMsum⟩ := hbig_sum
  -- Pick r ∈ (0, R) close enough to R that (|d| * r)^(M - 1) ≥ 1 / 2!
  have hlim_pow : Tendsto (fun t : ℝ => t ^ (M - 1)) (nhds 1) (nhds 1) := by
    simpa using (continuous_pow (M - 1)).continuousAt.tendsto (x := (1 : ℝ))
  have hmem : Set.Ioi (1 / 2 : ℝ) ∈ nhds (1 : ℝ) := Ioi_mem_nhds (by norm_num)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hlim_pow hmem)
  set θ := max (1 / 2 : ℝ) (1 - δ / 2)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hθ_pow : (1 / 2 : ℝ) < θ ^ (M - 1) := by
    apply hδ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · have : 1 - δ / 2 ≤ θ := le_max_right _ _; linarith
    · linarith
  set r := θ * R
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) R := ⟨mul_pos hθ0 hR, by nlinarith⟩
  refine ⟨r, hr_mem, ?_⟩
  have harg : (if 0 < d then r else -r) = sgn * r := by dsimp [sgn]; split_ifs <;> ring
  rw [harg]
  -- Summability of the derivative series at r < R
  have hsumm_r : Summable fun n : ℕ => (n : ℝ) * a n * (sgn * r) ^ (n - 1) := by
    have hbase := summable_mul_pow_of_asymp hc hasym
    -- Derive summability directly via ratio to (r + R) / 2
    set r2 := (r + R) / 2
    have hrr2 : r < r2 := by dsimp [r2]; linarith [hr_mem.2]
    have hr2R : r2 < R := by dsimp [r2]; linarith [hr_mem.2]
    have hq_lt : r / r2 < 1 := (div_lt_one (by linarith [hr_mem.1])).mpr hrr2
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (r / r2) ^ n) atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr_mem.1.le (by linarith [hr_mem.1])) hq_lt
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
    have hsum2 := (hbase r2 (by linarith [hr_mem.1]) (by
      have : |d| * R = 1 := mul_one_div_cancel (abs_pos.mpr hd).ne'
      nlinarith [abs_pos.mpr hd])).mul_left (1 / r)
    refine Summable.of_norm_bounded_eventually hsum2 (Nat.cofinite_eq_atTop.symm ▸ ?_)
    filter_upwards [Filter.eventually_ge_atTop (max K 1)] with n hn
    have hnK : K ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hbd : (n : ℝ) * (r / r2) ^ n ≤ 1 := by
      have h := hK n hnK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, hsgn_abs, one_mul,
      abs_of_pos hr_mem.1, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have hpow : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
    have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg (norm_nonneg (a n)) (pow_nonneg (by linarith [hr_mem.1] : (0 : ℝ) ≤ r2) n))
    have hcalc : ‖a n‖ * r2 ^ n * ((n : ℝ) * (r / r2) ^ n) = (n : ℝ) * ‖a n‖ * r ^ n := by
      have hr2ne : r2 ^ n ≠ 0 := pow_ne_zero n (by linarith [hr_mem.1] : r2 ≠ 0)
      rw [div_pow r r2 n]
      calc ‖a n‖ * r2 ^ n * ((n : ℝ) * (r ^ n / r2 ^ n))
          = (n : ℝ) * ‖a n‖ * (r ^ n * (r2 ^ n / r2 ^ n)) := by ring
        _ = (n : ℝ) * ‖a n‖ * r ^ n := by rw [div_self hr2ne, mul_one]
    rw [hcalc, hpow] at hmul
    have hdiv2 := div_le_div_of_nonneg_right hmul hr_mem.1.le
    refine le_trans (le_of_eq ?_) (le_trans hdiv2 (le_of_eq ?_))
    · rw [Real.norm_eq_abs]; field_simp [hr_mem.1.ne']
    · rw [Real.norm_eq_abs]; ring
  -- Multiply the tsum by sgn (which preserves |·|!) so all terms n ≥ N1 are ≥ 0!
  have habs_sgn : |∑' n : ℕ, (n : ℝ) * a n * (sgn * r) ^ (n - 1)| =
      |∑' n : ℕ, sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1))| := by
    rw [tsum_mul_left, abs_mul, hsgn_abs, one_mul]
  rw [habs_sgn]
  have hsumm_s := hsumm_r.mul_left sgn
  rw [← hsumm_s.sum_add_tsum_nat_add N1]
  -- Lower bound the tail ∑' k, term (N1 + k) ≥ ∑_{n ∈ Ico N1 M} (c/4)*|d|/√n > |B| + P + 1
  have hterm_ge : ∀ n : ℕ, N1 ≤ n →
      (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * θ ^ (n - 1) ≤
        sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1)) := by
    intro n hn
    have hlow := hN₀ n (le_trans (le_max_left _ _) hn)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1)) =
        (n : ℝ) * (sgn ^ n * a n) * r ^ (n - 1) := by
      rw [mul_pow, show sgn ^ n = sgn * sgn ^ (n - 1) by rw [← pow_succ', show n - 1 + 1 = n by omega]]
      ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hlow hnpos.le
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_mem.1.le (n - 1))
    refine le_trans (le_of_eq ?_) h2
    have hpow_d : |d| ^ n * r ^ (n - 1) = |d| * θ ^ (n - 1) := by
      have hdR : |d| * R = 1 := mul_one_div_cancel (abs_pos.mpr hd).ne'
      calc |d| ^ n * r ^ (n - 1)
          = |d| * (|d| ^ (n - 1) * (θ * R) ^ (n - 1)) := by
            rw [show |d| ^ n = |d| * |d| ^ (n - 1) by rw [← pow_succ', show n - 1 + 1 = n by omega]]
            ring
        _ = |d| * ((|d| * R) * θ) ^ (n - 1) := by rw [← mul_pow]; congr 2; ring
        _ = |d| * θ ^ (n - 1) := by rw [hdR, one_mul]
    have hrpow : (n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one]
      rw [h32]; field_simp [hnpos.ne', (Real.rpow_pos_of_pos hnpos _).ne']
    calc (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * θ ^ (n - 1)
        = (c / 2) * (|d| * θ ^ (n - 1)) * ((n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by rw [hrpow]; ring
      _ = (n : ℝ) * (c / 2 * |d| ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) * r ^ (n - 1) := by
          rw [← hpow_d]; ring
  have htail_ge : |B| + P + 1 < ∑' k : ℕ, sgn * (((N1 + k : ℕ) : ℝ) * a (N1 + k) * (sgn * r) ^ (N1 + k - 1)) := by
    have hsumm_shift := hsumm_s.comp_injective (add_right_injective N1)
    have hnn_shift : ∀ k, 0 ≤ sgn * (((N1 + k : ℕ) : ℝ) * a (N1 + k) * (sgn * r) ^ (N1 + k - 1)) := by
      intro k
      exact le_trans (by positivity) (hterm_ge (N1 + k) (Nat.le_add_right N1 k))
    have hpart := hsumm_shift.sum_le_tsum (Finset.range (M - N1)) (fun k _ => hnn_shift k)
    have hIco : ∑ k ∈ Finset.range (M - N1),
          sgn * (((N1 + k : ℕ) : ℝ) * a (N1 + k) * (sgn * r) ^ (N1 + k - 1)) =
        ∑ n ∈ Finset.Ico N1 M, sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1)) := by
      refine Finset.sum_bij (fun k _ => N1 + k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro n hn
        have hn' := Finset.mem_Ico.mp hn
        refine ⟨n - N1, ?_, by omega⟩
        simp only [Finset.mem_range]; omega
      · intro _ _; rfl
    have hge_ico : (1 / 2 : ℝ) * ∑ n ∈ Finset.Ico N1 M, (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
        ∑ n ∈ Finset.Ico N1 M, sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro n hn
      have hn1 : N1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnM : n - 1 ≤ M - 1 := by have := (Finset.mem_Ico.mp hn).2; omega
      have hθ_n : (1 / 2 : ℝ) ≤ θ ^ (n - 1) :=
        le_trans hθ_pow.le (pow_le_pow_of_le_one hθ0.le hθ1.le hnM)
      calc (1 / 2 : ℝ) * ((c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹)
          = (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (1 / 2) := by ring
        _ ≤ (c / 2) * |d| * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * θ ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hθ_n (by positivity)
        _ ≤ sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1)) := hterm_ge n hn1
    linarith [hIco ▸ hpart]
  have hpre_le : |∑ n ∈ Finset.range N1, sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1))| ≤ P := by
    rw [← Finset.mul_sum, abs_mul, hsgn_abs, one_mul]
    exact hP r hr_mem
  have hpre_neg : -P ≤ ∑ n ∈ Finset.range N1, sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1)) :=
    (abs_le.mp hpre_le).1
  have htail_comm : (∑' k : ℕ, sgn * (((N1 + k : ℕ) : ℝ) * a (N1 + k) * (sgn * r) ^ (N1 + k - 1))) =
      ∑' i : ℕ, sgn * (((i + N1 : ℕ) : ℝ) * a (i + N1) * (sgn * r) ^ (i + N1 - 1)) := by
    apply tsum_congr; intro k; rw [add_comm]
  rw [htail_comm] at htail_ge
  have hpos_tot : B < (∑ n ∈ Finset.range N1, sgn * ((n : ℝ) * a n * (sgn * r) ^ (n - 1))) +
      ∑' i : ℕ, sgn * (((i + N1 : ℕ) : ℝ) * a (i + N1) * (sgn * r) ^ (i + N1 - 1)) := by
    linarith [le_abs_self B]
  exact lt_of_lt_of_le hpos_tot (le_abs_self _)

/-! ## Section 6: Determining `d = 1 / uFn sStar`, Algebraic Elimination, and `IsGreatest` -/

lemma continuousAt_tFn'_and_uFn' (s : ℝ) (hs1 : -0.2 < s) (hs2 : s < 0.4) :
    ContinuousAt tFn' s ∧ ContinuousAt uFn' s := by
  have hp_c : ContinuousAt pFn s := (analyticOnNhd_pFn s ⟨hs1, hs2⟩).continuousAt
  have hr_c : ContinuousAt radFn s := (hasDerivAt_radFn s hs2).continuousAt
  have hp'_c : ContinuousAt pFn' s := by
    unfold pFn'
    exact (((continuousAt_const.mul hp_c).sub continuousAt_const |>.add
      (continuousAt_const.mul continuousAt_id) |>.sub
      (continuousAt_const.mul (continuousAt_id.pow 2)))).div hr_c (radFn_pos s hs2.le).ne'
  have h1ms : ContinuousAt (fun x : ℝ => 1 - x) s := continuousAt_const.sub continuousAt_id
  have ht'_c : ContinuousAt tFn' s := by
    unfold tFn'
    exact ((((h1ms.pow 3).mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).sub
      (((continuousAt_const.mul continuousAt_id).mul (h1ms.pow 2)).mul
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))).sub
      ((continuousAt_const.mul continuousAt_id).mul (h1ms.pow 3))).add
      ((((((continuousAt_const.mul h1ms).mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).sub
        (continuousAt_const.mul (h1ms.pow 2))).mul hp_c)).add
        (((h1ms.pow 2).mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).mul hp'_c))
  have hu'_c : ContinuousAt uFn' s := by
    unfold uFn'
    have hden_c : ContinuousAt uDen s :=
      (continuousAt_const.mul hp_c).sub ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.pow 2))
    exact ((((hp'_c.mul ((continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul hp_c))).sub hp_c).mul hden_c).sub
      ((hp_c.mul ((continuousAt_const.sub continuousAt_id).add hp_c)).mul
        (((continuousAt_const.mul hp'_c).add continuousAt_const).sub (continuousAt_const.mul continuousAt_id)))).div
      (hden_c.pow 2) (pow_ne_zero 2 (uDen_neg s hs1.le hs2.le).ne)
  exact ⟨ht'_c, hu'_c⟩

set_option maxHeartbeats 600000 in
lemma d_eq_inv_uFn_sStar {A : PowerSeries ℚ} {c d : ℝ} (hA : IsA A) (hc : 0 < c)
    (hasym : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((coeff n A : ℚ) : ℝ))
      (fun n : ℕ => c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)))
    {sStar : ℝ} (hs1 : 0.3082 < sStar) (hs2 : sStar < 0.3083) (hP7 : P7Poly sStar = 0)
    (hP7_neg : ∀ s ∈ Set.Icc (-0.2 : ℝ) sStar, s < sStar → P7Poly s < 0) :
    d = 1 / uFn sStar := by
  let aR : ℕ → ℝ := fun n => ((coeff n A : ℚ) : ℝ)
  let f : ℝ → ℝ := fun x => ∑' n, aR n * x ^ n
  have hu_star_pos : 0 < uFn sStar := lt_trans (by norm_num) (uFn_bounds_near_sStar sStar hs1.le hs2.le).1
  have hu_strict : StrictMonoOn uFn (Set.Icc (-0.15) sStar) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-0.15) sStar)
    · exact fun s hs => (hasDerivAt_uFn s (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_uFn s (by linarith [hs.1]) (by linarith [hs.2])).deriv]
      exact uFn'_sign_pos s (by linarith [hs.1]) (by linarith [hs.2])
        (hP7_neg s ⟨by linarith [hs.1], hs.2.le⟩ hs.2)
  have hu_cont : ContinuousOn uFn (Set.Icc (-0.15) sStar) :=
    fun s hs => (hasDerivAt_uFn s (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt
  -- Step 1: Rule out |d| < 1 / uFn sStar (which includes d = 0!)
  have hge_abs : 1 / uFn sStar ≤ |d| := by
    by_contra hlt
    push Not at hlt
    -- Pick R > uFn sStar with |d| * R ≤ 1
    have hexR : ∃ R : ℝ, uFn sStar < R ∧ |d| * R ≤ 1 := by
      by_cases hd0 : d = 0
      · exact ⟨uFn sStar + 1, by linarith, by simp [hd0]⟩
      · have hpos : 0 < |d| := abs_pos.mpr hd0
        have hltR : uFn sStar < 1 / |d| := by
          rw [lt_div_iff₀ hpos]; rw [lt_div_iff₀ hu_star_pos] at hlt; linarith
        exact ⟨1 / |d|, hltR, by rw [mul_one_div_cancel hpos.ne']⟩
    obtain ⟨R, hRu, hdR⟩ := hexR
    have hRpos : 0 < R := lt_trans hu_star_pos hRu
    have hsumm : ∀ r, 0 ≤ r → r < R → Summable fun n => ‖aR n‖ * r ^ n := fun r hr0 hrR =>
      summable_mul_pow_of_asymp hc hasym r hr0 (le_trans (mul_le_mul_of_nonneg_left hrR.le (abs_nonneg d)) hdR)
    -- Pick δ > 0 so sStar + δ < 0.35 and ∀ s ∈ (-0.01, sStar + δ), |uFn s| < R
    have hu_cont_star : ContinuousAt uFn sStar :=
      (hasDerivAt_uFn sStar (by linarith) (by linarith)).continuousAt
    have hnear : ∀ᶠ s in nhds sStar, |uFn s| < R :=
      hu_cont_star (Ioo_mem_nhds (by linarith) hRu) |> Filter.Eventually.mono <| fun s hs => abs_lt.mpr hs
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnear
    set s2 := min 0.35 (sStar + δ / 2)
    have hsStar_lt : sStar < s2 := lt_min (by linarith) (by linarith)
    -- Also for s ∈ (-0.01, sStar], |uFn s| ≤ max |uFn (-0.01)| (uFn sStar) < R
    have hneg_small : ∀ᶠ s in nhds (0 : ℝ), |uFn s| < R := by
      have hc0 : ContinuousAt uFn 0 := (hasDerivAt_uFn 0 (by norm_num) (by norm_num)).continuousAt
      have hmem : Set.Ioo (-R) R ∈ nhds (uFn 0) := by rw [uFn_zero]; exact Ioo_mem_nhds (by linarith) hRpos
      filter_upwards [hc0 hmem] with s hs using abs_lt.mpr hs
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hneg_small
    set s1 := -(min 0.1 (ε / 2))
    have hs1_neg : s1 < 0 := by dsimp [s1]; linarith [lt_min (by norm_num : (0 : ℝ) < 0.1) (by linarith : 0 < ε / 2)]
    have hbound : ∀ s ∈ Set.Ioo s1 s2, |uFn s| < R := by
      intro s hs
      by_cases hle : s ≤ sStar
      · by_cases h0 : 0 ≤ s
        · have hu0 : 0 ≤ uFn s := by
            rw [← uFn_zero]; exact hu_strict.monotoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, hle⟩ h0
          have hu_le : uFn s ≤ uFn sStar :=
            hu_strict.monotoneOn ⟨by linarith, hle⟩ ⟨by linarith, le_rfl⟩ hle
          rw [abs_of_nonneg hu0]; exact lt_of_le_of_lt hu_le hRu
        · apply hε
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
          have : -(ε / 2) ≤ s1 := by dsimp [s1]; linarith [min_le_right (0.1 : ℝ) (ε / 2)]
          linarith [hs.1]
      · apply hδ
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : s2 ≤ sStar + δ / 2 := min_le_right _ _
        linarith [hs.2]
    have hfunEq := analytic_functional_eq hA hRpos hsumm (s₁ := s1) (s₂ := s2)
      (by dsimp [s1]; linarith [min_le_left (0.1 : ℝ) (ε / 2)]) (by dsimp [s2]; linarith [min_le_left (0.35 : ℝ) (sStar + δ / 2)])
      ⟨hs1_neg, by linarith⟩ hbound
    -- Differentiate tFn s * f (uFn s) = uFn s at sStar!
    have hev_star : (fun s => tFn s * f (uFn s)) =ᶠ[nhds sStar] uFn := by
      filter_upwards [Ioo_mem_nhds (by linarith : s1 < sStar) hsStar_lt] with s hs using hfunEq s hs
    have hdu := hasDerivAt_uFn sStar (by linarith) (by linarith)
    have hdt := hasDerivAt_tFn sStar (by linarith : sStar < 0.4)
    have hdf := hasDerivAt_powerSeries_real hRpos hsumm (by rw [abs_of_pos hu_star_pos]; exact hRu)
    have hdlhs := hdt.mul (hdf.comp sStar hdu)
    have hd_eq : tFn' sStar * f (uFn sStar) +
        tFn sStar * ((∑' n : ℕ, (n : ℝ) * aR n * uFn sStar ^ (n - 1)) * uFn' sStar) = uFn' sStar :=
      (hdlhs.congr_of_eventuallyEq hev_star.symm).unique hdu
    have hu'0 : uFn' sStar = 0 := (uFn'_eq_zero_of_P7 sStar (by linarith) (by linarith) hP7).1
    rw [hu'0, mul_zero, mul_zero, add_zero] at hd_eq
    have ht_pos : 0 < tFn sStar := tFn_pos_of_pos sStar (by linarith) (by linarith)
    have hf_val : tFn sStar * f (uFn sStar) = uFn sStar := hfunEq sStar ⟨by linarith, hsStar_lt⟩
    have hf_pos : 0 < f (uFn sStar) := by nlinarith
    have ht'_neg : tFn' sStar < 0 := tFn'_neg_near_sStar sStar (by linarith) (by linarith)
    nlinarith
  have hd_ne : d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hge_abs
    linarith [div_pos one_pos hu_star_pos]
  set R := 1 / |d|
  have hR_pos : 0 < R := div_pos one_pos (abs_pos.mpr hd_ne)
  have hR_le : R ≤ uFn sStar := by
    rw [show R = 1 / |d| from rfl, div_le_iff₀ (abs_pos.mpr hd_ne)]
    rw [div_le_iff₀ hu_star_pos] at hge_abs; linarith
  have hsumm_le : ∀ r, 0 ≤ r → r ≤ R → Summable fun n => ‖aR n‖ * r ^ n := fun r hr0 hrR =>
    summable_mul_pow_of_asymp hc hasym r hr0 (by
      have : |d| * R = 1 := mul_one_div_cancel (abs_pos.mpr hd_ne).ne'
      nlinarith [abs_pos.mpr hd_ne])
  have hsumm_lt : ∀ r, 0 ≤ r → r < R → Summable fun n => ‖aR n‖ * r ^ n :=
    fun r hr0 hrR => hsumm_le r hr0 hrR.le
  have hf_cont : ContinuousOn f (Set.Icc (-R) R) :=
    continuousOn_powerSeries_Icc hR_pos.le (hsumm_le R hR_pos.le le_rfl)
  -- Step 2: Rule out d < 0 using s_R ∈ (-0.15, 0) where uFn s_R = -R!
  have hd_pos : 0 < d := by
    by_contra hd_le
    push Not at hd_le
    have hd_neg : d < 0 := lt_of_le_of_ne hd_le hd_ne
    -- Since uFn (-0.15) < -0.06 < -uFn sStar ≤ -R < 0 = uFn 0, IVT gives sR ∈ (-0.15, 0) with uFn sR = -R
    have hu_neg : uFn (-0.15) < -R := by
      have h1 := uFn_neg_point_lt
      have h2 := (uFn_bounds_near_sStar sStar hs1.le hs2.le).2
      linarith
    have hmem : -R ∈ Set.Icc (uFn (-0.15)) (uFn 0) := by rw [uFn_zero]; exact ⟨hu_neg.le, by linarith⟩
    obtain ⟨sR, hsR_Icc, hu_sR⟩ := intermediate_value_Icc (by norm_num : (-0.15 : ℝ) ≤ 0)
      (hu_cont.mono (Set.Icc_subset_Icc_right (by linarith))) hmem
    have hsR_gt : -0.15 < sR := lt_of_le_of_ne hsR_Icc.1 (fun h => by rw [← h] at hu_sR; linarith)
    have hsR_lt : sR < 0 := lt_of_le_of_ne hsR_Icc.2 (fun h => by rw [h, uFn_zero] at hu_sR; linarith)
    -- Also find sPos > 0 such that ∀ s ∈ (sR, sPos), |uFn s| < R
    have hnear0 : ∀ᶠ s in nhds (0 : ℝ), |uFn s| < R := by
      have hc0 : ContinuousAt uFn 0 := (hasDerivAt_uFn 0 (by norm_num) (by norm_num)).continuousAt
      have hm : Set.Ioo (-R) R ∈ nhds (uFn 0) := by rw [uFn_zero]; exact Ioo_mem_nhds (by linarith) hR_pos
      filter_upwards [hc0 hm] with s hs using abs_lt.mpr hs
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hnear0
    set sPos := min 0.1 (ε / 2)
    have hsPos_pos : 0 < sPos := lt_min (by norm_num) (by linarith)
    have hbound : ∀ s ∈ Set.Ioo sR sPos, |uFn s| < R := by
      intro s hs
      by_cases h0 : s ≤ 0
      · have hgt : -R < uFn s := by
          rw [← hu_sR]; exact hu_strict ⟨hsR_Icc.1, by linarith⟩ ⟨by linarith [hs.1], by linarith⟩ hs.1
        have hle : uFn s ≤ 0 := by
          rw [← uFn_zero]; exact hu_strict.monotoneOn ⟨by linarith [hs.1], by linarith⟩ ⟨by norm_num, by linarith⟩ h0
        exact abs_lt.mpr ⟨hgt, by linarith⟩
      · apply hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        have : sPos ≤ ε / 2 := min_le_right _ _
        linarith [hs.2]
    have hfunEq := analytic_functional_eq hA hR_pos hsumm_lt (s₁ := sR) (s₂ := sPos)
      (by linarith) (by dsimp [sPos]; linarith [min_le_left (0.1 : ℝ) (ε / 2)])
      ⟨hsR_lt, hsPos_pos⟩ hbound
    -- On (sR, 0), f'(uFn s) = (uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s), which is bounded near sR!
    have hlim_rhs : Tendsto (fun s => (uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s))
        (nhdsWithin sR (Set.Ioi sR))
        (nhds ((uFn' sR - tFn' sR * f (-R)) / (tFn sR * uFn' sR))) := by
      have ht_c : ContinuousAt tFn sR := (hasDerivAt_tFn sR (by linarith)).continuousAt
      have hu_c : ContinuousAt uFn sR := (hasDerivAt_uFn sR (by linarith) (by linarith)).continuousAt
      obtain ⟨ht'_c, hu'_c⟩ := continuousAt_tFn'_and_uFn' sR (by linarith) (by linarith)
      have hfu_c : Tendsto (fun s => f (uFn s)) (nhdsWithin sR (Set.Ioi sR)) (nhds (f (-R))) := by
        have h1 : ContinuousWithinAt f (Set.Icc (-R) R) (-R) := hf_cont (-R) ⟨le_rfl, by linarith⟩
        refine h1.tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hu_sR ▸ hu_c.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hsR_lt] with s hs
        exact ⟨(abs_lt.mp (hbound s ⟨hs.1, by linarith [hs.2]⟩)).1.le,
               (abs_lt.mp (hbound s ⟨hs.1, by linarith [hs.2]⟩)).2.le⟩
      have hden_ne : tFn sR * uFn' sR ≠ 0 :=
        mul_ne_zero (tFn_neg_of_neg sR (by linarith) hsR_lt).ne
          (uFn'_sign_pos sR (by linarith) (by linarith) (hP7_neg sR ⟨by linarith, by linarith⟩ (by linarith))).ne'
      exact (hu'_c.tendsto.mono_left nhdsWithin_le_nhds |>.sub
        ((ht'_c.tendsto.mono_left nhdsWithin_le_nhds).mul hfu_c)).div
        ((ht_c.tendsto.mono_left nhdsWithin_le_nhds).mul (hu'_c.tendsto.mono_left nhdsWithin_le_nhds))
        hden_ne
    -- Hence there exists B and δ > 0 such that ∀ s ∈ (sR, sR + δ), |f'(uFn s)| ≤ B!
    set L := (uFn' sR - tFn' sR * f (-R)) / (tFn sR * uFn' sR)
    have hbd_ev : ∀ᶠ s in nhdsWithin sR (Set.Ioi sR),
        |(uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s)| ≤ |L| + 1 := by
      filter_upwards [hlim_rhs (Metric.ball_mem_nhds L one_pos)] with s hs
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub ((uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s)) L
      linarith
    -- Extract a concrete open interval (sR, sMid) where |f'(uFn s)| ≤ |L| + 1
    rw [eventually_nhdsWithin_iff] at hbd_ev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hbd_ev
    set sMid := min 0 (sR + δ / 2)
    have hsR_lt_mid : sR < sMid := lt_min hsR_lt (by linarith)
    have hsMid_le0 : sMid ≤ 0 := min_le_left _ _
    have hcomp_bd : ∃ B : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) R,
        |∑' n : ℕ, (n : ℝ) * aR n * (-r) ^ (n - 1)| ≤ B := by
      -- On [-R, uFn sMid], use |L| + 1; on [uFn sMid, 0], continuous derivative on compact set!
      have huMid_neg : uFn sMid ≤ 0 := by
        rw [← uFn_zero]; exact hu_strict.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ hsMid_le0
      have huMid_gt : -R < uFn sMid := by
        rw [← hu_sR]; exact hu_strict ⟨hsR_Icc.1, by linarith⟩ ⟨by linarith, by linarith⟩ hsR_lt_mid
      -- Derivative on compact [uFn sMid, 0] ⊂ (-R, R) is continuous (since f is analytic on (-R, R))!
      have hAn_f : AnalyticOnNhd ℝ f (Set.Ioo (-R) R) :=
        (powerSeries_analyticOnNhd_and_taylorPS hR_pos hsumm_lt).1
      have hderiv_cont : ContinuousOn (deriv f) (Set.Icc (uFn sMid) 0) :=
        (hAn_f.deriv.continuousOn).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
      refine ⟨max (|L| + 1) M_mid, fun r hr => ?_⟩
      have hfx := hasDerivAt_powerSeries_real hR_pos hsumm_lt (x := -r) (by rw [abs_neg, abs_of_pos hr.1]; exact hr.2)
      rw [← hfx.deriv]
      by_cases hle : uFn sMid ≤ -r
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM_mid (-r) ⟨hle, by linarith [hr.1]⟩) (le_max_right _ _)
      · push Not at hle
        -- -r ∈ (-R, uFn sMid) = (uFn sR, uFn sMid), so by IVT ∃ s ∈ (sR, sMid) with uFn s = -r!
        have hm2 : -r ∈ Set.Icc (uFn sR) (uFn sMid) := ⟨by rw [hu_sR]; linarith [hr.2], hle.le⟩
        obtain ⟨s, hsIcc, hus⟩ := intermediate_value_Icc hsR_lt_mid.le
          (hu_cont.mono (Set.Icc_subset_Icc hsR_Icc.1 (by linarith [min_le_left (0 : ℝ) (sR + δ / 2)]))) hm2
        have hs_gt : sR < s := lt_of_le_of_ne hsIcc.1 (fun h => by rw [← h, hu_sR] at hus; linarith [hr.2])
        have hs_lt : s < sMid := lt_of_le_of_ne hsIcc.2 (fun h => by rw [h] at hus; linarith)
        have hev_s : (fun y => tFn y * f (uFn y)) =ᶠ[nhds s] uFn := by
          filter_upwards [Ioo_mem_nhds hs_gt (lt_trans hs_lt (lt_of_le_of_lt (min_le_left _ _) hsPos_pos))] with y hy
          exact hfunEq y hy
        have hdu := hasDerivAt_uFn s (by linarith [hsR_gt]) (by linarith [min_le_left (0 : ℝ) (sR + δ / 2)])
        have hdt := hasDerivAt_tFn s (by linarith [min_le_left (0 : ℝ) (sR + δ / 2)])
        have hdf := hasDerivAt_powerSeries_real hR_pos hsumm_lt (x := uFn s)
          (by rw [hus, abs_neg, abs_of_pos hr.1]; exact hr.2)
        have hd_eq : tFn' s * f (uFn s) + tFn s * (deriv f (uFn s) * uFn' s) = uFn' s := by
          have := ((hdt.mul (hdf.comp s hdu)).congr_of_eventuallyEq hev_s.symm).unique hdu
          rwa [← hdf.deriv] at this
        have ht_ne : tFn s ≠ 0 := (tFn_neg_of_neg s (by linarith [hsR_gt]) (lt_of_lt_of_le hs_lt (min_le_left _ _))).ne
        have hu'_ne : uFn' s ≠ 0 :=
          (uFn'_sign_pos s (by linarith [hsR_gt]) (by linarith [min_le_left (0 : ℝ) (sR + δ / 2)])
            (hP7_neg s ⟨by linarith [hsR_gt], by linarith [min_le_left (0 : ℝ) (sR + δ / 2)]⟩
              (by linarith [min_le_left (0 : ℝ) (sR + δ / 2)]))).ne'
        have hderiv_eq : deriv f (-r) = (uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s) := by
          rw [← hus, eq_div_iff (mul_ne_zero ht_ne hu'_ne)]
          linarith
        rw [hderiv_eq]
        have hs_ball : s ∈ Metric.ball sR δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          linarith [min_le_right (0 : ℝ) (sR + δ / 2)]
        exact le_trans (hδ hs_ball hs_gt) (le_max_left _ _)
    obtain ⟨B, hB⟩ := hcomp_bd
    obtain ⟨r, hr, hgt⟩ := deriv_unbounded_at_singularity hc hd_ne hasym B
    rw [if_neg (not_lt.mpr hd_neg.le)] at hgt
    linarith [hB r hr]
  -- Step 3: Rule out d > 1 / uFn sStar (i.e. R < uFn sStar) using sR ∈ (0, sStar) with uFn sR = R!
  have hR_eq : R = uFn sStar := by
    by_contra hne
    have hR_lt : R < uFn sStar := lt_of_le_of_ne hR_le hne
    have hmem : R ∈ Set.Icc (uFn 0) (uFn sStar) := by rw [uFn_zero]; exact ⟨hR_pos.le, hR_lt.le⟩
    obtain ⟨sR, hsR_Icc, hu_sR⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ sStar)
      (hu_cont.mono (Set.Icc_subset_Icc_left (by norm_num))) hmem
    have hsR_gt : 0 < sR := lt_of_le_of_ne hsR_Icc.1 (fun h => by rw [← h, uFn_zero] at hu_sR; linarith)
    have hsR_lt : sR < sStar := lt_of_le_of_ne hsR_Icc.2 (fun h => by rw [h] at hu_sR; linarith)
    -- Find sNeg < 0 so that ∀ s ∈ (sNeg, sR), |uFn s| < R
    have hnear0 : ∀ᶠ s in nhds (0 : ℝ), |uFn s| < R := by
      have hc0 : ContinuousAt uFn 0 := (hasDerivAt_uFn 0 (by norm_num) (by norm_num)).continuousAt
      have hm : Set.Ioo (-R) R ∈ nhds (uFn 0) := by rw [uFn_zero]; exact Ioo_mem_nhds (by linarith) hR_pos
      filter_upwards [hc0 hm] with s hs using abs_lt.mpr hs
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hnear0
    set sNeg := -(min 0.1 (ε / 2))
    have hsNeg_neg : sNeg < 0 := by dsimp [sNeg]; linarith [lt_min (by norm_num : (0 : ℝ) < 0.1) (by linarith : 0 < ε / 2)]
    have hbound : ∀ s ∈ Set.Ioo sNeg sR, |uFn s| < R := by
      intro s hs
      by_cases h0 : 0 ≤ s
      · have hnn : 0 ≤ uFn s := by
          rw [← uFn_zero]; exact hu_strict.monotoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith [hs.2]⟩ h0
        have hlt : uFn s < R := by
          rw [← hu_sR]; exact hu_strict ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, hsR_lt.le⟩ hs.2
        rw [abs_of_nonneg hnn]; exact hlt
      · apply hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
        have : -(ε / 2) ≤ sNeg := by dsimp [sNeg]; linarith [min_le_right (0.1 : ℝ) (ε / 2)]
        linarith [hs.1]
    have hfunEq := analytic_functional_eq hA hR_pos hsumm_lt (s₁ := sNeg) (s₂ := sR)
      (by dsimp [sNeg]; linarith [min_le_left (0.1 : ℝ) (ε / 2)]) (by linarith)
      ⟨hsNeg_neg, hsR_gt⟩ hbound
    -- Same continuity & boundedness of (uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s) as s → sR⁻!
    have hlim_rhs : Tendsto (fun s => (uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s))
        (nhdsWithin sR (Set.Iio sR))
        (nhds ((uFn' sR - tFn' sR * f R) / (tFn sR * uFn' sR))) := by
      have ht_c : ContinuousAt tFn sR := (hasDerivAt_tFn sR (by linarith)).continuousAt
      have hu_c : ContinuousAt uFn sR := (hasDerivAt_uFn sR (by linarith) (by linarith)).continuousAt
      obtain ⟨ht'_c, hu'_c⟩ := continuousAt_tFn'_and_uFn' sR (by linarith) (by linarith)
      have hfu_c : Tendsto (fun s => f (uFn s)) (nhdsWithin sR (Set.Iio sR)) (nhds (f R)) := by
        have h1 : ContinuousWithinAt f (Set.Icc (-R) R) R := hf_cont R ⟨by linarith, le_rfl⟩
        refine h1.tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hu_sR ▸ hu_c.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hsR_gt] with s hs
        exact ⟨(abs_lt.mp (hbound s ⟨by linarith [hs.1], hs.2⟩)).1.le,
               (abs_lt.mp (hbound s ⟨by linarith [hs.1], hs.2⟩)).2.le⟩
      have hden_ne : tFn sR * uFn' sR ≠ 0 :=
        mul_ne_zero (tFn_pos_of_pos sR hsR_gt (by linarith)).ne'
          (uFn'_sign_pos sR (by linarith) (by linarith) (hP7_neg sR ⟨by linarith, hsR_lt.le⟩ hsR_lt)).ne'
      exact (hu'_c.tendsto.mono_left nhdsWithin_le_nhds |>.sub
        ((ht'_c.tendsto.mono_left nhdsWithin_le_nhds).mul hfu_c)).div
        ((ht_c.tendsto.mono_left nhdsWithin_le_nhds).mul (hu'_c.tendsto.mono_left nhdsWithin_le_nhds))
        hden_ne
    set L := (uFn' sR - tFn' sR * f R) / (tFn sR * uFn' sR)
    have hbd_ev : ∀ᶠ s in nhdsWithin sR (Set.Iio sR),
        |(uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s)| ≤ |L| + 1 := by
      filter_upwards [hlim_rhs (Metric.ball_mem_nhds L one_pos)] with s hs
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub ((uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s)) L
      linarith
    rw [eventually_nhdsWithin_iff] at hbd_ev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hbd_ev
    set sMid := max 0 (sR - δ / 2)
    have hmid_lt_sR : sMid < sR := max_lt hsR_gt (by linarith)
    have hcomp_bd : ∃ B : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) R,
        |∑' n : ℕ, (n : ℝ) * aR n * r ^ (n - 1)| ≤ B := by
      have huMid_nn : 0 ≤ uFn sMid := by
        rw [← uFn_zero]; exact hu_strict.monotoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith [le_max_left (0 : ℝ) (sR - δ / 2)], by linarith⟩ (le_max_left _ _)
      have huMid_lt : uFn sMid < R := by
        rw [← hu_sR]; exact hu_strict ⟨by linarith [le_max_left (0 : ℝ) (sR - δ / 2)], by linarith⟩ ⟨by linarith, hsR_lt.le⟩ hmid_lt_sR
      have hAn_f : AnalyticOnNhd ℝ f (Set.Ioo (-R) R) :=
        (powerSeries_analyticOnNhd_and_taylorPS hR_pos hsumm_lt).1
      have hderiv_cont : ContinuousOn (deriv f) (Set.Icc 0 (uFn sMid)) :=
        (hAn_f.deriv.continuousOn).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
      refine ⟨max (|L| + 1) M_mid, fun r hr => ?_⟩
      have hfx := hasDerivAt_powerSeries_real hR_pos hsumm_lt (x := r) (by rw [abs_of_pos hr.1]; exact hr.2)
      rw [← hfx.deriv]
      by_cases hle : r ≤ uFn sMid
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM_mid r ⟨hr.1.le, hle⟩) (le_max_right _ _)
      · push Not at hle
        have hm2 : r ∈ Set.Icc (uFn sMid) (uFn sR) := ⟨hle.le, by rw [hu_sR]; exact hr.2.le⟩
        obtain ⟨s, hsIcc, hus⟩ := intermediate_value_Icc hmid_lt_sR.le
          (hu_cont.mono (Set.Icc_subset_Icc (by linarith [le_max_left (0 : ℝ) (sR - δ / 2)]) hsR_lt.le)) hm2
        have hs_gt : sMid < s := lt_of_le_of_ne hsIcc.1 (fun h => by rw [← h] at hus; linarith)
        have hs_lt : s < sR := lt_of_le_of_ne hsIcc.2 (fun h => by rw [h, hu_sR] at hus; linarith [hr.2])
        have hev_s : (fun y => tFn y * f (uFn y)) =ᶠ[nhds s] uFn := by
          filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le hsNeg_neg (le_trans (le_max_left _ _) hs_gt.le)) hs_lt] with y hy
          exact hfunEq y hy
        have hdu := hasDerivAt_uFn s (by linarith [le_max_left (0 : ℝ) (sR - δ / 2), hs_gt]) (by linarith)
        have hdt := hasDerivAt_tFn s (by linarith)
        have hdf := hasDerivAt_powerSeries_real hR_pos hsumm_lt (x := uFn s)
          (by rw [hus, abs_of_pos hr.1]; exact hr.2)
        have hd_eq : tFn' s * f (uFn s) + tFn s * (deriv f (uFn s) * uFn' s) = uFn' s := by
          have := ((hdt.mul (hdf.comp s hdu)).congr_of_eventuallyEq hev_s.symm).unique hdu
          rwa [← hdf.deriv] at this
        have ht_ne : tFn s ≠ 0 :=
          (tFn_pos_of_pos s (lt_of_le_of_lt (le_max_left _ _) hs_gt) (by linarith)).ne'
        have hu'_ne : uFn' s ≠ 0 :=
          (uFn'_sign_pos s (by linarith [le_max_left (0 : ℝ) (sR - δ / 2), hs_gt]) (by linarith)
            (hP7_neg s ⟨by linarith [le_max_left (0 : ℝ) (sR - δ / 2), hs_gt], by linarith⟩ (by linarith))).ne'
        have hderiv_eq : deriv f r = (uFn' s - tFn' s * f (uFn s)) / (tFn s * uFn' s) := by
          rw [← hus, eq_div_iff (mul_ne_zero ht_ne hu'_ne)]
          linarith
        rw [hderiv_eq]
        have hs_ball : s ∈ Metric.ball sR δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith [le_max_right (0 : ℝ) (sR - δ / 2)]
        exact le_trans (hδ hs_ball hs_lt) (le_max_left _ _)
    obtain ⟨B, hB⟩ := hcomp_bd
    obtain ⟨r, hr, hgt⟩ := deriv_unbounded_at_singularity hc hd_ne hasym B
    rw [if_pos hd_pos] at hgt
    linarith [hB r hr]
  -- Conclude d = 1 / uFn sStar!
  have h1 : 1 / d = uFn sStar := by rwa [show R = 1 / |d| from rfl, abs_of_pos hd_pos] at hR_eq
  rw [← h1, one_div_one_div]

/-- Algebraic elimination: at `sStar ∈ (0.3082, 0.3083)` with `P7Poly sStar = 0`,
    `poly (1 / uFn sStar) = 0`. -/
lemma poly_inv_uFn_sStar_eq_zero {s : ℝ} (hs1 : 0.3082 < s) (hs2 : s < 0.3083)
    (hP7 : P7Poly s = 0) : poly (1 / uFn s) = 0 := by
  have hE1 : -pFn s ^ 2 + 3 * (1 - s) ^ 2 * pFn s + s * (1 - s) ^ 3 = 0 := pFn_quad s (by linarith)
  have hU0 : (1 - s) * g0Poly s + g1Poly s * pFn s = 0 :=
    (uFn'_eq_zero_of_P7 s (by linarith) (by linarith) hP7).2
  -- From g1 * B + (1 - s) * g0 * A = -3 * P7 = 0 and g1 * p = -(1 - s) * g0, deduce A * p = B!
  set A := 46 - 121 * s + 50 * s ^ 2
  set B := 4 - 31 * s + 67 * s ^ 2 - 65 * s ^ 3 + 20 * s ^ 4
  have hAB : g1Poly s * (A * pFn s - B) = 0 := by
    have hid : g1Poly s * B + (1 - s) * g0Poly s * A = -3 * P7Poly s := by
      unfold g0Poly g1Poly P7Poly; dsimp [A, B]; ring
    linear_combination A * hU0 - hid + 3 * hP7
  have hApB : A * pFn s = B := sub_eq_zero.mp ((mul_eq_zero.mp hAB).resolve_left (g1Poly_pos s (by linarith)).ne')
  -- Now D_s * d = N_s where d = 1 / uFn s!
  set N_s := -38 + 105 * s - 83 * s ^ 2 + 41 * s ^ 3 - 10 * s ^ 4
  set D_s := 16 - 106 * s + 238 * s ^ 2 - 271 * s ^ 3 + 177 * s ^ 4 - 64 * s ^ 5 + 10 * s ^ 6
  set d := 1 / uFn s
  have hden_ne : pFn s * (1 - s + pFn s) ≠ 0 := by
    have hu_pos : 0 < uFn s := lt_trans (by norm_num) (uFn_bounds_near_sStar s hs1.le hs2.le).1
    have hden_neg : uDen s < 0 := uDen_neg s (by linarith) (by linarith)
    unfold uFn at hu_pos
    intro h0; rw [h0, zero_div] at hu_pos; linarith
  have hd_rel : d * (pFn s * (1 - s + pFn s)) = 2 * pFn s - (1 - s + s ^ 2) := by
    dsimp [d]; unfold uFn
    rw [one_div_div, div_mul_cancel₀ _ hden_ne]; rfl
  -- Multiply hd_rel by A and reduce p^2 using hE1, then A * p = B!
  have hDs_d : D_s * d = N_s := by
    have hnum : A * (2 * pFn s - (1 - s + s ^ 2)) = N_s := by
      have hid : 2 * B - (1 - s + s ^ 2) * A = N_s := by dsimp [A, B, N_s]; ring
      linear_combination 2 * hApB + hid
    have hden : A * (pFn s * (1 - s + pFn s)) = D_s := by
      have h1 : pFn s * (1 - s + pFn s) = (1 - s) * ((4 - 3 * s) * pFn s + s * (1 - s) ^ 2) := by
        linear_combination -hE1
      have hid : (1 - s) * ((4 - 3 * s) * B + s * (1 - s) ^ 2 * A) = D_s := by
        dsimp [A, B, D_s]; ring
      rw [h1]
      linear_combination (1 - s) * (4 - 3 * s) * hApB + hid
    calc D_s * d = A * (pFn s * (1 - s + pFn s)) * d := by rw [hden]
      _ = A * (d * (pFn s * (1 - s + pFn s))) := by ring
      _ = A * (2 * pFn s - (1 - s + s ^ 2)) := by rw [hd_rel]
      _ = N_s := hnum
  have hDs_ne : D_s ≠ 0 := by
    -- D_s(s) ≈ -0.57 < 0 on [0.3082, 0.3083]
    have hD_neg : D_s < 0 := by
      set δ := s - 0.3082
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
      have hδ1 : δ ≤ 1 / 10000 := by dsimp [δ]; linarith
      have hδ2 : δ ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ1 2
      have hδ3 : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
      have hδ4 : δ ^ 4 ≤ (1 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ hδ0 hδ1 4
      have hδ5 : 0 ≤ δ ^ 5 := pow_nonneg hδ0 5
      have hδ6 : δ ^ 6 ≤ (1 / 10000 : ℝ) ^ 6 := pow_le_pow_left₀ hδ0 hδ1 6
      have hrew : D_s =
          (-887785052221406268759 / 1562500000000000000000 : ℝ) -
          (2892977686961188897 / 156250000000000000 : ℝ) * δ +
          (886589901611283 / 12500000000000 : ℝ) * δ ^ 2 -
          (67332012579 / 625000000 : ℝ) * δ ^ 3 +
          (46312043 / 500000 : ℝ) * δ ^ 4 -
          (11377 / 250 : ℝ) * δ ^ 5 + 10 * δ ^ 6 := by
        dsimp [D_s, δ]; ring
      rw [hrew]; linarith
    exact hD_neg.ne
  -- Compute D_s^7 * poly d = D_s^7 * poly (N_s / D_s) = q_hom(s) * P7Poly s = 0!
  have hhom : D_s ^ 7 * poly d =
      -132400 * D_s ^ 7 + 2959788 * N_s * D_s ^ 6 - 23123461 * N_s ^ 2 * D_s ^ 5 +
      55640000 * N_s ^ 3 * D_s ^ 4 - 43613528 * N_s ^ 4 * D_s ^ 3 +
      6629032 * N_s ^ 5 * D_s ^ 2 - 490000 * N_s ^ 6 * D_s + 12500 * N_s ^ 7 := by
    unfold poly
    have hd1 : d * D_s = N_s := by linarith
    have hd2 : d ^ 2 * D_s ^ 2 = N_s ^ 2 := by rw [← mul_pow, hd1]
    have hd3 : d ^ 3 * D_s ^ 3 = N_s ^ 3 := by rw [← mul_pow, hd1]
    have hd4 : d ^ 4 * D_s ^ 4 = N_s ^ 4 := by rw [← mul_pow, hd1]
    have hd5 : d ^ 5 * D_s ^ 5 = N_s ^ 5 := by rw [← mul_pow, hd1]
    have hd6 : d ^ 6 * D_s ^ 6 = N_s ^ 6 := by rw [← mul_pow, hd1]
    have hd7 : d ^ 7 * D_s ^ 7 = N_s ^ 7 := by rw [← mul_pow, hd1]
    calc D_s ^ 7 * (-132400 + 2959788 * d - 23123461 * d ^ 2 + 55640000 * d ^ 3 -
          43613528 * d ^ 4 + 6629032 * d ^ 5 - 490000 * d ^ 6 + 12500 * d ^ 7)
        = -132400 * D_s ^ 7 + 2959788 * (d * D_s) * D_s ^ 6 - 23123461 * (d ^ 2 * D_s ^ 2) * D_s ^ 5 +
          55640000 * (d ^ 3 * D_s ^ 3) * D_s ^ 4 - 43613528 * (d ^ 4 * D_s ^ 4) * D_s ^ 3 +
          6629032 * (d ^ 5 * D_s ^ 5) * D_s ^ 2 - 490000 * (d ^ 6 * D_s ^ 6) * D_s +
          12500 * (d ^ 7 * D_s ^ 7) := by ring
      _ = _ := by rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  have hfac : -132400 * D_s ^ 7 + 2959788 * N_s * D_s ^ 6 - 23123461 * N_s ^ 2 * D_s ^ 5 +
      55640000 * N_s ^ 3 * D_s ^ 4 - 43613528 * N_s ^ 4 * D_s ^ 3 +
      6629032 * N_s ^ 5 * D_s ^ 2 - 490000 * N_s ^ 6 * D_s + 12500 * N_s ^ 7 =
      ((5738900336909568 : ℝ) +
       (-139396619516284800 : ℝ) * s +
       (1606608752362023744 : ℝ) * s ^ 2 +
       (-11753601821030867424 : ℝ) * s ^ 3 +
       (61609112545049950768 : ℝ) * s ^ 4 +
       (-247589081291134747336 : ℝ) * s ^ 5 +
       (796821866265649264444 : ℝ) * s ^ 6 +
       (-2117162907395234738554 : ℝ) * s ^ 7 +
       (4749160772331266577748 : ℝ) * s ^ 8 +
       (-9147626907762777753598 : ℝ) * s ^ 9 +
       (15329449933799746422684 : ℝ) * s ^ 10 +
       (-22580807764296802605334 : ℝ) * s ^ 11 +
       (29476351605420868839617 : ℝ) * s ^ 12 +
       (-34317284068675914412015 : ℝ) * s ^ 13 +
       (35812786344156904867325 : ℝ) * s ^ 14 +
       (-33630139470201659057847 : ℝ) * s ^ 15 +
       (28499311297499173024220 : ℝ) * s ^ 16 +
       (-21838675452425784105646 : ℝ) * s ^ 17 +
       (15150636575357638938863 : ℝ) * s ^ 18 +
       (-9520282221503666580257 : ℝ) * s ^ 19 +
       (5417106385494539627741 : ℝ) * s ^ 20 +
       (-2788336645770131523271 : ℝ) * s ^ 21 +
       (1295997827942479318642 : ℝ) * s ^ 22 +
       (-542489452375515706602 : ℝ) * s ^ 23 +
       (203763539127068384252 : ℝ) * s ^ 24 +
       (-68348014021605595440 : ℝ) * s ^ 25 +
       (20346438081906820816 : ℝ) * s ^ 26 +
       (-5332478972750222848 : ℝ) * s ^ 27 +
       (1217670111367805040 : ℝ) * s ^ 28 +
       (-238972238238110000 : ℝ) * s ^ 29 +
       (39570900388148000 : ℝ) * s ^ 30 +
       (-5387900068500000 : ℝ) * s ^ 31 +
       (580669280200000 : ℝ) * s ^ 32 +
       (-46585926000000 : ℝ) * s ^ 33 +
       (2482500000000 : ℝ) * s ^ 34 +
       (-66200000000 : ℝ) * s ^ 35) * P7Poly s := by
    unfold P7Poly; dsimp [N_s, D_s]; ring
  rw [hfac, hP7, mul_zero] at hhom
  exact (mul_eq_zero.mp hhom).resolve_left (pow_ne_zero 7 hDs_ne)

lemma poly_strictMono_ge_20 : StrictMonoOn poly (Set.Ici (20 : ℝ)) := by
  let poly' : ℝ → ℝ := fun x =>
    2959788 - 2 * 23123461 * x + 3 * 55640000 * x ^ 2 - 4 * 43613528 * x ^ 3 +
    5 * 6629032 * x ^ 4 - 6 * 490000 * x ^ 5 + 7 * 12500 * x ^ 6
  have hd : ∀ x : ℝ, HasDerivAt poly (poly' x) x := by
    intro x; unfold poly; dsimp [poly']
    have h := (((((((hasDerivAt_const x (-132400 : ℝ)).add ((hasDerivAt_id x).const_mul 2959788)).sub
      ((hasDerivAt_pow 2 x).const_mul 23123461)).add ((hasDerivAt_pow 3 x).const_mul 55640000)).sub
      ((hasDerivAt_pow 4 x).const_mul 43613528)).add ((hasDerivAt_pow 5 x).const_mul 6629032)).sub
      ((hasDerivAt_pow 6 x).const_mul 490000)).add ((hasDerivAt_pow 7 x).const_mul 12500)
    simp only [Nat.cast_ofNat] at h
    have hEq : 0 + 2959788 * 1 - 23123461 * (2 * x ^ (2 - 1)) + 55640000 * (3 * x ^ (3 - 1)) -
        43613528 * (4 * x ^ (4 - 1)) + 6629032 * (5 * x ^ (5 - 1)) -
        490000 * (6 * x ^ (6 - 1)) + 12500 * (7 * x ^ (7 - 1)) =
        2959788 - 2 * 23123461 * x + 3 * 55640000 * x ^ 2 - 4 * 43613528 * x ^ 3 +
        5 * 6629032 * x ^ 4 - 6 * 490000 * x ^ 5 + 7 * 12500 * x ^ 6 := by
      ring
    rwa [hEq] at h
  apply strictMonoOn_of_deriv_pos (convex_Ici (20 : ℝ))
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · intro x hx
    have hxge : 20 ≤ x := interior_subset (s := Set.Ici (20 : ℝ)) hx
    rw [(hd x).deriv]
    set y := x - 20
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hid : poly' x =
        165438725348 + 185930738678 * y + 44048057280 * y ^ 2 + 4717158688 * y ^ 3 +
        264145160 * y ^ 4 + 7560000 * y ^ 5 + 87500 * y ^ 6 := by
      dsimp [poly', y]; ring
    rw [hid]; positivity

theorem solve_oeis_a396097 :
    ∀ (A : PowerSeries ℚ) (c d : ℝ), IsA A → 0 < c →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((coeff n A : ℚ) : ℝ))
        (fun n : ℕ => c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) →
      IsGreatest {x : ℝ | poly x = 0} d := by
  intro A c d hA hc hasym
  obtain ⟨sStar, hs1, hs2, hP7, hP7_neg⟩ := exists_sStar
  have hd_eq : d = 1 / uFn sStar := d_eq_inv_uFn_sStar hA hc hasym hs1 hs2 hP7 hP7_neg
  have hroot : poly d = 0 := hd_eq ▸ poly_inv_uFn_sStar_eq_zero hs1 hs2 hP7
  have hd_ge : 20 ≤ d := by
    rw [hd_eq]
    have hb := uFn_bounds_near_sStar sStar hs1.le hs2.le
    have hu_pos : 0 < uFn sStar := lt_trans (by norm_num) hb.1
    have hlt : uFn sStar < 1 / 20 := hb.2
    rw [le_div_iff₀ hu_pos]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 20)] at hlt
    linarith
  refine ⟨hroot, fun x hx => ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt := poly_strictMono_ge_20 hd_ge (le_trans hd_ge hgt.le) hgt
  rw [hroot, hx] at hlt
  exact lt_irrefl 0 hlt

end OMA.A396097Proof

open OMA.A396097Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a396097.main :=
  solve_oeis_a396097
