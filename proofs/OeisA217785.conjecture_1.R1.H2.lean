import OMAReductions.R_OeisA217785_conjecture_1_R1

/-!
# Irreducibility of `s_n(x) = 1 + 2x + ... + (n + 1)x^n` when `n + 2` is squarefree

We prove Borisov's theorem (1998) for composite squarefree `m = n + 2`:
`s_n(x) = ∑_{k=0}^n (k + 1) x^k` is irreducible over `ℚ`.

Suppose `s_n = A * B` is a nontrivial factorization in `ℤ[X]` with `A(0) = B(0) = 1`,
and let `f = A.reverse`, `g = B.reverse` be the monic reciprocal factors of degrees `d₁, d₂ ≥ 1`
(`d₁ + d₂ = m - 2`), with `(X - 1)^2 * f * g = X^m - m X + (m - 1)` and `a = f(0) ≥ 2`,
`b = g(0) ≥ 2`, `a * b = m - 1`.

1. **Modulus window and congruences:** Every complex root `β` of `f * g` satisfies `‖β‖ > 1`
   and `β^m = m β - (m - 1)`, whence `‖m β - (m - 1)‖ > (m - 1) ‖β - 1‖`. Taking products
   over the roots of `f` and `g` gives
   `(m - 1)^d₁ f(1) < a^m < 2 (m - 1)^d₁ f(1)` (hence `2^m < m^(d₁ + 2)`), as well as the
   exact identity `m^d₁ f((m - 1)/m) = a^m`, yielding `Nat.Coprime a b`,
   `a^(m - 1) ≡ 1 (mod b)`, `b^(m - 1) ≡ 1 (mod a)`, and `a^m ≡ ±1 (mod m)`.

2. **Modulo `p^2` Hensel step and Newton power sums:** For every prime `p ∣ m` (`m = p r`,
   `p ∤ r`), `(X - 1)^2 f g ≡ (X^r - 1)^p (mod p)` with `X^r - 1` separable mod `p`.
   A one-step Hensel lift modulo `p^2` shows no irreducible factor of `(X^r - 1)/(X - 1)`
   divides both `f` and `g` mod `p`, and `p^2 ∤ m(m - 1)/2 = f(1) g(1)` separates `X - 1`.
   Hence at least one of `f, g` is a `p`-th power mod `p`, so `m ∣ d₁ (d₁ + 2)` and by
   Newton's identities `p_k(f) ≡ d₁ (mod m)` for all `0 ≤ k ≤ m - 2`. Assuming WLOG
   `d₁ ≤ d₂`, this forces `|p_k(f)| ≥ d₁` for all `0 ≤ k ≤ m - 2`.

3. **Small `m < 4200`:** A finite decision procedure checks that no composite squarefree
   `6 ≤ m < 4200` admits integers `(a, d₁)` satisfying the congruences, `m ∣ d₁ (d₁ + 2)`,
   and `(m - 1)^d₁ < a^m < 2 (m - 1)^(d₁ + 2)`.

4. **Large `m ≥ 4200`:** Root separation for `X^m - m X + (m - 1)` places the `m - 2` simple
   roots of `f * g` into distinct angular slots of `Fin m` with circular angular separation
   at least `π t / m`. Weighting `∑_{k=0}^{m-2} r^(-2k) |p_k(f)|^2` with `r = (4m)^(1/(m-1))`
   gives an upper bound on `d₁` of order `(log m)^2`, contradicting `d₁ + 2 > m log 2 / log m`.
-/

namespace OMA.BorisovSquarefree

open Polynomial
open OMA.R_OeisA217785_conjecture_1_R1

/- ### Section 1: Basic polynomial identities and reciprocal factors -/

/-- The trinomial `Q_m(X) = X^m - m X + (m - 1)`. -/
noncomputable def polyQ (m : ℕ) : ℤ[X] :=
  X ^ m - C (m : ℤ) * X + C ((m : ℤ) - 1)

/-- The reverse of `s_n(X)` satisfies `(X - 1)^2 * (polyS n).reverse = polyQ (n + 2)`. -/
lemma X_sub_one_sq_mul_reverse_polyS (n : ℕ) :
    (X - 1) ^ 2 * (OeisA217785.polyS n).reverse = polyQ (n + 2) := by
  ext j
  have h1 : ((X - 1 : ℤ[X]) ^ 2 * (OeisA217785.polyS n).reverse).coeff j =
      ((X ^ 2 - C 2 * X + 1) * (OeisA217785.polyS n).reverse).coeff j := by
    congr 1
    simp only [map_ofNat]
    ring
  rw [h1]
  have hrev (k : ℕ) : (OeisA217785.polyS n).reverse.coeff k =
      if k ≤ n then ((n + 1 - k : ℕ) : ℤ) else 0 := by
    rw [Polynomial.coeff_reverse, natDegree_polyS]
    by_cases hk : k ≤ n
    · rw [if_pos hk, revAt_le hk, coeff_polyS, if_pos (Nat.sub_le n k)]
      have : n - k + 1 = n + 1 - k := by omega
      exact_mod_cast this
    · rw [if_neg hk]
      have hgt : n < revAt n k := by
        rw [revAt_eq_self_of_lt (by omega)]
        omega
      rw [coeff_polyS, if_neg (by omega)]
  have hmul : ∀ (p : ℤ[X]) (k : ℕ),
      ((X ^ 2 - C 2 * X + 1) * p).coeff k =
        (if 2 ≤ k then p.coeff (k - 2) else 0) - 2 * (if 1 ≤ k then p.coeff (k - 1) else 0) +
          p.coeff k := by
    intro p k
    rw [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul]
    have hX2 : (X ^ 2 * p).coeff k = if 2 ≤ k then p.coeff (k - 2) else 0 := by
      rw [mul_comm, coeff_mul_X_pow']
    have hX1 : (X * p).coeff k = if 1 ≤ k then p.coeff (k - 1) else 0 := by
      rw [mul_comm, show (X : ℤ[X]) = X ^ 1 from (pow_one X).symm, coeff_mul_X_pow']
    rw [hX2, hX1]
  rw [hmul, polyQ, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  simp only [hrev]
  by_cases hj0 : j = 0
  · subst hj0; simp; omega
  by_cases hj1 : j = 1
  · subst hj1
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [show 1 ≤ n by omega]; omega
  by_cases hjn : j ≤ n
  · simp [show 2 ≤ j by omega, show 1 ≤ j by omega, hjn,
      show j - 1 ≤ n by omega, show j - 2 ≤ n by omega,
      show j ≠ n + 2 by omega, show j ≠ 1 by omega, show j ≠ 0 by omega]
    omega
  by_cases hjn1 : j = n + 1
  · subst hjn1
    simp [show 2 ≤ n + 1 by omega, show 1 ≤ n + 1 by omega,
      show ¬ (n + 1 ≤ n) by omega, show n + 1 - 1 ≤ n by omega,
      show n + 1 - 2 ≤ n by omega, show n + 1 ≠ n + 2 by omega]
    omega
  by_cases hjn2 : j = n + 2
  · subst hjn2
    simp [show 2 ≤ n + 2 by omega, show 1 ≤ n + 2 by omega,
      show ¬ (n + 2 ≤ n) by omega]
  · simp [show 2 ≤ j by omega, show 1 ≤ j by omega, hjn,
      show ¬ (j - 1 ≤ n) by omega, show ¬ (j - 2 ≤ n) by omega,
      show j ≠ n + 2 by omega, show 1 ≠ j by omega, hj0]

/-- Evaluation of `s_n` at `1` is `(n + 1) * (n + 2) / 2` (doubled form). -/
lemma two_mul_eval_one_polyS (n : ℕ) :
    2 * (OeisA217785.polyS n).eval (1 : ℤ) = ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) := by
  induction n with
  | zero =>
    unfold OeisA217785.polyS
    simp
  | succ n ih =>
    have hstep : OeisA217785.polyS (n + 1) =
        OeisA217785.polyS n + C ((n + 2 : ℕ) : ℤ) * X ^ (n + 1) := by
      unfold OeisA217785.polyS
      rw [Finset.sum_range_succ]
      congr 1
    rw [hstep, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_add, ih]
    push_cast
    ring

/-- For nonnegative real `x`, `s_n(x) ≥ 1 > 0`. -/
lemma one_le_aeval_real_polyS (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 ≤ Polynomial.aeval x (OeisA217785.polyS n) := by
  unfold OeisA217785.polyS
  rw [map_sum, Finset.sum_range_succ']
  simp only [map_mul, map_add, map_pow, map_natCast, map_one, pow_zero, mul_one, aeval_X,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul]
  have hnn : 0 ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1 + 1) * x ^ (k + 1) := by
    refine Finset.sum_nonneg fun k _ => ?_
    positivity
  linarith

/-- If `A * B = polyS n` with `A.coeff 0 = 1`, then `A(x) > 0` for all real `x ≥ 0`. -/
lemma aeval_real_pos_of_dvd_polyS (n : ℕ) (A B : ℤ[X]) (hAB : A * B = OeisA217785.polyS n)
    (hA0 : A.coeff 0 = 1) (x : ℝ) (hx : 0 ≤ x) :
    0 < Polynomial.aeval x A := by
  by_contra hle
  push Not at hle
  have h0 : Polynomial.aeval (0 : ℝ) A = 1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hA0]
    simp
  have hne : ∀ t : ℝ, 0 ≤ t → Polynomial.aeval t A ≠ 0 := by
    intro t ht hAt
    have hprod : Polynomial.aeval t (OeisA217785.polyS n) = 0 := by
      rw [← hAB, map_mul, hAt, zero_mul]
    linarith [one_le_aeval_real_polyS n t ht]
  have hcont : ContinuousOn (fun t : ℝ => Polynomial.aeval t A) (Set.Icc 0 x) := by
    have : (fun t : ℝ => Polynomial.aeval t A) = fun t : ℝ => (A.map (algebraMap ℤ ℝ)).eval t := by
      ext t; exact (Polynomial.eval_map_algebraMap A t).symm
    rw [this]
    exact (A.map (algebraMap ℤ ℝ)).continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (Polynomial.aeval x A) (Polynomial.aeval 0 A) :=
    ⟨hle, by linarith⟩
  obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hx hcont hmem
  exact hne c hcIcc.1 hc0

/-- If `A * B = polyS n` with `A.coeff 0 = 1`, then `0 < A.leadingCoeff`. -/
lemma leadingCoeff_pos_of_dvd_polyS (n : ℕ) (A B : ℤ[X]) (hAB : A * B = OeisA217785.polyS n)
    (hA0 : A.coeff 0 = 1) : 0 < A.leadingCoeff := by
  by_contra hle
  push Not at hle
  have hAne : A ≠ 0 := by
    intro h; rw [h, coeff_zero] at hA0; omega
  have hlt : A.leadingCoeff < 0 := lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hAne)
  let AR : ℝ[X] := A.map (algebraMap ℤ ℝ)
  have hreal : AR.leadingCoeff < 0 := by
    dsimp [AR]
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast]
    exact_mod_cast hlt
  have hdeg : 1 ≤ A.natDegree := by
    by_contra hd0
    have h0 : A.natDegree = 0 := by omega
    rw [Polynomial.leadingCoeff, h0, hA0] at hlt
    omega
  let q : ℝ[X] := -AR
  have hAR_ne : AR ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hreal
    linarith
  have hq_lc : 0 ≤ q.leadingCoeff := by
    dsimp [q]
    rw [Polynomial.leadingCoeff_neg]
    linarith
  have hq_deg : 0 < q.degree := by
    dsimp [q]
    rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hAR_ne]
    dsimp [AR]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact_mod_cast hdeg
  have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q hq_deg hq_lc
  rw [Filter.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend 1)
  let x : ℝ := max M 0
  have hx1 : 1 ≤ -(AR.eval x) := by
    have := hM x (le_max_left M 0)
    dsimp [q] at this
    rwa [Polynomial.eval_neg] at this
  have hx2 : 0 < AR.eval x := by
    have := aeval_real_pos_of_dvd_polyS n A B hAB hA0 x (le_max_right M 0)
    rwa [← Polynomial.eval_map_algebraMap] at this
  linarith

/-- Degree of `p.reverse` is at most `p.natDegree`. -/
lemma natDegree_reverse_le_self (p : ℤ[X]) : p.reverse.natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Polynomial.coeff_reverse, revAt_eq_self_of_lt hk]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hk

/-- If `A.coeff 0 = 1`, then `A.reverse` is monic with the same `natDegree`, constant term
`A.leadingCoeff`, and value at `1` equal to `A.eval 1`. -/
lemma reverse_monic_props (A : ℤ[X]) (hA0 : A.coeff 0 = 1) :
    A.reverse.Monic ∧ A.reverse.natDegree = A.natDegree ∧
      A.reverse.eval 0 = A.leadingCoeff ∧ A.reverse.eval 1 = A.eval 1 := by
  have hrev_lc : A.reverse.coeff A.natDegree = 1 := by
    rw [Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, hA0]
  have hdeg : A.reverse.natDegree = A.natDegree :=
    le_antisymm (natDegree_reverse_le_self A)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hrev_lc]; omega))
  have hmon : A.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hrev_lc]
  have hev0 : A.reverse.eval 0 = A.leadingCoeff := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reverse,
      revAt_le (Nat.zero_le _), Nat.sub_zero, Polynomial.leadingCoeff]
  have hev1 : A.reverse.eval 1 = A.eval 1 := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdeg]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_range_reflect (fun i => A.coeff i) (A.natDegree + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ A.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_reverse, revAt_le hi']
    congr 1
  exact ⟨hmon, hdeg, hev0, hev1⟩

/-- Evaluation relation between `p` and `p.reverse` over a field `K`. -/
lemma pow_mul_aeval_inv_eq_aeval_reverse {K : Type*} [Field K] [Algebra ℤ K]
    (p : ℤ[X]) (β : K) (hβ : β ≠ 0) :
    β ^ p.natDegree * Polynomial.aeval β⁻¹ p = Polynomial.aeval β p.reverse := by
  have hdeg : p.reverse.natDegree ≤ p.natDegree := natDegree_reverse_le_self p
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le le_rfl),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  simp_rw [Algebra.smul_def]
  rw [← Finset.sum_range_reflect (fun k => β ^ p.natDegree * (algebraMap ℤ K (p.coeff k) * β⁻¹ ^ k))
    (p.natDegree + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : p.natDegree + 1 - 1 - k = p.natDegree - k := by omega
  rw [hsub, Polynomial.coeff_reverse, revAt_le hk']
  have hpow : β ^ p.natDegree * β⁻¹ ^ (p.natDegree - k) = β ^ k := by
    calc β ^ p.natDegree * β⁻¹ ^ (p.natDegree - k)
        = (β ^ k * β ^ (p.natDegree - k)) * β⁻¹ ^ (p.natDegree - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk']
      _ = β ^ k * (β * β⁻¹) ^ (p.natDegree - k) := by rw [mul_assoc, mul_pow]
      _ = β ^ k := by rw [mul_inv_cancel₀ hβ, one_pow, mul_one]
  calc β ^ p.natDegree * (algebraMap ℤ K (p.coeff (p.natDegree - k)) * β⁻¹ ^ (p.natDegree - k))
      = algebraMap ℤ K (p.coeff (p.natDegree - k)) * (β ^ p.natDegree * β⁻¹ ^ (p.natDegree - k)) := by
          ring
    _ = algebraMap ℤ K (p.coeff (p.natDegree - k)) * β ^ k := by rw [hpow]

/- ### Section 2: Complex modulus window and modular congruences -/

/-- Every complex root `β` of `(polyS n).reverse` satisfies `1 < ‖β‖`,
`β^(n + 2) = (n + 2) β - (n + 1)`, and `‖β‖^(n + 1) < 2 * (n + 2)`. -/
lemma root_props_of_reverse (n : ℕ) (β : ℂ)
    (hβ : Polynomial.aeval β (OeisA217785.polyS n).reverse = 0) :
    1 < ‖β‖ ∧ β ^ (n + 2) = ((n + 2 : ℕ) : ℂ) * β - ((n + 1 : ℕ) : ℂ) ∧
      ‖β‖ ^ (n + 1) < 2 * ((n + 2 : ℕ) : ℝ) := by
  have hQ0 : Polynomial.aeval β (polyQ (n + 2)) = 0 := by
    rw [← X_sub_one_sq_mul_reverse_polyS, map_mul, hβ, mul_zero]
  have hQeq : β ^ (n + 2) = ((n + 2 : ℕ) : ℂ) * β - ((n + 1 : ℕ) : ℂ) := by
    unfold polyQ at hQ0
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_natCast, map_one,
      eq_intCast, Int.cast_natCast, Int.cast_sub, Int.cast_one] at hQ0
    push_cast at hQ0 ⊢
    linear_combination hQ0
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero, zero_sub] at hQeq
    have h1 : ((n + 1 : ℕ) : ℂ) = 0 := neg_eq_zero.mp hQeq.symm
    exact absurd (Nat.cast_eq_zero.mp h1) (by omega)
  have hs0 : ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + 1) * β⁻¹ ^ k = 0 := by
    rw [← aeval_polyS]
    have hmul := pow_mul_aeval_inv_eq_aeval_reverse (OeisA217785.polyS n) β hβ0
    rw [hβ] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hβ0)
  have hinv : ‖β⁻¹‖ < 1 := norm_lt_one_of_root n β⁻¹ hs0
  rw [norm_inv] at hinv
  have hgt1 : 1 < ‖β‖ := (inv_lt_one_iff₀.mp hinv).resolve_left (not_le.mpr (norm_pos_iff.mpr hβ0))
  have hub : ‖β‖ ^ (n + 1) < 2 * ((n + 2 : ℕ) : ℝ) := by
    have h1 : ‖β‖ ^ (n + 2) ≤ ((n + 2 : ℕ) : ℝ) * ‖β‖ + ((n + 1 : ℕ) : ℝ) := by
      calc ‖β‖ ^ (n + 2) = ‖β ^ (n + 2)‖ := (norm_pow β (n + 2)).symm
        _ = ‖((n + 2 : ℕ) : ℂ) * β - ((n + 1 : ℕ) : ℂ)‖ := by rw [hQeq]
        _ ≤ ‖((n + 2 : ℕ) : ℂ) * β‖ + ‖((n + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
        _ = ((n + 2 : ℕ) : ℝ) * ‖β‖ + ((n + 1 : ℕ) : ℝ) := by
            rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h2 : ((n + 2 : ℕ) : ℝ) * ‖β‖ + ((n + 1 : ℕ) : ℝ) < (2 * ((n + 2 : ℕ) : ℝ)) * ‖β‖ := by
      have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hn12 : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
      nlinarith
    have h3 : ‖β‖ ^ (n + 1) * ‖β‖ < (2 * ((n + 2 : ℕ) : ℝ)) * ‖β‖ := by
      rw [← pow_succ]; linarith
    exact lt_of_mul_lt_mul_right h3 (norm_nonneg β)
  exact ⟨hgt1, hQeq, hub⟩

/-- Key root inequality: for `1 < ‖β‖` and `2 ≤ m`, `(m - 1) ‖β - 1‖ < ‖m β - (m - 1)‖`. -/
lemma norm_m_mul_sub_gt (m : ℕ) (hm : 2 ≤ m) (β : ℂ) (hβ : 1 < ‖β‖) :
    ((m - 1 : ℕ) : ℝ) * ‖β - 1‖ < ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hsq : (((m - 1 : ℕ) : ℝ) * ‖β - 1‖) ^ 2 < ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ ^ 2 := by
    have hL : ‖β - 1‖ ^ 2 = ‖β‖ ^ 2 - 2 * β.re + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      ring
    have hR : ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ ^ 2 =
        (m : ℝ) ^ 2 * ‖β‖ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * β.re + ((m - 1 : ℕ) : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, add_zero]
      ring
    rw [mul_pow, hL, hR, hm_eq]
    have hre : β.re ≤ ‖β‖ := Complex.re_le_norm β
    have h1 : 2 * ((m - 1 : ℕ) : ℝ) * β.re ≤ 2 * ((m - 1 : ℕ) : ℝ) * ‖β‖ := by nlinarith
    have h2 : 0 < ‖β‖ * (‖β‖ - 1) := by nlinarith
    have h3 : 0 < 2 * ((m - 1 : ℕ) : ℝ) * (‖β‖ * (‖β‖ - 1)) := by nlinarith
    nlinarith [sq_nonneg (‖β‖ - 1)]
  have hnn : 0 ≤ ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ := norm_nonneg _
  nlinarith [norm_nonneg (β - 1)]

/-- Helper: product of `‖x‖` over a multiset `R` vs strict inequality per element. -/
lemma multiset_prod_lt_prod {α : Type*} (s : Multiset α) (hs : s ≠ 0) (u v : α → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hlt : ∀ x ∈ s, u x < v x) :
    (s.map u).prod < (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ u a := hu a (Multiset.mem_cons_self a s)
    have halt : u a < v a := hlt a (Multiset.mem_cons_self a s)
    by_cases hs0 : s = 0
    · subst hs0; simpa using halt
    · have ih' := ih hs0 (fun x hx => hu x (Multiset.mem_cons_of_mem hx))
        (fun x hx => hlt x (Multiset.mem_cons_of_mem hx))
      have hsu : 0 ≤ (s.map u).prod := Multiset.prod_nonneg fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact hu x (Multiset.mem_cons_of_mem hx)
      have hsv : 0 < (s.map v).prod := lt_of_le_of_lt hsu ih'
      nlinarith

/-- For a monic factor `f` of `(polyS n).reverse` of degree `d₁ ≥ 1` with `f.eval 0 = a > 0`:
1. `((m - 1) ^ d₁) * f(1) < a ^ m` (with `m = n + 2`),
2. Exact integer identity `∑_{j=0}^{d₁} f_j (m - 1)^j m^(d₁ - j) = a^m`. -/
lemma factor_eval_identities (n : ℕ) (hn : 1 ≤ n) (A B : ℤ[X])
    (hAB : A * B = OeisA217785.polyS n) (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hdA : 1 ≤ A.natDegree) :
    let f := A.reverse
    let m := n + 2
    let d₁ := f.natDegree
    let a := f.eval 0
    (((m - 1 : ℕ) : ℝ) ^ d₁ * ((f.eval (1 : ℤ) : ℤ) : ℝ) < (a : ℝ) ^ m) ∧
      (∑ j ∈ Finset.range (d₁ + 1), f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) =
        a ^ m) := by
  intro f m d₁ a
  have hrevA := reverse_monic_props A hA0
  have hrevB := reverse_monic_props B hB0
  have hfg : f * B.reverse = (OeisA217785.polyS n).reverse := by
    rw [← Polynomial.reverse_mul_of_domain, hAB]
  have hf_mon : f.Monic := hrevA.1
  have hd1_pos : 1 ≤ d₁ := by rw [show d₁ = A.natDegree from hrevA.2.1]; exact hdA
  have ha_pos : 0 < a := by
    rw [show a = A.leadingCoeff from hrevA.2.2.1]
    exact leadingCoeff_pos_of_dvd_polyS n A B hAB hA0
  have hf1_pos : 0 < f.eval (1 : ℤ) := by
    have h1 := aeval_real_pos_of_dvd_polyS n A B hAB hA0 1 (by norm_num)
    have h2 : ((f.eval (1 : ℤ) : ℤ) : ℝ) = Polynomial.aeval (1 : ℝ) A := by
      rw [show f.eval (1 : ℤ) = A.eval (1 : ℤ) from hrevA.2.2.2]
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_apply]
    have : (0 : ℝ) < ((f.eval (1 : ℤ) : ℤ) : ℝ) := h2 ▸ h1
    exact_mod_cast this
  let fC : ℂ[X] := f.map (algebraMap ℤ ℂ)
  have hfC_mon : fC.Monic := hf_mon.map _
  have hsplit : fC.Splits := IsAlgClosed.splits fC
  have hcard : fC.roots.card = d₁ := by
    rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hroots_ne : fC.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hfC_eq : fC = (fC.roots.map fun r => X - C r).prod := by
    have h := hsplit.eq_prod_roots
    rw [hfC_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hroot_prop : ∀ r ∈ fC.roots,
      1 < ‖r‖ ∧ r ^ m = (m : ℂ) * r - ((m - 1 : ℕ) : ℂ) := by
    intro r hr
    have hr0 : Polynomial.aeval r f = 0 := by
      have := (Polynomial.mem_roots'.mp hr).2
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
      exact this
    have hrS : Polynomial.aeval r (OeisA217785.polyS n).reverse = 0 := by
      rw [← hfg, map_mul, hr0, zero_mul]
    have hp := root_props_of_reverse n r hrS
    exact ⟨hp.1, hp.2.1⟩
  have hprod_roots : fC.roots.prod = (-1 : ℂ) ^ d₁ * (a : ℂ) := by
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) hfC_eq
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_multiset_prod] at h0
    have hlhs : Polynomial.aeval (0 : ℂ) f = (a : ℂ) := by
      change Polynomial.aeval (0 : ℂ) f = ((f.eval (0 : ℤ) : ℤ) : ℂ)
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      simp [eq_intCast]
    have hrhs : ((fC.roots.map fun r => X - C r).map (Polynomial.eval (0 : ℂ))).prod =
        (-1 : ℂ) ^ d₁ * fC.roots.prod := by
      rw [Multiset.map_map]
      have hfn : (Polynomial.eval (0 : ℂ) ∘ fun r : ℂ => X - C r) = fun r => (-1 : ℂ) * r := by
        ext r; simp
      rw [hfn, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id', hcard]
    rw [hlhs, hrhs] at h0
    have hsign : (-1 : ℂ) ^ d₁ * (-1 : ℂ) ^ d₁ = 1 := by
      rw [← mul_pow]; norm_num
    calc fC.roots.prod = 1 * fC.roots.prod := (one_mul _).symm
      _ = (-1 : ℂ) ^ d₁ * ((-1 : ℂ) ^ d₁ * fC.roots.prod) := by rw [← mul_assoc, hsign]
      _ = (-1 : ℂ) ^ d₁ * (a : ℂ) := by rw [← h0]
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s =>
    Multiset.induction_on s (by simp) (fun x s ih => by simp [norm_mul, ih])
  have hprod_norm : (fC.roots.map fun r => ‖r‖ ^ m).prod = (a : ℝ) ^ m := by
    have hpow_m : ∀ (s : Multiset ℝ), (s.map fun x => x ^ m).prod = s.prod ^ m := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih, mul_pow]
    have h1 : (fC.roots.map fun r => ‖r‖ ^ m).prod = ‖fC.roots.prod‖ ^ m := by
      rw [hnorm_prod, ← hpow_m, Multiset.map_map]
      rfl
    rw [h1, hprod_roots, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_intCast, abs_of_pos (by exact_mod_cast ha_pos : (0 : ℝ) < a)]
  have hprod_eval1 : (fC.roots.map fun r => ((m - 1 : ℕ) : ℝ) * ‖r - 1‖).prod =
      ((m - 1 : ℕ) : ℝ) ^ d₁ * ((f.eval (1 : ℤ) : ℤ) : ℝ) := by
    have h1 := congrArg (Polynomial.eval (1 : ℂ)) hfC_eq
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_multiset_prod, Multiset.map_map] at h1
    have hlhs : Polynomial.aeval (1 : ℂ) f = ((f.eval (1 : ℤ) : ℤ) : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_apply]
    have hrhs : (fC.roots.map (Polynomial.eval (1 : ℂ) ∘ fun r : ℂ => X - C r)).prod =
        (fC.roots.map fun r : ℂ => 1 - r).prod := by
      congr 1; ext r; simp
    rw [hlhs, hrhs] at h1
    have hnorm := congrArg norm h1
    rw [Complex.norm_intCast, abs_of_pos (by exact_mod_cast hf1_pos : (0 : ℝ) < ((f.eval (1 : ℤ) : ℤ) : ℝ)),
      hnorm_prod, Multiset.map_map] at hnorm
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, hnorm]
    congr 1
    congr 1
    ext r
    simp only [Function.comp_apply, norm_sub_rev]
  have hpart1 : ((m - 1 : ℕ) : ℝ) ^ d₁ * ((f.eval (1 : ℤ) : ℤ) : ℝ) < (a : ℝ) ^ m := by
    rw [← hprod_eval1, ← hprod_norm]
    have hlt := multiset_prod_lt_prod fC.roots hroots_ne
      (fun r => ((m - 1 : ℕ) : ℝ) * ‖r - 1‖)
      (fun r => ‖r‖ ^ m)
      (fun r _ => by positivity)
      (fun r hr => by
        obtain ⟨hgt, heq⟩ := hroot_prop r hr
        calc ((m - 1 : ℕ) : ℝ) * ‖r - 1‖
            < ‖(m : ℂ) * r - ((m - 1 : ℕ) : ℂ)‖ := norm_m_mul_sub_gt m (by omega) r hgt
          _ = ‖r ^ m‖ := by rw [← heq]
          _ = ‖r‖ ^ m := norm_pow r m)
    exact hlt
  -- Part 2: Exact integer identity ∑_{j=0}^{d₁} f_j (m - 1)^j m^(d₁ - j) = a^m
  have hpart2 :
      ∑ j ∈ Finset.range (d₁ + 1), f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) =
        a ^ m := by
    let S : ℤ := ∑ j ∈ Finset.range (d₁ + 1),
      f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hSC : (S : ℂ) = (m : ℂ) ^ d₁ * Polynomial.aeval (((m - 1 : ℕ) : ℂ) / (m : ℂ)) f := by
      dsimp [S]
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le le_rfl), Finset.mul_sum]
      simp_rw [Algebra.smul_def, eq_intCast]
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [div_pow]
      have hpow : (m : ℂ) ^ d₁ / (m : ℂ) ^ j = (m : ℂ) ^ (d₁ - j) := by
        rw [div_eq_iff (pow_ne_zero j hm0), ← pow_add, Nat.sub_add_cancel hj']
      calc (f.coeff j : ℂ) * ((m - 1 : ℕ) : ℂ) ^ j * (m : ℂ) ^ (d₁ - j)
          = (f.coeff j : ℂ) * ((m - 1 : ℕ) : ℂ) ^ j * ((m : ℂ) ^ d₁ / (m : ℂ) ^ j) := by rw [hpow]
        _ = (m : ℂ) ^ d₁ * ((f.coeff j : ℂ) * (((m - 1 : ℕ) : ℂ) ^ j / (m : ℂ) ^ j)) := by ring
    have hprod_eval : (m : ℂ) ^ d₁ * Polynomial.aeval (((m - 1 : ℕ) : ℂ) / (m : ℂ)) f =
        (-1 : ℂ) ^ (d₁ * (m + 1)) * (a : ℂ) ^ m := by
      have hev := congrArg (Polynomial.eval (((m - 1 : ℕ) : ℂ) / (m : ℂ))) hfC_eq
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_multiset_prod, Multiset.map_map] at hev
      rw [hev]
      have h1 : (m : ℂ) ^ d₁ *
          (fC.roots.map (Polynomial.eval (((m - 1 : ℕ) : ℂ) / (m : ℂ)) ∘ fun r : ℂ => X - C r)).prod =
          (fC.roots.map fun r : ℂ => -(r ^ m)).prod := by
        have hconst : (m : ℂ) ^ d₁ = (fC.roots.map fun _ => (m : ℂ)).prod := by
          rw [Multiset.map_const', Multiset.prod_replicate, hcard]
        rw [hconst, ← Multiset.prod_map_mul]
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have heq := (hroot_prop r hr).2
        change r ^ m = (m : ℂ) * r - ((m - 1 : ℕ) : ℂ) at heq
        have : (m : ℂ) * (((m - 1 : ℕ) : ℂ) / (m : ℂ) - r) = ((m - 1 : ℕ) : ℂ) - (m : ℂ) * r := by
          field_simp [hm0]
        rw [this]
        linear_combination heq
      rw [h1]
      have h2 : (fC.roots.map fun r : ℂ => -(r ^ m)).prod = (-1 : ℂ) ^ d₁ * (fC.roots.prod) ^ m := by
        have hfn : (fun r : ℂ => -(r ^ m)) = fun r => (-1 : ℂ) * r ^ m := by ext r; ring
        have hpow_mC : ∀ s : Multiset ℂ, (s.map fun r => r ^ m).prod = s.prod ^ m := fun s =>
          Multiset.induction_on s (by simp) (fun x s ih => by simp [ih, mul_pow])
        rw [hfn, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
          hpow_mC]
      rw [h2, hprod_roots]
      calc (-1 : ℂ) ^ d₁ * ((-1 : ℂ) ^ d₁ * (a : ℂ)) ^ m
          = (-1 : ℂ) ^ d₁ * ((-1 : ℂ) ^ (d₁ * m) * (a : ℂ) ^ m) := by rw [mul_pow, ← pow_mul]
        _ = (-1 : ℂ) ^ (d₁ + d₁ * m) * (a : ℂ) ^ m := by rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℂ) ^ (d₁ * (m + 1)) * (a : ℂ) ^ m := by rw [show d₁ + d₁ * m = d₁ * (m + 1) by ring]
    have hSR_pos : (0 : ℝ) < (S : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by positivity
      have hx_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
        have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        positivity
      have hinv_pos : (0 : ℝ) ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ := (inv_pos.mpr hx_pos).le
      have hApos := aeval_real_pos_of_dvd_polyS n A B hAB hA0 _ hinv_pos
      have hfpos : 0 < Polynomial.aeval (((m - 1 : ℕ) : ℝ) / (m : ℝ)) f := by
        have := pow_mul_aeval_inv_eq_aeval_reverse A (((m - 1 : ℕ) : ℝ) / (m : ℝ)) hx_pos.ne'
        rw [← this]
        positivity
      have hSR_eq : (S : ℝ) = (m : ℝ) ^ d₁ * Polynomial.aeval (((m - 1 : ℕ) : ℝ) / (m : ℝ)) f := by
        dsimp [S]
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le le_rfl), Finset.mul_sum]
        simp_rw [Algebra.smul_def, eq_intCast]
        push_cast
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [div_pow]
        have hpow : (m : ℝ) ^ d₁ / (m : ℝ) ^ j = (m : ℝ) ^ (d₁ - j) := by
          rw [div_eq_iff (pow_ne_zero j hmR.ne'), ← pow_add, Nat.sub_add_cancel hj']
        calc (f.coeff j : ℝ) * ((m - 1 : ℕ) : ℝ) ^ j * (m : ℝ) ^ (d₁ - j)
            = (f.coeff j : ℝ) * ((m - 1 : ℕ) : ℝ) ^ j * ((m : ℝ) ^ d₁ / (m : ℝ) ^ j) := by rw [hpow]
          _ = (m : ℝ) ^ d₁ * ((f.coeff j : ℝ) * (((m - 1 : ℕ) : ℝ) ^ j / (m : ℝ) ^ j)) := by ring
      rw [hSR_eq]
      positivity
    have hnorm_eq : ‖(S : ℂ)‖ = ‖(a : ℂ) ^ m‖ := by
      rw [hSC, hprod_eval, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [Complex.norm_intCast, norm_pow, Complex.norm_intCast,
      abs_of_pos hSR_pos, abs_of_pos (by exact_mod_cast ha_pos : (0 : ℝ) < a)] at hnorm_eq
    exact_mod_cast hnorm_eq
  exact ⟨hpart1, hpart2⟩

/-- From the exact integer identity `∑_{j=0}^{d₁} f_j (m - 1)^j m^(d₁ - j) = a^m`, deduce
`Nat.Coprime a b`, `a^(m - 1) % b = 1`, and `a^m % m = 1 ∨ a^m % m = m - 1`. -/
lemma congruences_of_eval_identity (m d₁ a b : ℕ) (f : ℤ[X])
    (hm : 6 ≤ m) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = m - 1)
    (hf_mon : f.Monic) (hdeg : f.natDegree = d₁) (hf0 : f.eval 0 = (a : ℤ))
    (hid : ∑ j ∈ Finset.range (d₁ + 1),
      f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) = (a : ℤ) ^ m) :
    Nat.Coprime a b ∧ a ^ (m - 1) % b = 1 ∧ (a ^ m % m = 1 ∨ a ^ m % m = m - 1) := by
  -- 1. Modulo m - 1 = a * b:
  have hdvd_m1 : ((m - 1 : ℕ) : ℤ) ∣ ((a : ℤ) ^ m - (a : ℤ)) := by
    rw [← hid, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_zero_eq_eval_zero, hf0]
    have htail : ((m - 1 : ℕ) : ℤ) ∣ ∑ j ∈ Finset.range d₁,
        f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ (j + 1) * (m : ℤ) ^ (d₁ - (j + 1)) := by
      refine Finset.dvd_sum fun j _ => ?_
      rw [pow_succ']
      exact ⟨f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - (j + 1)), by ring⟩
    have hhead : ((m - 1 : ℕ) : ℤ) ∣ ((a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ)) := by
      have hm1 : ((m - 1 : ℕ) : ℤ) ∣ ((m : ℤ) - 1) := by
        have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [this]
      have hpow : ((m : ℤ) - 1) ∣ ((m : ℤ) ^ d₁ - 1 ^ d₁) := sub_dvd_pow_sub_pow (m : ℤ) 1 d₁
      rw [one_pow] at hpow
      have h1 : ((m - 1 : ℕ) : ℤ) ∣ ((m : ℤ) ^ d₁ - 1) := hm1.trans hpow
      have h2 : (a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ) = (a : ℤ) * ((m : ℤ) ^ d₁ - 1) := by ring
      rw [h2]
      exact dvd_mul_of_dvd_right h1 _
    have heq : (∑ j ∈ Finset.range d₁,
        f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ (j + 1) * (m : ℤ) ^ (d₁ - (j + 1))) +
        (a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ) =
        (∑ j ∈ Finset.range d₁,
        f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ (j + 1) * (m : ℤ) ^ (d₁ - (j + 1))) +
        ((a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ)) := by ring
    rw [heq]
    exact dvd_add htail hhead
  have hdvd_ab : ((a : ℤ) * (b : ℤ)) ∣ ((a : ℤ) * ((a : ℤ) ^ (m - 1) - 1)) := by
    have h1 : ((m - 1 : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
    have h2 : (a : ℤ) ^ m - (a : ℤ) = (a : ℤ) * ((a : ℤ) ^ (m - 1) - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ']
      ring
    rwa [h1, h2] at hdvd_m1
  have hb_dvd : (b : ℤ) ∣ ((a : ℤ) ^ (m - 1) - 1) :=
    (mul_dvd_mul_iff_left (by omega : (a : ℤ) ≠ 0)).mp hdvd_ab
  have hmod_b : a ^ (m - 1) % b = 1 := by
    have hpos : 1 ≤ a ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hnat : b ∣ (a ^ (m - 1) - 1) := by
      have : ((a ^ (m - 1) - 1 : ℕ) : ℤ) = (a : ℤ) ^ (m - 1) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      exact Int.natCast_dvd_natCast.mp (this ▸ hb_dvd)
    obtain ⟨q, hq⟩ := hnat
    have heq : a ^ (m - 1) = b * q + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hcop : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hgd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hpos : 1 ≤ a ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hga_pow : Nat.gcd a b ∣ a ^ (m - 1) := dvd_pow hga (by omega)
    have hgd_sub : Nat.gcd a b ∣ (a ^ (m - 1) - 1) := by
      have hnat : b ∣ (a ^ (m - 1) - 1) := by
        have : ((a ^ (m - 1) - 1 : ℕ) : ℤ) = (a : ℤ) ^ (m - 1) - 1 := by
          rw [Nat.cast_sub hpos]; simp
        exact Int.natCast_dvd_natCast.mp (this ▸ hb_dvd)
      exact hgd.trans hnat
    have hdvd1 : Nat.gcd a b ∣ 1 := by
      have : a ^ (m - 1) = (a ^ (m - 1) - 1) + 1 := by omega
      exact (Nat.dvd_add_right hgd_sub).mp (this ▸ hga_pow)
    exact hne (Nat.dvd_one.mp hdvd1)
  -- 2. Modulo m:
  have hdvd_m : (m : ℤ) ∣ ((a : ℤ) ^ m - (-1 : ℤ) ^ d₁) := by
    rw [← hid, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hlc : f.coeff d₁ = 1 := by rw [← hdeg]; exact hf_mon.leadingCoeff
    rw [hlc, one_mul]
    have hinit : (m : ℤ) ∣ ∑ j ∈ Finset.range d₁,
        f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj' : 1 ≤ d₁ - j := by have := Finset.mem_range.mp hj; omega
      have hpow : (m : ℤ) ∣ (m : ℤ) ^ (d₁ - j) := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_right hpow _
    have hlast : (m : ℤ) ∣ (((m - 1 : ℕ) : ℤ) ^ d₁ - (-1 : ℤ) ^ d₁) := by
      have h1 : ((m - 1 : ℕ) : ℤ) - (-1 : ℤ) = (m : ℤ) := by omega
      rw [← h1]
      exact sub_dvd_pow_sub_pow _ _ d₁
    have heq : (∑ j ∈ Finset.range d₁, f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j)) +
        ((m - 1 : ℕ) : ℤ) ^ d₁ - (-1 : ℤ) ^ d₁ =
        (∑ j ∈ Finset.range d₁, f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j)) +
        (((m - 1 : ℕ) : ℤ) ^ d₁ - (-1 : ℤ) ^ d₁) := by ring
    rw [heq]
    exact dvd_add hinit hlast
  have hmod_m : a ^ m % m = 1 ∨ a ^ m % m = m - 1 := by
    rcases Nat.even_or_odd d₁ with hev | hodd
    · left
      rw [hev.neg_one_pow] at hdvd_m
      have hpos : 1 ≤ a ^ m := Nat.one_le_pow _ _ (by omega)
      have hnat : m ∣ (a ^ m - 1) := by
        have : ((a ^ m - 1 : ℕ) : ℤ) = (a : ℤ) ^ m - 1 := by rw [Nat.cast_sub hpos]; simp
        exact Int.natCast_dvd_natCast.mp (this ▸ hdvd_m)
      obtain ⟨q, hq⟩ := hnat
      have heq : a ^ m = m * q + 1 := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · right
      rw [hodd.neg_one_pow] at hdvd_m
      have hnat : m ∣ (a ^ m + 1) := by
        have : ((a ^ m + 1 : ℕ) : ℤ) = (a : ℤ) ^ m - (-1 : ℤ) := by push_cast; ring
        exact Int.natCast_dvd_natCast.mp (this ▸ hdvd_m)
      obtain ⟨q, hq⟩ := hnat
      have hq1 : 1 ≤ q := by
        have hpos : 1 ≤ a ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have heq : a ^ m = m * (q - 1) + (m - 1) := by
        have : m * q = m * (q - 1) + m := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hcop, hmod_b, hmod_m⟩

/- ### Section 3: Newton power sums and modulo `p^2` Hensel separation -/

/-- Elementary symmetric coefficient `e_j` of a monic polynomial `f` of degree `d`. -/
noncomputable def elemSymm (f : ℤ[X]) (j : ℕ) : ℤ :=
  if j ≤ f.natDegree then (-1 : ℤ) ^ j * f.coeff (f.natDegree - j) else 0

/-- Newton power sum `p_k(f)` defined recursively via Newton's identities. -/
noncomputable def powerSum (f : ℤ[X]) : ℕ → ℤ
  | 0 => (f.natDegree : ℤ)
  | k + 1 =>
    (∑ j ∈ (Finset.Ico 1 (k + 1)).attach,
      (-1 : ℤ) ^ (j.1 - 1) * elemSymm f j.1 * powerSum f (k + 1 - j.1)) +
      (-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) * elemSymm f (k + 1)
termination_by k => k
decreasing_by
  have := (Finset.mem_Ico.mp j.2).1
  omega

lemma powerSum_zero (f : ℤ[X]) : powerSum f 0 = (f.natDegree : ℤ) := by
  rw [powerSum]

lemma powerSum_succ (f : ℤ[X]) (k : ℕ) :
    powerSum f (k + 1) =
      (∑ j ∈ Finset.Ico 1 (k + 1),
        (-1 : ℤ) ^ (j - 1) * elemSymm f j * powerSum f (k + 1 - j)) +
        (-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) * elemSymm f (k + 1) := by
  rw [powerSum]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (k + 1))
    (fun j => (-1 : ℤ) ^ (j - 1) * elemSymm f j * powerSum f (k + 1 - j))

/-- Telescoping Newton identity for the roots of `∏_{r ∈ R} (X - C r)` in `ℂ[X]`. -/
lemma newton_roots_identity (R : Multiset ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ j ∈ Finset.range k,
        (if j ≤ R.card then ((R.map fun r => X - C r).prod).coeff (R.card - j) else 0) *
          (R.map fun r => r ^ (k - j)).sum) +
        (k : ℂ) * (if k ≤ R.card then ((R.map fun r => X - C r).prod).coeff (R.card - k) else 0) = 0 := by
  induction R using Multiset.induction_on with
  | empty =>
    intro k hk
    simp [show ¬ (k ≤ 0) by omega]
  | cons a R ih =>
    intro k hk
    let P : ℂ[X] := (R.map fun r => X - C r).prod
    let d : ℕ := R.card
    let P' : ℂ[X] := ((a ::ₘ R).map fun r => X - C r).prod
    have hP'_eq : P' = (X - C a) * P := by simp [P', P]
    have hP_deg : P.natDegree = d := by
      dsimp [P, d]
      rw [Polynomial.natDegree_multiset_prod_of_monic _ (fun q hq => by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
        exact Polynomial.monic_X_sub_C r)]
      simp [Polynomial.natDegree_X_sub_C]
    have hP_gt : ∀ i, d < i → P.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hi)
    -- Coefficient recurrence: P'(d + 1 - j) = P(d - j) - a * P(d + 1 - j)
    let cP (j : ℕ) : ℂ := if j ≤ d then P.coeff (d - j) else 0
    let cP' (j : ℕ) : ℂ := if j ≤ d + 1 then P'.coeff (d + 1 - j) else 0
    have hc_rec : ∀ j : ℕ, cP' j = cP j - a * (if 1 ≤ j then cP (j - 1) else 0) := by
      intro j
      dsimp [cP', cP]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, le_zero_iff, one_ne_zero, mul_zero,
          sub_zero]
        rw [hP'_eq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, hP_gt (d + 1) (by omega),
          mul_zero, sub_zero]
      · have hj1 : 1 ≤ j := by omega
        rw [if_pos hj1]
        by_cases hjd : j ≤ d
        · rw [if_pos (by omega : j ≤ d + 1), if_pos hjd, if_pos (by omega : j - 1 ≤ d)]
          have hsub : d + 1 - j = (d - j) + 1 := by omega
          have hsub2 : d - (j - 1) = d + 1 - j := by omega
          rw [hP'_eq, sub_mul, coeff_sub, hsub, coeff_X_mul, coeff_C_mul, hsub2, hsub]
        · by_cases hjd1 : j = d + 1
          · subst hjd1
            rw [if_pos le_rfl, if_neg (by omega : ¬ (d + 1 ≤ d)), if_pos (by omega : d + 1 - 1 ≤ d)]
            simp only [Nat.sub_self, Nat.add_sub_cancel, zero_sub]
            rw [hP'_eq, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
          · rw [if_neg (by omega : ¬ (j ≤ d + 1)), if_neg hjd,
              if_neg (by omega : ¬ (j - 1 ≤ d))]
            ring
    let pR (t : ℕ) : ℂ := (R.map fun r => r ^ t).sum
    have hcard' : (a ::ₘ R).card = d + 1 := Multiset.card_cons a R
    have hsum' : ∀ t : ℕ, ((a ::ₘ R).map fun r => r ^ t).sum = a ^ t + pR t := fun t => by
      simp [pR]
    simp_rw [hcard', hsum']
    change (∑ j ∈ Finset.range k, cP' j * (a ^ (k - j) + pR (k - j))) + (k : ℂ) * cP' k = 0
    have hsplit_sum :
        ∑ j ∈ Finset.range k, cP' j * (a ^ (k - j) + pR (k - j)) =
          (∑ j ∈ Finset.range k, cP' j * a ^ (k - j)) +
          (∑ j ∈ Finset.range k, cP' j * pR (k - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- First sum telescopes to cP (k - 1) * a
    have hsum1 : ∑ j ∈ Finset.range k, cP' j * a ^ (k - j) = cP (k - 1) * a := by
      have h1 : ∑ j ∈ Finset.range k, cP' j * a ^ (k - j) =
          (∑ j ∈ Finset.range k, cP j * a ^ (k - j)) -
          (∑ j ∈ Finset.range k, (if 1 ≤ j then cP (j - 1) else 0) * a ^ (k - j + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc_rec j, pow_succ]
        ring
      rw [h1]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Finset.sum_range_succ (fun j => cP j * a ^ (k' + 1 - j)) k',
        Finset.sum_range_succ' (fun j => (if 1 ≤ j then cP (j - 1) else 0) * a ^ (k' + 1 - j + 1)) k']
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, pow_one, show ¬ (1 ≤ 0) by omega,
        ↓reduceIte, zero_mul, add_zero]
      have hcongr : ∑ j ∈ Finset.range k',
          (if 1 ≤ j + 1 then cP j else 0) * a ^ (k' + 1 - (j + 1) + 1) =
          ∑ j ∈ Finset.range k', cP j * a ^ (k' + 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < k' := Finset.mem_range.mp hj
        rw [if_pos (by omega)]
        congr 2
        omega
      rw [hcongr]
      ring
    -- Second sum splits via IH at k and at k - 1
    have hsum2 : ∑ j ∈ Finset.range k, cP' j * pR (k - j) =
        -(k : ℂ) * cP k + a * (((k - 1 : ℕ) : ℂ) * cP (k - 1)) := by
      have h1 : ∑ j ∈ Finset.range k, cP' j * pR (k - j) =
          (∑ j ∈ Finset.range k, cP j * pR (k - j)) -
          a * (∑ j ∈ Finset.range k, (if 1 ≤ j then cP (j - 1) else 0) * pR (k - j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc_rec j]
        ring
      rw [h1]
      have hih_k : ∑ j ∈ Finset.range k, cP j * pR (k - j) = -(k : ℂ) * cP k := by
        have := ih k hk
        linear_combination this
      rw [hih_k]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Finset.sum_range_succ' (fun j => (if 1 ≤ j then cP (j - 1) else 0) * pR (k' + 1 - j)) k']
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
      have hcongr : ∑ j ∈ Finset.range k',
          (if 1 ≤ j + 1 then cP j else 0) * pR (k' + 1 - (j + 1)) =
          ∑ j ∈ Finset.range k', cP j * pR (k' - j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos (by omega)]
        congr 2
        omega
      rw [hcongr]
      by_cases hk'0 : k' = 0
      · subst hk'0; simp
      · have hih_k' : ∑ j ∈ Finset.range k', cP j * pR (k' - j) = -(k' : ℂ) * cP k' := by
          have := ih k' (by omega)
          linear_combination this
        rw [hih_k']
        ring
    rw [hsplit_sum, hsum1, hsum2, hc_rec k, if_pos hk]
    have hkm1 : (((k - 1 : ℕ) : ℂ) + 1) = (k : ℂ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    linear_combination a * cP (k - 1) * hkm1

/-- For any monic `f : ℤ[X]`, `powerSum f k` equals the sum of `k`-th powers of its complex roots. -/
lemma powerSum_eq_roots_sum (f : ℤ[X]) (hf : f.Monic) (k : ℕ) :
    ((powerSum f k : ℤ) : ℂ) = ((f.map (algebraMap ℤ ℂ)).roots.map fun r => r ^ k).sum := by
  let fC : ℂ[X] := f.map (algebraMap ℤ ℂ)
  have hfC_mon : fC.Monic := hf.map _
  have hsplit : fC.Splits := IsAlgClosed.splits fC
  have hcard : fC.roots.card = f.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hfC_eq : fC = (fC.roots.map fun r => X - C r).prod := by
    have h := hsplit.eq_prod_roots
    rw [hfC_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [powerSum_zero]
      simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
        mul_one, Int.cast_natCast]
      exact_mod_cast hcard.symm
    | succ k =>
      have hnewt := newton_roots_identity fC.roots (k + 1) (by omega)
      rw [← hfC_eq, hcard] at hnewt
      rw [Finset.sum_range_succ'] at hnewt
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hnewt
      have hlc : fC.coeff f.natDegree = 1 := by
        rw [show fC.coeff f.natDegree = ((f.coeff f.natDegree : ℤ) : ℂ) by
          simp [fC, Polynomial.coeff_map]]
        change (f.leadingCoeff : ℂ) = 1
        rw [hf.leadingCoeff]; simp
      rw [hlc, one_mul] at hnewt
      have hcoeff_eq : ∀ j : ℕ,
          (if j ≤ f.natDegree then fC.coeff (f.natDegree - j) else 0) =
            (-1 : ℂ) ^ j * (elemSymm f j : ℂ) := by
        intro j
        unfold elemSymm
        by_cases hj : j ≤ f.natDegree
        · rw [if_pos hj, if_pos hj]
          simp only [fC, Polynomial.coeff_map, eq_intCast, Int.cast_mul, Int.cast_pow,
            Int.cast_neg, Int.cast_one]
          rw [← mul_assoc, ← mul_pow]
          norm_num
        · rw [if_neg hj, if_neg hj]; simp
      have hsum_eq :
          (∑ j ∈ Finset.range k,
            (if j + 1 ≤ f.natDegree then fC.coeff (f.natDegree - (j + 1)) else 0) *
              (fC.roots.map fun r => r ^ (k + 1 - (j + 1))).sum) =
          -(∑ j ∈ Finset.Ico 1 (k + 1),
            (-1 : ℂ) ^ (j - 1) * (elemSymm f j : ℂ) * ((powerSum f (k + 1 - j) : ℤ) : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun j => j + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hj; omega
        · intro j hj; rw [Finset.mem_range]; rw [Finset.mem_Ico] at hj; omega
        · intro j _; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; omega
        · intro j hj
          have hj' : j < k := Finset.mem_range.mp hj
          rw [hcoeff_eq (j + 1), ← ih (k + 1 - (j + 1)) (by omega)]
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      rw [hsum_eq, hcoeff_eq (k + 1)] at hnewt
      rw [powerSum_succ]
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_natCast]
      have hsign : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ]; ring
      rw [hsign] at hnewt
      linear_combination -hnewt

/-- Additivity of `powerSum` for monic polynomials. -/
lemma powerSum_mul (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic) (k : ℕ) :
    powerSum (f * g) k = powerSum f k + powerSum g k := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add, powerSum_eq_roots_sum (f * g) (hf.mul hg) k,
    powerSum_eq_roots_sum f hf k, powerSum_eq_roots_sum g hg k]
  rw [Polynomial.map_mul, Polynomial.roots_mul
      (by rw [← Polynomial.map_mul]; exact ((hf.mul hg).map (algebraMap ℤ ℂ)).ne_zero),
    Multiset.map_add, Multiset.sum_add]

/-- `polyQ m` is monic of degree `m` for `m ≥ 2`, and `powerSum (polyQ m) k = 0` for
`1 ≤ k ≤ m - 2`. -/
lemma polyQ_monic_and_powerSum (m : ℕ) (hm : 2 ≤ m) :
    (polyQ m).Monic ∧ (polyQ m).natDegree = m ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m - 2 → powerSum (polyQ m) k = 0 := by
  have hcoeff : ∀ j : ℕ, (polyQ m).coeff j =
      (if j = m then 1 else 0) - (if j = 1 then (m : ℤ) else 0) +
        (if j = 0 then (m : ℤ) - 1 else 0) := by
    intro j
    unfold polyQ
    rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> first | omega | ring
  have hdeg : (polyQ m).natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hcoeff, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff, if_pos rfl, if_neg (by omega), if_neg (by omega)]
      omega
  have hmon : (polyQ m).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff,
      if_pos rfl, if_neg (by omega), if_neg (by omega)]
    ring
  have hps : ∀ k : ℕ, 1 ≤ k → k ≤ m - 2 → powerSum (polyQ m) k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hk2
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [powerSum_succ]
      have he0 : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → elemSymm (polyQ m) j = 0 := by
        intro j hj1 hj2
        unfold elemSymm
        rw [hdeg, if_pos (by omega), hcoeff,
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
      have hsum0 : ∑ j ∈ Finset.Ico 1 (k' + 1),
          (-1 : ℤ) ^ (j - 1) * elemSymm (polyQ m) j * powerSum (polyQ m) (k' + 1 - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [he0 j hj.1 (by omega), mul_zero, zero_mul]
      rw [hsum0, he0 (k' + 1) (by omega) hk2, mul_zero, add_zero]
  exact ⟨hmon, hdeg, hps⟩

/-- For `(X - 1)^2 * f * g = polyQ m` with `f, g` monic, `powerSum f k + powerSum g k = -2`
for all `1 ≤ k ≤ m - 2`. -/
lemma powerSum_add_eq_neg_two (m : ℕ) (hm : 3 ≤ m) (f g : ℤ[X])
    (hf : f.Monic) (hg : g.Monic) (hQ : (X - 1) ^ 2 * (f * g) = polyQ m)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2) :
    powerSum f k + powerSum g k = -2 := by
  have hx1 : (X - 1 : ℤ[X]).Monic := Polynomial.monic_X_sub_C (1 : ℤ)
  have hps1 : powerSum (X - 1 : ℤ[X]) k = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [powerSum_eq_roots_sum _ hx1 k]
    have hmap : (X - 1 : ℤ[X]).map (algebraMap ℤ ℂ) = X - C (1 : ℂ) := by simp
    rw [hmap, Polynomial.roots_X_sub_C]
    simp
  have h0 := (polyQ_monic_and_powerSum m (by omega)).2.2 k hk1 hk2
  rw [← hQ, powerSum_mul _ _ (hx1.pow 2) (hf.mul hg),
    show (X - 1 : ℤ[X]) ^ 2 = (X - 1) * (X - 1) by ring,
    powerSum_mul _ _ hx1 hx1, powerSum_mul f g hf hg, hps1] at h0
  omega

/-- If `f : ℤ[X]` is monic and `f mod p = H ^ p` in `(ZMod p)[X]`, then `p ∣ f.natDegree` and
`(p : ℤ) ∣ powerSum f k` for every `k : ℕ`. -/
lemma dvd_powerSum_of_map_eq_pow (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime)
    (H : (ZMod p)[X]) (hmap : f.map (Int.castRingHom (ZMod p)) = H ^ p) :
    p ∣ f.natDegree ∧ ∀ k : ℕ, (p : ℤ) ∣ powerSum f k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdeg_f : (f.map (Int.castRingHom (ZMod p))).natDegree = f.natDegree :=
    hf.natDegree_map (Int.castRingHom (ZMod p))
  have hdeg_eq : f.natDegree = p * H.natDegree := by
    rw [← hdeg_f, hmap, Polynomial.natDegree_pow]
  have hp_deg : p ∣ f.natDegree := ⟨H.natDegree, hdeg_eq⟩
  have hcoeff_zero : ∀ i : ℕ, ¬ (p ∣ i) → (H ^ p).coeff i = 0 := by
    intro i hi
    have hpow : ∀ G : (ZMod p)[X], G ^ p = Polynomial.expand (ZMod p) p G := by
      intro G
      induction G using Polynomial.induction_on' with
      | add P Q ihP ihQ =>
        rw [add_pow_char, map_add, ihP, ihQ]
      | monomial m c =>
        rw [Polynomial.expand_monomial, Polynomial.monomial_pow, ZMod.pow_card]
    rw [hpow H, Polynomial.coeff_expand hp.pos, if_neg hi]
  have he_dvd : ∀ j : ℕ, ¬ (p ∣ j) → (p : ℤ) ∣ elemSymm f j := by
    intro j hj
    unfold elemSymm
    by_cases hjd : j ≤ f.natDegree
    · rw [if_pos hjd]
      apply dvd_mul_of_dvd_right
      have hndvd : ¬ (p ∣ (f.natDegree - j)) := by
        intro hd
        apply hj
        have h1 : f.natDegree = (f.natDegree - j) + j := (Nat.sub_add_cancel hjd).symm
        exact (Nat.dvd_add_right hd).mp (h1 ▸ hp_deg)
      have hc0 : (Int.castRingHom (ZMod p)) (f.coeff (f.natDegree - j)) = 0 := by
        rw [← Polynomial.coeff_map, hmap]
        exact hcoeff_zero _ hndvd
      rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc0
      exact hc0
    · rw [if_neg hjd]; exact dvd_zero _
  have hps : ∀ k : ℕ, (p : ℤ) ∣ powerSum f k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        rw [powerSum_zero]
        exact_mod_cast hp_deg
      | succ k =>
        rw [powerSum_succ]
        apply dvd_add
        · refine Finset.dvd_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          exact dvd_mul_of_dvd_right (ih (k + 1 - j) (by omega)) _
        · by_cases hpk : p ∣ (k + 1)
          · have h1 : (p : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hpk
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
          · exact dvd_mul_of_dvd_right (he_dvd (k + 1) hpk) _
  exact ⟨hp_deg, hps⟩

/-- Lift a polynomial from `(ZMod p)[X]` to `ℤ[X]` via `ZMod.val`. -/
noncomputable def liftZMod {p : ℕ} [NeZero p] (q : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (q.natDegree + 1), C ((q.coeff i).val : ℤ) * X ^ i

lemma map_liftZMod {p : ℕ} [NeZero p] (q : (ZMod p)[X]) :
    (liftZMod q).map (Int.castRingHom (ZMod p)) = q := by
  ext i
  unfold liftZMod
  rw [Polynomial.map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ x ∈ Finset.range (q.natDegree + 1),
      ((C ((q.coeff x).val : ℤ) * X ^ x).map (Int.castRingHom (ZMod p))).coeff i =
        if x = i then q.coeff x else 0 := by
    intro x _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_ite, mul_one, mul_zero]
    by_cases hxi : x = i
    · rw [if_pos hxi.symm, if_pos hxi]
    · rw [if_neg (Ne.symm hxi), if_neg hxi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hi : i ∈ Finset.range (q.natDegree + 1)
  · rw [if_pos hi]
  · rw [if_neg hi]
    rw [Finset.mem_range] at hi
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- If two integer polynomials have the same reduction mod `p`, their difference is a multiple
of `C (p : ℤ)`. -/
lemma exists_sub_eq_C_mul_of_map_eq (p : ℕ) (a b : ℤ[X])
    (h : a.map (Int.castRingHom (ZMod p)) = b.map (Int.castRingHom (ZMod p))) :
    ∃ r : ℤ[X], a - b = C (p : ℤ) * r := by
  have hdvd : ∀ i : ℕ, (p : ℤ) ∣ (a - b).coeff i := by
    intro i
    have hi := congrArg (fun q => q.coeff i) h
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hi
    have h0 : ((a - b).coeff i : ZMod p) = 0 := by
      rw [Polynomial.coeff_sub, Int.cast_sub]
      exact sub_eq_zero.mpr hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  refine ⟨∑ i ∈ Finset.range ((a - b).natDegree + 1), C (((a - b).coeff i) / (p : ℤ)) * X ^ i, ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  by_cases hi : i ∈ Finset.range ((a - b).natDegree + 1)
  · rw [if_pos hi]
    exact (Int.mul_ediv_cancel' (hdvd i)).symm
  · rw [if_neg hi]
    rw [Finset.mem_range] at hi
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- One-step Hensel modulo `p^2` lemma: for `p ∣ m` (`m = p * r`, `p ∤ r`), no irreducible
factor `q ∣ X^r - 1` in `(ZMod p)[X]` coprime to `X - 1` can divide both `f mod p` and `g mod p`. -/
lemma not_dvd_both_mod_p (m p r : ℕ) (hp : p.Prime) (hm : m = p * r) (hpr : ¬ (p ∣ r))
    (f g : ℤ[X]) (hQ : (X - 1) ^ 2 * (f * g) = polyQ m)
    (q : (ZMod p)[X]) (hq_irr : Irreducible q) (hq_dvd : q ∣ (X ^ r - 1 : (ZMod p)[X]))
    (hq_ne : ¬ (q ∣ (X - 1 : (ZMod p)[X]))) :
    ¬ (q ∣ f.map (Int.castRingHom (ZMod p)) ∧ q ∣ g.map (Int.castRingHom (ZMod p))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rintro ⟨hqf, hqg⟩
  obtain ⟨w, hw⟩ := hq_dvd
  -- `X^r - 1` is separable mod `p`, so `IsCoprime q w`.
  have hsep : IsCoprime (X ^ r - 1 : (ZMod p)[X]) (Polynomial.derivative (X ^ r - 1)) := by
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro h0; exact hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
    have hder : Polynomial.derivative (X ^ r - 1 : (ZMod p)[X]) =
        C (r : ZMod p) * X ^ (r - 1) := by
      simp [Polynomial.derivative_X_pow]
    rw [hder]
    refine ⟨-1, C ((r : ZMod p)⁻¹) * X, ?_⟩
    have hpow : X * X ^ (r - 1) = (X : (ZMod p)[X]) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero fun (h : r = 0) => hpr (h ▸ dvd_zero p))]
    calc -1 * (X ^ r - 1) + C (r : ZMod p)⁻¹ * X * (C (r : ZMod p) * X ^ (r - 1))
        = -(X ^ r - 1) + C ((r : ZMod p)⁻¹ * (r : ZMod p)) * (X * X ^ (r - 1)) := by
            rw [map_mul]; ring
      _ = -(X ^ r - 1) + 1 * X ^ r := by rw [inv_mul_cancel₀ hr0, map_one, hpow]
      _ = 1 := by ring
  have hcop : IsCoprime q w := by
    have hder : Polynomial.derivative (q * w) =
        Polynomial.derivative q * w + q * Polynomial.derivative w := Polynomial.derivative_mul
    rw [hw, hder] at hsep
    obtain ⟨u, v, huv⟩ := hsep
    refine ⟨u * w + v * Polynomial.derivative w, v * Polynomial.derivative q, ?_⟩
    linear_combination huv
  obtain ⟨u, v, huv⟩ := hcop
  -- Lift `q, w, u, v` to `ℤ[X]`
  let q₀ := liftZMod q
  let w₀ := liftZMod w
  let u₀ := liftZMod u
  let v₀ := liftZMod v
  have hq₀ : q₀.map (Int.castRingHom (ZMod p)) = q := map_liftZMod q
  have hw₀ : w₀.map (Int.castRingHom (ZMod p)) = w := map_liftZMod w
  have hu₀ : u₀.map (Int.castRingHom (ZMod p)) = u := map_liftZMod u
  have hv₀ : v₀.map (Int.castRingHom (ZMod p)) = v := map_liftZMod v
  obtain ⟨h, hh⟩ := exists_sub_eq_C_mul_of_map_eq p (X ^ r - 1) (q₀ * w₀) (by
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hq₀, hw₀, hw])
  obtain ⟨c, hc⟩ := exists_sub_eq_C_mul_of_map_eq p (u₀ * q₀ + v₀ * w₀) 1 (by
    simp [Polynomial.map_add, Polynomial.map_mul, hu₀, hq₀, hv₀, hw₀, huv])
  -- One-step Hensel lift `q₁, w₁`
  let q₁ := q₀ + C (p : ℤ) * v₀ * h
  let w₁ := w₀ + C (p : ℤ) * u₀ * h
  have hq₁_map : q₁.map (Int.castRingHom (ZMod p)) = q := by
    simp [q₁, Polynomial.map_add, Polynomial.map_mul, hq₀]
  have hXr_lift : ∃ s₁ : ℤ[X], X ^ r - 1 = q₁ * w₁ + C (p : ℤ) ^ 2 * s₁ := by
    refine ⟨-(c * h + u₀ * v₀ * h ^ 2), ?_⟩
    have h1 : q₀ * w₀ = X ^ r - 1 - C (p : ℤ) * h := by linear_combination -hh
    have h2 : u₀ * q₀ + v₀ * w₀ = 1 + C (p : ℤ) * c := by linear_combination hc
    dsimp [q₁, w₁]
    linear_combination -h1 - C (p : ℤ) * h * h2
  obtain ⟨s₁, hs₁⟩ := hXr_lift
  -- Since `X^r - 1 ∣ X^m - 1`, `X^m - 1 = q₁ * U₁ + p^2 * V₁`.
  have hXm_dvd : (X ^ r - 1 : ℤ[X]) ∣ (X ^ m - 1 : ℤ[X]) := by
    rw [hm, mul_comm, pow_mul]
    simpa [one_pow] using sub_dvd_pow_sub_pow (X ^ r : ℤ[X]) 1 p
  obtain ⟨t, ht⟩ := hXm_dvd
  have hXm : X ^ m - 1 = q₁ * (w₁ * t) + C (p : ℤ) ^ 2 * (s₁ * t) := by
    rw [ht, hs₁]; ring
  -- Since `q ∣ f̄` and `q ∣ ḡ`, `f = q₁ * a₁ + p * b₁` and `g = q₁ * a₂ + p * b₂`.
  obtain ⟨af, haf⟩ := hqf
  obtain ⟨ag, hag⟩ := hqg
  obtain ⟨bf, hbf⟩ := exists_sub_eq_C_mul_of_map_eq p f (q₁ * liftZMod af) (by
    rw [Polynomial.map_mul, hq₁_map, map_liftZMod, haf])
  obtain ⟨bg, hbg⟩ := exists_sub_eq_C_mul_of_map_eq p g (q₁ * liftZMod ag) (by
    rw [Polynomial.map_mul, hq₁_map, map_liftZMod, hag])
  have hf_eq : f = q₁ * liftZMod af + C (p : ℤ) * bf := by linear_combination hbf
  have hg_eq : g = q₁ * liftZMod ag + C (p : ℤ) * bg := by linear_combination hbg
  -- Combine `(X - 1)^2 * f * g = (X^m - 1) - m * (X - 1)`
  have hQ_alt : polyQ m = (X ^ m - 1) - C (p : ℤ) * C (r : ℤ) * (X - 1) := by
    unfold polyQ
    rw [hm, Nat.cast_mul, map_sub, map_one, map_mul]
    ring
  have hfg_eq : f * g =
      q₁ * (q₁ * liftZMod af * liftZMod ag + C (p : ℤ) * (liftZMod af * bg + liftZMod ag * bf)) +
      C (p : ℤ) ^ 2 * (bf * bg) := by
    rw [hf_eq, hg_eq]; ring
  let U := w₁ * t - (X - 1) ^ 2 *
    (q₁ * liftZMod af * liftZMod ag + C (p : ℤ) * (liftZMod af * bg + liftZMod ag * bf))
  let V := s₁ * t - (X - 1) ^ 2 * (bf * bg)
  have hcomb : C (p : ℤ) * (C (r : ℤ) * (X - 1)) = q₁ * U + C (p : ℤ) ^ 2 * V := by
    dsimp [U, V]
    linear_combination hQ + hQ_alt + hXm - (X - 1) ^ 2 * hfg_eq
  -- Reduce `hcomb` mod `p`: `0 = q * Ū` implies `Ū = 0`, so `U = C p * W`.
  have hCp0 : (C (p : ℤ)).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_C]; simp
  have hCr : (C (r : ℤ)).map (Int.castRingHom (ZMod p)) = C (r : ZMod p) := by
    rw [Polynomial.map_C]; simp
  have hU_map : U.map (Int.castRingHom (ZMod p)) = 0 := by
    have h0 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hcomb
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, hCp0, hq₁_map, zero_mul, zero_pow (by omega : 2 ≠ 0),
      zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hq_irr.ne_zero
  obtain ⟨W, hW⟩ := exists_sub_eq_C_mul_of_map_eq p U 0 (by simpa using hU_map)
  rw [sub_zero] at hW
  rw [hW] at hcomb
  have hcancel : C (r : ℤ) * (X - 1) = q₁ * W + C (p : ℤ) * V := by
    apply mul_left_cancel₀ (show C (p : ℤ) ≠ 0 by simp [hp.ne_zero])
    linear_combination hcomb
  have hfin := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hcancel
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hCr, hCp0, hq₁_map,
    zero_mul, add_zero] at hfin
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h0; exact hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
  apply hq_ne
  refine ⟨C (r : ZMod p)⁻¹ * W.map (Int.castRingHom (ZMod p)), ?_⟩
  calc (X - 1 : (ZMod p)[X])
      = C (r : ZMod p)⁻¹ * (C (r : ZMod p) * (X - 1)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]
    _ = C (r : ZMod p)⁻¹ * (q * W.map (Int.castRingHom (ZMod p))) := by rw [hfin]
    _ = q * (C (r : ZMod p)⁻¹ * W.map (Int.castRingHom (ZMod p))) := by ring

/-- Helper: coprimality in `(ZMod p)[X]` via irreducible common divisors. -/
lemma isCoprime_of_irred_dvd {p : ℕ} [Fact p.Prime] {a b : (ZMod p)[X]}
    (ha : a ≠ 0) (h : ∀ q : (ZMod p)[X], Irreducible q → q ∣ a → q ∣ b → False) :
    IsCoprime a b := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h0 => ha h0.1) fun d hdu hd0 hda hdb => ?_
  obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
  exact h q hq_irr (hqd.trans hda) (hqd.trans hdb)

/-- In a UFD `(ZMod p)[X]`, if `u * v = w ^ p` with `IsCoprime u v` and `u` monic, then
`u = H ^ p` for some `H`. -/
lemma eq_pow_of_mul_eq_pow_of_isCoprime {p : ℕ} [Fact p.Prime]
    (u v w : (ZMod p)[X]) (hu : u.Monic) (hcop : IsCoprime u v) (hmul : u * v = w ^ p) :
    ∃ H : (ZMod p)[X], u = H ^ p := by
  have hgcd_unit : IsUnit (gcd u v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact isUnit_of_dvd_one
      (hab ▸ dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left u v) a)
        (dvd_mul_of_dvd_right (gcd_dvd_right u v) b))
  have hassoc : ∃ H₀ : (ZMod p)[X], Associated (H₀ ^ p) u :=
    exists_associated_pow_of_mul_eq_pow hgcd_unit hmul
  obtain ⟨H₀, hH₀⟩ := hassoc
  obtain ⟨c, hc⟩ := hH₀
  -- Since `u` is monic, `c` is a nonzero constant in `ZMod p`, and in `ZMod p`, `c = c^p`!
  have hc_deg : (c : (ZMod p)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit c.isUnit
  let c0 : ZMod p := (c : (ZMod p)[X]).coeff 0
  have hc_eq : (c : (ZMod p)[X]) = C c0 := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
  refine ⟨C c0 * H₀, ?_⟩
  rw [mul_pow, ← map_pow, ZMod.pow_card, ← hc_eq, mul_comm, hc]

/-- For every prime `p ∣ m` (with `Squarefree m`), either `f mod p` is a `p`-th power or
`g mod p` is a `p`-th power in `(ZMod p)[X]`. -/
lemma exists_map_eq_pow_prime (n p : ℕ) (hsq : Squarefree (n + 2)) (hp : p.Prime)
    (hpm : p ∣ n + 2) (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f * g = (OeisA217785.polyS n).reverse) :
    (∃ H : (ZMod p)[X], f.map (Int.castRingHom (ZMod p)) = H ^ p) ∨
      (∃ H : (ZMod p)[X], g.map (Int.castRingHom (ZMod p)) = H ^ p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let m := n + 2
  have hpm' : p ∣ m := hpm
  obtain ⟨r, hr⟩ := hpm'
  have hpr : ¬ (p ∣ r) := by
    intro hdiv
    have hsq2 : p * p ∣ m := by
      obtain ⟨t, rfl⟩ := hdiv
      exact ⟨t, by rw [hr]; ring⟩
    exact hp.not_isUnit (hsq p hsq2)
  have hQ : (X - 1) ^ 2 * (f * g) = polyQ m := by
    rw [hfg]; exact X_sub_one_sq_mul_reverse_polyS n
  let fb := f.map (Int.castRingHom (ZMod p))
  let gb := g.map (Int.castRingHom (ZMod p))
  have hfb_mon : fb.Monic := hf.map _
  have hgb_mon : gb.Monic := hg.map _
  -- `(X - 1)^2 * fb * gb = (X^r - 1)^p` in `(ZMod p)[X]`
  have hmod_eq : (X - 1 : (ZMod p)[X]) ^ 2 * (fb * gb) = (X ^ r - 1 : (ZMod p)[X]) ^ p := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQ
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one] at h1
    rw [h1]
    have hQm : (polyQ m).map (Int.castRingHom (ZMod p)) = X ^ m - 1 := by
      unfold polyQ
      rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
      have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr ⟨r, hr⟩
      simp [hm0]
      ring
    rw [hQm, hr, mul_comm, pow_mul, sub_pow_char, one_pow]
  -- Write `X^r - 1 = (X - 1) * S` in `(ZMod p)[X]`.
  have hx1_dvd : (X - 1 : (ZMod p)[X]) ∣ (X ^ r - 1 : (ZMod p)[X]) := by
    simpa [one_pow] using sub_dvd_pow_sub_pow (X : (ZMod p)[X]) 1 r
  obtain ⟨S, hS⟩ := hx1_dvd
  -- `X - 1` does not divide `S` since `p ∤ r`.
  have hx1_ndvd_S : ¬ ((X - 1 : (ZMod p)[X]) ∣ S) := by
    intro hdiv
    have hder := congrArg Polynomial.derivative hS
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at hder
    have hev := congrArg (Polynomial.eval (1 : ZMod p)) hder
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      sub_self, zero_mul, add_zero] at hev
    have hS1 : S.eval (1 : ZMod p) = 0 := by
      obtain ⟨T, hT⟩ := hdiv; rw [hT]; simp
    rw [hS1] at hev
    exact hpr ((ZMod.natCast_eq_zero_iff r p).mp hev)
  have hcancel : fb * gb = (X - 1 : (ZMod p)[X]) ^ (p - 2) * S ^ p := by
    apply mul_left_cancel₀ (show (X - 1 : (ZMod p)[X]) ^ 2 ≠ 0 from
      pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
    rw [hmod_eq, hS, mul_pow]
    have hp2 : 2 + (p - 2) = p := by have := hp.two_le; omega
    calc (X - 1 : (ZMod p)[X]) ^ p * S ^ p
        = (X - 1 : (ZMod p)[X]) ^ (2 + (p - 2)) * S ^ p := by rw [hp2]
      _ = (X - 1 : (ZMod p)[X]) ^ 2 * ((X - 1 : (ZMod p)[X]) ^ (p - 2) * S ^ p) := by
          rw [pow_add]; ring
  -- No irreducible divisor `q` of `S` divides both `fb` and `gb`
  have hno_S : ∀ q : (ZMod p)[X], Irreducible q → q ∣ S → ¬ (q ∣ fb ∧ q ∣ gb) := by
    intro q hq hqS
    apply not_dvd_both_mod_p m p r hp hr hpr f g hQ q hq (by rw [hS]; exact dvd_mul_of_dvd_right hqS _)
    intro hqx1
    have hass : Associated q (X - 1) :=
      hq.associated_of_dvd (Polynomial.irreducible_X_sub_C 1) hqx1
    exact hx1_ndvd_S (hass.symm.dvd.trans hqS)
  by_cases hp2 : p = 2
  · -- Case `p = 2`: `fb * gb = S ^ 2` and `IsCoprime fb gb`.
    subst hp2
    simp only [Nat.sub_self, pow_zero, one_mul] at hcancel
    have hcop : IsCoprime fb gb := by
      refine isCoprime_of_irred_dvd hfb_mon.ne_zero fun q hq hqf hqg => ?_
      have hqS2 : q ∣ S ^ 2 := by rw [← hcancel]; exact dvd_mul_of_dvd_left hqf gb
      exact hno_S q hq (hq.prime.dvd_of_dvd_pow hqS2) ⟨hqf, hqg⟩
    left
    exact eq_pow_of_mul_eq_pow_of_isCoprime fb gb S hfb_mon hcop hcancel
  · -- Case `p` odd: `p^2 ∤ m * (m - 1) / 2 = f(1) * g(1)`, so `(X - 1)` cannot divide both `fb, gb`.
    have hp_odd : 3 ≤ p := by have := hp.two_le; omega
    have hnot_both_x1 : ¬ ((X - 1 : (ZMod p)[X]) ∣ fb ∧ (X - 1 : (ZMod p)[X]) ∣ gb) := by
      rintro ⟨hf1, hg1⟩
      have hpf : (p : ℤ) ∣ f.eval (1 : ℤ) := by
        have h0 : fb.eval (1 : ZMod p) = 0 := by obtain ⟨T, hT⟩ := hf1; rw [hT]; simp
        rw [show fb.eval (1 : ZMod p) = ((f.eval (1 : ℤ) : ℤ) : ZMod p) by
          simp [fb, Polynomial.eval_map, Polynomial.eval₂_at_apply]] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hpg : (p : ℤ) ∣ g.eval (1 : ℤ) := by
        have h0 : gb.eval (1 : ZMod p) = 0 := by obtain ⟨T, hT⟩ := hg1; rw [hT]; simp
        rw [show gb.eval (1 : ZMod p) = ((g.eval (1 : ℤ) : ℤ) : ZMod p) by
          simp [gb, Polynomial.eval_map, Polynomial.eval₂_at_apply]] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hp2_dvd : (p : ℤ) ^ 2 ∣ (2 * (f.eval (1 : ℤ) * g.eval (1 : ℤ))) := by
        rw [pow_two]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hpf hpg) 2
      have hfg1 : f.eval (1 : ℤ) * g.eval (1 : ℤ) = (OeisA217785.polyS n).eval (1 : ℤ) := by
        have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
          rw [coeff_polyS, if_pos (Nat.zero_le _)]; simp
        rw [← Polynomial.eval_mul, hfg, (reverse_monic_props _ h0).2.2.2]
      rw [hfg1, two_mul_eval_one_polyS] at hp2_dvd
      have hp2_nat : p * p ∣ (n + 1) * (n + 2) := by
        rw [pow_two] at hp2_dvd
        exact_mod_cast hp2_dvd
      have hcop_n1 : Nat.Coprime p (n + 1) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have h1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp ⟨r, hr⟩
        exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
      have hpp_m : p * p ∣ m :=
        (hcop_n1.mul_left hcop_n1).dvd_of_dvd_mul_left hp2_nat
      exact hp.not_isUnit (hsq p hpp_m)
    have hx1_irr : Irreducible (X - 1 : (ZMod p)[X]) := Polynomial.irreducible_X_sub_C 1
    -- Since `(X - 1)` divides `fb * gb` and cannot divide both, one of `fb, gb` is coprime to `X - 1`.
    have hx1_dvd_prod : (X - 1 : (ZMod p)[X]) ∣ fb * gb := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rcases hx1_irr.prime.dvd_or_dvd hx1_dvd_prod with hfx1 | hgx1
    · right
      have hgx1_not : ¬ ((X - 1 : (ZMod p)[X]) ∣ gb) := fun h => hnot_both_x1 ⟨hfx1, h⟩
      have hcop_x1 : IsCoprime gb ((X - 1 : (ZMod p)[X]) ^ (p - 2)) :=
        (hx1_irr.coprime_iff_not_dvd.mpr hgx1_not).pow_left.symm
      have hgb_dvd : gb ∣ S ^ p := hcop_x1.dvd_of_dvd_mul_left (by rw [← hcancel]; exact dvd_mul_left gb fb)
      obtain ⟨v, hv⟩ := hgb_dvd
      have hcop_gv : IsCoprime gb v := by
        refine isCoprime_of_irred_dvd hgb_mon.ne_zero fun q hq hqg hqv => ?_
        have hqS : q ∣ S := hq.prime.dvd_of_dvd_pow (by rw [hv]; exact dvd_mul_of_dvd_left hqg v)
        have hfb_eq : fb = (X - 1 : (ZMod p)[X]) ^ (p - 2) * v := by
          apply mul_right_cancel₀ hgb_mon.ne_zero
          rw [hcancel, hv]; ring
        exact hno_S q hq hqS ⟨by rw [hfb_eq]; exact dvd_mul_of_dvd_right hqv _, hqg⟩
      exact eq_pow_of_mul_eq_pow_of_isCoprime gb v S hgb_mon hcop_gv hv.symm
    · left
      have hfx1_not : ¬ ((X - 1 : (ZMod p)[X]) ∣ fb) := fun h => hnot_both_x1 ⟨h, hgx1⟩
      have hcop_x1 : IsCoprime fb ((X - 1 : (ZMod p)[X]) ^ (p - 2)) :=
        (hx1_irr.coprime_iff_not_dvd.mpr hfx1_not).pow_left.symm
      have hfb_dvd : fb ∣ S ^ p := hcop_x1.dvd_of_dvd_mul_left (by rw [← hcancel]; exact dvd_mul_right fb gb)
      obtain ⟨v, hv⟩ := hfb_dvd
      have hcop_fv : IsCoprime fb v := by
        refine isCoprime_of_irred_dvd hfb_mon.ne_zero fun q hq hqf hqv => ?_
        have hqS : q ∣ S := hq.prime.dvd_of_dvd_pow (by rw [hv]; exact dvd_mul_of_dvd_left hqf v)
        have hgb_eq : gb = (X - 1 : (ZMod p)[X]) ^ (p - 2) * v := by
          apply mul_left_cancel₀ hfb_mon.ne_zero
          rw [hcancel, hv]; ring
        exact hno_S q hq hqS ⟨hqf, by rw [hgb_eq]; exact dvd_mul_of_dvd_right hqv _⟩
      exact eq_pow_of_mul_eq_pow_of_isCoprime fb v S hfb_mon hcop_fv hv.symm

/-- A squarefree natural number divides an integer iff every prime dividing it divides the integer. -/
lemma squarefree_int_dvd_of_prime_dvd (m : ℕ) (hsq : Squarefree m) (z : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℤ) ∣ z) : (m : ℤ) ∣ z := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨r, rfl⟩ := hpm
      have hr_sq : Squarefree r := hsq.of_mul_right
      have hr0 : r ≠ 0 := hr_sq.ne_zero
      have hpr : ¬ (p ∣ r) := by
        intro hdiv
        obtain ⟨t, rfl⟩ := hdiv
        exact hp.not_isUnit (hsq p ⟨t, by ring⟩)
      have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
      have hpz : (p : ℤ) ∣ z := h p hp (dvd_mul_right p r)
      have hr_lt : r < p * r := by
        have := hp.one_lt
        have := Nat.pos_of_ne_zero hr0
        nlinarith
      have hrz : (r : ℤ) ∣ z := ih r hr_lt
        hr_sq (fun q hq hqr => h q hq (dvd_mul_of_dvd_right hqr p))
      rw [Nat.cast_mul]
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd hpz hrz

/-- Main congruence theorem for squarefree `m = n + 2`:
1. `m ∣ d₁ * (d₁ + 2)`,
2. For all `0 ≤ k ≤ m - 2`, `(m : ℤ) ∣ (powerSum f k - d₁)`. -/
lemma squarefree_degree_and_powerSum (n : ℕ) (hn : 1 ≤ n) (hsq : Squarefree (n + 2))
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f * g = (OeisA217785.polyS n).reverse) :
    (n + 2) ∣ f.natDegree * (f.natDegree + 2) ∧
      ∀ k : ℕ, k ≤ n → ((n + 2 : ℕ) : ℤ) ∣ (powerSum f k - (f.natDegree : ℤ)) := by
  let m := n + 2
  have hQ : (X - 1) ^ 2 * (f * g) = polyQ m := by
    rw [hfg]; exact X_sub_one_sq_mul_reverse_polyS n
  have hsum_deg : f.natDegree + g.natDegree = n := by
    have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
      rw [coeff_polyS, if_pos (Nat.zero_le _)]; simp
    rw [← Polynomial.natDegree_mul hf.ne_zero hg.ne_zero, hfg,
      (reverse_monic_props _ h0).2.1, natDegree_polyS]
  have hprime : ∀ p : ℕ, p.Prime → p ∣ m →
      (p ∣ f.natDegree ∧ ∀ k, (p : ℤ) ∣ powerSum f k) ∨
      (p ∣ g.natDegree ∧ ∀ k, (p : ℤ) ∣ powerSum g k) := by
    intro p hp hpm
    rcases exists_map_eq_pow_prime n p hsq hp hpm f g hf hg hfg with ⟨H, hH⟩ | ⟨H, hH⟩
    · exact Or.inl (dvd_powerSum_of_map_eq_pow f hf p hp H hH)
    · exact Or.inr (dvd_powerSum_of_map_eq_pow g hg p hp H hH)
  have hdvd_deg : m ∣ f.natDegree * (f.natDegree + 2) := by
    have hint : (m : ℤ) ∣ ((f.natDegree * (f.natDegree + 2) : ℕ) : ℤ) := by
      refine squarefree_int_dvd_of_prime_dvd m hsq _ fun p hp hpm => ?_
      rcases hprime p hp hpm with ⟨hpf, _⟩ | ⟨hpg, _⟩
      · exact_mod_cast dvd_mul_of_dvd_left hpf (f.natDegree + 2)
      · have hpf2 : p ∣ (f.natDegree + 2) := by
          have : f.natDegree + 2 + g.natDegree = m := by omega
          exact (Nat.dvd_add_left hpg).mp (this ▸ hpm)
        exact_mod_cast dvd_mul_of_dvd_right hpf2 f.natDegree
    exact_mod_cast hint
  have hdvd_ps : ∀ k : ℕ, k ≤ n → (m : ℤ) ∣ (powerSum f k - (f.natDegree : ℤ)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [powerSum_zero]
    · refine squarefree_int_dvd_of_prime_dvd m hsq _ fun p hp hpm => ?_
      have hadd := powerSum_add_eq_neg_two m (by omega) f g hf hg hQ k (by omega) (by omega)
      rcases hprime p hp hpm with ⟨hpf, hpf_k⟩ | ⟨hpg, hpg_k⟩
      · exact dvd_sub (hpf_k k) (by exact_mod_cast hpf)
      · have h1 : powerSum f k - (f.natDegree : ℤ) =
            (g.natDegree : ℤ) - powerSum g k - (m : ℤ) := by omega
        rw [h1]
        exact dvd_sub (dvd_sub (by exact_mod_cast hpg) (hpg_k k)) (by exact_mod_cast hpm)
  exact ⟨hdvd_deg, hdvd_ps⟩

/- ### Section 4: Finite decision procedure for `6 ≤ m < 4200` -/

/-- Fast binary modular exponentiation (structurally recursive on `fuel` for fast kernel `decide`). -/
def powModGo (mod : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else if e % 2 == 0 then
      powModGo mod fuel ((b * b) % mod) (e / 2) acc
    else
      powModGo mod fuel ((b * b) % mod) (e / 2) ((acc * b) % mod)

def powMod (base exp mod : ℕ) : ℕ :=
  if mod ≤ 1 then 0
  else powModGo mod 16 (base % mod) exp 1

lemma powModGo_eq (mod fuel b e acc : ℕ) (hacc : acc < mod) (he : e < 2 ^ fuel) :
    powModGo mod fuel b e acc = (acc * b ^ e) % mod := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp only [powModGo, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ fuel ih =>
    unfold powModGo
    have hmod0 : 0 < mod := lt_of_le_of_lt (Nat.zero_le acc) hacc
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · have hbeq0 : (e == 0) = false := beq_eq_false_iff_ne.mpr he0
      rw [hbeq0, if_neg Bool.false_ne_true]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      by_cases hev : e % 2 = 0
      · have hbeq2 : (e % 2 == 0) = true := beq_iff_eq.mpr hev
        rw [hbeq2, if_pos rfl, ih ((b * b) % mod) (e / 2) acc hacc hdiv_lt]
        have heq : 2 * (e / 2) = e := by omega
        calc (acc * ((b * b) % mod) ^ (e / 2)) % mod
            = (acc * (b * b) ^ (e / 2)) % mod := by
                rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % mod := by rw [← pow_two, ← pow_mul, heq]
      · have hbeq2 : (e % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        rw [hbeq2, if_neg Bool.false_ne_true,
          ih ((b * b) % mod) (e / 2) ((acc * b) % mod) (Nat.mod_lt _ hmod0) hdiv_lt]
        have heq : 2 * (e / 2) + 1 = e := by omega
        calc ((acc * b) % mod * ((b * b) % mod) ^ (e / 2)) % mod
            = ((acc * b) * (b * b) ^ (e / 2)) % mod := by
                rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % mod := by
                rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ', heq]

lemma powMod_eq (base exp mod : ℕ) (hmod : 1 < mod) (hexp : exp < 65536) :
    powMod base exp mod = base ^ exp % mod := by
  unfold powMod
  rw [if_neg (by omega), powModGo_eq mod 16 (base % mod) exp 1 hmod (by omega), one_mul,
    ← Nat.pow_mod]

/-- Balanced binary-tree universal quantifier over `[start, start + count)` (depth ≤ 14,
zero `maxRecDepth` risk in kernel `decide`). -/
def allRangeGo (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | _, s, 1 => p s
  | 0, _, _ => false
  | d + 1, s, n =>
    let h := n / 2
    allRangeGo p d s h && allRangeGo p d (s + h) (n - h)

def allRange (start count : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeGo p 14 start count

lemma allRangeGo_eq_true (p : ℕ → Bool) (d start count : ℕ) (hc : count ≤ 2 ^ d) :
    allRangeGo p d start count = true ↔ ∀ i < count, p (start + i) = true := by
  induction d generalizing start count with
  | zero =>
    have hle1 : count ≤ 1 := by simpa using hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · simp [allRangeGo]
    · simp only [allRangeGo]
      constructor
      · intro h i hi
        have hi0 : i = 0 := by omega
        simpa [hi0] using h
      · intro h; simpa using h 0 (by omega)
  | succ d ih =>
    cases count with
    | zero => simp [allRangeGo]
    | succ c =>
      cases c with
      | zero =>
        change p start = true ↔ ∀ i < 1, p (start + i) = true
        constructor
        · intro h i hi
          have hi0 : i = 0 := by omega
          simpa [hi0] using h
        · intro h; simpa using h 0 (by omega)
      | succ c' =>
        let n := c' + 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
        have hh1 : n / 2 ≤ 2 ^ d := by omega
        have hh2 : n - n / 2 ≤ 2 ^ d := by omega
        change (allRangeGo p d start (n / 2) && allRangeGo p d (start + n / 2) (n - n / 2)) = true ↔
          ∀ i < n, p (start + i) = true
        rw [Bool.and_eq_true, ih start (n / 2) hh1, ih (start + n / 2) (n - n / 2) hh2]
        constructor
        · rintro ⟨hL, hR⟩ i hi
          by_cases hil : i < n / 2
          · exact hL i hil
          · have := hR (i - n / 2) (by omega)
            rwa [show start + n / 2 + (i - n / 2) = start + i by omega] at this
        · intro h
          refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
          have := h (n / 2 + i) (by omega)
          rwa [show start + (n / 2 + i) = start + n / 2 + i by omega] at this

lemma allRange_eq_true (start count : ℕ) (p : ℕ → Bool) (hc : count ≤ 16384) :
    allRange start count p = true ↔ ∀ i < count, p (start + i) = true :=
  allRangeGo_eq_true p 14 start count (by omega)

/-- Zero-allocation existential quantifier over `[start, start + count)`. -/
def anyRange (start : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, p => if p start then true else anyRange (start + 1) k p

lemma anyRange_eq_true (start count : ℕ) (p : ℕ → Bool) :
    anyRange start count p = true ↔ ∃ i < count, p (start + i) = true := by
  induction count generalizing start with
  | zero => simp [anyRange]
  | succ k ih =>
    unfold anyRange
    constructor
    · intro h
      cases hp : p start with
      | true => exact ⟨0, by omega, by simpa using hp⟩
      | false =>
        rw [hp] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i', hi', hpi'⟩ := (ih (start + 1)).mp h
        exact ⟨i' + 1, by omega, by rwa [show start + (i' + 1) = start + 1 + i' by omega]⟩
    · rintro ⟨i, hi, hpi⟩
      cases hp : p start with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases i with
        | zero => simp [hp] at hpi
        | succ i' =>
          exact (ih (start + 1)).mpr ⟨i', by omega, by rwa [show start + 1 + i' = start + (i' + 1) by omega]⟩

/-- Fast squarefree check for `m < 4200` via the 18 prime squares `< 4200`. -/
def isSqfSmall (m : ℕ) : Bool :=
  m % 4 != 0 && m % 9 != 0 && m % 25 != 0 && m % 49 != 0 &&
  m % 121 != 0 && m % 169 != 0 && m % 289 != 0 && m % 361 != 0 &&
  m % 529 != 0 && m % 841 != 0 && m % 961 != 0 && m % 1369 != 0 &&
  m % 1681 != 0 && m % 1849 != 0 && m % 2209 != 0 && m % 2809 != 0 &&
  m % 3481 != 0 && m % 3721 != 0

/-- Check if there exists `t ∈ [1..25]` (`t ≤ m`) witnessing impossibility of
`(m - 1)^d₁ < a^m < 2 * (m - 1)^(d₁ + 2)`. -/
def killedBySmallT (m a d₁ : ℕ) : Bool :=
  anyRange 1 25 fun t =>
    let q := (t * d₁) / m
    let r := (t * (d₁ + 2) + m - 1) / m
    decide (t ≤ m ∧ (a ^ t ≤ (m - 1) ^ q ∨ 2 * (m - 1) ^ r ≤ a ^ t))

lemma not_window_of_killedBySmallT (m a d₁ : ℕ) (hm : 6 ≤ m) (ha : 2 ≤ a)
    (hkill : killedBySmallT m a d₁ = true) :
    ¬ ((m - 1) ^ d₁ < a ^ m ∧ a ^ m < 2 * (m - 1) ^ (d₁ + 2)) := by
  unfold killedBySmallT at hkill
  rw [anyRange_eq_true] at hkill
  obtain ⟨i, _, hi⟩ := hkill
  simp only [decide_eq_true_eq] at hi
  rintro ⟨hlo, hhi⟩
  let t := 1 + i
  have ht1 : 1 ≤ t := by omega
  let q := (t * d₁) / m
  let r := (t * (d₁ + 2) + m - 1) / m
  obtain ⟨htm, hle | hge⟩ := hi
  · have hqm : q * m ≤ t * d₁ := Nat.div_mul_le_self (t * d₁) m
    have h1 : ((m - 1) ^ q) ^ m ≤ ((m - 1) ^ d₁) ^ t := by
      rw [← pow_mul, ← pow_mul, mul_comm d₁ t]
      exact Nat.pow_le_pow_right (by omega) hqm
    have h2 : ((m - 1) ^ d₁) ^ t < (a ^ m) ^ t := Nat.pow_lt_pow_left hlo (by omega)
    have h3 : (a ^ m) ^ t = (a ^ t) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h4 : (a ^ t) ^ m ≤ ((m - 1) ^ q) ^ m := Nat.pow_le_pow_left hle m
    have h12 : ((m - 1) ^ q) ^ m < (a ^ m) ^ t := lt_of_le_of_lt h1 h2
    rw [h3] at h12
    exact lt_irrefl _ (lt_of_lt_of_le h12 h4)
  · have hrm : t * (d₁ + 2) ≤ r * m := by
      have hdiv : m * r + (t * (d₁ + 2) + m - 1) % m = t * (d₁ + 2) + m - 1 :=
        Nat.div_add_mod (t * (d₁ + 2) + m - 1) m
      have hmod := Nat.mod_lt (t * (d₁ + 2) + m - 1) (by omega : 0 < m)
      have : r * m = m * r := mul_comm r m
      omega
    have h1 : (a ^ t) ^ m = (a ^ m) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : (a ^ m) ^ t < (2 * (m - 1) ^ (d₁ + 2)) ^ t := Nat.pow_lt_pow_left hhi (by omega)
    have h3 : (2 * (m - 1) ^ (d₁ + 2)) ^ t ≤ (2 * (m - 1) ^ r) ^ m := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (d₁ + 2) t]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) htm)
        (Nat.pow_le_pow_right (by omega) hrm)
    have h4 : (2 * (m - 1) ^ r) ^ m ≤ (a ^ t) ^ m := Nat.pow_le_pow_left hge m
    exact lt_irrefl _ (lt_of_lt_of_le (h1 ▸ h2) (h3.trans h4))

/-- Check a single factor pair `(a, b)` for fixed `m`. -/
def checkPair (m a b : ℕ) : Bool :=
  if a < 2 || b < 2 || Nat.gcd a b != 1 then true
  else if powMod a (m - 1) b != 1 || powMod b (m - 1) a != 1 then true
  else
    let am := powMod a m m
    let bm := powMod b m m
    if (am != 1 && am != m - 1) || (bm != 1 && bm != m - 1) then true
    else
      allRange 1 (m / 2) fun d₁ =>
        if (d₁ * (d₁ + 2)) % m != 0 then true
        else killedBySmallT m a d₁

/-- Check that for a fixed `m < 4200`, no valid `(a, b, d₁)` with `a * b = m - 1` and
`2 * d₁ ≤ m - 2` survives the congruences + `m ∣ d₁(d₁+2)` + window. -/
def checkSingleM (m : ℕ) : Bool :=
  if !isSqfSmall m then true
  else
    allRange 2 63 fun k =>
      if m - 1 < k * k || (m - 1) % k != 0 then true
      else
        let q := (m - 1) / k
        checkPair m k q && checkPair m q k

def checkRange (lo len : ℕ) : Bool :=
  allRange lo len checkSingleM

set_option maxHeartbeats 800000 in
lemma checkRange_0 : checkRange 6 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_1 : checkRange 271 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_2 : checkRange 536 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_3 : checkRange 801 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_4a : checkRange 1066 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_4b : checkRange 1199 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_5 : checkRange 1331 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_6a : checkRange 1596 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_6b : checkRange 1729 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_7 : checkRange 1861 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_8 : checkRange 2126 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_9a : checkRange 2391 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_9b : checkRange 2524 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_10 : checkRange 2656 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_11 : checkRange 2921 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_12a : checkRange 3186 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_12b : checkRange 3319 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_13 : checkRange 3451 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_14 : checkRange 3716 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_15 : checkRange 3981 219 = true := by decide

lemma small_m_impossible (m a b d₁ : ℕ) (hm6 : 6 ≤ m) (hm_lt : m < 4200)
    (hsq : Squarefree m) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = m - 1)
    (hcop : Nat.Coprime a b) (hmod_b : a ^ (m - 1) % b = 1) (hmod_a : b ^ (m - 1) % a = 1)
    (hmod_am : a ^ m % m = 1 ∨ a ^ m % m = m - 1)
    (hmod_bm : b ^ m % m = 1 ∨ b ^ m % m = m - 1)
    (hd1_lo : 1 ≤ d₁) (hd1_half : 2 * d₁ ≤ m - 2) (hdvd : m ∣ d₁ * (d₁ + 2))
    (hwin : (m - 1) ^ d₁ < a ^ m ∧ a ^ m < 2 * (m - 1) ^ (d₁ + 2)) : False := by
  have hchk : checkSingleM m = true := by
    have hmem : ∀ lo len, len ≤ 16384 → checkRange lo len = true → lo ≤ m → m < lo + len →
        checkSingleM m = true := by
      intro lo len hlen hcr hlo hhi
      unfold checkRange at hcr
      rw [allRange_eq_true _ _ _ hlen] at hcr
      have := hcr (m - lo) (by omega)
      rwa [show lo + (m - lo) = m by omega] at this
    by_cases h0 : m < 271
    · exact hmem 6 265 (by omega) checkRange_0 hm6 (by omega)
    by_cases h1 : m < 536
    · exact hmem 271 265 (by omega) checkRange_1 (by omega) (by omega)
    by_cases h2 : m < 801
    · exact hmem 536 265 (by omega) checkRange_2 (by omega) (by omega)
    by_cases h3 : m < 1066
    · exact hmem 801 265 (by omega) checkRange_3 (by omega) (by omega)
    by_cases h4a : m < 1199
    · exact hmem 1066 133 (by omega) checkRange_4a (by omega) (by omega)
    by_cases h4b : m < 1331
    · exact hmem 1199 132 (by omega) checkRange_4b (by omega) (by omega)
    by_cases h5 : m < 1596
    · exact hmem 1331 265 (by omega) checkRange_5 (by omega) (by omega)
    by_cases h6a : m < 1729
    · exact hmem 1596 133 (by omega) checkRange_6a (by omega) (by omega)
    by_cases h6b : m < 1861
    · exact hmem 1729 132 (by omega) checkRange_6b (by omega) (by omega)
    by_cases h7 : m < 2126
    · exact hmem 1861 265 (by omega) checkRange_7 (by omega) (by omega)
    by_cases h8 : m < 2391
    · exact hmem 2126 265 (by omega) checkRange_8 (by omega) (by omega)
    by_cases h9a : m < 2524
    · exact hmem 2391 133 (by omega) checkRange_9a (by omega) (by omega)
    by_cases h9b : m < 2656
    · exact hmem 2524 132 (by omega) checkRange_9b (by omega) (by omega)
    by_cases h10 : m < 2921
    · exact hmem 2656 265 (by omega) checkRange_10 (by omega) (by omega)
    by_cases h11 : m < 3186
    · exact hmem 2921 265 (by omega) checkRange_11 (by omega) (by omega)
    by_cases h12a : m < 3319
    · exact hmem 3186 133 (by omega) checkRange_12a (by omega) (by omega)
    by_cases h12b : m < 3451
    · exact hmem 3319 132 (by omega) checkRange_12b (by omega) (by omega)
    by_cases h13 : m < 3716
    · exact hmem 3451 265 (by omega) checkRange_13 (by omega) (by omega)
    by_cases h14 : m < 3981
    · exact hmem 3716 265 (by omega) checkRange_14 (by omega) (by omega)
    · exact hmem 3981 219 (by omega) checkRange_15 (by omega) (by omega)
  have hsq_mod : ∀ d : ℕ, 2 ≤ d → (m % (d * d) != 0) = true := by
    intro d hd
    simp only [bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
    intro hdvd2
    have hu := hsq d hdvd2
    rw [Nat.isUnit_iff] at hu
    omega
  have hsq_b : isSqfSmall m = true := by
    unfold isSqfSmall
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hsq_mod 2 (by omega), hsq_mod 3 (by omega)⟩, hsq_mod 5 (by omega)⟩,
      hsq_mod 7 (by omega)⟩, hsq_mod 11 (by omega)⟩, hsq_mod 13 (by omega)⟩,
      hsq_mod 17 (by omega)⟩, hsq_mod 19 (by omega)⟩, hsq_mod 23 (by omega)⟩,
      hsq_mod 29 (by omega)⟩, hsq_mod 31 (by omega)⟩, hsq_mod 37 (by omega)⟩,
      hsq_mod 41 (by omega)⟩, hsq_mod 43 (by omega)⟩, hsq_mod 47 (by omega)⟩,
      hsq_mod 53 (by omega)⟩, hsq_mod 59 (by omega)⟩, hsq_mod 61 (by omega)⟩
  unfold checkSingleM at hchk
  rw [hsq_b] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rw [allRange_eq_true _ _ _ (by omega)] at hchk
  have hpair : checkPair m a b = true := by
    rcases le_total a b with hab_le | hba_le
    · have ha_sq : a * a ≤ m - 1 := by
        calc a * a ≤ a * b := Nat.mul_le_mul_left a hab_le
          _ = m - 1 := hab
      have ha65 : a < 65 := by
        by_contra hge; push Not at hge
        have : 65 * 65 ≤ a * a := Nat.mul_le_mul hge hge
        omega
      have hk := hchk (a - 2) (by omega)
      have ha_eq : 2 + (a - 2) = a := by omega
      have hdiv_a : (m - 1) % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b, hab.symm⟩
      have hb_eq : (m - 1) / a = b := by rw [← hab, Nat.mul_div_cancel_left b (by omega)]
      have hcond : (decide (m - 1 < a * a) || ((m - 1) % a != 0)) = false := by
        simp [hdiv_a, show ¬ (m - 1 < a * a) by omega]
      simp only [ha_eq, hcond, Bool.false_eq_true, ↓reduceIte, hb_eq, Bool.and_eq_true] at hk
      exact hk.1
    · have hb_sq : b * b ≤ m - 1 := by
        calc b * b ≤ a * b := Nat.mul_le_mul_right b hba_le
          _ = m - 1 := hab
      have hb65 : b < 65 := by
        by_contra hge; push Not at hge
        have : 65 * 65 ≤ b * b := Nat.mul_le_mul hge hge
        omega
      have hk := hchk (b - 2) (by omega)
      have hb_eq : 2 + (b - 2) = b := by omega
      have hdiv_b : (m - 1) % b = 0 := Nat.mod_eq_zero_of_dvd ⟨a, by rw [mul_comm, hab]⟩
      have ha_eq : (m - 1) / b = a := by rw [← hab, Nat.mul_div_cancel a (by omega)]
      have hcond : (decide (m - 1 < b * b) || ((m - 1) % b != 0)) = false := by
        simp [hdiv_b, show ¬ (m - 1 < b * b) by omega]
      simp only [hb_eq, hcond, Bool.false_eq_true, ↓reduceIte, ha_eq, Bool.and_eq_true] at hk
      exact hk.2
  unfold checkPair at hpair
  have hgcd1 : Nat.gcd a b = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
  have hp1 : powMod a (m - 1) b = 1 := by rw [powMod_eq a (m - 1) b (by omega) (by omega), hmod_b]
  have hp2 : powMod b (m - 1) a = 1 := by rw [powMod_eq b (m - 1) a (by omega) (by omega), hmod_a]
  have hp3 : powMod a m m = 1 ∨ powMod a m m = m - 1 := by
    rw [powMod_eq a m m (by omega) (by omega)]; exact hmod_am
  have hp4 : powMod b m m = 1 ∨ powMod b m m = m - 1 := by
    rw [powMod_eq b m m (by omega) (by omega)]; exact hmod_bm
  have hcond1 : (decide (a < 2) || decide (b < 2) || (Nat.gcd a b != 1)) = false := by
    simp [hgcd1, show ¬ (a < 2) by omega, show ¬ (b < 2) by omega]
  have hcond2 : ((powMod a (m - 1) b != 1) || (powMod b (m - 1) a != 1)) = false := by
    simp [hp1, hp2]
  have hcond3 :
      (((powMod a m m != 1) && (powMod a m m != m - 1)) ||
       ((powMod b m m != 1) && (powMod b m m != m - 1))) = false := by
    rcases hp3 with h3 | h3 <;> rcases hp4 with h4 | h4 <;> simp [h3, h4]
  simp only [hcond1, hcond2, hcond3, Bool.false_eq_true, ↓reduceIte] at hpair
  rw [allRange_eq_true _ _ _ (by omega)] at hpair
  have h2 := hpair (d₁ - 1) (by omega)
  have hd_eq : 1 + (d₁ - 1) = d₁ := by omega
  have hmod_d : (d₁ * (d₁ + 2)) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp only [hd_eq, hmod_d, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h2
  exact not_window_of_killedBySmallT m a d₁ hm6 ha h2 hwin

/- ### Section 5: Root angular separation and weighted power-sum upper bound (`m ≥ 4200`) -/

/-- All complex roots of `(polyS n).reverse` are simple (`Nodup`). -/
lemma nodup_roots_reverse_polyS (n : ℕ) (hn : 1 ≤ n) :
    ((OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)).roots.Nodup := by
  let pC : ℂ[X] := (OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)
  have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
    rw [coeff_polyS, if_pos (Nat.zero_le _)]; simp
  have hpC_mon : pC.Monic := (reverse_monic_props _ h0).1.map _
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  by_contra hgt
  push Not at hgt
  have h2 : 2 ≤ pC.rootMultiplicity r := by
    rwa [← Polynomial.count_roots]
  have hdvd2 : (X - C r) ^ 2 ∣ pC :=
    (Polynomial.le_rootMultiplicity_iff hpC_mon.ne_zero).mp h2
  have hQ_eq : (X - C (1 : ℂ)) ^ 2 * pC = (polyQ (n + 2)).map (algebraMap ℤ ℂ) := by
    have := congrArg (Polynomial.map (algebraMap ℤ ℂ)) (X_sub_one_sq_mul_reverse_polyS n)
    simpa [pC] using this
  have hQ_dvd2 : (X - C r) ^ 2 ∣ (polyQ (n + 2)).map (algebraMap ℤ ℂ) :=
    hQ_eq ▸ dvd_mul_of_dvd_right hdvd2 _
  obtain ⟨W, hW⟩ := hQ_dvd2
  have hder := congrArg Polynomial.derivative hW
  have hQ_der : Polynomial.derivative ((polyQ (n + 2)).map (algebraMap ℤ ℂ)) =
      C ((n + 2 : ℕ) : ℂ) * (X ^ (n + 1) - 1) := by
    have hQ_map : (polyQ (n + 2)).map (algebraMap ℤ ℂ) =
        X ^ (n + 2) - C ((n + 2 : ℕ) : ℂ) * X + C (((n + 2 : ℕ) : ℂ) - 1) := by
      unfold polyQ
      rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
      simp
    rw [hQ_map, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero,
      show n + 2 - 1 = n + 1 by omega]
    ring
  rw [hQ_der] at hder
  have hev := congrArg (Polynomial.eval r) hder
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    mul_one, Polynomial.eval_add, sub_self, show 2 - 1 = 1 by rfl, pow_one, mul_zero, zero_mul,
    add_zero, zero_pow (by omega : 2 ≠ 0)] at hev
  have hr_pow : r ^ (n + 1) = 1 := by
    have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have h0' := (mul_eq_zero.mp hev).resolve_left hne
    linear_combination h0'
  have hr_norm : ‖r‖ ^ (n + 1) = 1 := by rw [← norm_pow, hr_pow, norm_one]
  have hr_mem : r ∈ pC.roots := Multiset.count_pos.mp (lt_trans Nat.zero_lt_one hgt)
  have hr0 : Polynomial.aeval r (OeisA217785.polyS n).reverse = 0 := by
    have := (Polynomial.mem_roots'.mp hr_mem).2
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
    exact this
  have hgt1 : 1 < ‖r‖ := (root_props_of_reverse n r hr0).1
  have hpow_gt : 1 < ‖r‖ ^ (n + 1) := one_lt_pow₀ hgt1 (by omega)
  linarith

/-- Zero-calculus strict monotonicity of the root radius `ρ(θ)` for `θ ∈ (0, π)`. -/
lemma radius_strictMono_of_cos_gt (m : ℕ) (hm : 2 ≤ m) (c₁ c₂ ρ₁ ρ₂ : ℝ)
    (hc1 : c₁ < 1) (hc12 : c₂ < c₁) (hρ1 : 1 < ρ₁) (hρ2 : 1 < ρ₂)
    (heq1 : ρ₁ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₁ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₁ * c₁ +
      ((m - 1 : ℕ) : ℝ) ^ 2)
    (heq2 : ρ₂ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₂ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * c₂ +
      ((m - 1 : ℕ) : ℝ) ^ 2) :
    ρ₁ < ρ₂ := by
  by_contra hle
  push Not at hle
  let h (x : ℝ) : ℝ :=
    x ^ (2 * m) - (m : ℝ) ^ 2 * x ^ 2 + 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * x * c₁ -
      ((m - 1 : ℕ) : ℝ) ^ 2
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hh1 : h 1 < 0 := by
    dsimp [h]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have : (1 : ℝ) ^ (2 * m) - (m : ℝ) ^ 2 * 1 ^ 2 +
        2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * 1 * c₁ - ((m - 1 : ℕ) : ℝ) ^ 2 =
        -2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c₁)) := by rw [hm_eq]; ring
    rw [this]
    have hpos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c₁) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    linarith
  have hhρ1 : h ρ₁ = 0 := by dsimp [h]; linarith
  have hhρ2 : 0 < h ρ₂ := by
    dsimp [h]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    rw [show ρ₂ ^ (2 * m) - (m : ℝ) ^ 2 * ρ₂ ^ 2 +
      2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * c₁ - ((m - 1 : ℕ) : ℝ) ^ 2 =
      2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * (c₁ - c₂)) by linarith]
    have hpos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * (c₁ - c₂) :=
      mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith)
    linarith
  -- Secant slope `q(x) = (h(x) - h(1)) / (x - 1)` is monotone on `[1, ∞)`.
  let q (x : ℝ) : ℝ :=
    (∑ k ∈ Finset.range (2 * m), x ^ k) - (m : ℝ) ^ 2 * (x + 1) +
      2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c₁
  have hfactor : ∀ x : ℝ, (x - 1) * q x = h x - h 1 := by
    intro x
    dsimp [q, h]
    have hgeom : (x - 1) * ∑ k ∈ Finset.range (2 * m), x ^ k = x ^ (2 * m) - 1 := by
      have := geom_sum_mul x (2 * m)
      linear_combination this
    linear_combination hgeom
  have hq_mono : q ρ₂ ≤ q ρ₁ := by
    dsimp [q]
    have hdiff :
        ((∑ k ∈ Finset.range (2 * m), ρ₁ ^ k) - (m : ℝ) ^ 2 * (ρ₁ + 1) +
          2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c₁) -
        ((∑ k ∈ Finset.range (2 * m), ρ₂ ^ k) - (m : ℝ) ^ 2 * (ρ₂ + 1) +
          2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c₁) =
        (∑ k ∈ Finset.range (2 * m), (ρ₁ ^ k - ρ₂ ^ k)) - (m : ℝ) ^ 2 * (ρ₁ - ρ₂) := by
      rw [Finset.sum_sub_distrib]; ring
    suffices hnn : 0 ≤ (∑ k ∈ Finset.range (2 * m), (ρ₁ ^ k - ρ₂ ^ k)) - (m : ℝ) ^ 2 * (ρ₁ - ρ₂) by
      linarith
    have hterm : ∀ k : ℕ, (k : ℝ) * (ρ₁ - ρ₂) ≤ ρ₁ ^ k - ρ₂ ^ k := by
      intro k
      have hgeom : ρ₁ ^ k - ρ₂ ^ k = (ρ₁ - ρ₂) * ∑ j ∈ Finset.range k, ρ₁ ^ j * ρ₂ ^ (k - 1 - j) := by
        rw [mul_comm]; exact (geom_sum₂_mul ρ₁ ρ₂ k).symm
      rw [hgeom]
      have hsum_ge : (k : ℝ) ≤ ∑ j ∈ Finset.range k, ρ₁ ^ j * ρ₂ ^ (k - 1 - j) := by
        calc (k : ℝ) = ∑ _j ∈ Finset.range k, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ Finset.range k, ρ₁ ^ j * ρ₂ ^ (k - 1 - j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 : (1 : ℝ) ≤ ρ₁ ^ j := one_le_pow₀ hρ1.le
              have h2 : (1 : ℝ) ≤ ρ₂ ^ (k - 1 - j) := one_le_pow₀ hρ2.le
              nlinarith
      nlinarith
    have hsum_lb : (∑ k ∈ Finset.range (2 * m), ((k : ℝ) * (ρ₁ - ρ₂))) ≤
        ∑ k ∈ Finset.range (2 * m), (ρ₁ ^ k - ρ₂ ^ k) :=
      Finset.sum_le_sum fun k _ => hterm k
    have harith : (∑ k ∈ Finset.range (2 * m), (k : ℝ)) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have hnat : 2 * ∑ k ∈ Finset.range (2 * m), k = (2 * m) * (2 * m - 1) := by
        have := Finset.sum_range_id_mul_two (2 * m)
        linarith
      have hcast : 2 * ∑ k ∈ Finset.range (2 * m), (k : ℝ) = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
        have h1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h2 : (2 * ∑ k ∈ Finset.range (2 * m), k : ℕ) = (2 * m) * (2 * m - 1) := hnat
        have h3 : ((2 * ∑ k ∈ Finset.range (2 * m), k : ℕ) : ℝ) =
            (((2 * m) * (2 * m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h3
        rw [h1] at h3
        exact h3
      linarith
    rw [← Finset.sum_mul, harith] at hsum_lb
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmq : (m : ℝ) ^ 2 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
    have hmul : (m : ℝ) ^ 2 * (ρ₁ - ρ₂) ≤ (m : ℝ) * (2 * (m : ℝ) - 1) * (ρ₁ - ρ₂) :=
      mul_le_mul_of_nonneg_right hmq (by linarith)
    linarith
  have h1 := hfactor ρ₁
  have h2 := hfactor ρ₂
  rw [hhρ1, zero_sub] at h1
  have hq1_pos : 0 < q ρ₁ := by nlinarith
  have hbound : h ρ₂ - h 1 ≤ (ρ₂ - 1) * q ρ₁ := by nlinarith
  have hbound2 : (ρ₂ - 1) * q ρ₁ ≤ (ρ₁ - 1) * q ρ₁ := by nlinarith
  linarith

/-- Same-angle uniqueness: two roots with the same `arg ∈ (0, π)` have the same radius. -/
lemma radius_eq_of_cos_eq (m : ℕ) (hm : 2 ≤ m) (c ρ₁ ρ₂ : ℝ)
    (hc1 : c < 1) (hρ1 : 1 < ρ₁) (hρ2 : 1 < ρ₂)
    (heq1 : ρ₁ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₁ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₁ * c +
      ((m - 1 : ℕ) : ℝ) ^ 2)
    (heq2 : ρ₂ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₂ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * c +
      ((m - 1 : ℕ) : ℝ) ^ 2) :
    ρ₁ = ρ₂ := by
  by_contra hne
  -- Symmetrically assume ρ₂ < ρ₁ and use strict convexity of `q(x)` from above
  suffices hlt : ∀ x y : ℝ, 1 < y → y < x →
      x ^ (2 * m) = (m : ℝ) ^ 2 * x ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * x * c +
        ((m - 1 : ℕ) : ℝ) ^ 2 →
      y ^ (2 * m) = (m : ℝ) ^ 2 * y ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * y * c +
        ((m - 1 : ℕ) : ℝ) ^ 2 → False by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt ρ₂ ρ₁ hρ1 h heq2 heq1
    · exact hlt ρ₁ ρ₂ hρ2 h heq1 heq2
  intro x y hy hyx hx hy'
  let h (t : ℝ) : ℝ :=
    t ^ (2 * m) - (m : ℝ) ^ 2 * t ^ 2 + 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t * c -
      ((m - 1 : ℕ) : ℝ) ^ 2
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hh1 : h 1 < 0 := by
    dsimp [h]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have : (1 : ℝ) ^ (2 * m) - (m : ℝ) ^ 2 * 1 ^ 2 +
        2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * 1 * c - ((m - 1 : ℕ) : ℝ) ^ 2 =
        -2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c)) := by rw [hm_eq]; ring
    rw [this]
    have hpos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    linarith
  have hhx : h x = 0 := by dsimp [h]; linarith
  have hhy : h y = 0 := by dsimp [h]; linarith
  let q (t : ℝ) : ℝ :=
    (∑ k ∈ Finset.range (2 * m), t ^ k) - (m : ℝ) ^ 2 * (t + 1) +
      2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c
  have hfactor : ∀ t : ℝ, (t - 1) * q t = h t - h 1 := by
    intro t; dsimp [q, h]
    linear_combination geom_sum_mul t (2 * m)
  have hq_mono : q y ≤ q x := by
    dsimp [q]
    suffices hnn : 0 ≤ (∑ k ∈ Finset.range (2 * m), (x ^ k - y ^ k)) - (m : ℝ) ^ 2 * (x - y) by
      rw [Finset.sum_sub_distrib] at hnn; linarith
    have hterm : ∀ k : ℕ, (k : ℝ) * (x - y) ≤ x ^ k - y ^ k := by
      intro k
      have hgeom : x ^ k - y ^ k = (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
        rw [mul_comm]; exact (geom_sum₂_mul x y k).symm
      rw [hgeom]
      have hsum_ge : (k : ℝ) ≤ ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
        calc (k : ℝ) = ∑ _j ∈ Finset.range k, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) :=
              Finset.sum_le_sum fun j _ => by
                have h1 : (1 : ℝ) ≤ x ^ j := one_le_pow₀ (by linarith)
                have h2 : (1 : ℝ) ≤ y ^ (k - 1 - j) := one_le_pow₀ hy.le
                nlinarith
      nlinarith
    have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (2 * m)) => hterm k
    have harith : (∑ k ∈ Finset.range (2 * m), (k : ℝ)) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have hnat : 2 * ∑ k ∈ Finset.range (2 * m), k = (2 * m) * (2 * m - 1) := by
        linarith [Finset.sum_range_id_mul_two (2 * m)]
      have h1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : ((2 * ∑ k ∈ Finset.range (2 * m), k : ℕ) : ℝ) =
          (((2 * m) * (2 * m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at h3; rw [h1] at h3; linarith
    rw [← Finset.sum_mul, harith] at hsum_lb
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmq : (m : ℝ) ^ 2 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
    have hmul : (m : ℝ) ^ 2 * (x - y) ≤ (m : ℝ) * (2 * (m : ℝ) - 1) * (x - y) :=
      mul_le_mul_of_nonneg_right hmq (by linarith)
    linarith
  have hx1 := hfactor x; rw [hhx, zero_sub] at hx1
  have hy1 := hfactor y; rw [hhy, zero_sub] at hy1
  have hqx_pos : 0 < q x := by nlinarith
  nlinarith

/-- The helper angle function `G_{m, R}(t) = π/2 - arctan((R cos t - (m - 1)) / (R sin t))`
has derivative strictly less than `m` on `(0, π)` whenever `R > m ≥ 2`. -/
lemma arctan_angle_deriv_lt (m : ℕ) (hm : 2 ≤ m) (R : ℝ) (hR : (m : ℝ) < R) :
    let G : ℝ → ℝ := fun t =>
      if t = 0 then 0 else Real.pi / 2 - Real.arctan ((R * Real.cos t - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin t))
    (∀ t : ℝ, 0 < t → t < Real.pi →
      ∃ d : ℝ, HasDerivAt G d t ∧ d < (m : ℝ)) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.pi → ContinuousOn G (Set.Icc 0 θ)) := by
  intro G
  have hRpos : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hderiv : ∀ t : ℝ, 0 < t → t < Real.pi →
      ∃ d : ℝ, HasDerivAt G d t ∧ d < (m : ℝ) := by
    intro t ht0 htpi
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
    have hden_ne : R * Real.sin t ≠ 0 := mul_ne_zero hRpos.ne' hsin.ne'
    let u : ℝ → ℝ := fun s => (R * Real.cos s - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin s)
    have hnum_d : HasDerivAt (fun s => R * Real.cos s - ((m - 1 : ℕ) : ℝ)) (-(R * Real.sin t)) t := by
      have h1 := (Real.hasDerivAt_cos t).const_mul R
      simpa using h1.sub_const ((m - 1 : ℕ) : ℝ)
    have hden_d : HasDerivAt (fun s => R * Real.sin s) (R * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul R
    have hu_d : HasDerivAt u
        ((-(R * Real.sin t) * (R * Real.sin t) -
          (R * Real.cos t - ((m - 1 : ℕ) : ℝ)) * (R * Real.cos t)) / (R * Real.sin t) ^ 2) t :=
      hnum_d.div hden_d hden_ne
    have hnum_simp :
        -(R * Real.sin t) * (R * Real.sin t) -
          (R * Real.cos t - ((m - 1 : ℕ) : ℝ)) * (R * Real.cos t) =
        -(R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * Real.cos t) := by
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      linear_combination -R ^ 2 * hsc
    rw [hnum_simp] at hu_d
    have harc_d := (Real.hasDerivAt_arctan (u t)).comp t hu_d
    have hG_d : HasDerivAt (fun s => Real.pi / 2 - Real.arctan (u s))
        (-(1 / (1 + (u t) ^ 2) * (-(R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * Real.cos t) / (R * Real.sin t) ^ 2))) t :=
      harc_d.const_sub (Real.pi / 2)
    have hev_eq : G =ᶠ[nhds t] fun s => Real.pi / 2 - Real.arctan (u s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with s hs
      simp only [G, u, if_neg (ne_of_gt (Set.mem_Ioi.mp hs))]
    have hG_d' := hG_d.congr_of_eventuallyEq hev_eq
    have hden2 : (R * Real.sin t) ^ 2 * (1 + (u t) ^ 2) =
        R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * Real.cos t + ((m - 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [u]
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      field_simp [hden_ne]
      linear_combination R ^ 2 * hsc
    have hD_pos : 0 < R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * Real.cos t + ((m - 1 : ℕ) : ℝ) ^ 2 := by
      have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
      have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      have hcos_mul : 2 * R * ((m - 1 : ℕ) : ℝ) * Real.cos t ≤ 2 * R * ((m - 1 : ℕ) : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * R * ((m - 1 : ℕ) : ℝ))
      have h1 : (R - ((m - 1 : ℕ) : ℝ)) ^ 2 ≤
          R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * Real.cos t + ((m - 1 : ℕ) : ℝ) ^ 2 := by
        linarith [show (R - ((m - 1 : ℕ) : ℝ)) ^ 2 =
          R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) ^ 2 by ring]
      have h2 : 0 < (R - ((m - 1 : ℕ) : ℝ)) ^ 2 := by
        apply sq_pos_of_pos; rw [hm1_eq]; linarith
      linarith
    have hd_eq :
        -(1 / (1 + (u t) ^ 2) * (-(R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * Real.cos t) / (R * Real.sin t) ^ 2)) =
        (R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * Real.cos t) /
          (R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * Real.cos t + ((m - 1 : ℕ) : ℝ) ^ 2) := by
      rw [← hden2]
      have h1u : 1 + (u t) ^ 2 ≠ 0 := by positivity
      field_simp [hden_ne, h1u]
    refine ⟨_, hG_d', ?_⟩
    rw [hd_eq, div_lt_iff₀ hD_pos]
    have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hfac : 0 < (R - (m : ℝ)) * (R - ((m - 1 : ℕ) : ℝ)) := by
      apply mul_pos (by linarith) (by rw [hm1_eq]; linarith)
    have hfac3 : 0 < ((m - 1 : ℕ) : ℝ) * ((R - (m : ℝ)) * (R - ((m - 1 : ℕ) : ℝ))) :=
      mul_pos (by linarith) hfac
    have hcos_mul : (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) * Real.cos t ≤
        (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
        positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos hnn
    have hid :
        (m : ℝ) * (R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * Real.cos t + ((m - 1 : ℕ) : ℝ) ^ 2) -
          (R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * Real.cos t) =
        ((m - 1 : ℕ) : ℝ) * ((R - (m : ℝ)) * (R - ((m - 1 : ℕ) : ℝ))) +
          ((2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) -
            (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) * Real.cos t) := by
      rw [hm1_eq]; ring
    linarith
  have hcont : ∀ θ : ℝ, 0 < θ → θ < Real.pi → ContinuousOn G (Set.Icc 0 θ) := by
    intro θ hθ0 hθpi
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousWithinAt, show G 0 = 0 by simp [G]]
      have hsin_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 θ), s ≠ 0 → 0 < R * Real.sin s := by
        filter_upwards [self_mem_nhdsWithin] with s hs hs0
        exact mul_pos hRpos (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hs.1 (Ne.symm hs0))
          (lt_of_le_of_lt hs.2 hθpi))
      -- Show `G s → 0` as `s → 0` within `[0, θ]`
      rw [Metric.tendsto_nhds]
      intro ε hε
      have htend_arc := Metric.tendsto_nhds.mp (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) ε hε
      rw [Filter.eventually_atTop] at htend_arc
      obtain ⟨M, hM⟩ := htend_arc
      let M' : ℝ := max M 1
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      -- For `0 < s ≤ δ` small enough, `R * cos s - (m - 1) ≥ 1/2` and `R * sin s ≤ 1 / (2 * M')`.
      have hnum_tend : Filter.Tendsto (fun s => R * Real.cos s - ((m - 1 : ℕ) : ℝ))
          (nhdsWithin 0 (Set.Icc 0 θ)) (nhds (R - ((m - 1 : ℕ) : ℝ))) := by
        have hc : Continuous (fun s => R * Real.cos s - ((m - 1 : ℕ) : ℝ)) :=
          (continuous_const.mul Real.continuous_cos).sub continuous_const
        have h0 : R * Real.cos 0 - ((m - 1 : ℕ) : ℝ) = R - ((m - 1 : ℕ) : ℝ) := by simp
        rw [← h0]
        exact hc.continuousWithinAt
      have hgap : (1 : ℝ) < R - ((m - 1 : ℕ) : ℝ) := by rw [hm1_eq]; linarith
      have hev_num : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 θ),
          (1 : ℝ) < R * Real.cos s - ((m - 1 : ℕ) : ℝ) :=
        hnum_tend.eventually (Ioi_mem_nhds hgap)
      have hden_tend : Filter.Tendsto (fun s => R * Real.sin s)
          (nhdsWithin 0 (Set.Icc 0 θ)) (nhds 0) := by
        have hc : Continuous (fun s => R * Real.sin s) := continuous_const.mul Real.continuous_sin
        have h1 : Filter.Tendsto (fun s => R * Real.sin s)
            (nhdsWithin 0 (Set.Icc 0 θ)) (nhds (R * Real.sin 0)) := hc.continuousWithinAt
        simpa only [Real.sin_zero, mul_zero] using h1
      have hev_den : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 θ),
          R * Real.sin s < 1 / M' :=
        hden_tend.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hev_num, hev_den, hsin_pos] with s hnum hden hsp
      by_cases hs0 : s = 0
      · subst hs0; simp [G, hε]
      · have hs_pos : 0 < R * Real.sin s := hsp hs0
        have hquot : M ≤ (R * Real.cos s - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin s) := by
          have h1 : M' ≤ 1 / (R * Real.sin s) := by
            rw [le_div_iff₀ hs_pos]
            have := (lt_div_iff₀ hM').mp hden
            linarith
          have h2 : 1 / (R * Real.sin s) ≤ (R * Real.cos s - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin s) :=
            div_le_div_of_nonneg_right hnum.le hs_pos.le
          exact le_trans (le_max_left M 1) (le_trans h1 h2)
        have hd := hM _ hquot
        simp only [G, if_neg hs0, Real.dist_eq, sub_zero]
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact hd
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < Real.pi := lt_of_le_of_lt ht.2 hθpi
      obtain ⟨d, hd, _⟩ := hderiv t ht_pos ht_lt
      exact hd.continuousAt.continuousWithinAt
  exact ⟨hderiv, hcont⟩

/-- Every upper-half-plane root `β` of `(polyS n).reverse` (`0 < β.arg < π`) lands in a unique
slot `k` with `1 ≤ k`, `2 * k + 1 < m`, and `2 * π * k / m < β.arg < (2 * k + 1) * π / m`. -/
lemma upper_root_slot (n : ℕ) (hn : 2 ≤ n) (β : ℂ)
    (hβ : Polynomial.aeval β (OeisA217785.polyS n).reverse = 0)
    (hpos : 0 < β.arg) (hlt : β.arg < Real.pi) :
    let m := n + 2
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k + 1 < m ∧
      (2 * (k : ℝ)) * Real.pi / (m : ℝ) < β.arg ∧
      β.arg < (2 * (k : ℝ) + 1) * Real.pi / (m : ℝ) ∧
      (m : ℝ) * β.arg - 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 - Real.arctan (((m : ℝ) * ‖β‖ * Real.cos β.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖β‖ * Real.sin β.arg)) := by
  intro m
  obtain ⟨hρ1, hQeq, _⟩ := root_props_of_reverse n β hβ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hθ := β.arg
  have hsin_pos : 0 < Real.sin β.arg := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hβ_polar : β = (‖β‖ : ℂ) * Complex.exp (β.arg * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I β).symm
  have hβm_polar : β ^ m = ((‖β‖ ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * β.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hβ_polar]
    rw [mul_pow, ← Complex.exp_nat_mul]
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    congr 2
    ring
  have hre_eq : ‖β‖ ^ m * Real.cos ((m : ℝ) * β.arg) =
      (m : ℝ) * ‖β‖ * Real.cos β.arg - ((m - 1 : ℕ) : ℝ) := by
    have hβre : β.re = ‖β‖ * Real.cos β.arg := by
      have := Complex.cos_arg (show β ≠ 0 by intro h0; rw [h0, norm_zero] at hρ1; linarith)
      rw [this, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (by intro h0; rw [h0, norm_zero] at hρ1; linarith))]
    have hQre := congrArg Complex.re hQeq
    change (β ^ m).re = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).re at hQre
    rw [hβm_polar] at hQre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_im] at hQre
    rw [hβre] at hQre
    linarith
  have him_eq : ‖β‖ ^ m * Real.sin ((m : ℝ) * β.arg) = (m : ℝ) * ‖β‖ * Real.sin β.arg := by
    have hβim : β.im = ‖β‖ * Real.sin β.arg := by
      have := Complex.sin_arg β
      rw [this, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (by intro h0; rw [h0, norm_zero] at hρ1; linarith))]
    have hQim := congrArg Complex.im hQeq
    change (β ^ m).im = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).im at hQim
    rw [hβm_polar] at hQim
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      sub_zero] at hQim
    rw [hβim] at hQim
    linarith
  have hsin_m_pos : 0 < Real.sin ((m : ℝ) * β.arg) := by
    have h1 : 0 < ‖β‖ ^ m * Real.sin ((m : ℝ) * β.arg) := by
      rw [him_eq]; positivity
    have h2 : 0 < ‖β‖ ^ m := by positivity
    nlinarith
  -- Let `k = ⌊m * β.arg / (2 * π)⌋.toNat`
  let kZ : ℤ := ⌊(m : ℝ) * β.arg / (2 * Real.pi)⌋
  have hkZ_nn : 0 ≤ kZ := Int.floor_nonneg.mpr (by positivity)
  let k : ℕ := kZ.toNat
  have hk_cast : (k : ℝ) = (kZ : ℝ) := by
    dsimp [k]; exact_mod_cast Int.toNat_of_nonneg hkZ_nn
  let α : ℝ := (m : ℝ) * β.arg - 2 * (k : ℝ) * Real.pi
  have hα_nn : 0 ≤ α := by
    have hfl := Int.floor_le ((m : ℝ) * β.arg / (2 * Real.pi))
    rw [← hk_cast, le_div_iff₀ (by positivity)] at hfl
    dsimp [α]; linarith
  have hα_lt2pi : α < 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one ((m : ℝ) * β.arg / (2 * Real.pi))
    rw [← hk_cast, div_lt_iff₀ (by positivity)] at hfl
    dsimp [α]; linarith
  have hsin_α : Real.sin α = Real.sin ((m : ℝ) * β.arg) := by
    have : (m : ℝ) * β.arg = α + (k : ℕ) * (2 * Real.pi) := by dsimp [α]; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have hcos_α : Real.cos α = Real.cos ((m : ℝ) * β.arg) := by
    have : (m : ℝ) * β.arg = α + (k : ℕ) * (2 * Real.pi) := by dsimp [α]; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hα_pos : 0 < α := by
    by_contra h0
    have hα0 : α = 0 := le_antisymm (not_lt.mp h0) hα_nn
    rw [hα0, Real.sin_zero] at hsin_α
    linarith
  have hα_lt_pi : α < Real.pi := by
    by_contra hge
    push Not at hge
    have hnp : Real.sin α ≤ 0 := by
      have : α - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have h1 : 0 ≤ Real.sin (α - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi this.1 this.2
      rw [Real.sin_sub_pi] at h1
      linarith
    linarith
  -- Express `α` via `Real.arctan`
  have hα_arc : α = Real.pi / 2 - Real.arctan (((m : ℝ) * ‖β‖ * Real.cos β.arg - ((m - 1 : ℕ) : ℝ)) /
      ((m : ℝ) * ‖β‖ * Real.sin β.arg)) := by
    have hquot : ((m : ℝ) * ‖β‖ * Real.cos β.arg - ((m - 1 : ℕ) : ℝ)) /
        ((m : ℝ) * ‖β‖ * Real.sin β.arg) = Real.tan (Real.pi / 2 - α) := by
      rw [← hre_eq, ← him_eq, ← hcos_α, ← hsin_α, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos,
        inv_div]
      have hρm : ‖β‖ ^ m ≠ 0 := by positivity
      field_simp [hρm]
    rw [hquot, Real.arctan_tan (by linarith) (by linarith)]
    ring
  -- Rule out `k = 0` via MVT on `G_{m, m * ‖β‖}`
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hα_eq : α = (m : ℝ) * β.arg := by dsimp [α]; rw [hk0']; simp
    have hR : (m : ℝ) < (m : ℝ) * ‖β‖ := by nlinarith
    obtain ⟨hder, hcont⟩ := arctan_angle_deriv_lt m (by omega) ((m : ℝ) * ‖β‖) hR
    let G : ℝ → ℝ := fun t =>
      if t = 0 then 0 else Real.pi / 2 -
        Real.arctan (((m : ℝ) * ‖β‖ * Real.cos t - ((m - 1 : ℕ) : ℝ)) / ((m : ℝ) * ‖β‖ * Real.sin t))
    have hdiff : DifferentiableOn ℝ G (Set.Ioo 0 β.arg) := fun t ht =>
      (hder t ht.1 (lt_trans ht.2 hlt)).choose_spec.1.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun t => if h : 0 < t ∧ t < Real.pi then (hder t h.1 h.2).choose else 0)
      hpos (hcont β.arg hpos hlt) (fun t ht => by
        have h' : 0 < t ∧ t < Real.pi := ⟨ht.1, lt_trans ht.2 hlt⟩
        simp only [dif_pos h']
        exact (hder t h'.1 h'.2).choose_spec.1)
    have hc' : 0 < c ∧ c < Real.pi := ⟨hc.1, lt_trans hc.2 hlt⟩
    simp only [dif_pos hc'] at hslope
    have hdlt := (hder c hc'.1 hc'.2).choose_spec.2
    have hG0 : G 0 = 0 := by simp [G]
    have hGβ : G β.arg = (m : ℝ) * β.arg := by
      simp only [G, if_neg hpos.ne', ← hα_arc, hα_eq]
    rw [hGβ, hG0, sub_zero, sub_zero, mul_div_cancel_right₀ _ hpos.ne'] at hslope
    linarith
  -- Rule out `2 * k + 1 ≥ m` using `α > β.arg`
  have hα_gt_θ : β.arg < α := by
    have hquot_lt : ((m : ℝ) * ‖β‖ * Real.cos β.arg - ((m - 1 : ℕ) : ℝ)) /
        ((m : ℝ) * ‖β‖ * Real.sin β.arg) < Real.tan (Real.pi / 2 - β.arg) := by
      rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
      have hden_pos : 0 < (m : ℝ) * ‖β‖ * Real.sin β.arg := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have h1 : ((m : ℝ) * ‖β‖ * Real.cos β.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖β‖ * Real.sin β.arg) =
          Real.cos β.arg / Real.sin β.arg - ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖β‖ * Real.sin β.arg) := by
        field_simp [hsin_pos.ne', hden_pos.ne']
      rw [h1]
      have : 0 < ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖β‖ * Real.sin β.arg) := by positivity
      linarith
    have harc_lt := Real.arctan_strictMono hquot_lt
    rw [Real.arctan_tan (by linarith) (by linarith)] at harc_lt
    rw [hα_arc]
    linarith
  have hk_ub : 2 * k + 1 < m := by
    by_contra hge
    push Not at hge
    have h2k_le : 2 * k < m := by
      have : (2 * (k : ℝ)) * Real.pi < (m : ℝ) * Real.pi := by
        have h1 : (2 * (k : ℝ)) * Real.pi < (m : ℝ) * β.arg := by dsimp [α] at hα_pos; linarith
        have h2 : (m : ℝ) * β.arg < (m : ℝ) * Real.pi := mul_lt_mul_of_pos_left hlt hm_pos
        linarith
      have h2' : (2 * (k : ℝ)) < (m : ℝ) := lt_of_mul_lt_mul_right this hpi_pos.le
      exact_mod_cast h2'
    have h2k_eq : 2 * k + 1 = m := by omega
    have hcast : (2 * (k : ℝ)) = (m : ℝ) - 1 := by
      have : (2 * k + 1 : ℝ) = (m : ℝ) := by exact_mod_cast h2k_eq
      linarith
    have hα_eq : α = Real.pi - (m : ℝ) * (Real.pi - β.arg) := by
      dsimp [α]; rw [hcast]; ring
    have hm3 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
    nlinarith
  refine ⟨k, hk_ge1, hk_ub, ?_, ?_, hα_arc⟩
  · rw [div_lt_iff₀ hm_pos]; dsimp [α] at hα_pos; linarith
  · rw [lt_div_iff₀ hm_pos]; dsimp [α] at hα_lt_pi; linarith

/-- Two upper-half-plane roots in the same slot `k` must be equal. -/
lemma upper_root_slot_inj (n : ℕ) (hn : 2 ≤ n) (β₁ β₂ : ℂ)
    (hβ₁ : Polynomial.aeval β₁ (OeisA217785.polyS n).reverse = 0)
    (hβ₂ : Polynomial.aeval β₂ (OeisA217785.polyS n).reverse = 0)
    (hpos₁ : 0 < β₁.arg) (hlt₁ : β₁.arg < Real.pi)
    (hpos₂ : 0 < β₂.arg) (hlt₂ : β₂.arg < Real.pi)
    (k : ℕ)
    (harc₁ : ((n + 2 : ℕ) : ℝ) * β₁.arg - 2 * (k : ℝ) * Real.pi =
      Real.pi / 2 - Real.arctan ((((n + 2 : ℕ) : ℝ) * ‖β₁‖ * Real.cos β₁.arg - ((n + 1 : ℕ) : ℝ)) /
        (((n + 2 : ℕ) : ℝ) * ‖β₁‖ * Real.sin β₁.arg)))
    (harc₂ : ((n + 2 : ℕ) : ℝ) * β₂.arg - 2 * (k : ℝ) * Real.pi =
      Real.pi / 2 - Real.arctan ((((n + 2 : ℕ) : ℝ) * ‖β₂‖ * Real.cos β₂.arg - ((n + 1 : ℕ) : ℝ)) /
        (((n + 2 : ℕ) : ℝ) * ‖β₂‖ * Real.sin β₂.arg))) :
    β₁ = β₂ := by
  let m := n + 2
  have hnorm_eq_poly : ∀ β : ℂ, Polynomial.aeval β (OeisA217785.polyS n).reverse = 0 →
      ‖β‖ ^ (2 * m) = (m : ℝ) ^ 2 * ‖β‖ ^ 2 -
        2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ‖β‖ * Real.cos β.arg + ((m - 1 : ℕ) : ℝ) ^ 2 := by
    intro β hβ
    obtain ⟨hρ1, hQeq, _⟩ := root_props_of_reverse n β hβ
    have hβne : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hρ1; linarith
    have hβre : β.re = ‖β‖ * Real.cos β.arg := by
      rw [Complex.cos_arg hβne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hβne)]
    have h1 : ‖β ^ m‖ ^ 2 = ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ ^ 2 := by
      change β ^ m = (m : ℂ) * β - ((m - 1 : ℕ) : ℂ) at hQeq
      rw [hQeq]
    rw [norm_pow, ← pow_mul, mul_comm m 2] at h1
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, add_zero] at h1
    have hsq : β.re ^ 2 + β.im ^ 2 = ‖β‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1]
    linear_combination (m : ℝ) ^ 2 * hsq - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * hβre
  -- First prove `β₁.arg = β₂.arg` by ruling out `β₁.arg < β₂.arg` (and symmetrically `β₂.arg < β₁.arg`)
  have hlt_imp : ∀ z₁ z₂ : ℂ,
      Polynomial.aeval z₁ (OeisA217785.polyS n).reverse = 0 →
      Polynomial.aeval z₂ (OeisA217785.polyS n).reverse = 0 →
      0 < z₁.arg → z₁.arg < z₂.arg → z₂.arg < Real.pi →
      ((m : ℝ) * z₁.arg - 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 - Real.arctan (((m : ℝ) * ‖z₁‖ * Real.cos z₁.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖z₁‖ * Real.sin z₁.arg))) →
      ((m : ℝ) * z₂.arg - 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 - Real.arctan (((m : ℝ) * ‖z₂‖ * Real.cos z₂.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖z₂‖ * Real.sin z₂.arg))) → False := by
    intro z₁ z₂ hz₁ hz₂ hp1 h12 hl2 ha1 ha2
    have hρ1 : 1 < ‖z₁‖ := (root_props_of_reverse n z₁ hz₁).1
    have hρ2 : 1 < ‖z₂‖ := (root_props_of_reverse n z₂ hz₂).1
    have hcos_lt : Real.cos z₂.arg < Real.cos z₁.arg :=
      Real.strictAntiOn_cos ⟨hp1.le, (lt_trans h12 hl2).le⟩ ⟨(lt_trans hp1 h12).le, hl2.le⟩ h12
    have hcos1_lt : Real.cos z₁.arg < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hp1.le, (lt_trans h12 hl2).le⟩ hp1
    have hρ_lt : ‖z₁‖ < ‖z₂‖ := radius_strictMono_of_cos_gt m (by omega)
      (Real.cos z₁.arg) (Real.cos z₂.arg) ‖z₁‖ ‖z₂‖ hcos1_lt hcos_lt hρ1 hρ2
      (hnorm_eq_poly z₁ hz₁) (hnorm_eq_poly z₂ hz₂)
    let R : ℝ := (m : ℝ) * ‖z₂‖
    have hm_pos' : (0 : ℝ) < (m : ℝ) := by positivity
    have hR : (m : ℝ) < R := by dsimp [R]; nlinarith
    obtain ⟨hder, hcont⟩ := arctan_angle_deriv_lt m (by omega) R hR
    let G : ℝ → ℝ := fun t =>
      if t = 0 then 0 else Real.pi / 2 -
        Real.arctan ((R * Real.cos t - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin t))
    have hcont12 : ContinuousOn G (Set.Icc z₁.arg z₂.arg) :=
      (hcont z₂.arg (lt_trans hp1 h12) hl2).mono (fun t ht => ⟨le_trans hp1.le ht.1, ht.2⟩)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun t => if h : 0 < t ∧ t < Real.pi then (hder t h.1 h.2).choose else 0)
      h12 hcont12 (fun t ht => by
        have h' : 0 < t ∧ t < Real.pi := ⟨lt_trans hp1 ht.1, lt_trans ht.2 hl2⟩
        simp only [dif_pos h']
        exact (hder t h'.1 h'.2).choose_spec.1)
    have hc' : 0 < c ∧ c < Real.pi := ⟨lt_trans hp1 hc.1, lt_trans hc.2 hl2⟩
    simp only [dif_pos hc'] at hslope
    have hdlt := (hder c hc'.1 hc'.2).choose_spec.2
    have hG_diff : G z₂.arg - G z₁.arg < (m : ℝ) * (z₂.arg - z₁.arg) := by
      have := (div_lt_iff₀ (sub_pos.mpr h12)).mp (hslope ▸ hdlt)
      linarith
    have hGz2 : G z₂.arg = (m : ℝ) * z₂.arg - 2 * (k : ℝ) * Real.pi := by
      simp only [G, if_neg (lt_trans hp1 h12).ne', R, ← ha2]
    have hGz1_lt : G z₁.arg < (m : ℝ) * z₁.arg - 2 * (k : ℝ) * Real.pi := by
      simp only [G, if_neg hp1.ne', ha1]
      have hsin1 : 0 < Real.sin z₁.arg := Real.sin_pos_of_pos_of_lt_pi hp1 (lt_trans h12 hl2)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hq : ((m : ℝ) * ‖z₁‖ * Real.cos z₁.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖z₁‖ * Real.sin z₁.arg) <
          (R * Real.cos z₁.arg - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin z₁.arg) := by
        have h1 : ((m : ℝ) * ‖z₁‖ * Real.cos z₁.arg - ((m - 1 : ℕ) : ℝ)) /
            ((m : ℝ) * ‖z₁‖ * Real.sin z₁.arg) =
            Real.cos z₁.arg / Real.sin z₁.arg - ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖z₁‖ * Real.sin z₁.arg) := by
          field_simp [hsin1.ne', hm_pos.ne', (show ‖z₁‖ ≠ 0 by linarith)]
        have h2 : (R * Real.cos z₁.arg - ((m - 1 : ℕ) : ℝ)) / (R * Real.sin z₁.arg) =
            Real.cos z₁.arg / Real.sin z₁.arg - ((m - 1 : ℕ) : ℝ) / (R * Real.sin z₁.arg) := by
          field_simp [hsin1.ne', (show R ≠ 0 by linarith)]
        rw [h1, h2]
        have hdiv_lt : ((m - 1 : ℕ) : ℝ) / (R * Real.sin z₁.arg) <
            ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖z₁‖ * Real.sin z₁.arg) := by
          apply div_lt_div_of_pos_left hm1_pos (by positivity)
          dsimp [R]
          have : 0 < (m : ℝ) * Real.sin z₁.arg := mul_pos hm_pos hsin1
          nlinarith
        linarith
      linarith [Real.arctan_strictMono hq]
    linarith
  have harg_eq : β₁.arg = β₂.arg := by
    rcases lt_trichotomy β₁.arg β₂.arg with h | h | h
    · exact (hlt_imp β₁ β₂ hβ₁ hβ₂ hpos₁ h hlt₂ harc₁ harc₂).elim
    · exact h
    · exact (hlt_imp β₂ β₁ hβ₂ hβ₁ hpos₂ h hlt₁ harc₂ harc₁).elim
  have hcos1_lt : Real.cos β₁.arg < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos₁.le, hlt₁.le⟩ hpos₁
  have hnorm_eq : ‖β₁‖ = ‖β₂‖ := radius_eq_of_cos_eq m (by omega) (Real.cos β₁.arg) ‖β₁‖ ‖β₂‖
    hcos1_lt (root_props_of_reverse n β₁ hβ₁).1 (root_props_of_reverse n β₂ hβ₂).1
    (hnorm_eq_poly β₁ hβ₁) (harg_eq ▸ hnorm_eq_poly β₂ hβ₂)
  rw [← Complex.norm_mul_exp_arg_mul_I β₁, ← Complex.norm_mul_exp_arg_mul_I β₂, hnorm_eq, harg_eq]

/-- At most one real root of `(polyS n).reverse` exists (and it must be `< -1`, with `m` odd). -/
lemma real_root_unique (n : ℕ) (hn : 2 ≤ n) (β₁ β₂ : ℂ)
    (hβ₁ : Polynomial.aeval β₁ (OeisA217785.polyS n).reverse = 0)
    (hβ₂ : Polynomial.aeval β₂ (OeisA217785.polyS n).reverse = 0)
    (him₁ : β₁.im = 0) (him₂ : β₂.im = 0) :
    β₁ = β₂ ∧ β₁.arg = Real.pi ∧ (n + 2) % 2 = 1 := by
  let m := n + 2
  have hneg : ∀ β : ℂ, Polynomial.aeval β (OeisA217785.polyS n).reverse = 0 → β.im = 0 →
      β.re < -1 ∧ β.arg = Real.pi ∧ m % 2 = 1 := by
    intro β hβ him
    obtain ⟨hρ1, hQeq, _⟩ := root_props_of_reverse n β hβ
    have hβ_eq : β = (β.re : ℂ) := Complex.ext rfl (by simp [him])
    have hnorm : |β.re| = ‖β‖ := by
      conv_rhs => rw [hβ_eq]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hlt0 : β.re < 0 := by
      by_contra hge
      push Not at hge
      have hpos : 0 < β.re := by
        have : 1 < |β.re| := hnorm.symm ▸ hρ1
        rw [abs_of_nonneg hge] at this; linarith
      have hinv := pow_mul_aeval_inv_eq_aeval_reverse (OeisA217785.polyS n) β.re hpos.ne'
      have hrev0 : Polynomial.aeval β.re (OeisA217785.polyS n).reverse = 0 := by
        have : ((Polynomial.aeval β.re (OeisA217785.polyS n).reverse : ℝ) : ℂ) =
            Polynomial.aeval β (OeisA217785.polyS n).reverse := by
          rw [hβ_eq, Polynomial.aeval_def, Polynomial.aeval_def,
            Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
          push_cast
          rfl
        rw [hβ] at this
        exact Complex.ofReal_eq_zero.mp this
      rw [hrev0] at hinv
      have hs0 : Polynomial.aeval β.re⁻¹ (OeisA217785.polyS n) = 0 :=
        (mul_eq_zero.mp hinv).resolve_left (pow_ne_zero _ hpos.ne')
      linarith [one_le_aeval_real_polyS n β.re⁻¹ (inv_nonneg.mpr hpos.le)]
    have hlt_m1 : β.re < -1 := by
      rw [abs_of_neg hlt0] at hnorm; linarith
    have harg : β.arg = Real.pi := by
      rw [hβ_eq, Complex.arg_ofReal_of_neg hlt0]
    have hQre : β.re ^ m = (m : ℝ) * β.re - ((m - 1 : ℕ) : ℝ) := by
      have h := congrArg Complex.re hQeq
      change (β ^ m).re = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).re at h
      rw [hβ_eq] at h
      simpa [← Complex.ofReal_pow] using h
    have hodd : m % 2 = 1 := by
      by_contra hne
      have hev : Even m := Nat.even_iff.mpr (by omega)
      have hpow_pos : 0 < β.re ^ m := by
        obtain ⟨t, ht⟩ := hev
        rw [ht, ← two_mul, pow_mul]
        have hsq_pos : 0 < β.re ^ 2 := sq_pos_of_neg hlt0
        positivity
      have hrhs_neg : (m : ℝ) * β.re - ((m - 1 : ℕ) : ℝ) < 0 := by
        have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
        nlinarith
      linarith
    exact ⟨hlt_m1, harg, hodd⟩
  obtain ⟨hre₁, harg₁, hodd⟩ := hneg β₁ hβ₁ him₁
  obtain ⟨hre₂, _, _⟩ := hneg β₂ hβ₂ him₂
  have hQre : ∀ β : ℂ, Polynomial.aeval β (OeisA217785.polyS n).reverse = 0 → β.im = 0 →
      β.re ^ m - (m : ℝ) * β.re + ((m - 1 : ℕ) : ℝ) = 0 := by
    intro β hβ him
    have hQeq := (root_props_of_reverse n β hβ).2.1
    have hβ_eq : β = (β.re : ℂ) := Complex.ext rfl (by simp [him])
    have h := congrArg Complex.re hQeq
    change (β ^ m).re = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).re at h
    rw [hβ_eq] at h
    have h' : β.re ^ m = (m : ℝ) * β.re - ((m - 1 : ℕ) : ℝ) := by
      simpa [← Complex.ofReal_pow] using h
    linarith
  have hre_eq : β₁.re = β₂.re := by
    by_contra hne
    -- For `m` odd, `x ↦ x^m - m x` is strictly increasing on `(-∞, -1)` since `x^m - y^m = (x - y) ∑ x^j y^{m-1-j}`
    -- and every term `x^j y^{m-1-j} > 1` (since `m - 1` is even and `x, y < -1` -> Wait: signs alternate!).
    -- Use `HasDerivAt`: derivative of `x^m - m x` is `m (x^(m-1) - 1) > 0` for `x < -1` (`m - 1` even)!
    have hev_m1 : Even (m - 1) := Nat.even_iff.mpr (by omega)
    let F : ℝ → ℝ := fun x => x ^ m - (m : ℝ) * x + ((m - 1 : ℕ) : ℝ)
    have hF1 : F β₁.re = 0 := hQre β₁ hβ₁ him₁
    have hF2 : F β₂.re = 0 := hQre β₂ hβ₂ him₂
    have hmono : ∀ a b : ℝ, a < b → b < -1 → F a = 0 → F b = 0 → False := by
      intro a b hab hb ha0 hb0
      have hcont : ContinuousOn F (Set.Icc a b) := by
        dsimp [F]; fun_prop
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
        (fun x => (m : ℝ) * x ^ (m - 1) - (m : ℝ)) hab hcont (fun x _ => by
          dsimp [F]
          have h1 : HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * x ^ (m - 1)) x :=
            hasDerivAt_pow m x
          have h2 : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) x := by
            simpa using (hasDerivAt_id x).const_mul (m : ℝ)
          exact (h1.sub h2).add_const _)
      rw [hb0, ha0, sub_self, zero_div] at hslope
      have hc1 : c < -1 := lt_trans hc.2 hb
      have hpow_gt : 1 < c ^ (m - 1) := by
        obtain ⟨t, ht⟩ := hev_m1
        have ht_pos : 1 ≤ t := by omega
        rw [ht, ← two_mul, pow_mul]
        have hsq : 1 < c ^ 2 := by nlinarith
        exact one_lt_pow₀ hsq (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      nlinarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono β₁.re β₂.re h hre₂ hF1 hF2
    · exact hmono β₂.re β₁.re h hre₁ hF2 hF1
  exact ⟨Complex.ext hre_eq (by rw [him₁, him₂]), harg₁, hodd⟩

/-- Circular distance on `Fin m`. -/
def circDist (m : ℕ) (a b : Fin m) : ℕ :=
  min ((a.val + m - b.val) % m) ((b.val + m - a.val) % m)

lemma circDist_pos_of_ne (m : ℕ) (a b : Fin m) (hne : a ≠ b) : 1 ≤ circDist m a b := by
  unfold circDist
  have h1 : (a.val + m - b.val) % m ≠ 0 := by
    intro h0
    have hdvd := Nat.dvd_of_mod_eq_zero h0
    have hlt : a.val + m - b.val < 2 * m := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have : 0 < a.val + m - b.val := by omega
      nlinarith
    subst hq1
    exact hne (Fin.ext (by omega))
  have h2 : (b.val + m - a.val) % m ≠ 0 := by
    intro h0
    have hdvd := Nat.dvd_of_mod_eq_zero h0
    have hlt : b.val + m - a.val < 2 * m := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have : 0 < b.val + m - a.val := by omega
      nlinarith
    subst hq1
    exact hne (Fin.ext (by omega))
  omega

lemma circDist_le_half (m : ℕ) (a b : Fin m) : circDist m a b ≤ m / 2 := by
  unfold circDist
  by_cases hab : a.val ≤ b.val
  · have h1 : (b.val + m - a.val) % m = b.val - a.val := by
      have : b.val + m - a.val = (b.val - a.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + m - b.val) % m = if a.val = b.val then 0 else m - (b.val - a.val) := by
      split_ifs with heq
      · rw [heq]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, h2]
    split_ifs <;> omega
  · have h1 : (a.val + m - b.val) % m = a.val - b.val := by
      have : a.val + m - b.val = (a.val - b.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (b.val + m - a.val) % m = m - (a.val - b.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, h2]; omega

lemma card_circDist_eq_le_two (m : ℕ) (a : Fin m) (t : ℕ) (ht : 1 ≤ t) :
    ((Finset.univ : Finset (Fin m)).filter fun b => circDist m a b = t).card ≤ 2 := by
  have hm : 0 < m := a.pos
  let b₁ : Fin m := ⟨(a.val + t) % m, Nat.mod_lt _ hm⟩
  let b₂ : Fin m := ⟨(a.val + m - t % m) % m, Nat.mod_lt _ hm⟩
  have hsub : ((Finset.univ : Finset (Fin m)).filter fun b => circDist m a b = t) ⊆ {b₁, b₂} := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_insert, Finset.mem_singleton]
    have hcd := hb.2
    unfold circDist at hcd
    rcases min_cases ((a.val + m - b.val) % m) ((b.val + m - a.val) % m) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · right
      rw [hmin] at hcd
      apply Fin.ext
      dsimp [b₂]
      have ht_lt : t < m := hcd ▸ Nat.mod_lt _ hm
      rw [Nat.mod_eq_of_lt ht_lt]
      by_cases hab : b.val ≤ a.val
      · have : (a.val + m - b.val) % m = a.val - b.val := by
          rw [show a.val + m - b.val = (a.val - b.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at hcd
        have : a.val + m - t = b.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      · have : (a.val + m - b.val) % m = a.val + m - b.val := Nat.mod_eq_of_lt (by omega)
        rw [this] at hcd
        have : a.val + m - t = b.val := by omega
        rw [this, Nat.mod_eq_of_lt b.isLt]
    · left
      rw [hmin] at hcd
      apply Fin.ext
      dsimp [b₁]
      have ht_lt : t < m := hcd ▸ Nat.mod_lt _ hm
      by_cases hab : a.val ≤ b.val
      · have : (b.val + m - a.val) % m = b.val - a.val := by
          rw [show b.val + m - a.val = (b.val - a.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at hcd
        have : a.val + t = b.val := by omega
        rw [this, Nat.mod_eq_of_lt b.isLt]
      · have : (b.val + m - a.val) % m = b.val + m - a.val := Nat.mod_eq_of_lt (by omega)
        rw [this] at hcd
        have : a.val + t = b.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Elementary chord-length lower bound: for `0 < u` and `φ ∈ [-π, π]`,
`2 * sqrt u * |φ| / π ≤ ‖1 - u * exp (φ * I)‖`. -/
lemma norm_one_sub_mul_exp_ge (u φ : ℝ) (hu : 0 ≤ u) (hφ : |φ| ≤ Real.pi) :
    2 * Real.sqrt u * |φ| / Real.pi ≤ ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : |φ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hsin_lb : 2 / Real.pi * |φ / 2| ≤ Real.sin |φ / 2| :=
    Real.mul_le_sin (abs_nonneg _) hhalf
  have hsin_abs : |Real.sin (φ / 2)| = Real.sin |φ / 2| := by
    rcases le_or_gt 0 (φ / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h ▸ hhalf]))]
    · have hsin_nn : 0 ≤ Real.sin (-(φ / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h ▸ hhalf])
      rw [abs_of_neg h, ← abs_neg (Real.sin (φ / 2)), ← Real.sin_neg, abs_of_nonneg hsin_nn]
  have hsq : (2 * Real.sqrt u * |φ| / Real.pi) ^ 2 ≤
      ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by
    have hnorm2 : ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
        (1 - u) ^ 2 + 4 * u * Real.sin (φ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
        Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, add_zero]
      have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
      have hcos2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at this
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        linarith
      linear_combination u ^ 2 * hsc - 2 * u * hcos2
    rw [hnorm2]
    have h1 : (|φ| / Real.pi) ^ 2 ≤ Real.sin (φ / 2) ^ 2 := by
      have h2 : |φ| / Real.pi = 2 / Real.pi * |φ / 2| := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
      rw [h2, ← sq_abs (Real.sin (φ / 2)), hsin_abs]
      have hnn1 : 0 ≤ 2 / Real.pi * |φ / 2| := by positivity
      have hnn2 : 0 ≤ Real.sin |φ / 2| := le_trans hnn1 hsin_lb
      exact sq_le_sq' (by linarith) hsin_lb
    have h3 : (2 * Real.sqrt u * |φ| / Real.pi) ^ 2 = 4 * u * (|φ| / Real.pi) ^ 2 := by
      rw [mul_div_assoc, mul_pow, mul_pow, Real.sq_sqrt hu]; ring
    rw [h3]
    nlinarith [sq_nonneg (1 - u)]
  nlinarith [norm_nonneg ((1 : ℂ) - (u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)),
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg u)) (abs_nonneg φ)) hpi.le]

/-- Harmonic sum upper bound: `∑_{t=1}^N 1/t ≤ 1 + log N` for `1 ≤ N`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hN1pos.ne' hNpos.ne']
      have h1 : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hN1pos hNpos)
        rwa [inv_div] at this
      have h2 : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hN1pos.ne']; ring
      linarith
    linarith

/- Slot assignment and angular separation for all roots of `(polyS n).reverse`. -/
set_option maxHeartbeats 800000 in
lemma root_slot_injection (n : ℕ) (hn : 4 ≤ n) :
    let m := n + 2
    let U : Finset ℂ := ((OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)).roots.toFinset
    ∃ slot : ℂ → Fin m,
      Set.InjOn slot (U : Set ℂ) ∧
      ∀ β₁ ∈ U, ∀ β₂ ∈ U, β₁ ≠ β₂ →
        ∃ φ : ℝ, |φ| ≤ Real.pi ∧
          Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp (((β₁.arg - β₂.arg : ℝ) : ℂ) * Complex.I) ∧
          Real.pi * (circDist m (slot β₁) (slot β₂) : ℝ) / (m : ℝ) ≤ |φ| := by
  intro m U
  have hmem_root : ∀ β ∈ U, Polynomial.aeval β (OeisA217785.polyS n).reverse = 0 := by
    intro β hβ
    have hm' := Multiset.mem_toFinset.mp hβ
    have := (Polynomial.mem_roots'.mp hm').2
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
    exact this
  -- Conjugate of a root of a real polynomial is a root
  have hconj_root : ∀ β : ℂ, Polynomial.aeval β (OeisA217785.polyS n).reverse = 0 →
      Polynomial.aeval (starRingEnd ℂ β) (OeisA217785.polyS n).reverse = 0 := by
    intro β hβ
    have h1 := congrArg (starRingEnd ℂ) hβ
    rw [map_zero] at h1
    have h2 : (starRingEnd ℂ) (Polynomial.aeval β (OeisA217785.polyS n).reverse) =
        Polynomial.aeval (starRingEnd ℂ β) (OeisA217785.polyS n).reverse := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rwa [h2] at h1
  -- Classify every root `β ∈ U` into upper (`0 < arg < π`), lower (`arg < 0`), or real (`arg = π`).
  have harg_ne_zero : ∀ β ∈ U, β.arg ≠ 0 := by
    intro β hβ h0
    have him : β.im = 0 := by
      have := Complex.sin_arg β
      rw [h0, Real.sin_zero] at this
      have hne : ‖β‖ ≠ 0 := by
        have := (root_props_of_reverse n β (hmem_root β hβ)).1; linarith
      exact (div_eq_zero_iff.mp this.symm).resolve_right hne
    have hpi := (real_root_unique n (by omega) β β (hmem_root β hβ) (hmem_root β hβ) him him).2.1
    linarith [Real.pi_pos]
  -- Define `slot β` using classical choice on `upper_root_slot`
  classical
  have harg_conj : ∀ z : ℂ, z.arg < 0 → (starRingEnd ℂ z).arg = -z.arg := fun z hz => by
    rw [Complex.arg_conj, if_neg (by linarith [Real.pi_pos])]
  let slot (β : ℂ) : Fin m :=
    if h : β ∈ U then
      if hup : 0 < β.arg ∧ β.arg < Real.pi then
        ⟨(upper_root_slot n (by omega) β (hmem_root β h) hup.1 hup.2).choose,
          by
            have hs := (upper_root_slot n (by omega) β (hmem_root β h) hup.1 hup.2).choose_spec
            omega⟩
      else if hlo : β.arg < 0 then
        have hconj_pos : 0 < (starRingEnd ℂ β).arg := by
          rw [harg_conj β hlo]; linarith
        have hconj_lt : (starRingEnd ℂ β).arg < Real.pi := by
          rw [harg_conj β hlo]
          linarith [Complex.neg_pi_lt_arg β]
        ⟨m - (upper_root_slot n (by omega) (starRingEnd ℂ β)
            (hconj_root β (hmem_root β h)) hconj_pos hconj_lt).choose,
          by
            have hs := (upper_root_slot n (by omega) (starRingEnd ℂ β)
              (hconj_root β (hmem_root β h)) hconj_pos hconj_lt).choose_spec
            omega⟩
      else
        ⟨m / 2, by omega⟩
    else ⟨0, by omega⟩
  -- For every `β ∈ U`, define its normalized angle `θ(β) ∈ (0, 2π)` and prove exact slot bounds!
  let normAng (β : ℂ) : ℝ := if 0 ≤ β.arg then β.arg else β.arg + 2 * Real.pi
  have hslot_spec : ∀ β ∈ U,
      (1 ≤ (slot β).val ∧ 2 * (slot β).val + 1 < m ∧
        (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) < normAng β ∧
        normAng β < (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) ∧
        0 < β.arg ∧ β.arg < Real.pi) ∨
      (m + 1 < 2 * (slot β).val ∧ (slot β).val < m ∧
        (2 * ((slot β).val : ℝ) - 1) * Real.pi / (m : ℝ) < normAng β ∧
        normAng β < (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) ∧
        β.arg < 0) ∨
      ((slot β).val = m / 2 ∧ m % 2 = 1 ∧ normAng β = Real.pi ∧ β.arg = Real.pi) := by
    intro β hβ
    by_cases hup : 0 < β.arg ∧ β.arg < Real.pi
    · left
      have hs := (upper_root_slot n (by omega) β (hmem_root β hβ) hup.1 hup.2).choose_spec
      have hsv : (slot β).val = (upper_root_slot n (by omega) β (hmem_root β hβ) hup.1 hup.2).choose := by
        simp only [slot, dif_pos hβ, dif_pos hup]
      have hna : normAng β = β.arg := by simp only [normAng, if_pos hup.1.le]
      rw [hsv, hna]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hup.1, hup.2⟩
    · by_cases hlo : β.arg < 0
      · right; left
        have hconj_pos : 0 < (starRingEnd ℂ β).arg := by
          rw [harg_conj β hlo]; linarith
        have hconj_lt : (starRingEnd ℂ β).arg < Real.pi := by
          rw [harg_conj β hlo]
          linarith [Complex.neg_pi_lt_arg β]
        have hs := (upper_root_slot n (by omega) (starRingEnd ℂ β)
          (hconj_root β (hmem_root β hβ)) hconj_pos hconj_lt).choose_spec
        set k := (upper_root_slot n (by omega) (starRingEnd ℂ β)
          (hconj_root β (hmem_root β hβ)) hconj_pos hconj_lt).choose
        have hsv : (slot β).val = m - k := by
          simp only [slot, dif_pos hβ, dif_neg hup, dif_pos hlo, k]
        have hna : normAng β = β.arg + 2 * Real.pi := by
          simp only [normAng, if_neg (not_le.mpr hlo)]
        have hcarg : (starRingEnd ℂ β).arg = -β.arg := harg_conj β hlo
        rw [hcarg] at hs
        rw [hsv, hna]
        have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hmk]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        refine ⟨by omega, by omega, ?_, ?_, hlo⟩
        · rw [div_lt_iff₀ hm_pos]
          have h1 := (lt_div_iff₀ hm_pos).mp hs.2.2.2.1
          linarith
        · rw [lt_div_iff₀ hm_pos]
          have h1 := (div_lt_iff₀ hm_pos).mp hs.2.2.1
          linarith
      · right; right
        have harg_pi : β.arg = Real.pi := by
          have h1 := Complex.arg_le_pi β
          have h2 := harg_ne_zero β hβ
          have h3 : 0 ≤ β.arg := not_lt.mp hlo
          have h4 : 0 < β.arg := lt_of_le_of_ne h3 h2.symm
          by_contra hne
          exact hup ⟨h4, lt_of_le_of_ne h1 hne⟩
        have him : β.im = 0 := by
          have := Complex.sin_arg β
          rw [harg_pi, Real.sin_pi] at this
          have hne : ‖β‖ ≠ 0 := by
            have := (root_props_of_reverse n β (hmem_root β hβ)).1; linarith
          exact (div_eq_zero_iff.mp this.symm).resolve_right hne
        have hodd := (real_root_unique n (by omega) β β (hmem_root β hβ) (hmem_root β hβ) him him).2.2
        have hsv : (slot β).val = m / 2 := by
          simp only [slot, dif_pos hβ, dif_neg hup, dif_neg hlo]
        have hna : normAng β = Real.pi := by
          simp only [normAng, if_pos (harg_pi ▸ Real.pi_pos.le), harg_pi]
        exact ⟨hsv, hodd, hna, harg_pi⟩
  -- Prove `slot` is injective on `U`
  have hinj : Set.InjOn slot (U : Set ℂ) := by
    intro β₁ hβ₁ β₂ hβ₂ hseq
    have hval := congrArg Fin.val hseq
    rcases hslot_spec β₁ hβ₁ with ⟨h1l, h1u, _, _, hp1, hl1⟩ | ⟨h1l, h1u, _, _, hlo1⟩ | ⟨h1v, _, _, hpi1⟩ <;>
    rcases hslot_spec β₂ hβ₂ with ⟨h2l, h2u, _, _, hp2, hl2⟩ | ⟨h2l, h2u, _, _, hlo2⟩ | ⟨h2v, _, _, hpi2⟩
    · -- both upper
      have hs1 := (upper_root_slot n (by omega) β₁ (hmem_root β₁ hβ₁) hp1 hl1).choose_spec
      have hs2 := (upper_root_slot n (by omega) β₂ (hmem_root β₂ hβ₂) hp2 hl2).choose_spec
      have hv1 : (slot β₁).val = (upper_root_slot n (by omega) β₁ (hmem_root β₁ hβ₁) hp1 hl1).choose := by
        dsimp only [slot]
        rw [dif_pos (Finset.mem_coe.mp hβ₁), dif_pos ⟨hp1, hl1⟩]
      have hv2 : (slot β₂).val = (upper_root_slot n (by omega) β₂ (hmem_root β₂ hβ₂) hp2 hl2).choose := by
        dsimp only [slot]
        rw [dif_pos (Finset.mem_coe.mp hβ₂), dif_pos ⟨hp2, hl2⟩]
      rw [hv1, hv2] at hval
      exact upper_root_slot_inj n (by omega) β₁ β₂ (hmem_root β₁ hβ₁) (hmem_root β₂ hβ₂)
        hp1 hl1 hp2 hl2 _ hs1.2.2.2.2 (hval ▸ hs2.2.2.2.2)
    · omega
    · omega
    · omega
    · -- both lower: conjugate both and use `upper_root_slot_inj`
      have hc1_p : 0 < (starRingEnd ℂ β₁).arg := by
        rw [harg_conj β₁ hlo1]; linarith
      have hc1_l : (starRingEnd ℂ β₁).arg < Real.pi := by
        rw [harg_conj β₁ hlo1]; linarith [Complex.neg_pi_lt_arg β₁]
      have hc2_p : 0 < (starRingEnd ℂ β₂).arg := by
        rw [harg_conj β₂ hlo2]; linarith
      have hc2_l : (starRingEnd ℂ β₂).arg < Real.pi := by
        rw [harg_conj β₂ hlo2]; linarith [Complex.neg_pi_lt_arg β₂]
      have hs1 := (upper_root_slot n (by omega) (starRingEnd ℂ β₁)
        (hconj_root β₁ (hmem_root β₁ hβ₁)) hc1_p hc1_l).choose_spec
      have hs2 := (upper_root_slot n (by omega) (starRingEnd ℂ β₂)
        (hconj_root β₂ (hmem_root β₂ hβ₂)) hc2_p hc2_l).choose_spec
      have hv1 : (slot β₁).val = m - (upper_root_slot n (by omega) (starRingEnd ℂ β₁)
          (hconj_root β₁ (hmem_root β₁ hβ₁)) hc1_p hc1_l).choose := by
        dsimp only [slot]
        rw [dif_pos (Finset.mem_coe.mp hβ₁), dif_neg (fun h => by linarith [h.1]), dif_pos hlo1]
      have hv2 : (slot β₂).val = m - (upper_root_slot n (by omega) (starRingEnd ℂ β₂)
          (hconj_root β₂ (hmem_root β₂ hβ₂)) hc2_p hc2_l).choose := by
        dsimp only [slot]
        rw [dif_pos (Finset.mem_coe.mp hβ₂), dif_neg (fun h => by linarith [h.1]), dif_pos hlo2]
      rw [hv1, hv2] at hval
      have hk_eq : (upper_root_slot n (by omega) (starRingEnd ℂ β₁)
          (hconj_root β₁ (hmem_root β₁ hβ₁)) hc1_p hc1_l).choose =
          (upper_root_slot n (by omega) (starRingEnd ℂ β₂)
          (hconj_root β₂ (hmem_root β₂ hβ₂)) hc2_p hc2_l).choose := by omega
      have hceq := upper_root_slot_inj n (by omega) (starRingEnd ℂ β₁) (starRingEnd ℂ β₂)
        (hconj_root β₁ (hmem_root β₁ hβ₁)) (hconj_root β₂ (hmem_root β₂ hβ₂))
        hc1_p hc1_l hc2_p hc2_l _ hs1.2.2.2.2 (hk_eq ▸ hs2.2.2.2.2)
      exact (starRingEnd ℂ).injective hceq
    · omega
    · omega
    · omega
    · -- both at `arg = π`
      have him1 : β₁.im = 0 := by
        have := Complex.sin_arg β₁; rw [hpi1, Real.sin_pi] at this
        have hne : ‖β₁‖ ≠ 0 := by have := (root_props_of_reverse n β₁ (hmem_root β₁ hβ₁)).1; linarith
        exact (div_eq_zero_iff.mp this.symm).resolve_right hne
      have him2 : β₂.im = 0 := by
        have := Complex.sin_arg β₂; rw [hpi2, Real.sin_pi] at this
        have hne : ‖β₂‖ ≠ 0 := by have := (root_props_of_reverse n β₂ (hmem_root β₂ hβ₂)).1; linarith
        exact (div_eq_zero_iff.mp this.symm).resolve_right hne
      exact (real_root_unique n (by omega) β₁ β₂ (hmem_root β₁ hβ₁) (hmem_root β₂ hβ₂) him1 him2).1
  -- Prove angular separation: for `β₁ ≠ β₂` in `U`, circular distance of `normAng` is `≥ π * t / m`.
  refine ⟨slot, hinj, fun β₁ hβ₁ β₂ hβ₂ hne => ?_⟩
  have hsne : slot β₁ ≠ slot β₂ := fun he => hne (hinj hβ₁ hβ₂ he)
  let c₁ := (slot β₁).val
  let c₂ := (slot β₂).val
  let t := circDist m (slot β₁) (slot β₂)
  have ht1 : 1 ≤ t := circDist_pos_of_ne m (slot β₁) (slot β₂) hsne
  have hthalf : t ≤ m / 2 := circDist_le_half m (slot β₁) (slot β₂)
  have hna_bounds : ∀ β ∈ U,
      (2 * ((slot β).val : ℝ) - 1) * Real.pi / (m : ℝ) ≤ normAng β ∧
      normAng β ≤ (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) ∧
      0 < normAng β ∧ normAng β < 2 * Real.pi := by
    intro β hβ
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rcases hslot_spec β hβ with ⟨h1, h2, hl, hu, hp, hlt⟩ | ⟨h1, h2, hl, hu, hlo⟩ | ⟨hv, hodd, hna, _⟩
    · have hstep : (2 * ((slot β).val : ℝ) - 1) * Real.pi / (m : ℝ) ≤
          (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le; nlinarith
      refine ⟨le_trans hstep hl.le, hu.le, ?_, ?_⟩
      · exact lt_trans (by positivity) hl
      · calc normAng β < (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) := hu
          _ ≤ (2 * (m : ℝ)) * Real.pi / (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hm_pos.le
              have : (2 * (slot β).val + 1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 * (slot β).val + 1 ≤ 2 * m)
              nlinarith
          _ = 2 * Real.pi := by field_simp [hm_pos.ne']
    · have hstep : (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) ≤
          (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le; nlinarith
      refine ⟨hl.le, le_trans hu.le hstep, ?_, ?_⟩
      · have hpos : (0 : ℝ) ≤ 2 * ((slot β).val : ℝ) - 1 := by
          have : (1 : ℝ) ≤ ((slot β).val : ℝ) := by exact_mod_cast (by omega : 1 ≤ (slot β).val)
          linarith
        exact lt_of_le_of_lt (by positivity) hl
      · calc normAng β < (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) := hu
          _ ≤ (2 * (m : ℝ)) * Real.pi / (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hm_pos.le
              have : ((slot β).val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (slot β).val ≤ m)
              nlinarith
          _ = 2 * Real.pi := by field_simp [hm_pos.ne']
    · rw [hv, hna]
      have hm_eq : (2 * (m / 2 : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : 2 * (m / 2) + 1 = m)
      have h1 : (2 * ((m / 2 : ℕ) : ℝ) + 1) * Real.pi / (m : ℝ) = Real.pi := by
        rw [hm_eq]; field_simp [hm_pos.ne']
      refine ⟨?_, h1.ge, hpi, by linarith⟩
      rw [← h1]
      apply div_le_div_of_nonneg_right _ hm_pos.le
      nlinarith
  -- Show both `|normAng β₁ - normAng β₂| ≥ π * t / m` and `2π - |normAng β₁ - normAng β₂| ≥ π * t / m`
  have hsep_raw : ∀ x y : ℂ, x ∈ U → y ∈ U → x ≠ y →
      Real.pi * (circDist m (slot x) (slot y) : ℝ) / (m : ℝ) ≤ |normAng x - normAng y| ∧
      Real.pi * (circDist m (slot x) (slot y) : ℝ) / (m : ℝ) ≤ 2 * Real.pi - |normAng x - normAng y| := by
    intro x y hx hy hxy
    have hsne' : slot x ≠ slot y := fun he => hxy (hinj hx hy he)
    let cx := (slot x).val
    let cy := (slot y).val
    let tx := circDist m (slot x) (slot y)
    have htx1 : 1 ≤ tx := circDist_pos_of_ne m (slot x) (slot y) hsne'
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hbx := hna_bounds x hx
    have hby := hna_bounds y hy
    -- Case `tx ≥ 2`: immediate from triangle inequality `|normAng - 2π c/m| ≤ π/m`!
    by_cases htx2 : 2 ≤ tx
    · have hdiff_c : ∀ d : ℕ, d = (if cx ≤ cy then cy - cx else cx - cy) →
          tx ≤ d ∧ tx ≤ m - d := by
        intro d hd
        dsimp [tx, circDist]
        by_cases hle : cx ≤ cy
        · rw [if_pos hle] at hd
          have h1 : (cy + m - cx) % m = d := by
            rw [show cy + m - cx = d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (cx + m - cy) % m = m - d := by
            have hne0 : cx ≠ cy := fun h => hsne' (Fin.ext h)
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, h2]; exact ⟨min_le_right _ _, min_le_left _ _⟩
        · rw [if_neg hle] at hd
          have h1 : (cx + m - cy) % m = d := by
            rw [show cx + m - cy = d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (cy + m - cx) % m = m - d := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, h2]; exact ⟨min_le_left _ _, min_le_right _ _⟩
      set d := if cx ≤ cy then cy - cx else cx - cy
      obtain ⟨hd1, hd2⟩ := hdiff_c d rfl
      have hcd_real : |(cx : ℝ) - (cy : ℝ)| = (d : ℝ) := by
        dsimp [d]
        split_ifs with hle
        · have hleR : (cx : ℝ) ≤ (cy : ℝ) := by exact_mod_cast hle
          rw [abs_sub_comm, abs_of_nonneg (by linarith), Nat.cast_sub hle]
        · have hle' : cy ≤ cx := by omega
          have hleR : (cy : ℝ) ≤ (cx : ℝ) := by exact_mod_cast hle'
          rw [abs_of_nonneg (by linarith), Nat.cast_sub hle']
      have hxa : |normAng x - 2 * (cx : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (m : ℝ) := by
        rw [abs_le]; constructor <;>
        · have h1 := hbx.1; have h2 := hbx.2.1
          have hl : (2 * (cx : ℝ) - 1) * Real.pi / (m : ℝ) =
              2 * (cx : ℝ) * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
          have hu : (2 * (cx : ℝ) + 1) * Real.pi / (m : ℝ) =
              2 * (cx : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by ring
          linarith
      have hya : |normAng y - 2 * (cy : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (m : ℝ) := by
        rw [abs_le]; constructor <;>
        · have h1 := hby.1; have h2 := hby.2.1
          have hl : (2 * (cy : ℝ) - 1) * Real.pi / (m : ℝ) =
              2 * (cy : ℝ) * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
          have hu : (2 * (cy : ℝ) + 1) * Real.pi / (m : ℝ) =
              2 * (cy : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by ring
          linarith
      have htri : abs (|normAng x - normAng y| - 2 * (d : ℝ) * Real.pi / (m : ℝ)) ≤ 2 * Real.pi / (m : ℝ) := by
        have h1 : |2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ)| =
            2 * (d : ℝ) * Real.pi / (m : ℝ) := by
          have : 2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ) =
              ((cx : ℝ) - (cy : ℝ)) * (2 * Real.pi / (m : ℝ)) := by ring
          rw [this, abs_mul, hcd_real, abs_of_pos (by positivity)]; ring
        rw [← h1]
        have h2 := abs_abs_sub_abs_le_abs_sub (normAng x - normAng y)
          (2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ))
        have h3 : (normAng x - normAng y) -
            (2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ)) =
            (normAng x - 2 * (cx : ℝ) * Real.pi / (m : ℝ)) -
            (normAng y - 2 * (cy : ℝ) * Real.pi / (m : ℝ)) := by ring
        rw [h3] at h2
        have h4 := abs_sub (normAng x - 2 * (cx : ℝ) * Real.pi / (m : ℝ))
          (normAng y - 2 * (cy : ℝ) * Real.pi / (m : ℝ))
        have h2pi : Real.pi / (m : ℝ) + Real.pi / (m : ℝ) = 2 * Real.pi / (m : ℝ) := by ring
        linarith only [h2, h4, hxa, hya, h2pi]
      rw [abs_le] at htri
      have h2t : (tx : ℝ) ≤ 2 * (d : ℝ) - 2 := by
        have : tx + 2 ≤ 2 * d := by omega
        have hcast : ((tx : ℕ) : ℝ) + 2 ≤ 2 * (d : ℝ) := by exact_mod_cast this
        linarith
      have h2t' : (tx : ℝ) ≤ 2 * ((m : ℝ) - (d : ℝ)) - 2 := by
        have hd_le : d ≤ m := by dsimp [d]; split_ifs <;> omega
        have : tx + 2 ≤ 2 * (m - d) := by omega
        have hcast : ((tx : ℕ) : ℝ) + 2 ≤ 2 * ((m - d : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hd_le] at hcast
        linarith
      constructor
      · have h1 : (2 * (d : ℝ) - 2) * Real.pi / (m : ℝ) ≤ |normAng x - normAng y| := by
          have : (2 * (d : ℝ) - 2) * Real.pi / (m : ℝ) =
              2 * (d : ℝ) * Real.pi / (m : ℝ) - 2 * Real.pi / (m : ℝ) := by ring
          linarith
        have h2 : Real.pi * (tx : ℝ) / (m : ℝ) ≤ (2 * (d : ℝ) - 2) * Real.pi / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          have hpi := Real.pi_pos
          nlinarith only [h2t, hpi]
        linarith
      · have h1 : 2 * Real.pi - |normAng x - normAng y| ≥
            (2 * ((m : ℝ) - (d : ℝ)) - 2) * Real.pi / (m : ℝ) := by
          have : (2 * ((m : ℝ) - (d : ℝ)) - 2) * Real.pi / (m : ℝ) =
              2 * Real.pi - (2 * (d : ℝ) * Real.pi / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by
            field_simp [hm_pos.ne']; ring
          linarith
        have h2 : Real.pi * (tx : ℝ) / (m : ℝ) ≤ (2 * ((m : ℝ) - (d : ℝ)) - 2) * Real.pi / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          have hpi := Real.pi_pos
          nlinarith only [h2t', hpi]
        linarith
    · -- Case `tx = 1`: `cx` and `cy` are adjacent mod `m`!
      have htx_eq : tx = 1 := by omega
      change Real.pi * (tx : ℝ) / (m : ℝ) ≤ |normAng x - normAng y| ∧
        Real.pi * (tx : ℝ) / (m : ℝ) ≤ 2 * Real.pi - |normAng x - normAng y|
      rw [htx_eq, Nat.cast_one, mul_one]
      -- First check `cx` and `cy` cannot wrap around `0` because `1 ≤ cx, cy ≤ m - 1`!
      have hcx_pos : 1 ≤ cx := by
        rcases hslot_spec x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hcy_pos : 1 ≤ cy := by
        rcases hslot_spec y hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hcx_lt : cx < m := (slot x).isLt
      have hcy_lt : cy < m := (slot y).isLt
      have hadj : cy = cx + 1 ∨ cx = cy + 1 := by
        dsimp [tx, circDist] at htx_eq
        by_cases hle : cx ≤ cy
        · have h1 : (cy + m - cx) % m = cy - cx := by
            rw [show cy + m - cx = (cy - cx) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (cx + m - cy) % m = m - (cy - cx) := by
            have : cx ≠ cy := fun h => hsne' (Fin.ext h)
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, h2] at htx_eq
          have : cy - cx = 1 ∨ m - (cy - cx) = 1 := by omega
          rcases this with h | h <;> omega
        · have h1 : (cx + m - cy) % m = cx - cy := by
            rw [show cx + m - cy = (cx - cy) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (cy + m - cx) % m = m - (cx - cy) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, h2] at htx_eq
          have : cx - cy = 1 ∨ m - (cx - cy) = 1 := by omega
          rcases this with h | h <;> omega
      -- Helper for `cy = cx + 1`: `normAng y - normAng x ≥ π / m` and `normAng y - normAng x ≤ 4π / m ≤ 2π - π/m`
      have hstep : ∀ u v : ℂ, u ∈ U → v ∈ U → (slot v).val = (slot u).val + 1 →
          Real.pi / (m : ℝ) ≤ normAng v - normAng u ∧
          normAng v - normAng u ≤ 2 * Real.pi - Real.pi / (m : ℝ) := by
        intro u v hu hv hvu
        have hub := hna_bounds u hu
        have hvb := hna_bounds v hv
        have hdiff_ub : normAng v - normAng u ≤ 4 * Real.pi / (m : ℝ) := by
          have h1 := hub.1; have h2 := hvb.2.1
          have hvc : ((slot v).val : ℝ) = ((slot u).val : ℝ) + 1 := by exact_mod_cast hvu
          rw [hvc] at h2
          have : (2 * (((slot u).val : ℝ) + 1) + 1) * Real.pi / (m : ℝ) -
              (2 * ((slot u).val : ℝ) - 1) * Real.pi / (m : ℝ) = 4 * Real.pi / (m : ℝ) := by ring
          linarith
        have hub_fin : normAng v - normAng u ≤ 2 * Real.pi - Real.pi / (m : ℝ) := by
          have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
          have h1 : 5 * Real.pi / (m : ℝ) ≤ 2 * Real.pi := by
            rw [div_le_iff₀ hm_pos]
            have hpi := Real.pi_pos
            nlinarith only [hm6, hpi]
          have : 4 * Real.pi / (m : ℝ) = 5 * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
          linarith
        refine ⟨?_, hub_fin⟩
        rcases hslot_spec u hu with ⟨h1u, h2u, _, huu, _, _⟩ | ⟨h1u, h2u, _, huu, _⟩ | ⟨hvu', hodd, hnau, _⟩ <;>
        rcases hslot_spec v hv with ⟨h1v, h2v, hlv, _, _, _⟩ | ⟨h1v, h2v, hlv, _, _⟩ | ⟨hvv', hoddv, hnav, _⟩
        · -- both upper
          have hvc : ((slot v).val : ℝ) = ((slot u).val : ℝ) + 1 := by exact_mod_cast hvu
          rw [hvc] at hlv
          have : (2 * (((slot u).val : ℝ) + 1)) * Real.pi / (m : ℝ) -
              (2 * ((slot u).val : ℝ) + 1) * Real.pi / (m : ℝ) = Real.pi / (m : ℝ) := by ring
          linarith
        · omega
        · -- u upper, v real at π
          rw [hnav]
          have h1 : 2 * (slot u).val + 2 ≤ m := by omega
          have h2 : (2 * ((slot u).val : ℝ) + 1) * Real.pi / (m : ℝ) ≤ Real.pi - Real.pi / (m : ℝ) := by
            rw [show Real.pi - Real.pi / (m : ℝ) = ((m : ℝ) - 1) * Real.pi / (m : ℝ) by
              rw [sub_mul, one_mul, sub_div, mul_div_cancel_left₀ _ hm_pos.ne']]
            apply div_le_div_of_nonneg_right _ hm_pos.le
            have hle_u : (2 * ((slot u).val : ℝ) + 1) ≤ (m : ℝ) - 1 := by
              have : (2 * (slot u).val + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
              linarith
            have hpi := Real.pi_pos
            nlinarith only [hle_u, hpi]
          linarith
        · omega
        · -- both lower
          have hvc : ((slot v).val : ℝ) = ((slot u).val : ℝ) + 1 := by exact_mod_cast hvu
          rw [hvc] at hlv
          have : (2 * (((slot u).val : ℝ) + 1) - 1) * Real.pi / (m : ℝ) -
              (2 * ((slot u).val : ℝ)) * Real.pi / (m : ℝ) = Real.pi / (m : ℝ) := by ring
          linarith
        · omega
        · omega
        · -- u real (`m/2`, `m` odd), v lower (`m + 1 < 2 * slot v`): impossible when `slot v = slot u + 1`!
          omega
        · omega
      rcases hadj with h | h
      · obtain ⟨hlo, hhi⟩ := hstep x y hx hy h
        have hpos : 0 ≤ normAng y - normAng x := le_trans (by positivity) hlo
        rw [abs_sub_comm, abs_of_nonneg hpos]
        exact ⟨hlo, by linarith⟩
      · obtain ⟨hlo, hhi⟩ := hstep y x hy hx h
        have hpos : 0 ≤ normAng x - normAng y := le_trans (by positivity) hlo
        rw [abs_of_nonneg hpos]
        exact ⟨hlo, by linarith⟩
  obtain ⟨hsep1, hsep2⟩ := hsep_raw β₁ β₂ hβ₁ hβ₂ hne
  -- Reduce `normAng β₁ - normAng β₂ ∈ (-2π, 2π)` into `φ ∈ (-π, π]`!
  let δ := normAng β₁ - normAng β₂
  have hna_exp : ∀ β : ℂ, Complex.exp ((normAng β : ℂ) * Complex.I) =
      Complex.exp ((β.arg : ℂ) * Complex.I) := by
    intro β
    dsimp [normAng]
    split_ifs
    · rfl
    · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hδ_exp : Complex.exp ((δ : ℂ) * Complex.I) =
      Complex.exp (((β₁.arg - β₂.arg : ℝ) : ℂ) * Complex.I) := by
    dsimp [δ]
    push_cast
    rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, hna_exp β₁, hna_exp β₂]
  have hδ_lt : |δ| < 2 * Real.pi := by
    have h1 := hna_bounds β₁ hβ₁
    have h2 := hna_bounds β₂ hβ₂
    rw [abs_lt]; dsimp [δ]; constructor <;> linarith
  by_cases hle : |δ| ≤ Real.pi
  · exact ⟨δ, hle, hδ_exp, hsep1⟩
  · push Not at hle
    by_cases hpos : 0 < δ
    · refine ⟨δ - 2 * Real.pi, ?_, ?_, ?_⟩
      · rw [abs_le]; rw [abs_of_pos hpos] at hle hδ_lt; constructor <;> linarith
      · push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hδ_exp,
          Complex.ofReal_sub]
      · rw [abs_of_pos hpos] at hsep2 hle hδ_lt
        rw [abs_of_neg (by linarith)]
        linarith
    · have hneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) (by
        intro h0; rw [h0, abs_zero] at hle; linarith [Real.pi_pos])
      refine ⟨δ + 2 * Real.pi, ?_, ?_, ?_⟩
      · rw [abs_le]; rw [abs_of_neg hneg] at hle hδ_lt; constructor <;> linarith
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hδ_exp,
          Complex.ofReal_sub]
      · rw [abs_of_neg hneg] at hsep2 hle hδ_lt
        rw [abs_of_pos (by linarith)]
        linarith

/- Weighted power-sum contradiction for `m ≥ 4200`. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma large_m_impossible (n : ℕ) (hn : 4198 ≤ n) (hsq : Squarefree (n + 2))
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f * g = (OeisA217785.polyS n).reverse)
    (hd1_pos : 1 ≤ f.natDegree) (hd1_half : 2 * f.natDegree ≤ n)
    (hlb : 2 ^ (n + 2) < (n + 2) ^ (f.natDegree + 2)) : False := by
  let m := n + 2
  have hm4200 : 4200 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hd1_nat : 1 ≤ f.natDegree := hd1_pos
  let d₁ := f.natDegree
  have hd1_posR : (0 : ℝ) < (d₁ : ℝ) := by positivity
  -- Root finsets `S ⊆ U`
  let fC : ℂ[X] := f.map (algebraMap ℤ ℂ)
  let pC : ℂ[X] := (OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)
  have hU_nodup : pC.roots.Nodup := nodup_roots_reverse_polyS n (by omega)
  have hS_le_U : fC.roots ≤ pC.roots := by
    have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
      rw [coeff_polyS, if_pos (Nat.zero_le _)]; simp
    have hpC_ne : pC ≠ 0 := ((reverse_monic_props _ h0).1.map _).ne_zero
    have hdvd : fC ∣ pC := ⟨g.map (algebraMap ℤ ℂ), by rw [← Polynomial.map_mul, hfg]⟩
    exact Polynomial.roots.le_of_dvd hpC_ne hdvd
  have hS_nodup : fC.roots.Nodup := Multiset.nodup_of_le hS_le_U hU_nodup
  let S : Finset ℂ := fC.roots.toFinset
  let U : Finset ℂ := pC.roots.toFinset
  have hSU : S ⊆ U := fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hS_le_U (Multiset.mem_toFinset.mp hx))
  have hS_card : S.card = d₁ := by
    have hsplit : fC.Splits := IsAlgClosed.splits fC
    rw [Multiset.toFinset_card_of_nodup hS_nodup, ← hsplit.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hS_sum : ∀ k : ℕ, ((powerSum f k : ℤ) : ℂ) = ∑ β ∈ S, β ^ k := by
    intro k
    rw [powerSum_eq_roots_sum f hf k]
    have hval : S.val = fC.roots := by
      dsimp [S]
      exact Multiset.dedup_eq_self.mpr hS_nodup
    rw [Finset.sum_eq_multiset_sum, hval]
  -- Power-sum lower bound: `d₁ ≤ ‖∑ β ∈ S, β ^ k‖` for all `k ≤ n = m - 2`.
  have hps_lb : ∀ k ∈ Finset.range (m - 1), (d₁ : ℝ) ≤ ‖∑ β ∈ S, β ^ k‖ := by
    intro k hk
    have hk_le : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hdvd := (squarefree_degree_and_powerSum n (by omega) hsq f g hf hg hfg).2 k hk_le
    rw [← hS_sum k, Complex.norm_intCast]
    have habs : (d₁ : ℤ) ≤ |powerSum f k| := by
      obtain ⟨q, hq⟩ := hdvd
      by_cases hq0 : q = 0
      · subst hq0; simp only [mul_zero, sub_eq_zero] at hq
        rw [hq, abs_of_nonneg (by positivity)]
      · by_cases hq_pos : 0 < q
        · have hmZ : (0 : ℤ) < (m : ℤ) := by omega
          have : (d₁ : ℤ) ≤ powerSum f k := by nlinarith only [hq, hq_pos, hmZ]
          rw [abs_of_nonneg (by omega)]; exact this
        · have hq_neg : q ≤ -1 := by omega
          have hmZ : (0 : ℤ) < (m : ℤ) := by omega
          have h1 : powerSum f k ≤ (d₁ : ℤ) - (m : ℤ) := by nlinarith only [hq, hq_neg, hmZ]
          have h2 : powerSum f k < 0 := by omega
          rw [abs_of_neg h2]; omega
    exact_mod_cast habs
  -- Set `r = (4 * m) ^ (1 / (m - 1))`
  let r : ℝ := (4 * (m : ℝ)) ^ ((1 : ℝ) / ((m - 1 : ℕ) : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_pow : r ^ (m - 1) = 4 * (m : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : 1 / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) = 1 := one_div_mul_cancel hm1_pos.ne'
    rw [this, Real.rpow_one]
  have hr_gt1 : 1 < r := by
    by_contra hle; push Not at hle
    have h1 : r ^ (m - 1) ≤ 1 := pow_le_one₀ hr_pos.le hle
    have h2 : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
    linarith
  have hr_exp : r = Real.exp (Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
    dsimp [r]
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1; ring
  have hr_le : r ≤ 101 / 100 := by
    rw [hr_exp]
    have hlog4m : Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ) ≤ 1 / 200 := by
      rw [div_le_iff₀ hm1_pos]
      -- For `m ≥ 4200`, `log (4m) ≤ 4m / 1000`? Actually `log x ≤ x / 1000`? Use `log (4m) = log (4m / 10000) + log 10000 ≤ 4m/10000 - 1 + 10`!
      -- Even simpler: `log (4m / e^9) ≤ 4m / e^9 - 1`, or `log x ≤ x^0.5` -> `log (4m) = 2 * log (2 * sqrt m) ≤ 2 * (2 * sqrt m - 1)`!
      -- Wait: `sqrt(4200) < 65`, `2 * 2 * 65 = 260`, while `(4199)/200 = 20.995`. Better: `log (4m) = 4 * log ((4m)^(1/4)) ≤ 4 * (4m)^(1/4)`?
      -- Even cleaner: `Real.log_le_sub_one_of_pos` on `(4 * m) / 16384`:
      -- `log (4m) = log (2^14) + log (4m / 2^14) = 14 * log 2 + log (m / 4096) ≤ 14 * 0.7 + (m / 4096 - 1) = 8.8 + m / 4096`!
      -- At `m = 4200`: `8.8 + 4200/4096 = 9.83 < 20.99 = 4199 / 200`!!
      have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
      have h1 : Real.log (4 * (m : ℝ)) = 14 * Real.log 2 + Real.log ((m : ℝ) / 4096) := by
        have h4m : 4 * (m : ℝ) = (2 : ℝ) ^ (14 : ℕ) * ((m : ℝ) / 4096) := by norm_num; ring
        rw [h4m, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      have h2 : Real.log ((m : ℝ) / 4096) ≤ (m : ℝ) / 4096 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hm_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hm4200R : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
      rw [h1, hm_eq]
      linarith
    calc Real.exp (Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ))
        ≤ Real.exp (1 / 200) := Real.exp_le_exp.mpr hlog4m
      _ ≤ (1 - 1 / 200)⁻¹ := by
          have h := Real.add_one_le_exp (-(1 / 200 : ℝ))
          rw [Real.exp_neg] at h
          have hpos : (0 : ℝ) < 1 - 1 / 200 := by norm_num
          exact (le_inv_comm₀ hpos (Real.exp_pos _)).mp (by linarith)
      _ ≤ 101 / 100 := by norm_num
  -- Lower bound on weighted sum: `d₁^2 * c(r) ≤ ∑_{k=0}^{m-2} (r^(-2))^k * ‖∑ β ∈ S, β^k‖^2`
  let cr : ℝ := ∑ k ∈ Finset.range (m - 1), (r ^ 2)⁻¹ ^ k
  have hcr_lb : (15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * Real.log (4 * (m : ℝ))) ≤ cr := by
    have hgeom : cr = (1 - ((r ^ 2)⁻¹) ^ (m - 1)) / (1 - (r ^ 2)⁻¹) := by
      dsimp [cr]
      have hne : (r ^ 2)⁻¹ ≠ 1 := by
        intro h1
        have : r ^ 2 = 1 := inv_eq_one.mp h1
        nlinarith only [this, hr_gt1]
      rw [geom_sum_eq hne, ← neg_div_neg_eq]
      ring
    rw [hgeom]
    have hnum : (15 / 16 : ℝ) ≤ 1 - ((r ^ 2)⁻¹) ^ (m - 1) := by
      rw [inv_pow, ← pow_mul, mul_comm 2 (m - 1), pow_mul, hr_pow]
      have hm4200R : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
      have h16 : (16 : ℝ) ≤ (4 * (m : ℝ)) ^ 2 := by nlinarith only [hm4200R]
      have hinv : ((4 * (m : ℝ)) ^ 2)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
      linarith
    have hden_pos : 0 < 1 - (r ^ 2)⁻¹ := by
      have : 1 < r ^ 2 := by nlinarith only [hr_gt1]
      have : (r ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
      linarith
    have hden_ub : 1 - (r ^ 2)⁻¹ ≤ 2 * Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ) := by
      have h1 : (r ^ 2)⁻¹ = Real.exp (-(2 * Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ))) := by
        rw [hr_exp, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [h1]
      linarith [Real.add_one_le_exp (-(2 * Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)))]
    have hlog_pos : 0 < 2 * Real.log (4 * (m : ℝ)) := by
      have : (1 : ℝ) < 4 * (m : ℝ) := by
        have : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
        linarith
      linarith [Real.log_pos this]
    calc (15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * Real.log (4 * (m : ℝ)))
        = (15 / 16 : ℝ) / (2 * Real.log (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
            field_simp [hm1_pos.ne', hlog_pos.ne']
      _ ≤ (15 / 16 : ℝ) / (1 - (r ^ 2)⁻¹) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub
      _ ≤ (1 - ((r ^ 2)⁻¹) ^ (m - 1)) / (1 - (r ^ 2)⁻¹) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
  have hLHS : (d₁ : ℝ) ^ 2 * cr ≤
      ∑ k ∈ Finset.range (m - 1), (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := hps_lb k hk
    have h2 : (d₁ : ℝ) ^ 2 ≤ ‖∑ β ∈ S, β ^ k‖ ^ 2 := by nlinarith only [h1, hd1_posR]
    have h3 : 0 ≤ (r ^ 2)⁻¹ ^ k := by positivity
    nlinarith only [h2, h3]
  -- Double-sum upper bound
  let Mterm (β γ : ℂ) : ℂ := ∑ k ∈ Finset.range (m - 1), (β * starRingEnd ℂ γ / ((r ^ 2 : ℝ) : ℂ)) ^ k
  have hRHS_eq :
      ∑ k ∈ Finset.range (m - 1), (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 ≤
        ∑ β ∈ S, ∑ γ ∈ U, ‖Mterm β γ‖ := by
    have hre :
        ∑ k ∈ Finset.range (m - 1), (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 =
          (∑ β ∈ S, ∑ γ ∈ S, Mterm β γ).re := by
      have h1 : ∀ k : ℕ,
          (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 =
            (∑ β ∈ S, ∑ γ ∈ S, (β * starRingEnd ℂ γ / ((r ^ 2 : ℝ) : ℂ)) ^ k).re := by
        intro k
        have hsq : (‖∑ β ∈ S, β ^ k‖ ^ 2 : ℝ) =
            ((∑ β ∈ S, β ^ k) * starRingEnd ℂ (∑ γ ∈ S, γ ^ k)).re := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hsq, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_pow]
        have hmul : (r ^ 2)⁻¹ ^ k * (∑ β ∈ S, ∑ γ ∈ S, β ^ k * (starRingEnd ℂ γ) ^ k).re =
            ((((r ^ 2)⁻¹ ^ k : ℝ) : ℂ) * ∑ β ∈ S, ∑ γ ∈ S, β ^ k * (starRingEnd ℂ γ) ^ k).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hmul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [div_pow, mul_pow]
        push_cast
        ring
      simp_rw [h1]
      rw [← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
    rw [hre]
    calc (∑ β ∈ S, ∑ γ ∈ S, Mterm β γ).re
        ≤ ‖∑ β ∈ S, ∑ γ ∈ S, Mterm β γ‖ := Complex.re_le_norm _
      _ ≤ ∑ β ∈ S, ‖∑ γ ∈ S, Mterm β γ‖ := norm_sum_le _ _
      _ ≤ ∑ β ∈ S, ∑ γ ∈ S, ‖Mterm β γ‖ := Finset.sum_le_sum fun β _ => norm_sum_le _ _
      _ ≤ ∑ β ∈ S, ∑ γ ∈ U, ‖Mterm β γ‖ :=
          Finset.sum_le_sum fun β _ => Finset.sum_le_sum_of_subset_of_nonneg hSU (fun _ _ _ => norm_nonneg _)
  -- Now bound `∑ γ ∈ U, ‖Mterm β γ‖` uniformly for every `β ∈ U`!
  obtain ⟨slot, hslot_inj, hslot_sep⟩ := root_slot_injection n (by omega)
  have hU_props : ∀ β ∈ U, 1 < ‖β‖ ∧ ‖β‖ ^ (m - 1) < 2 * (m : ℝ) := by
    intro β hβ
    have hm' := Multiset.mem_toFinset.mp hβ
    have h0 : Polynomial.aeval β (OeisA217785.polyS n).reverse = 0 := by
      have := (Polynomial.mem_roots'.mp hm').2
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
      exact this
    have hp := root_props_of_reverse n β h0
    exact ⟨hp.1, hp.2.2⟩
  have hrow_ub : ∀ β ∈ U,
      ∑ γ ∈ U, ‖Mterm β γ‖ ≤
        (1 + ((m - 1 : ℕ) : ℝ) / Real.log 4) +
        (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ)) := by
    intro β hβ
    rw [← Finset.add_sum_erase U (fun γ => ‖Mterm β γ‖) hβ]
    -- 1. Diagonal bound: `‖Mterm β β‖ ≤ 1 + (m - 1) / log 4`
    have hdiag : ‖Mterm β β‖ ≤ 1 + ((m - 1 : ℕ) : ℝ) / Real.log 4 := by
      let z : ℂ := β * starRingEnd ℂ β / ((r ^ 2 : ℝ) : ℂ)
      let u : ℝ := Real.exp (-(Real.log 4 / ((m - 1 : ℕ) : ℝ)))
      have hu_lt1 : u < 1 := by
        dsimp [u]; rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
        exact neg_lt_zero.mpr (div_pos this hm1_pos)
      have hz_le_u : ‖z‖ ≤ u := by
        have hnz : ‖z‖ = ‖β‖ ^ 2 / r ^ 2 := by
          dsimp [z]
          rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg r), ← sq]
        rw [hnz]
        have hpow_le : (‖β‖ ^ 2 / r ^ 2) ^ (m - 1) ≤ u ^ (m - 1) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 (m - 1), pow_mul, pow_mul, hr_pow]
          have hβub : ‖β‖ ^ (m - 1) < 2 * (m : ℝ) := (hU_props β hβ).2
          have h1 : (‖β‖ ^ (m - 1)) ^ 2 / (4 * (m : ℝ)) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hβub, hm_pos, pow_nonneg (norm_nonneg β) (m - 1)]
          have hu_pow : u ^ (m - 1) = 1 / 4 := by
            dsimp [u]
            rw [← Real.exp_nat_mul]
            have : ((m - 1 : ℕ) : ℝ) * -(Real.log 4 / ((m - 1 : ℕ) : ℝ)) = -Real.log 4 := by
              field_simp [hm1_pos.ne']
            rw [this, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          linarith
        exact le_of_pow_le_pow_left₀ (by omega : m - 1 ≠ 0) (Real.exp_pos _).le hpow_le
      have hsum_le : ‖Mterm β β‖ ≤ ∑ k ∈ Finset.range (m - 1), u ^ k := by
        calc ‖Mterm β β‖ ≤ ∑ k ∈ Finset.range (m - 1), ‖z ^ k‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.range (m - 1), ‖z‖ ^ k := by simp_rw [norm_pow]
          _ ≤ ∑ k ∈ Finset.range (m - 1), u ^ k :=
              Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg z) hz_le_u k
      have hgeom : ∑ k ∈ Finset.range (m - 1), u ^ k ≤ (1 - u)⁻¹ := by
        rw [geom_sum_eq hu_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        have hu_nn : 0 ≤ u ^ (m - 1) := by positivity
        have h1 : 1 - u ^ (m - 1) ≤ 1 := by linarith
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right h1 (by linarith)
      have hinv_ub : (1 - u)⁻¹ ≤ 1 + ((m - 1 : ℕ) : ℝ) / Real.log 4 := by
        let x : ℝ := Real.log 4 / ((m - 1 : ℕ) : ℝ)
        have hx_pos : 0 < x := div_pos (Real.log_pos (by norm_num)) hm1_pos
        have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have hu_ub : u ≤ (1 + x)⁻¹ := by
          dsimp [u]; rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) hexp
        have h1u_lb : x / (1 + x) ≤ 1 - u := by
          have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
          linarith
        have hinv : (1 - u)⁻¹ ≤ (x / (1 + x))⁻¹ := inv_anti₀ (by positivity) h1u_lb
        have hsimp : (x / (1 + x))⁻¹ = 1 + ((m - 1 : ℕ) : ℝ) / Real.log 4 := by
          dsimp [x]
          have hl4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [hm1_pos.ne', hl4]; ring
        linarith
      linarith
    -- 2. Off-diagonal bound: `∑ γ ∈ U.erase β, ‖Mterm β γ‖ ≤ (5/4) * r * m * (1 + log (m/2))`
    have hoff : ∑ γ ∈ U.erase β, ‖Mterm β γ‖ ≤
        (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ)) := by
      have hterm_ub : ∀ γ ∈ U.erase β,
          ‖Mterm β γ‖ ≤ (5 / 8 : ℝ) * r * (m : ℝ) / (circDist m (slot β) (slot γ) : ℝ) := by
        intro γ hγ
        have hγU : γ ∈ U := Finset.mem_of_mem_erase hγ
        have hne : β ≠ γ := (Finset.ne_of_mem_erase hγ).symm
        let z : ℂ := β * starRingEnd ℂ γ / ((r ^ 2 : ℝ) : ℂ)
        have hz_norm_lt1 : ‖z‖ ^ (m - 1) < 1 / 4 := by
          have h1 : ‖z‖ = ‖β‖ * ‖γ‖ / r ^ 2 := by
            dsimp [z]
            rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg r)]
          rw [h1, div_pow, mul_pow, ← pow_mul, mul_comm 2 (m - 1), pow_mul, hr_pow]
          have hβub := (hU_props β hβ).2
          have hγub := (hU_props γ hγU).2
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hβub, hγub, hm_pos, pow_nonneg (norm_nonneg β) (m - 1), pow_nonneg (norm_nonneg γ) (m - 1)]
        have hz_ne1 : z ≠ 1 := by
          intro h1
          rw [h1, norm_one, one_pow] at hz_norm_lt1
          norm_num at hz_norm_lt1
        have hM_eq : Mterm β γ = (1 - z ^ (m - 1)) / (1 - z) := by
          dsimp [Mterm, z]
          rw [geom_sum_eq hz_ne1, ← neg_div_neg_eq, neg_sub, neg_sub]
        have hnum_ub : ‖1 - z ^ (m - 1)‖ ≤ 5 / 4 := by
          calc ‖1 - z ^ (m - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (m - 1)‖ := norm_sub_le _ _
            _ = 1 + ‖z‖ ^ (m - 1) := by rw [norm_one, norm_pow]
            _ ≤ 5 / 4 := by linarith
        obtain ⟨φ, hφ_le, hφ_exp, hφ_lb⟩ := hslot_sep β hβ γ hγU hne
        have hz_polar : z = ((‖β‖ * ‖γ‖ / r ^ 2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
          dsimp [z]
          have hβp := (Complex.norm_mul_exp_arg_mul_I β).symm
          have hγp := (Complex.norm_mul_exp_arg_mul_I γ).symm
          have hγc : starRingEnd ℂ γ = (‖γ‖ : ℂ) * Complex.exp ((-(γ.arg : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [hγp]
            rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            simp
          conv_lhs => rw [hβp, hγc]
          rw [hφ_exp]
          have hexp_eq : Complex.exp ((β.arg : ℂ) * Complex.I) *
              Complex.exp ((-(γ.arg : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((β.arg - γ.arg : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          push_cast
          calc (‖β‖ : ℂ) * Complex.exp ((β.arg : ℂ) * Complex.I) *
                ((‖γ‖ : ℂ) * Complex.exp ((-(γ.arg : ℝ) : ℂ) * Complex.I)) / (r : ℂ) ^ 2
              = ((‖β‖ : ℂ) * (‖γ‖ : ℂ) / (r : ℂ) ^ 2) *
                (Complex.exp ((β.arg : ℂ) * Complex.I) *
                  Complex.exp ((-(γ.arg : ℝ) : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [hexp_eq, Complex.ofReal_sub]
        have hden_lb : 2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ)) ≤ ‖1 - z‖ := by
          rw [hz_polar]
          have hu_ge : 1 / r ^ 2 ≤ ‖β‖ * ‖γ‖ / r ^ 2 := by
            apply div_le_div_of_nonneg_right _ (sq_nonneg r)
            have h1 := (hU_props β hβ).1; have h2 := (hU_props γ hγU).1
            nlinarith only [h1, h2]
          have hsqrt : 1 / r ≤ Real.sqrt (‖β‖ * ‖γ‖ / r ^ 2) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / r)]
            apply Real.sqrt_le_sqrt
            rw [div_pow, one_pow]; exact hu_ge
          have hchord := norm_one_sub_mul_exp_ge (‖β‖ * ‖γ‖ / r ^ 2) φ (by positivity) hφ_le
          have hpi : 0 < Real.pi := Real.pi_pos
          calc 2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ))
              = 2 * (1 / r) * (Real.pi * (circDist m (slot β) (slot γ) : ℝ) / (m : ℝ)) / Real.pi := by
                  field_simp [hpi.ne', hr_pos.ne', hm_pos.ne']
            _ ≤ 2 * Real.sqrt (‖β‖ * ‖γ‖ / r ^ 2) * |φ| / Real.pi := by
                  apply div_le_div_of_nonneg_right _ hpi.le
                  have h1 : 2 * (1 / r) ≤ 2 * Real.sqrt (‖β‖ * ‖γ‖ / r ^ 2) := by linarith
                  exact mul_le_mul h1 hφ_lb (by positivity) (by positivity)
            _ ≤ _ := hchord
        have ht_pos : (0 : ℝ) < (circDist m (slot β) (slot γ) : ℝ) := by
          exact_mod_cast circDist_pos_of_ne m (slot β) (slot γ) (fun he => hne (hslot_inj hβ hγU he))
        have hden_pos : 0 < 2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ)) := by positivity
        rw [hM_eq, norm_div]
        calc ‖1 - z ^ (m - 1)‖ / ‖1 - z‖
            ≤ (5 / 4 : ℝ) / (2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ))) :=
              div_le_div₀ (by norm_num) hnum_ub hden_pos hden_lb
          _ = (5 / 8 : ℝ) * r * (m : ℝ) / (circDist m (slot β) (slot γ) : ℝ) := by
              field_simp [ht_pos.ne', hr_pos.ne', hm_pos.ne']; ring
      calc ∑ γ ∈ U.erase β, ‖Mterm β γ‖
          ≤ ∑ γ ∈ U.erase β, (5 / 8 : ℝ) * r * (m : ℝ) / (circDist m (slot β) (slot γ) : ℝ) :=
            Finset.sum_le_sum hterm_ub
        _ = (5 / 8 : ℝ) * r * (m : ℝ) *
            ∑ γ ∈ U.erase β, (1 : ℝ) / (circDist m (slot β) (slot γ) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (5 / 8 : ℝ) * r * (m : ℝ) *
            ∑ b ∈ (Finset.univ : Finset (Fin m)).erase (slot β),
              (1 : ℝ) / (circDist m (slot β) b : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hmap_sub : (U.erase β).image slot ⊆ (Finset.univ : Finset (Fin m)).erase (slot β) := by
              intro b hb
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
              rw [Finset.mem_erase]
              exact ⟨fun he => Finset.ne_of_mem_erase hγ (hslot_inj (Finset.mem_of_mem_erase hγ) hβ he),
                Finset.mem_univ _⟩
            have hinj_e : Set.InjOn slot ((U.erase β : Finset ℂ) : Set ℂ) :=
              hslot_inj.mono (Finset.coe_subset.mpr (Finset.erase_subset β U))
            rw [← Finset.sum_image (f := fun b : Fin m => (1 : ℝ) / (circDist m (slot β) b : ℝ)) hinj_e]
            exact Finset.sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ => by positivity)
        _ ≤ (5 / 8 : ℝ) * r * (m : ℝ) *
            (2 * ∑ t ∈ Finset.Icc 1 (m / 2), (1 : ℝ) / (t : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hfib :
                ∑ b ∈ (Finset.univ : Finset (Fin m)).erase (slot β),
                  (1 : ℝ) / (circDist m (slot β) b : ℝ) =
                ∑ t ∈ Finset.Icc 1 (m / 2),
                  ∑ b ∈ ((Finset.univ : Finset (Fin m)).erase (slot β)).filter
                    (fun b => circDist m (slot β) b = t),
                    (1 : ℝ) / (circDist m (slot β) b : ℝ) := by
              exact (Finset.sum_fiberwise_of_maps_to
                (g := fun b : Fin m => circDist m (slot β) b)
                (fun b hb => by
                  rw [Finset.mem_Icc]
                  exact ⟨circDist_pos_of_ne m (slot β) b (Finset.ne_of_mem_erase hb).symm,
                    circDist_le_half m (slot β) b⟩) _).symm
            rw [hfib, Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            have hconst : ∑ b ∈ ((Finset.univ : Finset (Fin m)).erase (slot β)).filter
                (fun b => circDist m (slot β) b = t), (1 : ℝ) / (circDist m (slot β) b : ℝ) =
                (((Finset.univ : Finset (Fin m)).erase (slot β)).filter
                  (fun b => circDist m (slot β) b = t)).card * ((1 : ℝ) / (t : ℝ)) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_congr rfl fun b hb => ?_
              rw [(Finset.mem_filter.mp hb).2]
            rw [hconst]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub_f : ((Finset.univ : Finset (Fin m)).erase (slot β)).filter
                (fun b => circDist m (slot β) b = t) ⊆
                (Finset.univ : Finset (Fin m)).filter (fun b => circDist m (slot β) b = t) :=
              Finset.filter_subset_filter _ (Finset.erase_subset _ _)
            exact_mod_cast (Finset.card_le_card hsub_f).trans (card_circDist_eq_le_two m (slot β) t ht1)
        _ ≤ (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ)) := by
            have hharm := harmonic_le_one_add_log (m / 2) (by omega)
            have hrm : 0 ≤ (5 / 8 : ℝ) * r * (m : ℝ) := by positivity
            nlinarith only [hharm, hrm]
    linarith
  -- Combine `d₁^2 * cr ≤ d₁ * row_ub` to get `d₁ < 2.7 * (log m + 2)^2`!
  have hd1_cr_le : (d₁ : ℝ) * cr ≤
      (1 + ((m - 1 : ℕ) : ℝ) / Real.log 4) +
      (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ)) := by
    have h1 : (d₁ : ℝ) ^ 2 * cr ≤
        (d₁ : ℝ) * ((1 + ((m - 1 : ℕ) : ℝ) / Real.log 4) +
          (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ))) := by
      calc (d₁ : ℝ) ^ 2 * cr
          ≤ ∑ β ∈ S, ∑ γ ∈ U, ‖Mterm β γ‖ := hLHS.trans hRHS_eq
        _ ≤ ∑ _β ∈ S, ((1 + ((m - 1 : ℕ) : ℝ) / Real.log 4) +
              (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun β hβ => hrow_ub β (hSU hβ)
        _ = (d₁ : ℝ) * _ := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    have h2 : (d₁ : ℝ) * ((d₁ : ℝ) * cr) ≤
        (d₁ : ℝ) * ((1 + ((m - 1 : ℕ) : ℝ) / Real.log 4) +
          (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ))) := by linarith
    exact le_of_mul_le_mul_left h2 hd1_posR
  -- Translate into pure inequality in `x = Real.log m` and contradict `2^m < m^(d₁ + 2)`!
  let x : ℝ := Real.log (m : ℝ)
  have hm4200R : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
  have hlog2_lb : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog4_lb : (138 / 100 : ℝ) < Real.log 4 := by linarith
  have hlog4m_eq : Real.log (4 * (m : ℝ)) = x + 2 * Real.log 2 := by
    rw [Real.log_mul (by norm_num) hm_pos.ne', hlog4_eq]; ring
  have hlog4m_ub : Real.log (4 * (m : ℝ)) < x + 14 / 10 := by linarith
  have hlogm2_ub : Real.log ((m / 2 : ℕ) : ℝ) ≤ x - 69 / 100 := by
    have h1 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have h2 : Real.log ((m / 2 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) / 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m / 2)) h1
    rw [Real.log_div hm_pos.ne' (by norm_num)] at h2
    linarith
  have hx_ge : (829 / 100 : ℝ) < x := by
    have hexp8 : Real.exp 8 < 2981 := by
      have h1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ 8 < (27182818286 / 10000000000 : ℝ) ^ 8 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 2981 := by norm_num
    have hexp029 : Real.exp (29 / 100) ≤ 100 / 71 := by
      have h := Real.add_one_le_exp (-(29 / 100 : ℝ))
      rw [Real.exp_neg] at h
      have h1 : (71 / 100 : ℝ) ≤ (Real.exp (29 / 100))⁻¹ := by linarith
      have h2 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 71 / 100) (Real.exp_pos _)).mp h1
      norm_num at h2
      exact h2
    have hexp_lt : Real.exp (829 / 100) < (m : ℝ) := by
      have hsplit : Real.exp (829 / 100) = Real.exp 8 * Real.exp (29 / 100) := by
        rw [← Real.exp_add]; norm_num
      rw [hsplit]
      have : Real.exp 8 * Real.exp (29 / 100) < 2981 * (100 / 71) := by
        nlinarith only [hexp8, hexp029, Real.exp_pos (29 / 100)]
      linarith
    rw [← Real.log_exp (829 / 100)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hx_pos : 0 < x := by linarith
  -- Upper bound on `d₁`: `d₁ < 28 / 10 * (x + 2)^2`
  have hd1_ub : (d₁ : ℝ) < (28 / 10 : ℝ) * (x + 2) ^ 2 := by
    have hm_ratio : (m : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 4200 / 4199 := by
      rw [div_le_div_iff₀ hm1_pos (by norm_num)]
      have hm_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hm_eq]; linarith
    have hrow_simp :
        (1 + ((m - 1 : ℕ) : ℝ) / Real.log 4) +
        (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) * (127 / 100 * x + 115 / 100) := by
      have h1 : 1 ≤ ((m - 1 : ℕ) : ℝ) * (1 / 4000) := by
        have : (4199 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4199 ≤ m - 1)
        linarith
      have h2 : ((m - 1 : ℕ) : ℝ) / Real.log 4 ≤ ((m - 1 : ℕ) : ℝ) * (73 / 100) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith only [hlog4_lb, hm1_pos]
      have h3 : (5 / 4 : ℝ) * r * (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (1265 / 1000) := by
        have hm_le' : (m : ℝ) ≤ (4200 / 4199 : ℝ) * ((m - 1 : ℕ) : ℝ) :=
          (div_le_iff₀ hm1_pos).mp hm_ratio
        nlinarith only [hr_le, hm_le', hm1_pos, hm_pos, hr_pos]
      have h4 : 0 ≤ 1 + Real.log ((m / 2 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m / 2)
        linarith [Real.log_nonneg this]
      have h5 : (5 / 4 : ℝ) * r * (m : ℝ) * (1 + Real.log ((m / 2 : ℕ) : ℝ)) ≤
          ((m - 1 : ℕ) : ℝ) * (1265 / 1000) * (x + 31 / 100) := by
        nlinarith only [h3, h4, hlogm2_ub, hm1_pos, hx_pos]
      nlinarith only [h1, h2, h5, hm1_pos, hx_pos]
    have hcr_pos : 0 < (15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * Real.log (4 * (m : ℝ))) := by
      have : 0 < Real.log (4 * (m : ℝ)) := Real.log_pos (by linarith)
      positivity
    have hd1_mul :
        (d₁ : ℝ) * ((15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * Real.log (4 * (m : ℝ)))) ≤
        ((m - 1 : ℕ) : ℝ) * (127 / 100 * x + 115 / 100) :=
      le_trans (mul_le_mul_of_nonneg_left hcr_lb hd1_posR.le) (le_trans hd1_cr_le hrow_simp)
    have hcancel : (d₁ : ℝ) * ((15 / 16 : ℝ) / (2 * Real.log (4 * (m : ℝ)))) ≤
        127 / 100 * x + 115 / 100 := by
      apply le_of_mul_le_mul_left _ hm1_pos
      calc ((m - 1 : ℕ) : ℝ) * ((d₁ : ℝ) * ((15 / 16 : ℝ) / (2 * Real.log (4 * (m : ℝ)))))
          = (d₁ : ℝ) * ((15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * Real.log (4 * (m : ℝ)))) := by ring
        _ ≤ ((m - 1 : ℕ) : ℝ) * (127 / 100 * x + 115 / 100) := hd1_mul
    have hlog4m_pos : 0 < Real.log (4 * (m : ℝ)) := Real.log_pos (by linarith)
    have hd1_le2 : (d₁ : ℝ) ≤ (32 / 15 : ℝ) * Real.log (4 * (m : ℝ)) * (127 / 100 * x + 115 / 100) := by
      have h1 : (d₁ : ℝ) * (15 / 32 : ℝ) / Real.log (4 * (m : ℝ)) ≤ 127 / 100 * x + 115 / 100 := by
        linarith [show (d₁ : ℝ) * ((15 / 16 : ℝ) / (2 * Real.log (4 * (m : ℝ)))) =
          (d₁ : ℝ) * (15 / 32 : ℝ) / Real.log (4 * (m : ℝ)) by ring]
      have h2 := (div_le_iff₀ hlog4m_pos).mp h1
      linarith
    have hprod_lt : (32 / 15 : ℝ) * Real.log (4 * (m : ℝ)) * (127 / 100 * x + 115 / 100) <
        (28 / 10 : ℝ) * (x + 2) ^ 2 := by
      have h1 : (32 / 15 : ℝ) * Real.log (4 * (m : ℝ)) * (127 / 100 * x + 115 / 100) <
          (32 / 15 : ℝ) * (x + 14 / 10) * (127 / 100 * x + 115 / 100) := by
        nlinarith only [hlog4m_ub, hx_pos]
      have h2 : (32 / 15 : ℝ) * (x + 14 / 10) * (127 / 100 * x + 115 / 100) ≤
          (28 / 10 : ℝ) * (x + 2) ^ 2 := by
        nlinarith only [hx_pos]
      linarith
    linarith
  -- Lower bound on `d₁` from `2^m < m^(d₁ + 2)`:
  have hd1_lb : (69 / 100 : ℝ) * (m : ℝ) < ((d₁ : ℝ) + 2) * x := by
    have hR : ((2 : ℝ) ^ m) < ((m : ℝ) ^ (d₁ + 2)) := by exact_mod_cast hlb
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith only [hlog, hlog2_lb, hm_pos]
  -- Compare `(69/100) * exp(8 + y)` vs `(2.8 * (x+2)^2 + 2) * x`!
  let y : ℝ := x - 8
  have hy : (29 / 100 : ℝ) < y := by dsimp [y]; linarith
  have hexp8_lb : (2980 : ℝ) < Real.exp 8 := by
    have h1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (2980 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 8 := by norm_num
      _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 8 ≠ 0)
  have hexp_y : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [h3] at h
    linarith
  have hm_eq_exp : (m : ℝ) = Real.exp 8 * Real.exp y := by
    rw [← Real.exp_add, show (8 : ℝ) + y = x by dsimp [y]; ring, Real.exp_log hm_pos]
  have hm_lb : 2980 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) < (m : ℝ) := by
    rw [hm_eq_exp]
    have hpos : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
    nlinarith only [hexp8_lb, hexp_y, hpos]
  have hpoly : ((28 / 10 : ℝ) * (x + 2) ^ 2 + 2) * x <
      (69 / 100 : ℝ) * (2980 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) := by
    have hx_eq : x = y + 8 := by dsimp [y]; ring
    rw [hx_eq]
    let u : ℝ := y - 29 / 100
    have hu : 0 < u := by dsimp [u]; linarith
    have hy_eq : y = u + 29 / 100 := by dsimp [u]; ring
    rw [hy_eq]
    nlinarith only [hu, sq_nonneg u, mul_nonneg hu.le (sq_nonneg u)]
  nlinarith only [hd1_ub, hd1_lb, hm_lb, hpoly, hx_pos]

end OMA.BorisovSquarefree

open Polynomial OMA.R_OeisA217785_conjecture_1_R1 OMA.BorisovSquarefree in
theorem OMA.solution : OMA.R_OeisA217785_conjecture_1_R1.H2 := by
  intro n hn hsq hnp
  let m := n + 2
  have hm6 : 6 ≤ m := by
    by_contra hlt
    have : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases this with h | h | h
    · exact hnp (by change Nat.Prime m; rw [h]; decide)
    · have : 2 * 2 ∣ m := by omega
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 this)
    · exact hnp (by change Nat.Prime m; rw [h]; decide)
  refine (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (isPrimitive_polyS n)).mp ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_polyS] at this
    omega
  · by_contra hcon
    push Not at hcon
    -- Normalize `A.coeff 0 = 1` and `B.coeff 0 = 1`
    have hc0 : A.coeff 0 * B.coeff 0 = 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hAB, coeff_polyS, if_pos (Nat.zero_le _)]; simp
    have hunit : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hc0)
    suffices hnorm : ∀ A' B' : ℤ[X], A' * B' = OeisA217785.polyS n →
        ¬ IsUnit A' → ¬ IsUnit B' → A'.coeff 0 = 1 → B'.coeff 0 = 1 → False by
      rcases hunit with h1 | h1
      · have hB1 : B.coeff 0 = 1 := by rw [h1, one_mul] at hc0; exact hc0
        exact hnorm A B hAB.symm hcon.1 hcon.2 h1 hB1
      · have hB1 : B.coeff 0 = -1 := by rw [h1] at hc0; linarith
        exact hnorm (-A) (-B) (by rw [neg_mul_neg, hAB])
          (fun hu => hcon.1 (by simpa using hu.neg)) (fun hu => hcon.2 (by simpa using hu.neg))
          (by rw [Polynomial.coeff_neg, h1]; norm_num) (by rw [Polynomial.coeff_neg, hB1]; norm_num)
    intro A' B' hAB' hAu hBu hA0 hB0
    have hdA : 1 ≤ A'.natDegree := one_le_natDegree_of_not_isUnit n A' B' hAB' hAu
    have hdB : 1 ≤ B'.natDegree := one_le_natDegree_of_not_isUnit n B' A' (by rw [mul_comm, hAB']) hBu
    -- WLOG `A'.natDegree ≤ B'.natDegree`
    suffices hwlog : ∀ P Q : ℤ[X], P * Q = OeisA217785.polyS n →
        P.coeff 0 = 1 → Q.coeff 0 = 1 → 1 ≤ P.natDegree → 1 ≤ Q.natDegree →
        P.natDegree ≤ Q.natDegree → False by
      rcases le_total A'.natDegree B'.natDegree with hle | hle
      · exact hwlog A' B' hAB' hA0 hB0 hdA hdB hle
      · exact hwlog B' A' (by rw [mul_comm, hAB']) hB0 hA0 hdB hdA hle
    intro P Q hPQ hP0 hQ0 hdP hdQ hPQ_deg
    let f := P.reverse
    let g := Q.reverse
    have hrevP := reverse_monic_props P hP0
    have hrevQ := reverse_monic_props Q hQ0
    have hfg : f * g = (OeisA217785.polyS n).reverse := by
      rw [← Polynomial.reverse_mul_of_domain, hPQ]
    have hd_sum : f.natDegree + g.natDegree = n := by
      have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
        rw [coeff_polyS, if_pos (Nat.zero_le _)]; simp
      rw [← Polynomial.natDegree_mul hrevP.1.ne_zero hrevQ.1.ne_zero, hfg,
        (reverse_monic_props _ h0).2.1, natDegree_polyS]
    have hd1_pos : 1 ≤ f.natDegree := hrevP.2.1 ▸ hdP
    have hd2_pos : 1 ≤ g.natDegree := hrevQ.2.1 ▸ hdQ
    have hd1_half : 2 * f.natDegree ≤ n := by
      have : f.natDegree ≤ g.natDegree := by rw [hrevP.2.1, hrevQ.2.1]; exact hPQ_deg
      omega
    have ha_pos : 0 < f.eval 0 := by
      rw [hrevP.2.2.1]; exact leadingCoeff_pos_of_dvd_polyS n P Q hPQ hP0
    have hb_pos : 0 < g.eval 0 := by
      rw [hrevQ.2.2.1]; exact leadingCoeff_pos_of_dvd_polyS n Q P (by rw [mul_comm, hPQ]) hQ0
    let a : ℕ := (f.eval 0).toNat
    let b : ℕ := (g.eval 0).toNat
    have ha_cast : (a : ℤ) = f.eval 0 := Int.toNat_of_nonneg ha_pos.le
    have hb_cast : (b : ℤ) = g.eval 0 := Int.toNat_of_nonneg hb_pos.le
    have ha2 : 2 ≤ a := by
      have h := two_le_natAbs_leadingCoeff n P Q hPQ hdP
      rw [← hrevP.2.2.1, ← ha_cast, Int.natAbs_natCast] at h
      exact h
    have hb2 : 2 ≤ b := by
      have h := two_le_natAbs_leadingCoeff n Q P (by rw [mul_comm, hPQ]) hdQ
      rw [← hrevQ.2.2.1, ← hb_cast, Int.natAbs_natCast] at h
      exact h
    have hab : a * b = m - 1 := by
      have h1 : P.leadingCoeff * Q.leadingCoeff = ((n + 1 : ℕ) : ℤ) := by
        rw [← Polynomial.leadingCoeff_mul, hPQ, Polynomial.leadingCoeff, natDegree_polyS,
          coeff_polyS, if_pos le_rfl]
        push_cast; ring
      rw [← hrevP.2.2.1, ← hrevQ.2.2.1, ← ha_cast, ← hb_cast] at h1
      have h2 : a * b = n + 1 := by exact_mod_cast h1
      omega
    -- Eval identities for `f` and `g`
    obtain ⟨hwin_f, hid_f⟩ := factor_eval_identities n hn P Q hPQ hP0 hQ0 hdP
    obtain ⟨hwin_g, hid_g⟩ := factor_eval_identities n hn Q P (by rw [mul_comm, hPQ]) hQ0 hP0 hdQ
    let f1 : ℤ := f.eval (1 : ℤ)
    let g1 : ℤ := g.eval (1 : ℤ)
    have hf1_pos : (0 : ℝ) < (f1 : ℝ) := by
      have := aeval_real_pos_of_dvd_polyS n P Q hPQ hP0 1 (by norm_num)
      rwa [show (f1 : ℝ) = Polynomial.aeval (1 : ℝ) P by
        dsimp [f1]; rw [hrevP.2.2.2]; simp [Polynomial.aeval_def]]
    have hg1_pos : (0 : ℝ) < (g1 : ℝ) := by
      have := aeval_real_pos_of_dvd_polyS n Q P (by rw [mul_comm, hPQ]) hQ0 1 (by norm_num)
      rwa [show (g1 : ℝ) = Polynomial.aeval (1 : ℝ) Q by
        dsimp [g1]; rw [hrevQ.2.2.2]; simp [Polynomial.aeval_def]]
    have hfg1 : (2 : ℝ) * ((f1 : ℝ) * (g1 : ℝ)) = ((m - 1 : ℕ) : ℝ) * (m : ℝ) := by
      have h1 : f1 * g1 = (OeisA217785.polyS n).eval 1 := by
        dsimp [f1, g1]; rw [hrevP.2.2.2, hrevQ.2.2.2, ← Polynomial.eval_mul, hPQ]
      have h2 := two_mul_eval_one_polyS n
      rw [← h1] at h2
      have h3 : (2 : ℝ) * ((f1 : ℝ) * (g1 : ℝ)) = ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast h2
      rwa [show n + 1 = m - 1 by omega] at h3
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hwin_f' : ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) < (a : ℝ) ^ m := by
      have h1 : ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) < ((f.eval (0 : ℤ) : ℤ) : ℝ) ^ m := hwin_f
      rwa [← ha_cast] at h1
    have hwin_g' : ((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ) < (b : ℝ) ^ m := by
      have h1 : ((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ) < ((g.eval (0 : ℤ) : ℤ) : ℝ) ^ m := hwin_g
      rwa [← hb_cast] at h1
    have hid_f' : ∑ j ∈ Finset.range (f.natDegree + 1),
        f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (f.natDegree - j) = (a : ℤ) ^ m := by
      have h1 : ∑ j ∈ Finset.range (f.natDegree + 1),
          f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (f.natDegree - j) = (f.eval (0 : ℤ)) ^ m := hid_f
      rwa [← ha_cast] at h1
    have hid_g' : ∑ j ∈ Finset.range (g.natDegree + 1),
        g.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (g.natDegree - j) = (b : ℤ) ^ m := by
      have h1 : ∑ j ∈ Finset.range (g.natDegree + 1),
          g.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (g.natDegree - j) = (g.eval (0 : ℤ)) ^ m := hid_g
      rwa [← hb_cast] at h1
    -- Upper bound `a^m < 2 * (m - 1)^d₁ * f(1)` from multiplying `hwin_f` and `hwin_g`
    have hwin_f_ub : (a : ℝ) ^ m < 2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) := by
      have hprod : (a : ℝ) ^ m * (b : ℝ) ^ m = ((m - 1 : ℕ) : ℝ) ^ m := by
        rw [← mul_pow]; exact_mod_cast congrArg (· ^ m) hab
      have h2 : (a : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ)) <
          ((m - 1 : ℕ) : ℝ) ^ m := by
        rw [← hprod]
        exact mul_lt_mul_of_pos_left hwin_g' (by positivity)
      have hm_eq : m = f.natDegree + g.natDegree + 2 := by omega
      have h3 : ((m - 1 : ℕ) : ℝ) ^ m =
          ((m - 1 : ℕ) : ℝ) ^ f.natDegree * ((m - 1 : ℕ) : ℝ) ^ g.natDegree * ((m - 1 : ℕ) : ℝ) ^ 2 := by
        rw [hm_eq, pow_add, pow_add]
      have h4 : ((m - 1 : ℕ) : ℝ) ^ 2 < 2 * ((f1 : ℝ) * (g1 : ℝ)) := by
        rw [hfg1]
        have : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
        nlinarith
      have h5 : (a : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ)) <
          (2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ)) *
            (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ)) := by
        calc (a : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ))
            < ((m - 1 : ℕ) : ℝ) ^ f.natDegree * ((m - 1 : ℕ) : ℝ) ^ g.natDegree * ((m - 1 : ℕ) : ℝ) ^ 2 := by
              rwa [← h3]
          _ < ((m - 1 : ℕ) : ℝ) ^ f.natDegree * ((m - 1 : ℕ) : ℝ) ^ g.natDegree *
              (2 * ((f1 : ℝ) * (g1 : ℝ))) :=
              mul_lt_mul_of_pos_left h4 (by positivity)
          _ = _ := by ring
      exact lt_of_mul_lt_mul_right h5 (by positivity)
    have hf1_ub : 2 * (f1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (m : ℝ) := by
      have hg1_ge1 : (1 : ℝ) ≤ (g1 : ℝ) := by
        have : (1 : ℤ) ≤ g1 := by
          have : (0 : ℤ) < g1 := by exact_mod_cast hg1_pos
          omega
        exact_mod_cast this
      nlinarith
    have hwin_nat : (m - 1) ^ f.natDegree < a ^ m ∧ a ^ m < 2 * (m - 1) ^ (f.natDegree + 2) := by
      constructor
      · have h1 : ((m - 1 : ℕ) : ℝ) ^ f.natDegree < (a : ℝ) ^ m := by
          have hf1_ge1 : (1 : ℝ) ≤ (f1 : ℝ) := by
            have : (0 : ℤ) < f1 := by exact_mod_cast hf1_pos
            exact_mod_cast (show (1 : ℤ) ≤ f1 by omega)
          nlinarith [pow_nonneg hm1_pos.le f.natDegree]
        exact_mod_cast h1
      · have h1 : (a : ℝ) ^ m < 2 * ((m - 1 : ℕ) : ℝ) ^ (f.natDegree + 2) := by
          have hm_le : (m : ℝ) < 2 * ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m < 2 * (m - 1))
          calc (a : ℝ) ^ m < 2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) := hwin_f_ub
            _ = ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (2 * (f1 : ℝ)) := by ring
            _ ≤ ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (((m - 1 : ℕ) : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hf1_ub (by positivity)
            _ < ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (((m - 1 : ℕ) : ℝ) * (2 * ((m - 1 : ℕ) : ℝ))) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hm_le hm1_pos) (by positivity)
            _ = 2 * ((m - 1 : ℕ) : ℝ) ^ (f.natDegree + 2) := by rw [pow_add, pow_two]; ring
        exact_mod_cast h1
    by_cases hm_lt : m < 4200
    · obtain ⟨hcop, hmod_b, hmod_am⟩ := congruences_of_eval_identity m f.natDegree a b f
        hm6 ha2 hb2 hab hrevP.1 rfl ha_cast.symm hid_f'
      obtain ⟨_, hmod_a, hmod_bm⟩ := congruences_of_eval_identity m g.natDegree b a g
        hm6 hb2 ha2 (by rw [mul_comm, hab]) hrevQ.1 rfl hb_cast.symm hid_g'
      have hdvd := (squarefree_degree_and_powerSum n hn hsq f g hrevP.1 hrevQ.1 hfg).1
      exact small_m_impossible m a b f.natDegree hm6 hm_lt hsq ha2 hb2 hab hcop hmod_b hmod_a
        hmod_am hmod_bm hd1_pos (by omega) hdvd hwin_nat
    · have h2lb : 2 ^ m < m ^ (f.natDegree + 2) := by
        have h1 : (2 : ℝ) ^ m < (m : ℝ) ^ (f.natDegree + 2) := by
          have ha2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
          have hm1_lt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          calc (2 : ℝ) ^ m ≤ (a : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) ha2R m
            _ < 2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) := hwin_f_ub
            _ = ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (2 * (f1 : ℝ)) := by ring
            _ ≤ ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (((m - 1 : ℕ) : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hf1_ub (by positivity)
            _ < (m : ℝ) ^ f.natDegree * ((m : ℝ) * (m : ℝ)) := by
                have hp1 : ((m - 1 : ℕ) : ℝ) ^ f.natDegree < (m : ℝ) ^ f.natDegree :=
                  pow_lt_pow_left₀ hm1_lt hm1_pos.le (by omega)
                have hp2 : ((m - 1 : ℕ) : ℝ) * (m : ℝ) < (m : ℝ) * (m : ℝ) :=
                  mul_lt_mul_of_pos_right hm1_lt hm_pos
                exact mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
            _ = (m : ℝ) ^ (f.natDegree + 2) := by rw [pow_add, pow_two]
        exact_mod_cast h1
      exact large_m_impossible n (by omega) hsq f g hrevP.1 hrevQ.1 hfg hd1_pos hd1_half h2lb

