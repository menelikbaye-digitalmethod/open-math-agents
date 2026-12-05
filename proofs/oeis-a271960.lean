import OMAStatements.S_oeis_a271960
import Mathlib

/-!
# OEIS A271960: the coefficient of x^(2^n - 2^k) in (x/A)^(2^n) vanishes for k <= n-2, for A^2 = A((x + 2A^2)^2)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let B be the compositional inverse of A; substituting x = B(t) gives B(t^2) = (B(t) + c t^2)^2. (1)
O = B + c t^2 is an odd series: O^2 = B(t^2) is even and O has leading term t. (2) Lemma, by
induction on r: if 0 <= s < 2^r, D > 0 and 2^r | D, then [t^(2s+D)] B(t)^s = 0. Indeed B^s = (O - c
t^2)^s, only even powers of O contribute to an even degree, O^(2i) = B(t^2)^i, and the coefficient
becomes a sum of multiples of [t^(2i + D/2)] B^i with i < 2^(r-1) and 2^(r-1) | D/2. (3) Lagrange
inversion in the form [x^(N-q)] (x/A)^N = (N/q) [t^N] B(t)^q for 0 < q <= N. (4) With N = 2^n, q = s
= 2^k, r = k+1 and D = 2^n - 2^(k+1) > 0 (as k <= n-2), the lemma gives [t^(2^n)] B^(2^k) = 0, hence
the claim.
-/

open OMA.S_oeis_a271960

namespace OMA.A271960Proof

open PowerSeries

/- The Lagrange identity below uses finite coefficient sums and the product rule.
The diagonal calculation is the formal residue cancellation, expressed entirely
in power series with nonnegative exponents. -/

lemma coeff_pow_low (A : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (n j : ℕ) (hn : n < j) : coeff n (A ^ j) = 0 := by
  obtain ⟨U, rfl⟩ := X_dvd_iff.mpr hA
  simp [mul_pow, coeff_X_pow_mul', Nat.not_le.mpr hn]

lemma coeff_subst_bound (A F : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (n M : ℕ) (hn : n ≤ M) :
    coeff n (subst A F) =
      ∑ j ∈ Finset.range (M + 1), coeff j F * coeff n (A ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  apply Finset.mem_range.mpr
  by_contra hjM
  have hjn : n < j := by omega
  exact hj (by simp [coeff_pow_low A hA n j hjn])

lemma coeff_subst_mul (A F K : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (n : ℕ) :
    coeff n (subst A F * K) =
      ∑ j ∈ Finset.range (n + 1), coeff j F * coeff n (A ^ j * K) := by
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ j ∈ Finset.range (n + 1), coeff j F * coeff p.1 (A ^ j)) *
          coeff p.2 K := by
      rw [coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [coeff_subst_bound A F hA p.1 n
        (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
    _ = _ := by
      simp_rw [Finset.sum_mul, coeff_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro p hp
      ring

lemma diagonal (A h : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (m : ℕ) :
    coeff m (derivative ℚ A * h ^ (m + 1)) = if m = 0 then 1 else 0 := by
  have hd : derivative ℚ h * A + h * derivative ℚ A = 1 := by
    simpa only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_comm,
      add_comm] using congrArg (derivative ℚ) hh
  cases m with
  | zero =>
    have hd0 := congrArg (constantCoeff (R := ℚ)) hd
    simpa [hA, mul_comm, coeff_zero_eq_constantCoeff] using hd0
  | succ m =>
    have he : C (m + 1 : ℚ) * (derivative ℚ A * h ^ (m + 2)) +
        X * derivative ℚ (h ^ (m + 1)) = C (m + 1 : ℚ) * h ^ (m + 1) := by
      rw [derivative_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast,
        map_one]
      calc
        _ = (m + 1) * h ^ (m + 1) *
            (derivative ℚ h * A + h * derivative ℚ A) := by
          rw [← hh]
          ring
        _ = _ := by rw [hd]; ring
    have hc := congrArg (coeff (m + 1) (R := ℚ)) he
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hc
    have hm : (m + 1 : ℚ) ≠ 0 := by positivity
    have hz : coeff (m + 1) (derivative ℚ A * h ^ (m + 2)) = 0 := by
      apply (mul_eq_zero.mp (show (m + 1 : ℚ) *
        coeff (m + 1) (derivative ℚ A * h ^ (m + 2)) = 0 by linarith)).resolve_left hm
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] using hz

lemma coefficient_weight (A h : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (n j : ℕ) (hj : j ≤ n) :
    coeff n (A ^ j * (derivative ℚ A * h ^ (n + 1))) =
      if j = n then 1 else 0 := by
  have hp : h ^ (n + 1) = h ^ j * h ^ (n - j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have he : A ^ j * (derivative ℚ A * h ^ (n + 1)) =
      X ^ j * (derivative ℚ A * h ^ (n - j + 1)) := by
    rw [hp, ← hh, mul_pow]
    ring
  rw [he, coeff_X_pow_mul', if_pos hj, diagonal A h hA hh]
  split_ifs <;> first | rfl | omega

lemma subst_derivative_coeff (A h F : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (n : ℕ) :
    coeff n (derivative ℚ (subst A F) * h ^ (n + 1)) =
      (n + 1 : ℚ) * coeff (n + 1) F := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero hA), mul_assoc,
    coeff_subst_mul A (derivative ℚ F) (derivative ℚ A * h ^ (n + 1)) hA]
  rw [Finset.sum_eq_single n]
  · rw [coefficient_weight A h hA hh n n le_rfl, if_pos rfl, mul_one,
      coeff_derivative]
    ring
  · intro j hj hjn
    rw [coefficient_weight A h hA hh n j (by simpa using hj), if_neg hjn, mul_zero]
  · simp

lemma lagrange (A B h : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (hBA : subst A B = X) (N q : ℕ)
    (hq : 0 < q) (hqN : q ≤ N) :
    (q : ℚ) * coeff (N - q) (h ^ N) = (N : ℚ) * coeff N (B ^ q) := by
  have hN : N - 1 + 1 = N := by omega
  have he := subst_derivative_coeff A h (B ^ q) hA hh (N - 1)
  rw [hN, subst_pow (HasSubst.of_constantCoeff_zero hA), hBA, derivative_pow,
    derivative_X, mul_one, mul_assoc] at he
  have hc : (q : PowerSeries ℚ) = C (q : ℚ) := by simp
  rw [hc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)] at he
  have hidx : N - 1 - (q - 1) = N - q := by omega
  have hNc : ((N - 1 : ℕ) : ℚ) + 1 = N := by exact_mod_cast hN
  rw [hidx, hNc] at he
  exact he

lemma rescale_square_subst (B : PowerSeries ℚ) :
    rescale (-1 : ℚ) (subst (X ^ 2 : PowerSeries ℚ) B) = subst (X ^ 2) B := by
  ext n
  rw [coeff_rescale, coeff_subst_X_pow (by omega : 2 ≠ 0)]
  split_ifs with hn
  · rw [(even_iff_two_dvd.mpr hn).neg_one_pow, one_mul]
  · simp

lemma odd_part (B : PowerSeries ℚ) (c : ℚ) (hB1 : coeff 1 B = 1)
    (hB : (B + C c * X ^ 2) ^ 2 = subst (X ^ 2 : PowerSeries ℚ) B) :
    rescale (-1 : ℚ) (B + C c * X ^ 2) = -(B + C c * X ^ 2) := by
  have hs : (rescale (-1 : ℚ) (B + C c * X ^ 2)) ^ 2 = (B + C c * X ^ 2) ^ 2 := by
    rw [← map_pow, hB, rescale_square_subst]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · have hc := congrArg (coeff 1 (R := ℚ)) he
    have h1 : coeff 1 (B + C c * X ^ 2) = 1 := by
      norm_num [coeff_C_mul, coeff_X_pow, hB1]
    rw [coeff_rescale, h1] at hc
    norm_num at hc
  · exact he

lemma even_coeff_odd_power (O : PowerSeries ℚ) (hO : rescale (-1 : ℚ) O = -O)
    (m j : ℕ) (hm : Even m) (hj : Odd j) : coeff m (O ^ j) = 0 := by
  have he := congrArg (coeff m (R := ℚ)) (map_pow (rescale (-1 : ℚ)) O j)
  rw [coeff_rescale, hO, hm.neg_one_pow, one_mul, neg_pow O j,
    hj.neg_one_pow, neg_one_mul, map_neg] at he
  linarith

/- This is the induction in the saved proof, with D written as 2^r * d.
Odd powers of O contribute zero; even powers reduce to the preceding value of r. -/
lemma vanishing (B O : PowerSeries ℚ) (c : ℚ)
    (hBO : B = O + C (-c) * X ^ 2)
    (hO : rescale (-1 : ℚ) O = -O)
    (hsq : O ^ 2 = subst (X ^ 2 : PowerSeries ℚ) B) :
    ∀ r s d : ℕ, s < 2 ^ r → 0 < d →
      coeff (2 * s + 2 ^ r * d) (B ^ s) = 0 := by
  intro r
  induction r with
  | zero =>
    intro s d hs hd
    have : s = 0 := by simpa using hs
    subst s
    simp [coeff_one, Nat.ne_of_gt hd]
  | succ r ih =>
    intro s d hs hd
    have hterm : ∀ j ≤ s, coeff (2 * j + 2 ^ (r + 1) * d) (O ^ j) = 0 := by
      intro j hj
      rcases Nat.even_or_odd j with hjE | hjO
      · obtain ⟨i, hi⟩ := hjE
        have hi' : j = 2 * i := by omega
        have hir : i < 2 ^ r := by rw [pow_succ] at hs; omega
        rw [hi', pow_mul, hsq, ← subst_pow (HasSubst.X_pow (by omega : 2 ≠ 0))]
        have hiD : 2 * (2 * i) + 2 ^ (r + 1) * d = 2 * (2 * i + 2 ^ r * d) := by
          rw [pow_succ]; ring
        rw [hiD, coeff_subst_X_pow (by omega : 2 ≠ 0), if_pos (dvd_mul_right 2 _),
          Nat.mul_div_right _ (by omega : 0 < 2)]
        simpa using ih i d hir hd
      · apply even_coeff_odd_power O hO _ j _ hjO
        rw [pow_succ]
        exact ⟨j + 2 ^ r * d, by ring⟩
    rw [hBO, add_pow, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hjs : j ≤ s := by simpa using hj
    have hdeg : 2 * s + 2 ^ (r + 1) * d =
        (2 * j + 2 ^ (r + 1) * d) + 2 * (s - j) := by omega
    have he : O ^ j * (C (-c) * X ^ 2) ^ (s - j) * (s.choose j : PowerSeries ℚ) =
        C ((-c) ^ (s - j) * (s.choose j : ℚ)) *
          (O ^ j * X ^ (2 * (s - j))) := by
      simp only [mul_pow, ← pow_mul, map_mul, map_pow, map_natCast]
      ring
    rw [he, coeff_C_mul, hdeg, coeff_mul_X_pow, hterm j hjs, mul_zero]

lemma inverse_equation (A B : PowerSeries ℚ) (c : ℚ)
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0)
    (hAB : subst B A = X) (hBA : subst A B = X)
    (heq : A ^ 2 = subst ((X + C c * A ^ 2) ^ 2) A) :
    (B + C c * X ^ 2) ^ 2 = subst (X ^ 2 : PowerSeries ℚ) B := by
  have hAs := HasSubst.of_constantCoeff_zero hA
  have hBs := HasSubst.of_constantCoeff_zero hB
  have hA2s : HasSubst (A ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by simp [hA])
  have hTs : HasSubst ((X + C c * A ^ 2) ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by simp [hA])
  have hback : subst (A ^ 2) B = (X + C c * A ^ 2) ^ 2 := by
    nth_rw 1 [heq]
    rw [← subst_comp_subst_apply hAs hTs, hBA, subst_X hTs]
  have ht := congrArg (fun f : PowerSeries ℚ => subst B f) hback
  rw [subst_comp_subst_apply hA2s hBs, subst_pow hBs, hAB] at ht
  rw [subst_pow hBs, subst_add hBs, subst_X hBs, subst_mul hBs, subst_C,
    subst_pow hBs, hAB] at ht
  simpa only [PowerSeries.C] using ht.symm

lemma inverse_exists (A : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hA1 : coeff 1 A = 1) :
    ∃ B : PowerSeries ℚ, constantCoeff B = 0 ∧ coeff 1 B = 1 ∧
      subst B A = X ∧ subst A B = X := by
  let : Invertible (coeff 1 A) := by rw [hA1]; exact invertibleOne
  refine ⟨substInv A, constantCoeff_substInv A, ?_,
    subst_substInv_right A hA, subst_substInv_left A hA⟩
  rw [coeff_one_substInv, invOf_eq_inv, hA1, inv_one]

theorem general_constant (c : ℚ) (A h : PowerSeries ℚ)
    (hA : constantCoeff A = 0) (hA1 : coeff 1 A = 1)
    (heq : A ^ 2 = subst ((X + C c * A ^ 2) ^ 2) A)
    (hh : h * A = X) (n k : ℕ) (hk : k + 2 ≤ n) :
    coeff (2 ^ n - 2 ^ k) (h ^ 2 ^ n) = 0 := by
  obtain ⟨B, hB, hB1, hAB, hBA⟩ := inverse_exists A hA hA1
  let O := B + C c * X ^ 2
  have hsq : O ^ 2 = subst (X ^ 2 : PowerSeries ℚ) B :=
    inverse_equation A B c hA hB hAB hBA heq
  have hodd : rescale (-1 : ℚ) O = -O := odd_part B c hB1 hsq
  have hBO : B = O + C (-c) * X ^ 2 := by
    dsimp [O]
    rw [map_neg]
    ring
  have hpow : 2 ^ (k + 1) < 2 ^ n := by gcongr <;> omega
  have hdiv : 2 ^ (k + 1) ∣ 2 ^ n - 2 ^ (k + 1) := by
    obtain ⟨e, he⟩ : 2 ^ (k + 1) ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
    refine ⟨e - 1, ?_⟩
    rw [he, Nat.mul_sub_left_distrib, mul_one]
  obtain ⟨d, hd⟩ := hdiv
  have hdpos : 0 < d := by
    by_contra hn
    have hz : d = 0 := by omega
    rw [hz, mul_zero] at hd
    omega
  have hq : 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ k := by positivity
    omega
  have hv := vanishing B O c hBO hodd hsq (k + 1) (2 ^ k) d hq hdpos
  have hidx : 2 * 2 ^ k + 2 ^ (k + 1) * d = 2 ^ n := by
    rw [← hd]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
    rw [← hp]
    omega
  rw [hidx] at hv
  have hl := lagrange A B h hA hh hBA (2 ^ n) (2 ^ k)
    (by positivity) (by omega)
  rw [hv, mul_zero] at hl
  exact (mul_eq_zero.mp hl).resolve_left (by positivity)

end OMA.A271960Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a271960.main := by
  intro A h hA hA1 heq hh n k hk
  exact OMA.A271960Proof.general_constant 2 A h hA hA1
    (by simpa only [map_ofNat] using heq) hh n k hk
