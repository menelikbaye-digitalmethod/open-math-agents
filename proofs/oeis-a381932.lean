import OMAStatements.S_oeis_a381932
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a381932_proof

open PowerSeries Polynomial
open scoped PowerSeries Polynomial

noncomputable section

abbrev E := OMA.S_oeis_a381932.E
abbrev iterateExp := OMA.S_oeis_a381932.iterateExp
abbrev represents := OMA.S_oeis_a381932.represents
abbrev harmonicDifference := OMA.S_oeis_a381932.harmonicDifference

/-! ### Part 1: Formal power series identities for `E` and `iterateExp` -/

lemma constantCoeff_E : constantCoeff E = 0 := by
  simp [E, OMA.S_oeis_a381932.E]

lemma coeff_E_zero : PowerSeries.coeff 0 E = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_E

lemma coeff_E_of_pos {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff d E = ((d.factorial : ℚ))⁻¹ := by
  have hd0 : d ≠ 0 := by omega
  simp [E, OMA.S_oeis_a381932.E, hd0]

lemma hasSubst_E : HasSubst E :=
  HasSubst.of_constantCoeff_zero' constantCoeff_E

lemma coeff_pow_eq_zero_of_lt {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    ∀ {d k : ℕ}, k < d → PowerSeries.coeff k (f ^ d) = 0
  | 0, _, h => by omega
  | d + 1, k, h => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_mul]
    · have h2 : p.2 < d := by omega
      rw [coeff_pow_eq_zero_of_lt hf h2, mul_zero]

lemma constantCoeff_iterateExp : ∀ r : ℕ, constantCoeff (iterateExp r) = 0
  | 0 => by simp [iterateExp, OMA.S_oeis_a381932.iterateExp]
  | r + 1 => by
    have hr := constantCoeff_iterateExp r
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (subst E (iterateExp r)) = 0
    rw [PowerSeries.coeff_subst' hasSubst_E]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rcases d with _ | d
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hr, zero_smul]
    · rw [coeff_pow_eq_zero_of_lt constantCoeff_E (Nat.succ_pos d), smul_zero]

lemma hasSubst_iterateExp (r : ℕ) : HasSubst (iterateExp r) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_iterateExp r)

lemma iterateExp_succ_eq_subst_E : ∀ r : ℕ, iterateExp (r + 1) = subst (iterateExp r) E
  | 0 => by
    change subst E (PowerSeries.X : ℚ⟦X⟧) = subst (PowerSeries.X : ℚ⟦X⟧) E
    rw [PowerSeries.subst_X hasSubst_E, PowerSeries.X_subst]
  | r + 1 => by
    have ih := iterateExp_succ_eq_subst_E r
    change subst E (iterateExp (r + 1)) = subst (iterateExp (r + 1)) E
    conv_lhs => rw [ih]
    rw [PowerSeries.subst_comp_subst_apply (hasSubst_iterateExp r) hasSubst_E E]
    rfl

lemma coeff_iterateExp_one : ∀ r : ℕ, PowerSeries.coeff 1 (iterateExp r) = 1
  | 0 => by simp [iterateExp, OMA.S_oeis_a381932.iterateExp]
  | r + 1 => by
    rw [iterateExp_succ_eq_subst_E, PowerSeries.coeff_subst' (hasSubst_iterateExp r)]
    rw [finsum_eq_single _ 1]
    · simp [coeff_E_of_pos (le_refl 1), coeff_iterateExp_one r]
    · intro d hd
      rcases d with _ | _ | d
      · simp [coeff_E_zero]
      · exact absurd rfl hd
      · rw [coeff_pow_eq_zero_of_lt (constantCoeff_iterateExp r) (by omega), smul_zero]

lemma coeff_iterateExp_succ (n r : ℕ) :
    PowerSeries.coeff (n + 1) (iterateExp (r + 1)) - PowerSeries.coeff (n + 1) (iterateExp r) =
      ∑ d ∈ Finset.Icc 2 (n + 1),
        ((d.factorial : ℚ))⁻¹ * PowerSeries.coeff (n + 1) ((iterateExp r) ^ d) := by
  have hsubst :
      PowerSeries.coeff (n + 1) (iterateExp (r + 1)) =
        ∑ d ∈ Finset.range (n + 2),
          PowerSeries.coeff d E * PowerSeries.coeff (n + 1) ((iterateExp r) ^ d) := by
    rw [iterateExp_succ_eq_subst_E, PowerSeries.coeff_subst' (hasSubst_iterateExp r)]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 2))]
    · rfl
    · intro d hd
      simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      push Not at hge
      exact hd (by rw [coeff_pow_eq_zero_of_lt (constantCoeff_iterateExp r) (by omega), mul_zero])
  rw [hsubst]
  have hsplit : Finset.range (n + 2) = insert 0 (insert 1 (Finset.Icc 2 (n + 1))) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert, Finset.sum_insert]
  · rw [coeff_E_zero, zero_mul, zero_add, coeff_E_of_pos (le_refl 1)]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [coeff_E_of_pos (by omega)]
  · simp
  · simp

/-! ### Part 2: Discrete summation operator `sumPoly` on `ℚ[X]` -/

lemma finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (q : ℚ[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

lemma coeff_X_add_one_pow (k m : ℕ) :
    ((Polynomial.X + 1 : ℚ[X]) ^ k).coeff m = (k.choose m : ℚ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ, (Polynomial.X ^ j * (k.choose j : ℚ[X])).coeff m =
      if m = j then (k.choose j : ℚ) else 0 := by
    intro j
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hm : m < k + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      simp [Ne.symm hbm]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h
  · push Not at hm
    rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · intro b hb
      rw [Finset.mem_range] at hb
      simp [show m ≠ b by omega]

lemma X_add_one_pow_sub_X_pow (d : ℕ) :
    (Polynomial.X + 1 : ℚ[X]) ^ (d + 1) - Polynomial.X ^ (d + 1) =
      Polynomial.C ((d + 1 : ℕ) : ℚ) * Polynomial.X ^ d +
        ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) * Polynomial.X ^ j.val := by
  ext m
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, coeff_X_add_one_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff]
  by_cases h1 : m = d + 1
  · subst h1
    simp only [Nat.choose_self, Nat.cast_one, ↓reduceIte, sub_self]
    have hlt : d + 1 ≠ d := by omega
    simp only [hlt, ↓reduceIte, zero_add]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : d + 1 ≠ j.val := by omega
    simp [hj]
  · by_cases h2 : m = d
    · subst h2
      simp only [h1, ↓reduceIte, sub_zero, Nat.choose_succ_self_right]
      have hsum : (∑ j : Fin m, if m = j.val then (((m + 1).choose j.val : ℕ) : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : m ≠ j.val := by omega
        simp [hj]
      rw [hsum, add_zero]
    · simp only [h1, h2, ↓reduceIte, sub_zero, zero_add]
      by_cases h3 : m < d
      · rw [Finset.sum_eq_single ⟨m, h3⟩]
        · simp
        · intro j _ hj
          have : m ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have : m ≠ j.val := by omega
        simp [this]

def sumMonomial (d : ℕ) : ℚ[X] :=
  Polynomial.C (((d + 1 : ℕ) : ℚ)⁻¹) *
    (Polynomial.X ^ (d + 1) -
      ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) * sumMonomial j.val)

lemma sumMonomial_eval_zero (d : ℕ) : (sumMonomial d).eval 0 = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [sumMonomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (Nat.succ_ne_zero d), Polynomial.eval_finsetSum]
    have hsum : (∑ j : Fin d, (((d + 1).choose j.val : ℕ) : ℚ) * (sumMonomial j.val).eval 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ih j.val j.isLt, mul_zero]
    rw [hsum, sub_zero, mul_zero]

lemma sumMonomial_diff (d : ℕ) :
    (sumMonomial d).comp (Polynomial.X + 1) - sumMonomial d = Polynomial.X ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    conv_lhs => rw [sumMonomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, finsetSum_comp]
    rw [← mul_sub]
    have hsub :
        ((Polynomial.X + 1 : ℚ[X]) ^ (d + 1) -
          ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) *
            (sumMonomial j.val).comp (Polynomial.X + 1)) -
        (Polynomial.X ^ (d + 1) -
          ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) * sumMonomial j.val) =
        ((Polynomial.X + 1 : ℚ[X]) ^ (d + 1) - Polynomial.X ^ (d + 1)) -
          ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) *
            ((sumMonomial j.val).comp (Polynomial.X + 1) - sumMonomial j.val) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsub]
    have hsum :
        ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) *
          ((sumMonomial j.val).comp (Polynomial.X + 1) - sumMonomial j.val) =
        ∑ j : Fin d, Polynomial.C (((d + 1).choose j.val : ℕ) : ℚ) * Polynomial.X ^ j.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.val j.isLt]
    rw [hsum, X_add_one_pow_sub_X_pow, add_sub_cancel_right, ← mul_assoc, ← map_mul]
    have hne : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    rw [inv_mul_cancel₀ hne, map_one, one_mul]

lemma sumMonomial_coeff_eq_zero (d : ℕ) :
    ∀ {m : ℕ}, d + 1 < m → (sumMonomial d).coeff m = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hm
    rw [sumMonomial]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff]
    have hm1 : m ≠ d + 1 := by omega
    simp only [hm1, ↓reduceIte]
    have hsum :
        (∑ j : Fin d, (((d + 1).choose j.val : ℕ) : ℚ) * (sumMonomial j.val).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ih j.val j.isLt (by omega), mul_zero]
    rw [hsum, sub_zero, mul_zero]

def sumPoly (q : ℚ[X]) : ℚ[X] :=
  q.sum fun d c => Polynomial.C c * sumMonomial d

lemma sumPoly_eval_zero (q : ℚ[X]) : (sumPoly q).eval 0 = 0 := by
  rw [sumPoly, Polynomial.sum_def, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun d _ => ?_
  simp [sumMonomial_eval_zero]

lemma sumPoly_diff (q : ℚ[X]) :
    (sumPoly q).comp (Polynomial.X + 1) - sumPoly q = q := by
  rw [sumPoly, Polynomial.sum_def, finsetSum_comp, ← Finset.sum_sub_distrib]
  have h :
      ∑ x ∈ q.support,
        ((Polynomial.C (q.coeff x) * sumMonomial x).comp (Polynomial.X + 1) -
          Polynomial.C (q.coeff x) * sumMonomial x) =
      ∑ x ∈ q.support, Polynomial.C (q.coeff x) * Polynomial.X ^ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, sumMonomial_diff]
  rw [h, ← Polynomial.as_sum_support_C_mul_X_pow q]

lemma sumPoly_coeff_eq_zero {q : ℚ[X]} {d m : ℕ}
    (hq : ∀ k, d < k → q.coeff k = 0) (hm : d + 1 < m) :
    (sumPoly q).coeff m = 0 := by
  rw [sumPoly, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Polynomial.mem_support_iff] at hk
  have hkd : k ≤ d := by
    by_contra hgt
    push Not at hgt
    exact hk (hq k hgt)
  rw [Polynomial.coeff_C_mul, sumMonomial_coeff_eq_zero k (by omega), mul_zero]

/-! ### Part 3: Coefficient extraction for `p.comp (X + 1) - p` and polynomial products -/

lemma poly_eq_sum_range {p : ℚ[X]} {n : ℕ} (hp : ∀ m, n < m → p.coeff m = 0) :
    p = ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < n + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [Ne.symm hkm]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h
  · push Not at hm
    rw [hp m (by omega)]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [show m ≠ k by omega]

lemma coeff_diff_eq_sum {p : ℚ[X]} {n : ℕ} (hp : ∀ m, n < m → p.coeff m = 0) (m : ℕ) :
    (p.comp (Polynomial.X + 1) - p).coeff m =
      ∑ k ∈ Finset.range (n + 1),
        p.coeff k * ((k.choose m : ℚ) - if m = k then 1 else 0) := by
  conv_lhs => rw [poly_eq_sum_range hp]
  rw [finsetSum_comp, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
    Polynomial.coeff_X_pow]

lemma coeff_diff_top {p : ℚ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : ∀ m, n < m → p.coeff m = 0) :
    (p.comp (Polynomial.X + 1) - p).coeff (n - 1) = (n : ℚ) * p.coeff n := by
  rw [coeff_diff_eq_sum hp (n - 1)]
  rw [Finset.sum_eq_single n]
  · have hne : n - 1 ≠ n := by omega
    simp only [hne, ↓reduceIte, sub_zero]
    have hch : n.choose (n - 1) = n := by
      rw [Nat.choose_symm hn, Nat.choose_one_right]
    rw [hch, mul_comm]
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    by_cases hkeq : k = n - 1
    · subst hkeq
      simp
    · have hlt : k < n - 1 := by omega
      have hne : n - 1 ≠ k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, if_neg hne, Nat.cast_zero, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma cast_choose_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma coeff_diff_subtop {p : ℚ[X]} {n : ℕ} (hn : 2 ≤ n) (hp : ∀ m, n < m → p.coeff m = 0) :
    (p.comp (Polynomial.X + 1) - p).coeff (n - 2) =
      ((n - 1 : ℕ) : ℚ) * p.coeff (n - 1) +
        ((n : ℚ) * ((n : ℚ) - 1) / 2) * p.coeff n := by
  rw [coeff_diff_eq_sum hp (n - 2)]
  have hrange : Finset.range (n + 1) = insert n (insert (n - 1) (Finset.range (n - 1))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hrange, Finset.sum_insert, Finset.sum_insert]
  · have hrest :
        ∑ k ∈ Finset.range (n - 1),
          p.coeff k * ((k.choose (n - 2) : ℚ) - if n - 2 = k then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkeq : k = n - 2
      · subst hkeq
        simp
      · have hlt : k < n - 2 := by omega
        have hne : n - 2 ≠ k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, if_neg hne, Nat.cast_zero, sub_self, mul_zero]
    rw [hrest, add_zero]
    have hne1 : n - 2 ≠ n := by omega
    have hne2 : n - 2 ≠ n - 1 := by omega
    simp only [hne1, hne2, ↓reduceIte, sub_zero]
    have hch1 : n.choose (n - 2) = n.choose 2 := Nat.choose_symm hn
    have hch2 : (n - 1).choose (n - 2) = n - 1 := by
      have h1 : 1 ≤ n - 1 := by omega
      have h2 : n - 2 = (n - 1) - 1 := by omega
      rw [h2, Nat.choose_symm h1, Nat.choose_one_right]
    rw [hch1, cast_choose_two, hch2]
    ring
  · simp
  · simp only [Finset.mem_insert, Finset.mem_range]
    omega

lemma coeff_mul_top {p q : ℚ[X]} {d1 d2 : ℕ}
    (hp : ∀ u, d1 < u → p.coeff u = 0) (hq : ∀ v, d2 < v → q.coeff v = 0) :
    (p * q).coeff (d1 + d2) = p.coeff d1 * q.coeff d2 := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d1, d2)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : d1 < x.1
    · rw [hp x.1 h1, zero_mul]
    · have h2 : d2 < x.2 := by
        by_contra hle
        push Not at h1 hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [hq x.2 h2, mul_zero]
  · intro h
    simp at h

lemma coeff_mul_subtop {p q : ℚ[X]} {d1 d2 : ℕ} (hd : 1 ≤ d1 + d2)
    (hp : ∀ u, d1 < u → p.coeff u = 0) (hq : ∀ v, d2 < v → q.coeff v = 0) :
    (p * q).coeff (d1 + d2 - 1) =
      (if 1 ≤ d1 then p.coeff (d1 - 1) * q.coeff d2 else 0) +
      (if 1 ≤ d2 then p.coeff d1 * q.coeff (d2 - 1) else 0) := by
  rw [Polynomial.coeff_mul]
  by_cases h1 : 1 ≤ d1
  · by_cases h2 : 1 ≤ d2
    · simp only [h1, h2, ↓reduceIte]
      have hmem1 : (d1 - 1, d2) ∈ Finset.antidiagonal (d1 + d2 - 1) := by
        rw [Finset.mem_antidiagonal]; omega
      have hmem2 : (d1, d2 - 1) ∈ Finset.antidiagonal (d1 + d2 - 1) := by
        rw [Finset.mem_antidiagonal]; omega
      have hne : (d1 - 1, d2) ≠ (d1, d2 - 1) := by
        intro heq
        have := congrArg Prod.fst heq
        omega
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hmem2' : (d1, d2 - 1) ∈ (Finset.antidiagonal (d1 + d2 - 1)).erase (d1 - 1, d2) :=
        Finset.mem_erase.mpr ⟨hne.symm, hmem2⟩
      rw [← Finset.add_sum_erase _ _ hmem2']
      have hrest :
          ∑ x ∈ ((Finset.antidiagonal (d1 + d2 - 1)).erase (d1 - 1, d2)).erase (d1, d2 - 1),
            p.coeff x.1 * q.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hx
        rcases hx with ⟨hx2, hx1, hsum⟩
        by_cases hu : d1 < x.1
        · rw [hp x.1 hu, zero_mul]
        · by_cases hv : d2 < x.2
          · rw [hq x.2 hv, mul_zero]
          · exfalso
            push Not at hu hv
            have hcases : x.1 = d1 - 1 ∨ x.1 = d1 := by omega
            rcases hcases with hxa | hxa
            · exact hx1 (Prod.ext hxa (by omega))
            · exact hx2 (Prod.ext hxa (by omega))
      rw [hrest, add_zero]
    · simp only [h1, h2, ↓reduceIte, add_zero]
      have hd2 : d2 = 0 := by omega
      subst hd2
      rw [Finset.sum_eq_single (d1 - 1, 0)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hv : 0 < x.2
        · rw [hq x.2 hv, mul_zero]
        · exfalso
          exact hne (Prod.ext (by omega) (by omega))
      · intro h
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  · have hd1 : d1 = 0 := by omega
    have h2 : 1 ≤ d2 := by omega
    subst hd1
    simp only [h1, h2, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (0, d2 - 1)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hu : 0 < x.1
      · rw [hp x.1 hu, zero_mul]
      · exfalso
        exact hne (Prod.ext (by omega) (by omega))
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-! ### Part 4: Polynomial power coefficients `powCoeff` and construction of `polySeq` -/

def powCoeff (P : ℕ → ℚ[X]) : ℕ → ℕ → ℚ[X]
  | 0, k => if k = 0 then 1 else 0
  | d + 1, k => ∑ i ∈ Finset.range k, P i * powCoeff P d (k - 1 - i)

lemma powCoeff_eq_zero_of_lt (P : ℕ → ℚ[X]) :
    ∀ {d k : ℕ}, k < d → powCoeff P d k = 0
  | 0, _, h => by omega
  | d + 1, k, h => by
    rw [powCoeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [powCoeff_eq_zero_of_lt P (by omega), mul_zero]

lemma powCoeff_congr {P Q : ℕ → ℚ[X]} :
    ∀ {d k : ℕ}, (∀ i, i + d ≤ k → P i = Q i) → powCoeff P d k = powCoeff Q d k
  | 0, k, _ => rfl
  | d + 1, k, h => by
    rw [powCoeff, powCoeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hlt : k - 1 - i < d
    · rw [powCoeff_eq_zero_of_lt P hlt, powCoeff_eq_zero_of_lt Q hlt, mul_zero, mul_zero]
    · rw [h i (by omega), powCoeff_congr (fun j hj => h j (by omega))]

lemma powCoeff_eval {P : ℕ → ℚ[X]} {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0) {r : ℚ} :
    ∀ {d k : ℕ}, (∀ i, i + d ≤ k → (P i).eval r = PowerSeries.coeff (i + 1) f) →
      (powCoeff P d k).eval r = PowerSeries.coeff k (f ^ d)
  | 0, k, _ => by
    rw [powCoeff, pow_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, PowerSeries.coeff_one]
  | d + 1, k, h => by
    rw [powCoeff, Polynomial.eval_finsetSum, pow_succ', PowerSeries.coeff_mul]
    have hanti :
        ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (f ^ d) =
          ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) f * PowerSeries.coeff (k - 1 - i) (f ^ d) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => PowerSeries.coeff u f * PowerSeries.coeff v (f ^ d))]
      rw [Finset.sum_range_succ', PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : k - (i + 1) = k - 1 - i := by omega
      rw [this]
    rw [hanti]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hlt : k - 1 - i < d
    · rw [Polynomial.eval_mul, powCoeff_eq_zero_of_lt P hlt, Polynomial.eval_zero, mul_zero,
        coeff_pow_eq_zero_of_lt hf0 hlt, mul_zero]
    · rw [Polynomial.eval_mul, h i (by omega), powCoeff_eval hf0 (fun j hj => h j (by omega))]

lemma powCoeff_coeff_eq_zero {P : ℕ → ℚ[X]} :
    ∀ {d k m : ℕ},
      (∀ i, i + d ≤ k → ∀ u, i < u → (P i).coeff u = 0) →
      k < m + d → (powCoeff P d k).coeff m = 0
  | 0, k, m, _, hm => by
    rw [powCoeff]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, Polynomial.coeff_one]
      have : m ≠ 0 := by omega
      simp [this]
    · simp [hk]
  | d + 1, k, m, hP, hm => by
    rw [powCoeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hlt : k - 1 - i < d
    · rw [powCoeff_eq_zero_of_lt P hlt, mul_zero, Polynomial.coeff_zero]
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hu : i < p.1
      · rw [hP i (by omega) p.1 hu, zero_mul]
      · have hv : k - 1 - i < p.2 + d := by omega
        rw [powCoeff_coeff_eq_zero (fun j hj => hP j (by omega)) hv, mul_zero]

lemma powCoeff_one (P : ℕ → ℚ[X]) (k : ℕ) :
    powCoeff P 1 (k + 1) = P k := by
  rw [powCoeff]
  rw [Finset.sum_eq_single k]
  · simp [powCoeff]
  · intro i hi hik
    rw [Finset.mem_range] at hi
    have hne : k - i ≠ 0 := by omega
    simp [powCoeff, hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

lemma powCoeff_two (P : ℕ → ℚ[X]) (n : ℕ) :
    powCoeff P 2 (n + 1) = ∑ i ∈ Finset.range n, P i * P (n - 1 - i) := by
  rw [powCoeff, Finset.sum_range_succ]
  have hlast : powCoeff P 1 (n + 1 - 1 - n) = 0 := by
    rw [show n + 1 - 1 - n = 0 by omega]
    exact powCoeff_eq_zero_of_lt P (by omega)
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, powCoeff_one]

lemma powCoeff_three (P : ℕ → ℚ[X]) {n : ℕ} (hn : 2 ≤ n) :
    powCoeff P 3 (n + 1) = ∑ i ∈ Finset.range (n - 1), P i * powCoeff P 2 (n - i) := by
  rw [powCoeff]
  have hsplit : Finset.range (n + 1) = insert n (insert (n - 1) (Finset.range (n - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert, Finset.sum_insert]
  · have h1 : powCoeff P 2 (n + 1 - 1 - n) = 0 := powCoeff_eq_zero_of_lt P (by omega)
    have h2 : powCoeff P 2 (n + 1 - 1 - (n - 1)) = 0 := powCoeff_eq_zero_of_lt P (by omega)
    rw [h1, h2, mul_zero, mul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - 1 - i = n - i by omega]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_range]
    omega

def polySeq (n : ℕ) : ℚ[X] :=
  if n = 0 then 1
  else
    let prev : ℕ → ℚ[X] := fun i => if _ : i < n then polySeq i else 0
    sumPoly (∑ d ∈ Finset.Icc 2 (n + 1),
      Polynomial.C ((d.factorial : ℚ)⁻¹) * powCoeff prev d (n + 1))

lemma polySeq_zero : polySeq 0 = 1 := by
  rw [polySeq]; simp

lemma polySeq_eq_sumPoly {n : ℕ} (hn : 1 ≤ n) :
    polySeq n = sumPoly (∑ d ∈ Finset.Icc 2 (n + 1),
      Polynomial.C ((d.factorial : ℚ)⁻¹) * powCoeff polySeq d (n + 1)) := by
  conv_lhs => rw [polySeq]
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  congr 1
  refine powCoeff_congr fun i hi => ?_
  have hin : i < n := by omega
  simp [hin]

lemma polySeq_diff {n : ℕ} (hn : 1 ≤ n) :
    (polySeq n).comp (Polynomial.X + 1) - polySeq n =
      ∑ d ∈ Finset.Icc 2 (n + 1),
        Polynomial.C ((d.factorial : ℚ)⁻¹) * powCoeff polySeq d (n + 1) := by
  rw [polySeq_eq_sumPoly hn, sumPoly_diff]

lemma polySeq_eval_zero {n : ℕ} (hn : 1 ≤ n) : (polySeq n).eval 0 = 0 := by
  rw [polySeq_eq_sumPoly hn, sumPoly_eval_zero]

/-! ### Part 5: Existence and uniqueness of `represents n p` -/

lemma polySeq_represents (n : ℕ) : represents n (polySeq n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n'
    · intro r
      rw [polySeq_zero, Polynomial.eval_one, coeff_iterateExp_one]
    · intro r
      induction r with
      | zero =>
        rw [Nat.cast_zero, polySeq_eval_zero (Nat.succ_pos n')]
        change 0 = PowerSeries.coeff (n' + 2) (PowerSeries.X : ℚ⟦X⟧)
        rw [PowerSeries.coeff_X]
        simp
      | succ r ihr =>
        have hstep :
            (polySeq (n' + 1)).eval ((r + 1 : ℕ) : ℚ) - (polySeq (n' + 1)).eval (r : ℚ) =
              PowerSeries.coeff (n' + 2) (iterateExp (r + 1)) -
                PowerSeries.coeff (n' + 2) (iterateExp r) := by
          have h1 :
              (polySeq (n' + 1)).eval ((r + 1 : ℕ) : ℚ) - (polySeq (n' + 1)).eval (r : ℚ) =
                ((polySeq (n' + 1)).comp (Polynomial.X + 1) - polySeq (n' + 1)).eval (r : ℚ) := by
            simp [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
          rw [h1, polySeq_diff (Nat.succ_pos n'), coeff_iterateExp_succ (n' + 1) r,
            Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          congr 1
          exact powCoeff_eval (constantCoeff_iterateExp r) (fun i hi => ih i (by omega) r)
        linarith

lemma represents_unique {n : ℕ} {p q : ℚ[X]} (hp : represents n p) (hq : represents n q) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let N := (p - q).natDegree + 1
  let S : Finset ℚ := (Finset.range N).image (fun r : ℕ => (r : ℚ))
  have hsub_roots : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨r, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hp r, hq r, sub_self]
  have hcard1 : S.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : S.card ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub_roots
  have hcard3 : (p - q).roots.toFinset.card ≤ (p - q).roots.card := Multiset.toFinset_card_le _
  have hcard4 : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-! ### Part 6: Degree bound, leading coefficient, and subleading coefficient of `polySeq n` -/

lemma polySeq_coeff_eq_zero (n : ℕ) : ∀ {m : ℕ}, n < m → (polySeq n).coeff m = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm
    rcases n with _ | n'
    · rw [polySeq_zero, Polynomial.coeff_one]
      have : m ≠ 0 := by omega
      simp [this]
    · rw [polySeq_eq_sumPoly (Nat.succ_pos n')]
      refine sumPoly_coeff_eq_zero (d := n') ?_ hm
      intro k hk
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      rw [Polynomial.coeff_C_mul]
      have hpow : (powCoeff polySeq d (n' + 2)).coeff k = 0 := by
        refine powCoeff_coeff_eq_zero (fun i hi u hu => ih i (by omega) hu) (by omega)
      rw [hpow, mul_zero]

lemma polySeq_lead_coeff (n : ℕ) : (polySeq n).coeff n = 1 / (2 : ℚ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n'
    · rw [polySeq_zero]; norm_num
    · have hdiff := congrArg (fun p : ℚ[X] => p.coeff (n' + 1 - 1)) (polySeq_diff (Nat.succ_pos n'))
      rw [coeff_diff_top (Nat.succ_pos n') (fun m hm => polySeq_coeff_eq_zero (n' + 1) hm)] at hdiff
      simp only [Nat.add_sub_cancel] at hdiff
      rw [Polynomial.finsetSum_coeff] at hdiff
      rw [Finset.sum_eq_single 2] at hdiff
      · rw [Polynomial.coeff_C_mul, powCoeff_two, Polynomial.finsetSum_coeff] at hdiff
        simp only [Nat.add_sub_cancel] at hdiff
        have hsum :
            ∑ i ∈ Finset.range (n' + 1),
              (polySeq i * polySeq (n' - i)).coeff n' =
            ((n' + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n' := by
          have hterm : ∀ i ∈ Finset.range (n' + 1),
              (polySeq i * polySeq (n' - i)).coeff n' = 1 / (2 : ℚ) ^ n' := by
            intro i hi
            rw [Finset.mem_range] at hi
            have heq : i + (n' - i) = n' := by omega
            have hmul := coeff_mul_top (p := polySeq i) (q := polySeq (n' - i))
              (d1 := i) (d2 := n' - i)
              (fun u hu => polySeq_coeff_eq_zero i hu)
              (fun v hv => polySeq_coeff_eq_zero (n' - i) hv)
            rw [heq] at hmul
            rw [hmul, ih i (by omega), ih (n' - i) (by omega)]
            rw [div_mul_div_comm, one_mul, ← pow_add, heq]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        rw [hsum] at hdiff
        have hn_ne : ((n' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
        have h2 : ((2 : ℕ).factorial : ℚ) = 2 := by norm_num
        rw [h2] at hdiff
        apply mul_left_cancel₀ hn_ne
        rw [hdiff, pow_succ]
        ring
      · intro d hd hd2
        rw [Finset.mem_Icc] at hd
        rw [Polynomial.coeff_C_mul]
        have hpow : (powCoeff polySeq d (n' + 2)).coeff n' = 0 :=
          powCoeff_coeff_eq_zero (fun i hi u hu => polySeq_coeff_eq_zero i hu) (by omega)
        rw [hpow, mul_zero]
      · intro h
        exact absurd (Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩) h

lemma sum_range_nat_add_one (j : ℕ) :
    ∑ i ∈ Finset.range j, ((i + 1 : ℕ) : ℚ) = (j : ℚ) * ((j : ℚ) + 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma harmonic_weighted_sum (j : ℕ) :
    2 * (∑ k ∈ Finset.range j, ((k + 1 : ℕ) : ℚ) * (harmonic (k + 1) - 1)) +
      (j : ℚ) * ((j : ℚ) + 1) / 2 =
    (j : ℚ) * ((j : ℚ) + 1) * (harmonic (j + 1) - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep :
        2 * ∑ k ∈ Finset.range j, ((k + 1 : ℕ) : ℚ) * (harmonic (k + 1) - 1) =
          (j : ℚ) * ((j : ℚ) + 1) * (harmonic (j + 1) - 1) - (j : ℚ) * ((j : ℚ) + 1) / 2 := by
      linarith
    rw [hstep, harmonic_succ (j + 1)]
    have hne : ((j + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hne ⊢
    field_simp [hne]
    ring

lemma polySeq_pow2_top (s : ℕ) :
    (powCoeff polySeq 2 (s + 2)).coeff s = ((s + 1 : ℕ) : ℚ) / (2 : ℚ) ^ s := by
  rw [powCoeff_two, Polynomial.finsetSum_coeff]
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ i ∈ Finset.range (s + 1),
      (polySeq i * polySeq (s - i)).coeff s = 1 / (2 : ℚ) ^ s := by
    intro i hi
    rw [Finset.mem_range] at hi
    have heq : i + (s - i) = s := by omega
    have hmul := coeff_mul_top (p := polySeq i) (q := polySeq (s - i))
      (d1 := i) (d2 := s - i)
      (fun u hu => polySeq_coeff_eq_zero i hu)
      (fun v hv => polySeq_coeff_eq_zero (s - i) hv)
    rw [heq] at hmul
    rw [hmul, polySeq_lead_coeff i, polySeq_lead_coeff (s - i), div_mul_div_comm, one_mul,
      ← pow_add, heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma polySeq_pow3_top {n : ℕ} (hn : 2 ≤ n) :
    (powCoeff polySeq 3 (n + 1)).coeff (n - 2) =
      (((n - 1 : ℕ) : ℚ) * (n : ℚ) / 2) / (2 : ℚ) ^ (n - 2) := by
  rw [powCoeff_three polySeq hn, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n - 1),
      (polySeq i * powCoeff polySeq 2 (n - i)).coeff (n - 2) =
        (((n - 1 - i : ℕ) : ℚ)) / (2 : ℚ) ^ (n - 2) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have heq : i + (n - 2 - i) = n - 2 := by omega
    have hdeg2 : ∀ v, n - 2 - i < v → (powCoeff polySeq 2 (n - i)).coeff v = 0 := by
      intro v hv
      exact powCoeff_coeff_eq_zero (fun k _ u hu => polySeq_coeff_eq_zero k hu) (by omega)
    rw [← heq, coeff_mul_top (fun u hu => polySeq_coeff_eq_zero i hu) hdeg2]
    rw [polySeq_lead_coeff i, show n - i = (n - 2 - i) + 2 by omega, polySeq_pow2_top]
    rw [div_mul_div_comm, one_mul, ← pow_add, heq, show n - 2 - i + 1 = n - 1 - i by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hrefl := Finset.sum_range_reflect (fun i => ((i + 1 : ℕ) : ℚ)) (n - 1)
  have hcongr :
      ∑ i ∈ Finset.range (n - 1), ((n - 1 - i : ℕ) : ℚ) =
        ∑ i ∈ Finset.range (n - 1), (((n - 1 - 1 - i + 1 : ℕ) : ℚ)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1; omega
  rw [hcongr, hrefl, sum_range_nat_add_one]
  have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    norm_cast
    omega
  rw [hcast]

lemma polySeq_sublead_coeff (j : ℕ) :
    (polySeq (j + 1)).coeff j =
      -((j + 1) / (3 * 2 ^ (j + 1)) : ℚ) * (harmonic (j + 1) - 1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | j'
    · rw [Polynomial.coeff_zero_eq_eval_zero, polySeq_eval_zero (le_refl 1)]
      simp
    · set n := j' + 2 with hn_def
      have hn2 : 2 ≤ n := by omega
      have hdiff := congrArg (fun p : ℚ[X] => p.coeff (n - 2)) (polySeq_diff (by omega : 1 ≤ n))
      rw [coeff_diff_subtop hn2 (fun m hm => polySeq_coeff_eq_zero n hm)] at hdiff
      rw [polySeq_lead_coeff n, Polynomial.finsetSum_coeff] at hdiff
      have hsplit : Finset.Icc 2 (n + 1) = insert 2 (insert 3 (Finset.Icc 4 (n + 1))) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert] at hdiff
      swap
      · simp
      swap
      · simp
      have hrest :
          ∑ d ∈ Finset.Icc 4 (n + 1),
            (Polynomial.C ((d.factorial : ℚ)⁻¹) * powCoeff polySeq d (n + 1)).coeff (n - 2) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        rw [Polynomial.coeff_C_mul]
        have hpow : (powCoeff polySeq d (n + 1)).coeff (n - 2) = 0 :=
          powCoeff_coeff_eq_zero (fun i _ u hu => polySeq_coeff_eq_zero i hu) (by omega)
        rw [hpow, mul_zero]
      rw [hrest, add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hdiff
      -- Evaluate d = 2 term
      have hpow2 :
          (powCoeff polySeq 2 (n + 1)).coeff (n - 2) =
            2 * ∑ k ∈ Finset.range (j' + 1),
              (polySeq (k + 1)).coeff k * (polySeq (j' - k)).coeff (j' - k) := by
        rw [powCoeff_two, Polynomial.finsetSum_coeff]
        have hterm : ∀ i ∈ Finset.range n,
            (polySeq i * polySeq (n - 1 - i)).coeff (n - 2) =
              (if 1 ≤ i then (polySeq i).coeff (i - 1) * (polySeq (n - 1 - i)).coeff (n - 1 - i) else 0) +
              (if 1 ≤ n - 1 - i then (polySeq i).coeff i * (polySeq (n - 1 - i)).coeff (n - 2 - i) else 0) := by
          intro i hi
          rw [Finset.mem_range] at hi
          have heq : i + (n - 1 - i) - 1 = n - 2 := by omega
          have h1 : 1 ≤ i + (n - 1 - i) := by omega
          have hmul := coeff_mul_subtop (p := polySeq i) (q := polySeq (n - 1 - i))
            (d1 := i) (d2 := n - 1 - i) h1
            (fun u hu => polySeq_coeff_eq_zero i hu)
            (fun v hv => polySeq_coeff_eq_zero (n - 1 - i) hv)
          rw [heq] at hmul
          rw [hmul, show n - 1 - i - 1 = n - 2 - i by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hsym :
            ∑ i ∈ Finset.range n,
              (if 1 ≤ n - 1 - i then (polySeq i).coeff i * (polySeq (n - 1 - i)).coeff (n - 2 - i) else 0) =
            ∑ i ∈ Finset.range n,
              (if 1 ≤ i then (polySeq i).coeff (i - 1) * (polySeq (n - 1 - i)).coeff (n - 1 - i) else 0) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have h1 : n - 1 - (n - 1 - i) = i := by omega
          have h2 : n - 2 - (n - 1 - i) = i - 1 := by omega
          rw [h1, h2]
          by_cases hle : 1 ≤ i
          · simp only [hle, ↓reduceIte, mul_comm]
          · simp [hle]
        rw [hsym, ← two_mul]
        congr 1
        rw [show n = (j' + 1) + 1 by omega, Finset.sum_range_succ']
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [show j' + 1 - (k + 1) = j' - k by omega]
      -- Simplify the sum in hpow2 using IH
      have hpow2_val :
          (powCoeff polySeq 2 (n + 1)).coeff (n - 2) =
            2 * (-(1 / (3 * (2 : ℚ) ^ (j' + 1))) *
              ∑ k ∈ Finset.range (j' + 1), ((k + 1 : ℕ) : ℚ) * (harmonic (k + 1) - 1)) := by
        rw [hpow2]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih k hk, polySeq_lead_coeff (j' - k)]
        have hpow_eq : (2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (j' - k) = (2 : ℚ) ^ (j' + 1) := by
          rw [← pow_add, show k + 1 + (j' - k) = j' + 1 by omega]
        have h2ne : (2 : ℚ) ^ (j' + 1) ≠ 0 := by positivity
        have h2a : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
        have h2b : (2 : ℚ) ^ (j' - k) ≠ 0 := by positivity
        push_cast
        field_simp [h2ne, h2a, h2b]
        rw [← hpow_eq]
        ring
      rw [hpow2_val, polySeq_pow3_top hn2] at hdiff
      have hf2 : ((2 : ℕ).factorial : ℚ) = 2 := by norm_num
      have hf3 : ((3 : ℕ).factorial : ℚ) = 6 := by norm_num
      rw [hf2, hf3] at hdiff
      have hhar := harmonic_weighted_sum (j' + 1)
      have hn_sub1 : n - 1 = j' + 1 := by omega
      have hn_sub2 : n - 2 = j' := by omega
      rw [hn_sub1, hn_sub2] at hdiff
      have h2j : (2 : ℚ) ^ j' ≠ 0 := by positivity
      have hpow1 : (2 : ℚ) ^ (j' + 1) = 2 * (2 : ℚ) ^ j' := by rw [pow_succ]; ring
      have hpow2' : (2 : ℚ) ^ n = 4 * (2 : ℚ) ^ j' := by
        rw [hn_def, pow_succ, pow_succ]; ring
      have hncast : (n : ℚ) = ((j' + 1 : ℕ) : ℚ) + 1 := by
        rw [hn_def]; push_cast; ring
      have hhar_n : harmonic (j' + 1 + 1) = harmonic n := rfl
      rw [hhar_n] at hhar
      have hsum_eq :
          ∑ k ∈ Finset.range (j' + 1), ((k + 1 : ℕ) : ℚ) * (harmonic (k + 1) - 1) =
            (((j' + 1 : ℕ) : ℚ) * (((j' + 1 : ℕ) : ℚ) + 1) * (harmonic n - 1) -
              ((j' + 1 : ℕ) : ℚ) * (((j' + 1 : ℕ) : ℚ) + 1) / 2) / 2 := by
        linarith
      rw [hsum_eq, hpow1, hpow2', hncast] at hdiff
      rw [hpow2']
      have hj_ne : ((j' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h2j] at hdiff ⊢
      apply mul_left_cancel₀ hj_ne
      ring_nf at hdiff ⊢
      linarith

/-! ### Part 7: Explicit numeric evaluations for n = 2 and n = 20 -/

lemma harmonic_one : harmonic 1 = 1 := by
  simp [harmonic]

lemma harmonic_two : harmonic 2 = 3 / 2 := by
  norm_num [harmonic, Finset.sum_range_succ]

lemma harmonic_twenty : harmonic 20 = 55835135 / 15519504 := by
  norm_num [harmonic, Finset.sum_range_succ]

end
end OMA.S_oeis_a381932_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a381932.main := by
  open OMA.S_oeis_a381932_proof in
  have h1 : ∀ n : ℕ, ∃! p : Polynomial ℚ, represents n p := by
    intro n
    exact ⟨polySeq n, polySeq_represents n, fun p hp => represents_unique hp (polySeq_represents n)⟩
  have h2 : ∀ j : ℕ, ∀ p : Polynomial ℚ, represents (j + 1) p →
      p.coeff j = -((j + 1) / (3 * 2 ^ (j + 1)) : ℚ) * (harmonic (j + 1) - 1) := by
    intro j p hp
    have heq : p = polySeq (j + 1) := represents_unique hp (polySeq_represents (j + 1))
    rw [heq]
    exact polySeq_sublead_coeff j
  refine ⟨h1, h2, ?_, ?_⟩
  · intro p hp
    have hc := h2 1 p hp
    rw [harmonic_two] at hc
    let q1 : ℚ := ⟨-1, 12, by norm_num, by norm_num⟩
    have hq1 : (-1 / 12 : ℚ) = q1 := by
      have := Rat.num_div_den q1
      simpa [q1] using this
    have hcval : p.coeff 1 = q1 := by
      rw [← hq1, hc]; norm_num
    rw [hcval]
    constructor
    · norm_num [q1]
    · simp [OMA.S_oeis_a381932.harmonicDifference, harmonic_one]
  · intro p hp
    have hc := h2 19 p hp
    rw [harmonic_twenty] at hc
    let q2 : ℚ := ⟨-201578155, 12205034569728, by norm_num, by norm_num⟩
    have hq2 : (-201578155 / 12205034569728 : ℚ) = q2 := by
      have := Rat.num_div_den q2
      simpa [q2] using this
    have hcval : p.coeff 19 = q2 := by
      rw [← hq2, hc]; norm_num
    let q3 : ℚ := ⟨55835135, 15519504, by norm_num, by norm_num⟩
    have hq3 : harmonic 20 = q3 := by
      have := Rat.num_div_den q3
      rw [harmonic_twenty]
      simpa [q3] using this
    rw [hcval]
    constructor
    · norm_num [q2]
    · simp only [OMA.S_oeis_a381932.harmonicDifference, hq3]
      norm_num [q3]
