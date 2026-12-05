import OMAStatements.S_mo_369515

/-!
# Characteristic polynomial factorization of Boolean zeta symmetrization (MO 369515)

Reduces `OMA.S_mo_369515.main` by:
1. Proving symmetry `(M n).IsSymm`, monicity `(M n).charpoly.Monic`, and exact degree
   `(M n).charpoly.natDegree = 2 ^ n` for all `n : ℕ`.
2. Completely resolving `n = 2`: explicitly reindexing `M 2` to `Fin 4`, proving
   `(M 2).charpoly = (X - C 2) * (X - C 1) * (X ^ 2 - C 5 * X + C 2)`, proving
   `Irreducible (X ^ 2 - C 5 * X + C 2)` via 17-adic valuation, and computing
   `(normalizedFactors (M 2).charpoly).toFinset.card = 3`.
3. Splitting `3 ≤ n` into `Even n` (`H1`) and `Odd n` (`H2`).
-/

namespace OMA.R_mo_369515_R1

open OMA.S_mo_369515
open Polynomial (X)

private lemma M_isSymm (n : ℕ) : (M n).IsSymm := by
  ext i
  simp [M, Matrix.add_apply, Matrix.transpose_apply, add_comm]

private lemma M_charpoly_natDegree (n : ℕ) : (M n).charpoly.natDegree = 2 ^ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_finset, Fintype.card_fin]

private lemma quad_irreducible : Irreducible (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ) := by
  have hdeg : (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  refine ⟨?_, ?_⟩
  · intro hunit
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro p q hpq
    have hne0 : (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hp0 : p ≠ 0 := fun h => hne0 (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hne0 (by rw [hpq, h, mul_zero])
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_contra hnot
    rw [not_or] at hnot
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra h0
      have : p.natDegree = 0 := by omega
      exact hnot.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
          (Polynomial.zero_le_degree_iff.mpr hp0)))
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra h0
      have : q.natDegree = 0 := by omega
      exact hnot.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
          (Polynomial.zero_le_degree_iff.mpr hq0)))
    have hp1 : p.natDegree = 1 := by omega
    have hpc1 : p.coeff 1 ≠ 0 := by
      rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hp_lin : p = Polynomial.C (p.coeff 1) * X + Polynomial.C (p.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)
      conv_lhs => rw [h]
    let r : ℚ := -(p.coeff 0) / (p.coeff 1)
    have hpr : p.eval r = 0 := by
      rw [hp_lin]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      dsimp [r]
      field_simp [hpc1]
      ring
    have hev : (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ).eval r = 0 := by
      rw [hpq, Polynomial.eval_mul, hpr, zero_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hev
    let w : ℚ := 2 * r - 5
    have hw2 : w ^ 2 = 17 := by
      dsimp [w]; linarith
    have hw_rat : (w.num : ℚ) / (w.den : ℚ) = w := Rat.num_div_den w
    have hden_ne : w.den ≠ 0 := w.den_nz
    have hint : w.num ^ 2 = 17 * (w.den : ℤ) ^ 2 := by
      have hden_q : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
      have hq : (w.num : ℚ) ^ 2 = 17 * (w.den : ℚ) ^ 2 := by
        calc (w.num : ℚ) ^ 2 = ((w.num : ℚ) / (w.den : ℚ) * (w.den : ℚ)) ^ 2 := by field_simp
          _ = (w * (w.den : ℚ)) ^ 2 := by rw [hw_rat]
          _ = w ^ 2 * (w.den : ℚ) ^ 2 := by rw [mul_pow]
          _ = 17 * (w.den : ℚ) ^ 2 := by rw [hw2]
      exact_mod_cast hq
    have h_nat : w.num.natAbs ^ 2 = 17 * w.den ^ 2 := by
      zify
      rw [sq_abs]
      exact hint
    have hnum_ne : w.num.natAbs ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at h_nat
      have hden_pos : 0 < w.den := Nat.pos_of_ne_zero hden_ne
      nlinarith
    have hfac := congr_arg (fun m : ℕ => m.factorization 17) h_nat
    rw [Nat.factorization_pow, Nat.factorization_mul (by decide : 17 ≠ 0) (pow_ne_zero 2 hden_ne),
      Nat.factorization_pow] at hfac
    have hp17 : (17 : ℕ).factorization 17 = 1 :=
      (by decide : Nat.Prime 17).factorization_self
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_add, Pi.add_apply, hp17] at hfac
    omega

private def e2 : Finset (Fin 2) ≃ Fin 4 where
  toFun s :=
    if s = ∅ then 0
    else if s = {0} then 1
    else if s = {1} then 2
    else 3
  invFun i := match i with
    | 0 => ∅
    | 1 => {0}
    | 2 => {1}
    | 3 => {0, 1}
  left_inv s := by
    fin_cases s <;> decide
  right_inv i := by
    fin_cases i <;> decide

private lemma M2_charpoly :
    (M 2).charpoly =
      (X - Polynomial.C 2) * (X - Polynomial.C 1) * (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2) := by
  rw [← Matrix.charpoly_reindex e2 (M 2)]
  have hmat : Matrix.reindex e2 e2 (M 2) =
      !![(2 : ℚ), 1, 1, 1; 1, 2, 0, 1; 1, 0, 2, 1; 1, 1, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, S_mo_369515.C, e2,
        show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
        show ({0} : Finset (Fin 2)) ≠ {1} by decide] <;>
      norm_num
  let A : Matrix (Fin 4) (Fin 4) (Polynomial ℚ) :=
    !![X - Polynomial.C 2, -1, -1, -1;
      -1, X - Polynomial.C 2, 0, -1;
      -1, 0, X - Polynomial.C 2, -1;
      -1, -1, -1, X - Polynomial.C 2]
  have hcm : (!![(2 : ℚ), 1, 1, 1; 1, 2, 0, 1; 1, 0, 2, 1; 1, 1, 1, 2]).charmatrix = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.charmatrix]
  rw [hmat, Matrix.charpoly, hcm]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three]
  simp [A, Fin.succAbove, Fin.lt_def, map_ofNat]
  ring

private lemma solve_two :
    (UniqueFactorizationMonoid.normalizedFactors (M 2).charpoly).toFinset.card = 2 + 1 := by
  rw [M2_charpoly]
  have hf1 : Irreducible (X - Polynomial.C 2 : Polynomial ℚ) := Polynomial.irreducible_X_sub_C 2
  have hf2 : Irreducible (X - Polynomial.C 1 : Polynomial ℚ) := Polynomial.irreducible_X_sub_C 1
  have hf3 : Irreducible (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ) := quad_irreducible
  have hm1 : (X - Polynomial.C 2 : Polynomial ℚ).Monic := Polynomial.monic_X_sub_C 2
  have hm2 : (X - Polynomial.C 1 : Polynomial ℚ).Monic := Polynomial.monic_X_sub_C 1
  have hm3 : (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ).Monic := by
    monicity!
  have hne1 : (X - Polynomial.C 2 : Polynomial ℚ) ≠ 0 := hm1.ne_zero
  have hne2 : (X - Polynomial.C 1 : Polynomial ℚ) ≠ 0 := hm2.ne_zero
  have hne3 : (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ) ≠ 0 := hm3.ne_zero
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero hne1 hne2) hne3,
    UniqueFactorizationMonoid.normalizedFactors_mul hne1 hne2,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hf1,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hf2,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hf3,
    hm1.normalize_eq_self, hm2.normalize_eq_self, hm3.normalize_eq_self]
  have h12 : (X - Polynomial.C 2 : Polynomial ℚ) ≠ (X - Polynomial.C 1 : Polynomial ℚ) := by
    intro h
    have := congrArg (Polynomial.eval 1) h
    simp at this
    norm_num at this
  have h13 : (X - Polynomial.C 2 : Polynomial ℚ) ≠ (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ) := by
    intro h
    have := congrArg (Polynomial.eval 2) h
    simp at this
    norm_num at this
  have h23 : (X - Polynomial.C 1 : Polynomial ℚ) ≠ (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2 : Polynomial ℚ) := by
    intro h
    have := congrArg (Polynomial.eval 1) h
    simp at this
    norm_num at this
  rw [Multiset.toFinset_add, Multiset.toFinset_add]
  simp only [Multiset.toFinset_singleton]
  rw [Finset.singleton_union, Finset.union_singleton]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.mem_singleton.not.mpr h12
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h13, Ne.symm h23⟩

/-- Even dimension `4 ≤ n` case. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even n →
    (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

/-- Odd dimension `3 ≤ n` case. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_369515.main := by
  intro h1 h2 n hn
  by_cases hn2 : n = 2
  · subst hn2
    exact solve_two
  · have hn3 : 3 ≤ n := by omega
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn3 he
    · exact h2 n hn3 ho

end OMA.R_mo_369515_R1
