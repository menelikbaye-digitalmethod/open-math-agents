import OMAStatements.S_arxiv_1912_01829

/-!
# Reduction of rational q-Catalan unimodality via symmetry and m = 1 base case

For coprime positive integers `m, n`, `C m n` is symmetric in `m` and `n`: `C m n = C n m`.
Moreover, for `m = 1`, `qfact 1 = 1` and `qfact (1 + n) = qfact n * qint (1 + n)`, so `C 1 n = 1`
and `(1 + X) * C 1 n = 1 + X`, which is unimodal. By symmetry this also proves all `n = 1` cases
(including `m = n = 1`).

This reduces `OMA.S_arxiv_1912_01829.main` to coprime pairs `1 < m < n` with `Even m` (`H1`)
and `Odd m` (`H2`).
-/

namespace OMA.R_arxiv_1912_01829_R1

open Polynomial OMA.S_arxiv_1912_01829

private lemma C_symm (m n : ℕ) : C m n = C n m := by
  unfold OMA.S_arxiv_1912_01829.C
  rw [add_comm m n, mul_comm (qfact m) (qfact n)]

private lemma qfact_zero : qfact 0 = 1 := by
  simp [qfact]

private lemma qfact_one : qfact 1 = 1 := by
  simp [qfact, qint]

private lemma qint_ne_zero {k : ℕ} (hk : 0 < k) : qint k ≠ 0 := by
  intro h
  have hc : (qint k).coeff 0 = 0 := by rw [h]; simp
  have h0 : (qint k).coeff 0 = 1 := by
    simp only [qint, finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  linarith

private lemma qfact_succ (k : ℕ) : qfact (k + 1) = qfact k * qint (k + 1) := by
  simp only [qfact]
  rw [Finset.prod_Icc_succ_top (by omega)]

private lemma qfact_ne_zero (k : ℕ) : qfact k ≠ 0 := by
  induction k with
  | zero => rw [qfact_zero]; exact one_ne_zero
  | succ k ih => rw [qfact_succ]; exact mul_ne_zero ih (qint_ne_zero (by omega))

private lemma C_one_left (n : ℕ) : C 1 n = 1 := by
  unfold OMA.S_arxiv_1912_01829.C
  rw [qfact_one, one_mul, add_comm 1 n, qfact_succ n]
  rw [mul_div_cancel_left₀ _ (qfact_ne_zero n)]
  exact EuclideanDomain.div_self (qint_ne_zero (k := n + 1) (by omega))

private lemma unimodal_one_add_X : Unimodal (1 + X : ℚ[X]) := by
  refine ⟨1, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [coeff_one, coeff_X]
  · intro i hi
    have hi1 : i = 1 ∨ 2 ≤ i := by omega
    rcases hi1 with rfl | hi2
    · simp [coeff_one, coeff_X]
    · have h1 : (1 + X : ℚ[X]).coeff (i + 1) = 0 := by
        rw [coeff_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), add_zero]
      have h2 : (1 + X : ℚ[X]).coeff i = 0 := by
        rw [coeff_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), add_zero]
      linarith

/-- Unimodality of `(1 + X) * C m n` for coprime `1 < m < n` with `Even m`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 < m → m < n → Even m → Nat.Coprime m n → Unimodal ((1 + X) * C m n)

/-- Unimodality of `(1 + X) * C m n` for coprime `1 < m < n` with `Odd m`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 < m → m < n → Odd m → Nat.Coprime m n → Unimodal ((1 + X) * C m n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_01829.main := by
  intro hH1 hH2 m n hm hn hcop
  by_cases hm1 : m = 1
  · subst hm1
    rw [C_one_left, mul_one]
    exact unimodal_one_add_X
  · by_cases hn1 : n = 1
    · subst hn1
      rw [C_symm, C_one_left, mul_one]
      exact unimodal_one_add_X
    · have hm_gt : 1 < m := by omega
      have hn_gt : 1 < n := by omega
      have hne : m ≠ n := by
        intro heq
        subst heq
        have h1 : m = 1 := (Nat.coprime_self m).mp hcop
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases Nat.even_or_odd m with heven | hodd
        · exact hH1 m n hm_gt hlt heven hcop
        · exact hH2 m n hm_gt hlt hodd hcop
      · rw [C_symm]
        rcases Nat.even_or_odd n with heven | hodd
        · exact hH1 n m hn_gt hgt heven hcop.symm
        · exact hH2 n m hn_gt hgt hodd hcop.symm

end OMA.R_arxiv_1912_01829_R1
