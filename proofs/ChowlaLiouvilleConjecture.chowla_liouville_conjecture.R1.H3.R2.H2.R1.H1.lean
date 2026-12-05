import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H2.R1.H1`

We prove the exact algebraic identity decomposing the `R2.H2` dilation difference into
`-(p - 1) / p ^ 2` times the sum of the unscaled correlation and the coprime residue-class average:
1. Partition `Finset.Icc 1 (p * M)` into `p ∣ n` and `¬ p ∣ n` via
   `Finset.sum_filter_add_sum_filter_not`.
2. Rewrite the `p ∣ n` sum via `dilation_identity` from `R1.H3.R2`.
3. Biject `(Finset.Ico 1 p) ×ˢ (Finset.range M)` onto
   `(Finset.Icc 1 (p * M)).filter (fun n => ¬ p ∣ n)` via `(r, m) ↦ p * m + r`.
4. Simplify the rational combination of `p`, `p - 1`, and `M`.
-/

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro k hk g p hp M hM
  let F : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)
  let S_div : ℝ := ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n), F n
  let S_cop : ℝ := ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => ¬ p ∣ n), F n
  let S_orig : ℝ := ∑ m ∈ Finset.Icc 1 M,
    (ArithmeticFunction.liouville m : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)
  have hsplit : ∑ n ∈ Finset.Icc 1 (p * M), F n = S_div + S_cop :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * M)) (fun n => p ∣ n) F).symm
  have hdiv : S_div = -S_orig :=
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2.dilation_identity hk g hp M
  have hcop : S_cop =
      ∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
        (ArithmeticFunction.liouville (p * m + r) : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (rm : ℕ × ℕ) _ => p * rm.2 + rm.1) ?_ ?_ ?_ ?_
    · intro rm hrm
      obtain ⟨hr, hm⟩ := Finset.mem_product.mp hrm
      obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp hr
      have hmM : rm.2 < M := Finset.mem_range.mp hm
      have hhi : p * rm.2 + rm.1 ≤ p * M := by
        have hm1 : rm.2 + 1 ≤ M := hmM
        have hmul : p * (rm.2 + 1) ≤ p * M := Nat.mul_le_mul_left p hm1
        have hexp : p * (rm.2 + 1) = p * rm.2 + p := by ring
        omega
      have hndvd : ¬ p ∣ (p * rm.2 + rm.1) := by
        intro hdvd
        have hmod0 : (p * rm.2 + rm.1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrp] at hmod0
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hndvd⟩
    · intro a ha b hb hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp ha).1
      obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hb).1
      have hmod := congrArg (fun x => x % p) hab
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at hmod
      have hmul : p * a.2 = p * b.2 := by omega
      have h2 : a.2 = b.2 := Nat.mul_left_cancel hp.pos hmul
      exact Prod.ext hmod h2
    · intro n hn
      obtain ⟨hnIcc, hndvd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnpM⟩ := Finset.mem_Icc.mp hnIcc
      have hr_lt : n % p < p := Nat.mod_lt n hp.pos
      have hr_pos : 1 ≤ n % p := by
        by_contra h0
        have hmod0 : n % p = 0 := by omega
        exact hndvd (Nat.dvd_of_mod_eq_zero hmod0)
      have hdiv_mod : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hm_lt : n / p < M := by
        have hmul_lt : p * (n / p) < p * M := by omega
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      refine ⟨(n % p, n / p), ?_, hdiv_mod⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩, Finset.mem_range.mpr hm_lt⟩
    · intro rm _
      dsimp only [F]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have heq : p * rm.2 + p * g i + rm.1 = p * rm.2 + rm.1 + p * g i := by ring
      rw [heq]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this.ne'
  have hM_ne : (M : ℝ) ≠ 0 := by
    have : 0 < M := by omega
    exact_mod_cast this.ne'
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  change S_div / ((p * M : ℕ) : ℝ) -
      (∑ n ∈ Finset.Icc 1 (p * M), F n) / ((p : ℝ) * ((p * M : ℕ) : ℝ)) =
    -(((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) *
      (S_orig / (M : ℝ) +
        (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
          (ArithmeticFunction.liouville (p * m + r) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
          (((p - 1 : ℕ) : ℝ) * (M : ℝ)))
  rw [hsplit, hdiv, ← hcop]
  push_cast
  field_simp [hp_ne, hp1_ne, hM_ne]
  rw [hp1_cast]
  ring
