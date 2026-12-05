import OMAStatements.S_arxiv_1912_01126

namespace OMA.X_arxiv_1912_01126

open PowerSeries OMA.S_arxiv_1912_01126

theorem cat_eq (K : Type*) [Field K] :
    OMA.S_arxiv_1912_01126.catalanSeries K = 1 + X * OMA.S_arxiv_1912_01126.catalanSeries K ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [OMA.S_arxiv_1912_01126.catalanSeries, catalan_zero]
  · rw [map_add, coeff_succ_X_mul, pow_two, coeff_mul]
    simp [OMA.S_arxiv_1912_01126.catalanSeries, catalan_succ']

theorem uniq {K : Type*} [Field K] (a b c d : K) (t t' : ℤ → ℤ → K)
    (h0 : t 0 0 = 1) (h1 : t 1 0 = a + 1)
    (hz : ∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0)
    (hr : ∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
      t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
        + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1))
    (h0' : t' 0 0 = 1) (h1' : t' 1 0 = a + 1)
    (hz' : ∀ n k : ℤ, (k < 0 ∨ n < k) → t' n k = 0)
    (hr' : ∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
      t' n k = t' (n - 1) (k - 1) + a * t' (n - 1) k + b * t' (n - 1) (k + 1)
        + t' (n - 2) (k - 1) + c * t' (n - 2) k + d * t' (n - 2) (k + 1)) :
    ∀ n : ℕ, ∀ k : ℤ, t n k = t' n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k
  by_cases hk : k < 0 ∨ (n : ℤ) < k
  · rw [hz _ _ hk, hz' _ _ hk]
  push Not at hk
  obtain ⟨hk0, hkn⟩ := hk
  rcases n with _ | n
  · have : k = 0 := by push_cast at hkn; omega
    subst this
    simpa using h0.trans h0'.symm
  · by_cases h10 : n = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h10
      simpa using h1.trans h1'.symm
    · have hne : (((n + 1 : ℕ) : ℤ), k) ≠ (1, 0) := by
        intro h; simp only [Prod.ext_iff] at h; push_cast at h; omega
      rw [hr _ _ (by push_cast; omega) hk0 hne, hr' _ _ (by push_cast; omega) hk0 hne]
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) := by push_cast; ring
      rw [e1]
      simp only [ih n (by omega)]
      rcases n with _ | m
      · have : ((0 + 1 : ℕ) : ℤ) - 2 = -1 := by norm_num
        rw [this, hz (-1) (k - 1) (by omega), hz (-1) k (by omega), hz (-1) (k + 1) (by omega),
          hz' (-1) (k - 1) (by omega), hz' (-1) k (by omega), hz' (-1) (k + 1) (by omega)]
      · have : ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℕ) := by push_cast; ring
        rw [this]
        simp only [ih m (by omega)]

end OMA.X_arxiv_1912_01126

open PowerSeries OMA.S_arxiv_1912_01126 OMA.X_arxiv_1912_01126 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01126.main := by
  intro K _ a b c d t h0 h1 hz hr
  set D := den a c with hD
  have hDc : constantCoeff D = 1 := by simp [hD, den]
  set Di := D⁻¹ with hDi
  have hd : D * Di = 1 := PowerSeries.mul_inv_cancel _ (by rw [hDc]; exact one_ne_zero)
  have hd2 : ((D ^ 2)⁻¹ : PowerSeries K) = Di ^ 2 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hDc])]
    linear_combination (D * Di + 1) * hd
  set A := arg a b c d with hA
  have hAdef : A = X ^ 2 * (1 + X) * (C b + C d * X) * Di ^ 2 := by
    rw [hA, arg, ← hD, hd2]
  have hAc : constantCoeff A = 0 := by simp [hAdef]
  have hsub : HasSubst A := HasSubst.of_constantCoeff_zero' hAc
  set Cs := (catalanSeries K).subst A with hCs
  have hC : Cs = 1 + A * Cs ^ 2 := by
    have := congrArg (substAlgHom hsub) (cat_eq K)
    rw [map_add, map_mul, map_pow, map_one, substAlgHom_X, coe_substAlgHom] at this
    exact this
  set G := rG a b c d with hG
  have hGdef : G = (1 + X) * Di * Cs := by rw [hG, rG, ← hD]
  set F := rF a b c d with hF
  have hFdef : F = X * G := by rw [hF, rF]
  have hGeq : G = (1 + X) + X * (C a + C c * X) * G + X ^ 2 * (C b + C d * X) * G ^ 2 := by
    rw [hGdef]
    have hDd : D = 1 - C a * X - C c * X ^ 2 := by rw [hD, den]
    rw [hDd] at hd
    rw [hAdef] at hC
    linear_combination ((1 + X) * Cs) * hd + (1 + X) * hC
  set u : ℕ → PowerSeries K := fun k => G * F ^ k with hu
  have hG0 : u 0 = 1 + X + X * (C a * u 0 + C b * u 1) + X * (X * (C c * u 0 + C d * u 1)) := by
    simp only [hu, pow_zero, mul_one, pow_one, hFdef]
    linear_combination hGeq
  have hFeq : F = X * (1 + X) + X * (C a + C c * X) * F + X * (C b + C d * X) * F ^ 2 := by
    rw [hFdef]
    linear_combination X * hGeq
  have hU : ∀ j, u (j + 1) = X * (u j + C a * u (j + 1) + C b * u (j + 2)) +
      X * (X * (u j + C c * u (j + 1) + C d * u (j + 2))) := by
    intro j
    simp only [hu]
    linear_combination (G * F ^ j) * hFeq
  have hGc : constantCoeff G = 1 := by
    have hCc : constantCoeff Cs = 1 := by
      have := congrArg constantCoeff hC
      simp [hAc] at this
      exact this
    have hDic : constantCoeff Di = 1 := by
      have := congrArg constantCoeff hd
      simp [hDc] at this
      exact this
    simp [hGdef, hCc, hDic]
  have hlow : ∀ n k : ℕ, n < k → coeff n (u k) = 0 := by
    intro n k hnk
    simp only [hu, hFdef, mul_pow]
    rw [show G * (X ^ k * G ^ k) = X ^ k * (G * G ^ k) by ring, coeff_X_pow_mul']
    simp [Nat.not_le.2 hnk]
  let s : ℤ → ℤ → K := fun n k => if 0 ≤ n ∧ 0 ≤ k then coeff n.toNat (u k.toNat) else 0
  have sN : ∀ n k : ℕ, s n k = coeff n (u k) := by intro n k; simp [s]
  have sNeg1 : ∀ n k : ℤ, n < 0 → s n k = 0 := by
    intro n k h; simp only [s]; rw [if_neg (by omega)]
  have sNeg2 : ∀ n k : ℤ, k < 0 → s n k = 0 := by
    intro n k h; simp only [s]; rw [if_neg (by omega)]
  have key := uniq a b c d t s h0 h1 hz hr
    (by
      have := sN 0 0
      simp only [Nat.cast_zero] at this
      rw [this]; simp [hu, hGc])
    (by
      have := sN 1 0
      simp only [Nat.cast_zero, Nat.cast_one] at this
      rw [this, hG0]
      have h10 : constantCoeff (u 1) = 0 := by simpa using hlow 0 1 (by norm_num)
      have h00 : constantCoeff (u 0) = 1 := by simp [hu, hGc]
      simp [coeff_X, h10, h00]
      ring)
    (by
      intro n k h
      rcases h with h | h
      · exact sNeg2 n k h
      · by_cases hn : n < 0
        · exact sNeg1 n k hn
        · obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
          obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0:ℤ) ≤ k)
          rw [sN]; exact hlow _ _ (by omega))
    (by
      intro n k hn hk hne
      obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0:ℤ) ≤ n)
      obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
      have e1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
      rw [e1, sN]
      rcases k' with _ | j
      · -- k = 0, m ≥ 1
        rcases m with _ | m
        · exact absurd rfl hne
        have e2 : ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℕ) := by push_cast; ring
        have e3 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
        rw [e2, e3, sN, sN, sN, sN, sNeg2 _ _ (by norm_num), sNeg2 _ _ (by norm_num)]
        conv_lhs => rw [hG0]
        simp only [map_add, coeff_succ_X_mul, coeff_C_mul, coeff_one, coeff_X]
        simp
        ring
      · have e3 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℕ) := by push_cast; ring
        have e4 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [e3, e4, sN, sN, sN]
        conv_lhs => rw [hU j]
        rcases m with _ | m
        · have e2 : ((0 + 1 : ℕ) : ℤ) - 2 = -1 := by norm_num
          rw [e2, sNeg1 _ _ (by norm_num), sNeg1 _ _ (by norm_num), sNeg1 _ _ (by norm_num)]
          simp only [map_add, coeff_succ_X_mul, coeff_C_mul, coeff_zero_X_mul]
          ring
        · have e2 : ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℕ) := by push_cast; ring
          rw [e2, sN, sN, sN]
          simp only [map_add, coeff_succ_X_mul, coeff_C_mul]
          ring)
  intro n k
  rw [key n k, sN]
