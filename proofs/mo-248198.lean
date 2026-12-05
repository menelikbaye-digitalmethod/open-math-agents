import OMAStatements.S_mo_248198

open scoped BigOperators

namespace MO248198

private lemma sum_indicator_eq_card {m k : ℕ} (hk : k ≤ m) :
    ∑ i : Fin m, (if (i : ℕ) < k then (1 : ℝ) else 0) = (k : ℝ) := by
  have h1 : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)).card = k := by
    let f : Fin k → Fin m := fun j => ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    have hf_inj : Function.Injective f := fun a b h => Fin.ext (congr_arg (fun x : Fin m => x.1) h)
    have hset : Finset.univ.filter (fun i : Fin m => (i : ℕ) < k) = Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, h1]

private lemma sum_weights_mul_antitone_le {m k : ℕ} (hk : k ≤ m)
    (lam : Fin m → ℝ) (hanti : Antitone lam)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hwsum : ∑ i : Fin m, w i = (k : ℝ)) :
    ∑ i : Fin m, w i * lam i ≤ ∑ i : Fin m, if (i : ℕ) < k then lam i else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero : ∀ i : Fin m, w i = 0 := by
      have hsum0 : ∑ i : Fin m, w i = 0 := by simpa using hwsum
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)).mp hsum0 i (Finset.mem_univ i)
    simp [hzero]
  · let p : Fin m := ⟨k - 1, by omega⟩
    let mu : ℝ := lam p
    have hdiff_zero :
        ∑ i : Fin m, ((if (i : ℕ) < k then (1 : ℝ) else 0) - w i) * mu = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_indicator_eq_card hk, hwsum, sub_self,
        zero_mul]
    have hnonneg :
        0 ≤ ∑ i : Fin m, ((if (i : ℕ) < k then (1 : ℝ) else 0) - w i) * (lam i - mu) := by
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte]
        have hip : i ≤ p := by
          change (i : ℕ) ≤ k - 1
          omega
        have hlam : mu ≤ lam i := hanti hip
        exact mul_nonneg (sub_nonneg.mpr (hw1 i)) (sub_nonneg.mpr hlam)
      · simp only [hi, ↓reduceIte, zero_sub]
        have hpi : p ≤ i := by
          change k - 1 ≤ (i : ℕ)
          omega
        have hlam : lam i ≤ mu := hanti hpi
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hw0 i)) (sub_nonpos.mpr hlam)
    have hexpand :
        ∑ i : Fin m, ((if (i : ℕ) < k then (1 : ℝ) else 0) - w i) * (lam i - mu) =
          (∑ i : Fin m, if (i : ℕ) < k then lam i else 0) - (∑ i : Fin m, w i * lam i) := by
      have hsplit :
          ∑ i : Fin m, ((if (i : ℕ) < k then (1 : ℝ) else 0) - w i) * (lam i - mu) =
            (∑ i : Fin m, ((if (i : ℕ) < k then (1 : ℝ) else 0) - w i) * lam i) -
              (∑ i : Fin m, ((if (i : ℕ) < k then (1 : ℝ) else 0) - w i) * mu) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsplit, hdiff_zero, sub_zero]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i : ℕ) < k <;> simp [hi, sub_mul]
    linarith

private lemma real_spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal hA.eigenvalues *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose := by
    ext i j
    simp
  have hdiag : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = hA.eigenvalues := rfl
  simpa only [hstar, hdiag] using hspec

private lemma unitary_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hstar : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose := by
    ext i j
    simp
  rwa [hstar] at h

private lemma unitary_mul_transpose_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose = 1 := by
  have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hstar : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose := by
    ext i j
    simp
  rw [Unitary.coe_star, hstar] at h
  exact h

private lemma trace_eq_weighted_eigenvalues {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (V : Matrix (Fin n) (Fin k) ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    (V.transpose * A * V).trace =
      ∑ i : Fin (Fintype.card (Fin n)),
        (∑ c : Fin k, ((U.transpose * V) (e i) c) ^ 2) * hA.eigenvalues₀ i := by
  intro U e
  have hspec := real_spectral_eq hA
  have hVAV : V.transpose * A * V =
      (U.transpose * V).transpose * Matrix.diagonal hA.eigenvalues * (U.transpose * V) := by
    conv_lhs => rw [hspec]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rfl
  rw [hVAV, Matrix.trace]
  calc ∑ c : Fin k,
        ((U.transpose * V).transpose * Matrix.diagonal hA.eigenvalues * (U.transpose * V)) c c
      = ∑ c : Fin k, ∑ a : Fin n, ((U.transpose * V) a c) ^ 2 * hA.eigenvalues a := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ a : Fin n, (∑ c : Fin k, ((U.transpose * V) a c) ^ 2) * hA.eigenvalues a := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
    _ = ∑ i : Fin (Fintype.card (Fin n)),
          (∑ c : Fin k, ((U.transpose * V) (e i) c) ^ 2) * hA.eigenvalues₀ i := by
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro i _
        have heig : hA.eigenvalues (e i) = hA.eigenvalues₀ i := by
          simp [Matrix.IsHermitian.eigenvalues, e]
        rw [heig]

private lemma row_sq_sum_le_one {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (hM : M.transpose * M = 1) (a : Fin n) :
    ∑ c : Fin k, (M a c) ^ 2 ≤ 1 := by
  have hnn : 0 ≤ ∑ b : Fin n, ((if b = a then (1 : ℝ) else 0) - ∑ c : Fin k, M a c * M b c) ^ 2 :=
    Finset.sum_nonneg (fun b _ => sq_nonneg _)
  have hexpand :
      ∑ b : Fin n, ((if b = a then (1 : ℝ) else 0) - ∑ c : Fin k, M a c * M b c) ^ 2 =
        1 - ∑ c : Fin k, (M a c) ^ 2 := by
    have h1 : ∀ b : Fin n,
        ((if b = a then (1 : ℝ) else 0) - ∑ c : Fin k, M a c * M b c) ^ 2 =
          (if b = a then (1 : ℝ) else 0) -
            2 * ((if b = a then (1 : ℝ) else 0) * ∑ c : Fin k, M a c * M b c) +
            (∑ c : Fin k, M a c * M b c) ^ 2 := by
      intro b
      by_cases hba : b = a
      · subst hba; simp; ring
      · simp [hba]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ b : Fin n, (if b = a then (1 : ℝ) else 0) = 1 := by simp
    have hB : ∑ b : Fin n, 2 * ((if b = a then (1 : ℝ) else 0) * ∑ c : Fin k, M a c * M b c) =
        2 * ∑ c : Fin k, (M a c) ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hC : ∑ b : Fin n, (∑ c : Fin k, M a c * M b c) ^ 2 = ∑ c : Fin k, (M a c) ^ 2 := by
      calc ∑ b : Fin n, (∑ c : Fin k, M a c * M b c) ^ 2
          = ∑ b : Fin n, ∑ c₁ : Fin k, ∑ c₂ : Fin k, M a c₁ * M a c₂ * (M b c₁ * M b c₂) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro c₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c₂ _
            ring
        _ = ∑ c₁ : Fin k, ∑ c₂ : Fin k, M a c₁ * M a c₂ * (∑ b : Fin n, M b c₁ * M b c₂) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro c₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro c₂ _
            rw [Finset.mul_sum]
        _ = ∑ c₁ : Fin k, ∑ c₂ : Fin k, M a c₁ * M a c₂ * (if c₁ = c₂ then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro c₁ _
            apply Finset.sum_congr rfl
            intro c₂ _
            have hcol : ∑ b : Fin n, M b c₁ * M b c₂ = (if c₁ = c₂ then (1 : ℝ) else 0) := by
              have h := congr_fun (congr_fun hM c₁) c₂
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
            rw [hcol]
        _ = ∑ c : Fin k, (M a c) ^ 2 := by
            apply Finset.sum_congr rfl
            intro c₁ _
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
    rw [hA, hB, hC]
    ring
  linarith

end MO248198

theorem OMA.solution : type_of% @OMA.S_mo_248198.main := by
  intro n k A hA hk
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hUtU : U.transpose * U = 1 := MO248198.unitary_transpose_mul_self hA
  have hUUt : U * U.transpose = 1 := MO248198.unitary_mul_transpose_self hA
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
  refine ⟨?_, ?_⟩
  · -- Attainment: pick the first k columns of U corresponding to eigenvalues₀ 0 .. k-1.
    let ι : Fin k → Fin (Fintype.card (Fin n)) := fun c => ⟨c.1, lt_of_lt_of_le c.2 hk'⟩
    have hι_inj : Function.Injective ι :=
      fun a b h => Fin.ext (congr_arg (fun x : Fin (Fintype.card (Fin n)) => x.1) h)
    let V₀ : Matrix (Fin n) (Fin k) ℝ := fun r c => U r (e (ι c))
    refine ⟨V₀, ?_, ?_⟩
    · ext c₁ c₂
      change ∑ r : Fin n, U r (e (ι c₁)) * U r (e (ι c₂)) = (1 : Matrix (Fin k) (Fin k) ℝ) c₁ c₂
      have h := congr_fun (congr_fun hUtU (e (ι c₁))) (e (ι c₂))
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
      rw [h]
      by_cases hc : c₁ = c₂
      · subst hc; simp
      · have hne : e (ι c₁) ≠ e (ι c₂) := fun heq => hc (hι_inj (e.injective heq))
        simp [hc, hne]
    · rw [MO248198.trace_eq_weighted_eigenvalues hA V₀]
      have hUV : ∀ i c, (U.transpose * V₀) (e i) c = if i = ι c then 1 else 0 := by
        intro i c
        have h := congr_fun (congr_fun hUtU (e i)) (e (ι c))
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
        change ∑ x : Fin n, U x (e i) * U x (e (ι c)) = _
        rw [h]
        by_cases hi : i = ι c
        · subst hi; simp
        · have hne : e i ≠ e (ι c) := fun heq => hi (e.injective heq)
          simp [hi, hne]
      symm
      apply Finset.sum_congr rfl
      intro i _
      change (∑ c : Fin k, ((U.transpose * V₀) (e i) c) ^ 2) * hA.eigenvalues₀ i = _
      simp_rw [hUV]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte]
        have hsum1 : ∑ c : Fin k, (if i = ι c then (1 : ℝ) else 0) ^ 2 = 1 := by
          rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin k)]
          · simp [ι]
          · intro c _ hc
            have hne : i ≠ ι c := fun h => hc (Fin.ext (congr_arg Fin.val h).symm)
            simp [hne]
          · simp
        rw [hsum1, one_mul]
      · simp only [hi, ↓reduceIte]
        have hsum0 : ∑ c : Fin k, (if i = ι c then (1 : ℝ) else 0) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          have hne : i ≠ ι c := fun h => hi (by simpa [ι, h] using c.2)
          simp [hne]
        rw [hsum0, zero_mul]
  · -- Upper bound: for any V with Vᵀ V = 1, tr(Vᵀ A V) = ∑ w_i λ_i ≤ ∑_{i < k} λ_i.
    rintro t ⟨V, hV, rfl⟩
    rw [MO248198.trace_eq_weighted_eigenvalues hA V]
    let M : Matrix (Fin n) (Fin k) ℝ := U.transpose * V
    have hMtM : M.transpose * M = 1 := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc V.transpose * U * (U.transpose * V)
          = V.transpose * (U * U.transpose) * V := by simp only [Matrix.mul_assoc]
        _ = V.transpose * V := by rw [hUUt, Matrix.mul_one]
        _ = 1 := hV
    let w : Fin (Fintype.card (Fin n)) → ℝ := fun i => ∑ c : Fin k, (M (e i) c) ^ 2
    have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg (fun c _ => sq_nonneg _)
    have hw1 : ∀ i, w i ≤ 1 := fun i => MO248198.row_sq_sum_le_one M hMtM (e i)
    have hwsum : ∑ i : Fin (Fintype.card (Fin n)), w i = (k : ℝ) := by
      calc ∑ i : Fin (Fintype.card (Fin n)), ∑ c : Fin k, (M (e i) c) ^ 2
          = ∑ a : Fin n, ∑ c : Fin k, (M a c) ^ 2 := Equiv.sum_comp e (fun a => ∑ c : Fin k, (M a c) ^ 2)
        _ = ∑ c : Fin k, ∑ a : Fin n, (M a c) ^ 2 := Finset.sum_comm
        _ = ∑ c : Fin k, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro c _
            have h := congr_fun (congr_fun hMtM c) c
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
            simpa only [sq] using h
        _ = (k : ℝ) := by simp
    exact MO248198.sum_weights_mul_antitone_le hk' hA.eigenvalues₀ hA.eigenvalues₀_antitone w hw0 hw1 hwsum
