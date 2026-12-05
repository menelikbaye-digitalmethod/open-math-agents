import OMAStatements.S_mo_444387

open Filter
open scoped Topology Matrix.Norms.Operator

namespace Mo444387

open Matrix
open scoped BigOperators

abbrev Level (n : ℕ) := Fin (4 * n + 1)
abbrev Nodes (n : ℕ) := Σ k : Level n, Fin (3 ^ k.val)

noncomputable def up (n : ℕ) : Matrix (Nodes n) (Nodes n) ℝ :=
  fun i j => if j.1.val = i.1.val + 1 then ((3 : ℝ) ^ i.1.val)⁻¹ else 0

noncomputable def walk (n : ℕ) : Matrix (Nodes n) (Nodes n) ℝ := up n + (up n)ᵀ

def radial {n : ℕ} (v : ℕ → ℝ) (i : Nodes n) : ℝ := v i.1.val

noncomputable def adjacent (n : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k < 4 * n then 3 * v (k + 1) else 0) +
  (if 0 < k then v (k - 1) else 0)

lemma up_apply_radial (n : ℕ) (v : ℕ → ℝ) (i : Nodes n) :
    (up n *ᵥ radial v) i = if i.1.val < 4 * n then 3 * v (i.1.val + 1) else 0 := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sigma, up, radial]
  by_cases hk : i.1.val < 4 * n
  · let k : Level n := ⟨i.1.val + 1, by omega⟩
    rw [if_pos hk, Finset.sum_eq_single k]
    · have he : k.val = i.1.val + 1 := rfl
      have h3 : (3 : ℝ) ^ i.1.val ≠ 0 := by positivity
      have hweight : ((3 ^ k.val : ℕ) : ℝ) * ((3 : ℝ) ^ i.1.val)⁻¹ = 3 := by
        have hc : ((3 ^ k.val : ℕ) : ℝ) = ((3 : ℝ) ^ i.1.val) * 3 := by
          simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, he, pow_succ]
        rw [hc, mul_comm ((3 : ℝ) ^ i.1.val) 3, mul_assoc, mul_inv_cancel₀ h3, mul_one]
      change (∑ _j : Fin (3 ^ k.val),
        (if k.val = i.1.val + 1 then ((3 : ℝ) ^ i.1.val)⁻¹ else 0) * v k.val) =
        3 * v (i.1.val + 1)
      rw [if_pos he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, hweight, he]
    · intro j _ hj
      have hne : j.val ≠ i.1.val + 1 := fun h => hj (Fin.ext h)
      simp [hne]
    · simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j _
    have hne : j.val ≠ i.1.val + 1 := by omega
    simp [hne]

lemma down_apply_radial (n : ℕ) (v : ℕ → ℝ) (i : Nodes n) :
    ((up n)ᵀ *ᵥ radial v) i = if 0 < i.1.val then v (i.1.val - 1) else 0 := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sigma, up, radial, transpose_apply]
  by_cases hk : 0 < i.1.val
  · let k : Level n := ⟨i.1.val - 1, by omega⟩
    rw [if_pos hk, Finset.sum_eq_single k]
    · have he : i.1.val = k.val + 1 := by dsimp [k]; omega
      simp only [if_pos he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have h3 : (3 : ℝ) ^ k.val ≠ 0 := by positivity
      field_simp [h3]
      rfl
    · intro j _ hj
      have hne : i.1.val ≠ j.val + 1 := by
        intro h
        exact hj (Fin.ext (by dsimp [k]; omega))
      simp [hne]
    · simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j _
    have hne : i.1.val ≠ j.val + 1 := by omega
    simp [hne]

lemma walk_radial (n : ℕ) (v : ℕ → ℝ) :
    walk n *ᵥ radial v = radial (adjacent n v) := by
  funext i
  rw [walk, add_mulVec]
  simp only [Pi.add_apply, up_apply_radial, down_apply_radial, radial, adjacent]

lemma walk_transpose (n : ℕ) : (walk n)ᵀ = walk n := by
  simp [walk, add_comm]

lemma walk_nonneg (n : ℕ) (i j : Nodes n) : 0 ≤ walk n i j := by
  simp only [walk, Matrix.add_apply, transpose_apply, up]
  apply add_nonneg <;> split <;> positivity

lemma opNorm_le {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K ℝ) (c : NNReal)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ (c : ℝ)) : ‖A‖ ≤ (c : ℝ) := by
  rw [linfty_opNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum, coe_nnnorm] using h i

lemma walk_row (n : ℕ) (i : Nodes n) : ∑ j, ‖walk n i j‖ ≤ 4 := by
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (walk_nonneg n i _)]
  calc
    ∑ j, walk n i j = (walk n *ᵥ radial (fun _ => 1)) i := by
      simp [mulVec, dotProduct, radial]
    _ ≤ 4 := by
      rw [walk_radial]
      unfold radial adjacent
      split_ifs <;> norm_num

noncomputable def height (n k : ℕ) : ℝ := (min k (4 * n - k) : ℕ)

noncomputable def signWave (k : ℕ) : ℝ :=
  if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

noncomputable def test (n k : ℕ) : ℝ := signWave k * height n k

lemma sign_two (k : ℕ) : signWave (k + 2) = -signWave k := by
  unfold signWave
  split_ifs <;> norm_num <;> omega

lemma sign_abs (k : ℕ) : |signWave k| ≤ 1 := by
  unfold signWave
  split_ifs <;> norm_num

lemma height_close (n k : ℕ) : |height n k - height n (k + 2)| ≤ 2 := by
  apply abs_le.mpr
  have h₁ : min (k + 2) (4 * n - (k + 2)) ≤ min k (4 * n - k) + 2 := by omega
  have h₂ : min k (4 * n - k) ≤ min (k + 2) (4 * n - (k + 2)) + 2 := by omega
  have h₁' : height n (k + 2) ≤ height n k + 2 := by
    dsimp [height]
    exact_mod_cast h₁
  have h₂' : height n k ≤ height n (k + 2) + 2 := by
    dsimp [height]
    exact_mod_cast h₂
  constructor <;> linarith

lemma test_out {n k : ℕ} (h : 4 * n ≤ k) : test n k = 0 := by
  simp [test, height, Nat.sub_eq_zero_of_le h]

lemma adj_twice (n k : ℕ) (hn : 0 < n) (hk : k ≤ 4 * n) :
    adjacent n (adjacent n (test n)) k =
      9 * test n (k + 2) + 6 * test n k + test n (k - 2) := by
  have h0 : test n 0 = 0 := by simp [test, height]
  have h1 : test n 1 = 0 := by norm_num [test, signWave]
  by_cases e0 : k = 0
  · subst k
    have hl0 : 0 < 4 * n := by omega
    have hl1 : 1 < 4 * n := by omega
    simp [adjacent, hl0, hl1, h0] <;> ring
  by_cases e1 : k = 1
  · subst k
    have hl0 : 0 < 4 * n := by omega
    have hl1 : 1 < 4 * n := by omega
    have hl2 : 2 < 4 * n := by omega
    simp [adjacent, hl0, hl1, hl2, h0, h1] <;> ring
  have hpos : 0 < k := by omega
  have hpos1 : 0 < k + 1 := by omega
  have hposm : 0 < k - 1 := by omega
  have hlm : k - 1 < 4 * n := by omega
  have hpm : k + 1 - 1 = k := by omega
  have hmp : k - 1 + 1 = k := by omega
  have hmm : k - 1 - 1 = k - 2 := by omega
  by_cases hu : k < 4 * n
  · by_cases huu : k + 1 < 4 * n
    · simp [adjacent, hu, huu, hpos, hpos1, hposm, hlm, hpm, hmp, hmm]
      ring
    · have hout : test n (k + 2) = 0 := test_out (by omega)
      simp [adjacent, hu, huu, hpos, hpos1, hposm, hlm, hpm, hmp, hmm, hout] <;> ring
  · have hout : test n (k + 2) = 0 := test_out (by omega)
    have hout' : test n k = 0 := test_out (by omega)
    simp [adjacent, hu, hpos, hposm, hlm, hmp, hmm, hout, hout']

lemma test_residual (n k : ℕ) (hn : 0 < n) (hk : k ≤ 4 * n) :
    |adjacent n (adjacent n (test n)) k + 4 * test n k| ≤ 20 := by
  rw [adj_twice n k hn hk]
  by_cases h : k < 2
  · interval_cases k
    · norm_num [test, signWave, height, show min 2 (4 * n - 2) = 2 by omega]
    · norm_num [test, signWave, height]
  · have he : k - 2 + 2 = k := by omega
    have hs : signWave (k - 2) = -signWave k := by
      have hv := sign_two (k - 2)
      rw [he] at hv
      linarith
    have hd := height_close n (k - 2)
    rw [he] at hd
    have hd' : |height n k - height n (k - 2)| ≤ 2 := by rwa [abs_sub_comm]
    unfold test
    rw [sign_two, hs]
    have eq :
        9 * (-signWave k * height n (k + 2)) + 6 * (signWave k * height n k) +
            -signWave k * height n (k - 2) + 4 * (signWave k * height n k)
          = signWave k * (9 * (height n k - height n (k + 2)) +
              (height n k - height n (k - 2))) := by ring
    rw [eq, abs_mul]
    calc
      _ ≤ 1 * |9 * (height n k - height n (k + 2)) +
          (height n k - height n (k - 2))| :=
        mul_le_mul_of_nonneg_right (sign_abs k) (abs_nonneg _)
      _ ≤ |9 * (height n k - height n (k + 2))| +
          |height n k - height n (k - 2)| := by
        simpa only [one_mul] using abs_add_le
          (9 * (height n k - height n (k + 2))) (height n k - height n (k - 2))
      _ ≤ 20 := by rw [abs_mul]; norm_num; linarith [height_close n k]

noncomputable def upper {J : Type} [DecidableEq J] (T : Matrix J J ℝ) :
    Matrix (J ⊕ J) (J ⊕ J) ℝ := fromBlocks 1 T 0 1

noncomputable def gram {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) :
    Matrix (J ⊕ J) (J ⊕ J) ℝ := (upper T)ᵀ * upper T

lemma gram_transpose {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) :
    (gram T)ᵀ = gram T := by simp [gram, transpose_mul]

lemma gram_nonneg {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) :
    (gram T).PosSemidef := by
  simpa [gram, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (upper T)

lemma upper_inv {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) :
    upper T * upper (-T) = 1 := by
  simp [upper, fromBlocks_multiply, fromBlocks_one]

lemma gram_inv {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) :
    (gram T)⁻¹ = upper (-T) * (upper (-T))ᵀ := by
  apply inv_eq_left_inv
  have hi : (upper (-T))ᵀ * (upper T)ᵀ = 1 := by
    simpa [transpose_mul] using congrArg Matrix.transpose (upper_inv T)
  calc
    _ = upper (-T) * (((upper (-T))ᵀ * (upper T)ᵀ) * upper T) := by
      simp only [gram, Matrix.mul_assoc]
    _ = 1 := by
      rw [hi, Matrix.one_mul]
      simpa using upper_inv (-T)

lemma identity_row {J : Type} [Fintype J] [DecidableEq J] (i : J) :
    (∑ j, ‖(1 : Matrix J J ℝ) i j‖) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [one_apply_ne' hj, norm_zero]
  · simp

lemma upper_norm {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ)
    (h : ∀ i, ∑ j, ‖T i j‖ ≤ 4) : ‖upper T‖ ≤ 5 := by
  apply opNorm_le (c := 5)
  intro i
  cases i with
  | inl i =>
      simp only [upper, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, identity_row]
      have hi := h i
      change 1 + ∑ j, ‖T i j‖ ≤ (5 : ℝ)
      linarith
  | inr i =>
      simp only [upper, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, norm_zero, Finset.sum_const_zero, zero_add, identity_row]
      norm_num

lemma upper_transpose_norm {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ)
    (h : ∀ i, ∑ j, ‖Tᵀ i j‖ ≤ 4) : ‖(upper T)ᵀ‖ ≤ 5 := by
  apply opNorm_le (c := 5)
  intro i
  rw [upper, fromBlocks_transpose, transpose_one, transpose_zero]
  cases i with
  | inl i =>
      simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        Matrix.zero_apply, norm_zero, Finset.sum_const_zero, add_zero, identity_row]
      norm_num
  | inr i =>
      simp only [Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, identity_row]
      have hi := h i
      change (∑ j, ‖Tᵀ i j‖) + 1 ≤ (5 : ℝ)
      linarith

lemma gram_control (n : ℕ) :
    IsUnit (gram (walk n)) ∧ ‖(gram (walk n))ᵀ‖ ≤ 25 ∧ ‖((gram (walk n))⁻¹)ᵀ‖ ≤ 25 := by
  classical
  have hA : IsUnit (gram (walk n)) := by
    have hu : IsUnit (upper (walk n)) := IsUnit.of_mul_eq_one _ (upper_inv _)
    exact ((Matrix.isUnit_transpose (upper (walk n))).mpr hu).mul hu
  refine ⟨hA, ?_, ?_⟩
  · rw [gram_transpose]
    exact (linfty_opNorm_mul _ _).trans (by
      have h₁ := upper_transpose_norm (walk n) (by rw [walk_transpose]; exact walk_row n)
      have h₂ := upper_norm (walk n) (walk_row n)
      calc _ ≤ 5 * 5 := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
           _ = 25 := by norm_num)
  · rw [transpose_nonsing_inv, gram_transpose, gram_inv]
    have h₁ := upper_norm (-walk n) (by simpa using walk_row n)
    have h₂ := upper_transpose_norm (-walk n) (by
      rw [transpose_neg, walk_transpose]
      simpa using walk_row n)
    exact (linfty_opNorm_mul _ _).trans (by
      calc _ ≤ 5 * 5 := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
           _ = 25 := by norm_num)

lemma gram_shift_form {J : Type} [Fintype J] [DecidableEq J]
    (T : Matrix J J ℝ) (hT : Tᵀ = T) :
    1 + gram T = fromBlocks ((2 : ℝ) • (1 : Matrix J J ℝ)) T T
      ((2 : ℝ) • (1 : Matrix J J ℝ) + T * T) := by
  simp only [gram, upper, fromBlocks_transpose, transpose_one, transpose_zero, hT,
    fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one,
    add_zero]
  rw [← fromBlocks_one, fromBlocks_add]
  simp only [zero_add, two_smul]
  congr 1
  abel

lemma shift_unit {J : Type} [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) :
    IsUnit (1 + gram T) :=
  (Matrix.PosDef.one.add_posSemidef (gram_nonneg T)).isUnit

lemma walk_shift_large (n : ℕ) (hn : 0 < n) :
    (2 * n : ℝ) ≤ ‖((1 + gram (walk n))⁻¹)ᵀ‖ * 10 := by
  classical
  let v : Nodes n → ℝ := radial (test n)
  let z := walk n *ᵥ v
  let w : Nodes n ⊕ Nodes n → ℝ := Sum.elim ((-1 / 2 : ℝ) • z) v
  let k : Level n := ⟨2 * n, by omega⟩
  let i : Nodes n := ⟨k, ⟨0, by positivity⟩⟩
  have hcenter : ‖w (Sum.inr i)‖ = (2 * n : ℝ) := by
    change |test n (2 * n)| = _
    have hmin : min (2 * n) (4 * n - 2 * n) = 2 * n := by omega
    rcases (show 2 * n % 4 = 0 ∨ 2 * n % 4 = 2 by omega) with h | h <;>
      simp [test, signWave, h, height, hmin, abs_of_nonneg, Nat.cast_mul]
  have hw : (2 * n : ℝ) ≤ ‖w‖ := hcenter ▸ norm_le_pi_norm w (Sum.inr i)
  let y := walk n *ᵥ z + (4 : ℝ) • v
  have hy : ‖y‖ ≤ 20 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)).mpr fun j => ?_
    have hz : z = radial (adjacent n (test n)) := walk_radial n _
    have hzz : walk n *ᵥ z = radial (adjacent n (adjacent n (test n))) := by
      rw [hz, walk_radial]
    change ‖((walk n *ᵥ z) : Nodes n → ℝ) j + 4 * v j‖ ≤ _
    rw [hzz]
    exact test_residual n _ hn (by omega)
  have hshift : (1 + gram (walk n)) *ᵥ w = Sum.elim (0 : Nodes n → ℝ) ((1 / 2 : ℝ) • y) := by
    rw [gram_shift_form (walk n) (walk_transpose n), fromBlocks_mulVec]
    have hl : w ∘ Sum.inl = (-1 / 2 : ℝ) • z := rfl
    have hr : w ∘ Sum.inr = v := rfl
    rw [hl, hr, smul_mulVec, one_mulVec, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec,
      ← mulVec_mulVec]
    funext j
    cases j <;> simp [y, z, smul_eq_mul] <;> ring
  have hnorm : ‖(1 + gram (walk n)) *ᵥ w‖ ≤ 10 := by
    rw [hshift]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)).mpr fun j => ?_
    cases j with
    | inl j => norm_num
    | inr j =>
        change ‖(1 / 2 : ℝ) • y j‖ ≤ 10
        rw [norm_smul]
        have h := (norm_le_pi_norm y j).trans hy
        rw [Real.norm_eq_abs] at h
        norm_num
        linarith
  have hInv : ((1 + gram (walk n))⁻¹) *ᵥ ((1 + gram (walk n)) *ᵥ w) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det (1 + gram (walk n))).mp (shift_unit (walk n))), one_mulVec]
  rw [transpose_nonsing_inv, transpose_add, transpose_one, gram_transpose]
  calc
    (2 * n : ℝ) ≤ ‖w‖ := hw
    _ ≤ ‖(1 + gram (walk n))⁻¹‖ * ‖(1 + gram (walk n)) *ᵥ w‖ := by
      have hb := linfty_opNorm_mulVec ((1 + gram (walk n))⁻¹) ((1 + gram (walk n)) *ᵥ w)
      rw [hInv] at hb
      exact hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

lemma opNorm_reindex {J K : Type} [Fintype J] [Fintype K]
    (e : J ≃ K) (A : Matrix J J ℝ) : ‖reindex e e A‖ = ‖A‖ := by
  classical
  simp only [linfty_opNorm_def, NNReal.coe_inj]
  have he (k : K) :
      (∑ j : K, ‖reindex e e A k j‖₊) = ∑ j : J, ‖A (e.symm k) j‖₊ :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  simp_rw [he]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i : J => ∑ j : J, ‖A i j‖₊) (Finset.mem_univ (e.symm k))
  · refine Finset.sup_le fun j _ => ?_
    simpa using
      (Finset.le_sup (f := fun k : K => ∑ l : J, ‖A (e.symm k) l‖₊) (Finset.mem_univ (e j)))

def Dim (n : ℕ) := Fintype.card (Nodes n ⊕ Nodes n)

lemma dim_monotone : StrictMono Dim := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [Dim, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  have hpos : 0 < ∑ k ∈ Finset.Ico (4 * n + 1) (4 * (n + 1) + 1), 3 ^ k := by
    apply Finset.sum_pos' (by intro k _; positivity)
    exact ⟨4 * n + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by positivity⟩
  have he := Finset.sum_range_add_sum_Ico (fun k => (3 : ℕ) ^ k)
    (show 4 * n + 1 ≤ 4 * (n + 1) + 1 by omega)
  omega

noncomputable def relabel (n N : ℕ) (h : Dim n = N) :=
  Matrix.reindexRingEquiv ℝ ((Fintype.equivFin (Nodes n ⊕ Nodes n)).trans (finCongr h))

lemma relabel_norm (n N : ℕ) (h : Dim n = N) (A : Matrix (Nodes n ⊕ Nodes n) (Nodes n ⊕ Nodes n) ℝ) :
    ‖(relabel n N h A)ᵀ‖ = ‖Aᵀ‖ := by
  exact opNorm_reindex _ Aᵀ

lemma relabel_inv (n N : ℕ) (h : Dim n = N) (A : Matrix (Nodes n ⊕ Nodes n) (Nodes n ⊕ Nodes n) ℝ)
    (hu : IsUnit A) : (relabel n N h A)⁻¹ = relabel n N h A⁻¹ := by
  apply inv_eq_left_inv
  rw [← map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hu), map_one]

noncomputable def familyMember (N : ℕ) (k : {n // Dim n = N}) :
    Matrix (Fin N) (Fin N) ℝ :=
  relabel k.1 N k.2 (gram (walk k.1))

noncomputable def family (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact if h : ∃ n, Dim n = N then familyMember N ⟨h.choose, h.choose_spec⟩ else 1

lemma family_at (n : ℕ) : family (Dim n) = relabel n (Dim n) rfl (gram (walk n)) := by
  classical
  have h : ∃ k, Dim k = Dim n := ⟨n, rfl⟩
  have hs : (⟨h.choose, h.choose_spec⟩ : {k // Dim k = Dim n}) = ⟨n, rfl⟩ :=
    Subtype.ext (dim_monotone.injective h.choose_spec)
  unfold family
  rw [dif_pos h, hs] <;> rfl

end Mo444387

open OMA.S_mo_444387 Mo444387 Matrix

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444387.main) := by
  classical
  intro h
  have hp (N : ℕ) : (family N).PosSemidef := by
    unfold family
    split_ifs with hN
    · unfold familyMember
      exact (gram_nonneg _).submatrix _
    · exact Matrix.PosSemidef.one
  have hb (N : ℕ) : IsUnit (family N) ∧ oneNorm (family N) ≤ 25 ∧ oneNorm ((family N)⁻¹) ≤ 25 := by
    unfold family
    split_ifs with hN
    · unfold familyMember
      obtain ⟨hu, hA, hInv⟩ := gram_control hN.choose
      exact ⟨hu.map (relabel hN.choose N hN.choose_spec).toMonoidHom,
        by simpa only [oneNorm, relabel_norm] using hA,
        by simpa only [oneNorm, relabel_inv _ _ _ _ hu, relabel_norm] using hInv⟩
    · have hI : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 25 := by
        apply opNorm_le (c := 25)
        intro i
        rw [identity_row]
        norm_num
      simpa [oneNorm] using hI
  obtain ⟨κ, hκ, hbound⟩ := h family hp ⟨25, 25, Filter.Eventually.of_forall hb⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * κ + N₀ + 1)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by
      have hN : (0 : ℝ) ≤ N₀ := by positivity
      linarith
    exact_mod_cast this
  have hlarge : N₀ ≤ Dim n := by
    have hnn : (N₀ : ℝ) ≤ n := by linarith
    exact (show N₀ ≤ n by exact_mod_cast hnn).trans (dim_monotone.id_le n)
  have hf := hN₀ (Dim n) hlarge
  have hu := shift_unit (walk n)
  have he : 1 + family (Dim n) = relabel n (Dim n) rfl (1 + gram (walk n)) := by
    rw [map_add, map_one, family_at]
  rw [he, relabel_inv _ _ _ _ hu, oneNorm, relabel_norm] at hf
  have hineq := walk_shift_large n hn0
  linarith
