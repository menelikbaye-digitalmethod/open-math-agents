import OMAStatements.S_mo_476602

open Matrix
open scoped MatrixOrder

open OMA.S_mo_476602

private theorem oddPowerBound (r : ℕ) (hr : Odd r) (x y : ℝ) :
    (y - x) ^ (r + 1) ≤ (2 : ℝ) ^ (r + 1) * ((y ^ r - x ^ r) * (y - x)) := by
  have hr0 : r ≠ 0 := by
    obtain ⟨t, ht⟩ := hr
    omega
  wlog hxy : x ≤ y generalizing x y
  · have hs : Even (r + 1) := by
      obtain ⟨t, ht⟩ := hr
      exact ⟨t + 1, by omega⟩
    rw [← neg_sub x y, hs.neg_pow]
    convert this y x (le_of_not_ge hxy) using 1
    ring
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hc : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
  have hg : (y - x) ^ r ≤ 2 ^ (r + 1) * (y ^ r - x ^ r) := by
    by_cases hx : 0 ≤ x
    · have h0 : (y - x) ^ r ≤ y ^ r - x ^ r := by
        have h := pow_add_pow_le hd hx hr0
        rw [sub_add_cancel] at h
        linarith
      exact h0.trans (le_mul_of_one_le_left (le_trans (pow_nonneg hd _) h0) hc)
    by_cases hy : 0 ≤ y
    · have h := add_pow_le hy (neg_nonneg.mpr (le_of_not_ge hx)) r
      rw [← sub_eq_add_neg, hr.neg_pow] at h
      have hx' := pow_nonneg (neg_nonneg.mpr (le_of_not_ge hx)) r
      rw [hr.neg_pow] at hx'
      rw [← sub_eq_add_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith [pow_nonneg hy r]))
    · have h := pow_add_pow_le hd (neg_nonneg.mpr (le_of_not_ge hy)) hr0
      rw [show (y - x) + -y = -x by ring, hr.neg_pow, hr.neg_pow] at h
      have h0 : (y - x) ^ r ≤ y ^ r - x ^ r := by linarith
      exact h0.trans (le_mul_of_one_le_left (le_trans (pow_nonneg hd _) h0) hc)
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg hd

private theorem weightedPower {ι : Type} [Fintype ι] (w v : ι → ℝ) (k : ℕ) (hk : 0 < k)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, w i * v i) ^ k ≤ ((∑ i, w i) + 1) ^ k * ∑ i, w i * (v i) ^ k := by
  classical
  let q : ℝ := (∑ i, w i) + 1
  have hq : 1 ≤ q := by
    dsimp [q]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hw i)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let weights : Option ι → ℝ := fun i => (i.elim 1 w) / q
  let values : Option ι → ℝ := fun i => i.elim 0 v
  have hweights : ∀ i, 0 ≤ weights i := by
    intro i
    cases i <;> simp [weights, div_nonneg, hw, hq0.le]
  have hvalues : ∀ i, values i ∈ Set.Ici (0 : ℝ) := by
    intro i
    cases i <;> simp [values, hv]
  have htotal : ∑ i, weights i = 1 := by
    rw [Fintype.sum_option]
    simp only [weights, Option.elim_none, Option.elim_some, ← Finset.sum_div, ← add_div]
    rw [add_comm, ← show q = _ from rfl, div_self hq0.ne']
  have hJ := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := Finset.univ)
    (fun i _ => hweights i) htotal (fun i _ => hvalues i)
  have hL : (∑ i, weights i * values i) = (∑ i, w i * v i) / q := by
    rw [Fintype.sum_option]
    simp only [weights, values, Option.elim_none, Option.elim_some, mul_zero, zero_add]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hR : (∑ i, weights i * (values i) ^ k) = (∑ i, w i * (v i) ^ k) / q := by
    rw [Fintype.sum_option]
    simp only [weights, values, Option.elim_none, Option.elim_some, zero_pow hk.ne', mul_zero, zero_add]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  change (∑ i, weights i * values i) ^ k ≤ ∑ i, weights i * (values i) ^ k at hJ
  rw [hL, hR, div_pow] at hJ
  have hsum : 0 ≤ ∑ i, w i * (v i) ^ k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hv i) _)
  have hJ' := hJ.trans (div_le_self hsum hq)
  rw [div_le_iff₀ (pow_pos hq0 k)] at hJ'
  simpa [q, mul_comm] using hJ'

private theorem frobeniusInner_eq_sum {m n : Type} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : frobeniusInner X Y = ∑ i, ∑ j, X i j * Y i j := rfl

private theorem frobeniusInner_change_basis {n : Type} [Fintype n] [DecidableEq n]
    (U V X Y : Matrix n n ℝ) (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) :
    frobeniusInner (Uᵀ * X * V) (Uᵀ * Y * V) = frobeniusInner X Y := by
  simp only [frobeniusInner, transpose_mul, transpose_transpose]
  calc
    _ = trace (Uᵀ * X * (V * Vᵀ) * Yᵀ * U) := by
      congr 1
      simp only [Matrix.mul_assoc]
    _ = trace (Uᵀ * X * Yᵀ * U) := by rw [hV, Matrix.mul_one]
    _ = trace (U * (Uᵀ * X * Yᵀ)) := trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hU, Matrix.one_mul]

private theorem spectralPow {n : Type} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (r : ℕ) :
    X ^ r = (hX.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i => hX.eigenvalues i ^ r) * (hX.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  calc
    X ^ r = (Unitary.conjStarAlgAut ℝ _ hX.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hX.eigenvalues))) ^ r :=
      congrArg (fun M : Matrix n n ℝ => M ^ r) hX.spectral_theorem
    _ = _ := by
      rw [← map_pow, diagonal_pow]
      simp [Matrix.star_eq_conjTranspose]
      rfl

private theorem squareInequality {n : Type} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (k : ℕ) (hk : 0 < k) :
    frobeniusInner (Y - X) (Y - X) ^ k ≤
      ((Fintype.card n : ℝ) + 1) ^ k * 2 ^ (2 * k) *
        frobeniusInner (Y ^ (2 * k - 1) - X ^ (2 * k - 1)) (Y - X) := by
  classical
  let U : Matrix n n ℝ := hX.eigenvectorUnitary
  let V : Matrix n n ℝ := hY.eigenvectorUnitary
  let W := Uᵀ * V
  let x := hX.eigenvalues
  let y := hY.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.property)
  have hU' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.property)
  have hV : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.property)
  have hV' : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.property)
  have hW : W * Wᵀ = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose]
    calc
      _ = Uᵀ * (V * Vᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one, hU']
  have hchange (r : ℕ) :
      Uᵀ * (Y ^ r - X ^ r) * V =
        W * diagonal (fun i => y i ^ r) - diagonal (fun i => x i ^ r) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [spectralPow hY r]
      change Uᵀ * (V * diagonal (fun i => y i ^ r) * Vᵀ) * V = _
      calc
        _ = W * diagonal (fun i => y i ^ r) * (Vᵀ * V) := by
          simp only [W, Matrix.mul_assoc]
        _ = _ := by rw [hV', Matrix.mul_one]
    · rw [spectralPow hX r]
      change Uᵀ * (U * diagonal (fun i => x i ^ r) * Uᵀ) * V = _
      calc
        _ = (Uᵀ * U) * diagonal (fun i => x i ^ r) * W := by
          simp only [W, Matrix.mul_assoc]
        _ = _ := by rw [hU', Matrix.one_mul]
  have hentry (r : ℕ) (i j : n) :
      (Uᵀ * (Y ^ r - X ^ r) * V) i j = W i j * (y j ^ r - x i ^ r) := by
    rw [hchange, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  let w (ij : n × n) := W ij.1 ij.2 ^ 2
  let v (ij : n × n) := (y ij.2 - x ij.1) ^ 2
  have hWsum : ∑ ij, w ij = (Fintype.card n : ℝ) := by
    calc
      _ = frobeniusInner W W := by
        rw [Fintype.sum_prod_type, frobeniusInner_eq_sum]
        simp only [w, pow_two]
      _ = _ := by simp [frobeniusInner, hW]
  have hsum (r s : ℕ) :
      frobeniusInner (Y ^ r - X ^ r) (Y ^ s - X ^ s) =
        ∑ ij, w ij * ((y ij.2 ^ r - x ij.1 ^ r) * (y ij.2 ^ s - x ij.1 ^ s)) := by
    rw [← frobeniusInner_change_basis U V _ _ hU hV, frobeniusInner_eq_sum, Fintype.sum_prod_type]
    simp only [hentry, w]
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro j
    ring
  have hnorm : frobeniusInner (Y - X) (Y - X) = ∑ ij, w ij * v ij := by
    simpa [v, pow_two] using hsum 1 1
  have hform :
      frobeniusInner (Y ^ (2 * k - 1) - X ^ (2 * k - 1)) (Y - X) =
        ∑ ij, w ij * ((y ij.2 ^ (2 * k - 1) - x ij.1 ^ (2 * k - 1)) * (y ij.2 - x ij.1)) := by
    simpa using hsum (2 * k - 1) 1
  have hpower := weightedPower w v k hk (fun ij => sq_nonneg _) (fun ij => sq_nonneg _)
  have hr : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hscalar :
      (∑ ij, w ij * v ij ^ k) ≤ 2 ^ (2 * k) *
          frobeniusInner (Y ^ (2 * k - 1) - X ^ (2 * k - 1)) (Y - X) := by
    rw [hform, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ij _
    have h := oddPowerBound (2 * k - 1) hr (x ij.1) (y ij.2)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, pow_mul (y ij.2 - x ij.1) 2 k] at h
    rw [← mul_assoc _ (w ij), mul_comm _ (w ij), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  rw [hnorm, ← hWsum, mul_assoc]
  apply hpower.trans
  exact mul_le_mul_of_nonneg_left hscalar (by positivity)

private def dilation {m n : Type} (A : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks 0 A Aᵀ 0

private theorem dilation_transpose {m n : Type} (A : Matrix m n ℝ) :
    (dilation A)ᵀ = dilation A := by
  simp [dilation, fromBlocks_transpose]

private theorem dilation_hermitian {m n : Type} (A : Matrix m n ℝ) :
    (dilation A).IsHermitian := by
  simpa [Matrix.IsHermitian] using dilation_transpose A

private theorem dilation_sub {m n : Type} (A B : Matrix m n ℝ) :
    dilation (A - B) = dilation A - dilation B := by
  ext i j
  cases i <;> cases j <;> simp [dilation]

private theorem dilation_odd_pow {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (r : ℕ) :
    dilation A ^ (2 * r + 1) = dilation ((A * Aᵀ) ^ r * A) := by
  have hsq : dilation A ^ 2 = fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A) := by
    simp [pow_two, dilation, fromBlocks_multiply]
  have hshape :
      dilation A ^ (2 * r + 1) =
        fromBlocks 0 ((A * Aᵀ) ^ r * A) ((Aᵀ * A) ^ r * Aᵀ) 0 := by
    rw [pow_succ, pow_mul, hsq, fromBlocks_diagonal_pow]
    simp [dilation, fromBlocks_multiply]
  have hs : (dilation A ^ (2 * r + 1))ᵀ = dilation A ^ (2 * r + 1) := by
    rw [transpose_pow, dilation_transpose]
  have hbottom : ((Aᵀ * A) ^ r * Aᵀ) = (((A * Aᵀ) ^ r * A)ᵀ) := by
    ext i j
    have ht := congrFun (congrFun hs (Sum.inr i)) (Sum.inl j)
    simpa [hshape, Matrix.transpose_apply] using ht.symm
  rw [hshape, hbottom]
  rfl

private theorem frobeniusInner_dilation {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner (dilation A) (dilation B) = 2 * frobeniusInner A B := by
  simp only [frobeniusInner_eq_sum, Fintype.sum_sum_type, dilation, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add, add_zero, transpose_apply]
  rw [show (∑ i : n, ∑ j : m, A j i * B j i) = ∑ j : m, ∑ i : n, A j i * B j i from
    Finset.sum_comm, two_mul]

open scoped Matrix.Norms.Frobenius in
private theorem frobeniusNorm_sq {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = frobeniusInner A A := by
  change ‖A‖ ^ 2 = _
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), frobeniusInner_eq_sum]
  simp only [Real.norm_eq_abs, Real.rpow_two, pow_two, abs_mul_abs_self]

private theorem even_sqrt_pow {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (r : ℕ) :
    CFC.sqrt (A * Aᵀ) ^ (2 * r) = (A * Aᵀ) ^ r := by
  have hA : 0 ≤ A * Aᵀ := by
    simpa using (posSemidef_self_mul_conjTranspose A).nonneg
  rw [pow_mul, CFC.sq_sqrt _ hA]

private theorem rectangularInequality (d c k : ℕ) (hk : 2 ≤ k)
    (A B : Matrix (Fin d) (Fin c) ℝ) :
    frobeniusNorm (A - B) ^ (2 * k) ≤
      (2 * ((d : ℝ) + (c : ℝ) + 1)) ^ (2 * k) *
        frobeniusInner (CFC.sqrt (B * Bᵀ) ^ (2 * k - 2) * B -
          CFC.sqrt (A * Aᵀ) ^ (2 * k - 2) * A) (B - A) := by
  let q : ℝ := (d : ℝ) + (c : ℝ) + 1
  let P := (B * Bᵀ) ^ (k - 1) * B - (A * Aᵀ) ^ (k - 1) * A
  let D := B - A
  let R := frobeniusInner P D
  let s := frobeniusNorm (A - B)
  have hcard : ((Fintype.card (Fin d ⊕ Fin c) : ℕ) : ℝ) + 1 = q := by
    simp [q]
  have hnorm : frobeniusInner D D = s ^ 2 := by
    rw [show s = frobeniusNorm (A - B) from rfl, frobeniusNorm_sq]
    change frobeniusInner (B - A) (B - A) = frobeniusInner (A - B) (A - B)
    rw [show A - B = -(B - A) by abel]
    simp only [frobeniusInner, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hLift := squareInequality (dilation A) (dilation B)
    (dilation_hermitian A) (dilation_hermitian B) k (by omega)
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, dilation_odd_pow, dilation_odd_pow,
    ← dilation_sub, ← dilation_sub, frobeniusInner_dilation, frobeniusInner_dilation, hcard] at hLift
  change (2 * frobeniusInner D D) ^ k ≤ q ^ k * 2 ^ (2 * k) * (2 * R) at hLift
  rw [hnorm, mul_pow] at hLift
  have hq : 1 ≤ q := by
    dsimp [q]
    exact le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg c))
  have hfactor : 0 < q ^ k * 2 ^ (2 * k) := by positivity
  have hR : 0 ≤ R := by
    have hprod := (by positivity : 0 ≤ (2 : ℝ) ^ k * (s ^ 2) ^ k).trans hLift
    have htwoR := nonneg_of_mul_nonneg_right hprod hfactor
    linarith
  have htwo : (2 : ℝ) ≤ 2 ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 1 ≤ k)
  have hclean : (s ^ 2) ^ k ≤ q ^ k * 2 ^ (2 * k) * R := by
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
    calc
      _ = 2 * (s ^ 2) ^ k := by ring
      _ ≤ 2 ^ k * (s ^ 2) ^ k := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ ≤ q ^ k * 2 ^ (2 * k) * (2 * R) := hLift
      _ = _ := by ring
  rw [show 2 * k - 2 = 2 * (k - 1) by omega, even_sqrt_pow, even_sqrt_pow]
  change s ^ (2 * k) ≤ (2 * q) ^ (2 * k) * R
  rw [pow_mul s 2 k, mul_pow]
  refine hclean.trans (mul_le_mul_of_nonneg_right ?_ hR)
  rw [mul_comm (q ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_476602.main := by
  intro d c
  refine ⟨2 * ((d : ℝ) + (c : ℝ) + 1), by positivity, ?_⟩
  intro p hp he A B
  obtain ⟨k, rfl⟩ := he
  have hk : 2 ≤ k := by omega
  rw [← two_mul k]
  exact rectangularInequality d c k hk A B
