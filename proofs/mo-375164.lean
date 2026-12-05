import OMAStatements.S_mo_375164
import Mathlib

namespace OMA.P_mo_375164

open OMA.S_mo_375164 Matrix

private lemma det_ne_zero_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (h : IsUnit M) : M.det ≠ 0 :=
  (h.map detMonoidHom).ne_zero

private lemma isUnit_of_det_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (h : M.det ≠ 0) : IsUnit M := by
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  exact isUnit_iff_exists_inv.mpr ⟨M⁻¹, mul_nonsing_inv M hd⟩

private lemma mul_inv_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (h : IsUnit M) : M * M⁻¹ = 1 :=
  mul_nonsing_inv M (h.map detMonoidHom)

private lemma inv_mul_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (h : IsUnit M) : M⁻¹ * M = 1 :=
  nonsing_inv_mul M (h.map detMonoidHom)

private lemma isUnit_inv_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (h : IsUnit M) : IsUnit M⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨M, inv_mul_of_isUnit h⟩

private lemma isUnit_smul {α : Type*} [Fintype α] [DecidableEq α]
    {c : ℂ} (hc : c ≠ 0) {M : Matrix α α ℂ} (hM : IsUnit M) : IsUnit (c • M) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • M⁻¹, by
    rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      mul_inv_of_isUnit hM]⟩

private lemma smul_fromBlocks {m n : ℕ} (c : ℂ)
    (A B C D : Matrix (Fin m) (Fin n) ℂ) :
    c • fromBlocks A B C D = fromBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext (i | i) (j | j) <;> simp

/-- The `2n × 2n` block matrix associated with `(A, B, C, D)`. -/
private noncomputable def M0 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks B⁻¹ (-(B⁻¹ * A)) (D * B⁻¹) (C - D * B⁻¹ * A)

/-- Explicit two-sided inverse of `M0 A B C D` when `B, C` are invertible. -/
private noncomputable def M0Inv {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (B - A * C⁻¹ * D) (A * C⁻¹) (-(C⁻¹ * D)) C⁻¹

private lemma M0_mul_M0Inv {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (hB : IsUnit B) (hC : IsUnit C) :
    M0 A B C D * M0Inv A B C D = 1 := by
  have hBB : B⁻¹ * B = 1 := inv_mul_of_isUnit hB
  have hCC : C * C⁻¹ = 1 := mul_inv_of_isUnit hC
  simp only [M0, M0Inv, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp only [mul_sub, mul_neg, neg_mul, mul_assoc, hBB]
    abel
  · simp only [neg_mul, mul_assoc]
    abel
  · have h1 : D * B⁻¹ * (B - A * C⁻¹ * D) = D - D * B⁻¹ * A * C⁻¹ * D := by
      rw [mul_sub, mul_assoc D B⁻¹ B, hBB, mul_one]
      simp only [mul_assoc]
    have h2 : (C - D * B⁻¹ * A) * -(C⁻¹ * D) = -(D - D * B⁻¹ * A * C⁻¹ * D) := by
      rw [mul_neg, sub_mul, ← mul_assoc C, hCC, one_mul]
      simp only [mul_assoc]
    rw [h1, h2, add_neg_cancel]
  · have h1 : (C - D * B⁻¹ * A) * C⁻¹ = 1 - D * B⁻¹ * A * C⁻¹ := by
      rw [sub_mul, hCC]
    rw [h1]
    simp only [mul_assoc]
    abel

private lemma M0Inv_mul_M0 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (hB : IsUnit B) (hC : IsUnit C) :
    M0Inv A B C D * M0 A B C D = 1 := by
  have hBB : B * B⁻¹ = 1 := mul_inv_of_isUnit hB
  have hCC : C⁻¹ * C = 1 := inv_mul_of_isUnit hC
  simp only [M0, M0Inv, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · have h1 : (B - A * C⁻¹ * D) * B⁻¹ = 1 - A * C⁻¹ * D * B⁻¹ := by
      rw [sub_mul, hBB]
    rw [h1]
    simp only [mul_assoc]
    abel
  · have h1 : (B - A * C⁻¹ * D) * -(B⁻¹ * A) = -(A - A * C⁻¹ * D * B⁻¹ * A) := by
      rw [mul_neg, sub_mul, ← mul_assoc B, hBB, one_mul]
      simp only [mul_assoc]
    have h2 : A * C⁻¹ * (C - D * B⁻¹ * A) = A - A * C⁻¹ * D * B⁻¹ * A := by
      rw [mul_sub, mul_assoc A C⁻¹ C, hCC, mul_one]
      simp only [mul_assoc]
    rw [h1, h2, neg_add_cancel]
  · simp only [neg_mul, mul_assoc]
    abel
  · have h1 : C⁻¹ * (C - D * B⁻¹ * A) = 1 - C⁻¹ * D * B⁻¹ * A := by
      rw [mul_sub, hCC]
      simp only [mul_assoc]
    rw [h1]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    abel

/-- Key algebraic equivalence: for `N = M0 * T` with `T = fromBlocks U1 U2 U3 U4` and `X` in the
domain of `mobius A B C D`, the linear equation `f(X) (R X + S) = P X + Q` is equivalent to
`U1 * X + U2 = X * (U3 * X + U4)`. -/
private lemma linear_eq_iff_block_preserve {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B) (hC : IsUnit C)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : InDomain A B C D X)
    (U1 U2 U3 U4 : Matrix (Fin n) (Fin n) ℂ) :
    let N := M0 A B C D * fromBlocks U1 U2 U3 U4
    let P := N.toBlocks₁₁
    let Q := N.toBlocks₁₂
    let R := N.toBlocks₂₁
    let S := N.toBlocks₂₂
    mobius A B C D X * (R * X + S) = P * X + Q ↔
      U1 * X + U2 = X * (U3 * X + U4) := by
  intro N P Q R S
  let Ux := D * B⁻¹ * (X - A) + C
  let Z := mobius A B C D X
  have hUx : IsUnit Ux := hX
  have hZ_Ux : Z * Ux = B⁻¹ * (X - A) := by
    change B⁻¹ * (X - A) * Ux⁻¹ * Ux = B⁻¹ * (X - A)
    rw [mul_assoc, inv_mul_of_isUnit hUx, mul_one]
  have hP : P = B⁻¹ * U1 + -(B⁻¹ * A) * U3 := by
    simp only [P, N, M0, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
  have hQ : Q = B⁻¹ * U2 + -(B⁻¹ * A) * U4 := by
    simp only [Q, N, M0, fromBlocks_multiply, toBlocks_fromBlocks₁₂]
  have hR : R = D * B⁻¹ * U1 + (C - D * B⁻¹ * A) * U3 := by
    simp only [R, N, M0, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
  have hS : S = D * B⁻¹ * U2 + (C - D * B⁻¹ * A) * U4 := by
    simp only [S, N, M0, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
  let V1 := U1 * X + U2
  let V2 := U3 * X + U4
  let Δ := V1 - X * V2
  have hPXQ : P * X + Q = B⁻¹ * Δ + Z * Ux * V2 := by
    rw [hP, hQ, hZ_Ux]
    simp only [Δ, V1, V2, add_mul, mul_add, mul_sub, sub_mul,
      neg_mul, mul_assoc]
    abel
  have hRXS : R * X + S = D * B⁻¹ * Δ + Ux * V2 := by
    rw [hR, hS]
    simp only [Δ, V1, V2, Ux, add_mul, mul_add, mul_sub, sub_mul,
      mul_assoc]
    abel
  have hdiff : Z * (R * X + S) - (P * X + Q) = (Z * D - 1) * B⁻¹ * Δ := by
    rw [hRXS, hPXQ]
    simp only [mul_add, sub_mul, one_mul, mul_assoc]
    abel
  have h1DZ : 1 - D * Z = C * Ux⁻¹ := by
    have h1 : D * Z * Ux = D * B⁻¹ * (X - A) := by
      rw [mul_assoc, hZ_Ux, mul_assoc]
    calc 1 - D * Z = (Ux - D * B⁻¹ * (X - A)) * Ux⁻¹ := by
            rw [sub_mul, mul_inv_of_isUnit hUx, ← h1, mul_assoc,
              mul_inv_of_isUnit hUx, mul_one]
      _ = C * Ux⁻¹ := by simp [Ux]
  have hinv_ZD : (1 + Z * Ux * C⁻¹ * D) * (1 - Z * D) = 1 := by
    have hmid : D * (1 - Z * D) = C * Ux⁻¹ * D := by
      calc D * (1 - Z * D) = D - D * Z * D := by
              rw [mul_sub, mul_one, mul_assoc]
        _ = (1 - D * Z) * D := by rw [sub_mul, one_mul]
        _ = C * Ux⁻¹ * D := by rw [h1DZ]
    calc (1 + Z * Ux * C⁻¹ * D) * (1 - Z * D)
        = (1 - Z * D) + Z * Ux * C⁻¹ * (D * (1 - Z * D)) := by
            simp only [add_mul, one_mul, mul_assoc]
      _ = (1 - Z * D) + Z * Ux * C⁻¹ * (C * Ux⁻¹ * D) := by rw [hmid]
      _ = (1 - Z * D) + Z * D := by
            congr 1
            calc Z * Ux * C⁻¹ * (C * Ux⁻¹ * D)
                = Z * (Ux * ((C⁻¹ * C) * Ux⁻¹)) * D := by simp only [mul_assoc]
              _ = Z * (Ux * Ux⁻¹) * D := by rw [inv_mul_of_isUnit hC, one_mul]
              _ = Z * D := by rw [mul_inv_of_isUnit hUx, mul_one]
      _ = 1 := by abel
  constructor
  · intro heq
    have h0 : (Z * D - 1) * B⁻¹ * Δ = 0 := by rw [← hdiff, heq, sub_self]
    have h1 : (1 - Z * D) * (B⁻¹ * Δ) = 0 := by
      have : -((Z * D - 1) * B⁻¹ * Δ) = 0 := by rw [h0, neg_zero]
      simpa only [← neg_mul, neg_sub, mul_assoc] using this
    have h2 : B⁻¹ * Δ = 0 := by
      have := congrArg ((1 + Z * Ux * C⁻¹ * D) * ·) h1
      rw [← mul_assoc, hinv_ZD, one_mul, mul_zero] at this
      exact this
    have h3 : Δ = 0 := by
      have := congrArg (B * ·) h2
      rw [← mul_assoc, mul_inv_of_isUnit hB, one_mul, mul_zero] at this
      exact this
    exact sub_eq_zero.mp h3
  · intro hΔ
    have hΔ0 : Δ = 0 := sub_eq_zero.mpr hΔ
    have h0 : Z * (R * X + S) - (P * X + Q) = 0 := by rw [hdiff, hΔ0, mul_zero]
    exact sub_eq_zero.mp h0

/-- Polynomial evaluation of `det (A + t • B)` as a univariate polynomial in `t`. -/
private lemma det_add_smul_eq_eval {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    ∃ p : Polynomial ℂ, ∀ t : ℂ, (A + t • B).det = p.eval t := by
  let M : Matrix α α (Polynomial ℂ) :=
    of fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)
  refine ⟨M.det, fun t => ?_⟩
  have hmap : M.map (Polynomial.evalRingHom t) = A + t • B := by
    ext i j
    simp [M]; ring
  rw [← hmap]
  change ((Polynomial.evalRingHom t).mapMatrix M).det = Polynomial.evalRingHom t M.det
  exact (RingHom.map_det (Polynomial.evalRingHom t) M).symm

/-- Given a finite family of matrices `C_i, D_i` with each `C_i` invertible, there exists `t ≠ 0`
in `ℂ` such that every `C_i + t • D_i` is invertible. -/
private lemma exists_ne_zero_forall_isUnit {ι : Type*} [Fintype ι]
    {α : Type*} [Fintype α] [DecidableEq α]
    (C D : ι → Matrix α α ℂ) (hC : ∀ i, IsUnit (C i)) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ i, IsUnit (C i + t • D i) := by
  have hpoly : ∀ i : ι, ∃ p : Polynomial ℂ, ∀ t : ℂ, (C i + t • D i).det = p.eval t :=
    fun i => det_add_smul_eq_eval (C i) (D i)
  choose p hp using hpoly
  let P : Polynomial ℂ := Polynomial.X * ∏ i : ι, p i
  have hP_ne0 : P ≠ 0 := by
    apply mul_ne_zero Polynomial.X_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have hdet := hp i 0
    rw [zero_smul, add_zero, h0, Polynomial.eval_zero] at hdet
    exact det_ne_zero_of_isUnit (hC i) hdet
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have ht_ne : P.eval t ≠ 0 := by
    intro h0
    apply ht.2
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
    exact h0
  simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at ht_ne
  refine ⟨t, left_ne_zero_of_mul ht_ne, fun i => ?_⟩
  apply isUnit_of_det_ne_zero
  rw [hp i t]
  have hprod_ne : (∏ j : ι, (p j).eval t) ≠ 0 := right_ne_zero_of_mul ht_ne
  exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)

/-- The canonical reference matrices `M_0 = 0, M_1 = 1, M_2 = -1, M_3 = diag(0,...,n-1), M_4 = J`. -/
private def refMat {n : ℕ} (k : Fin (minPoints n)) : Matrix (Fin n) (Fin n) ℂ :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => diagonal (fun i : Fin n => (i.val : ℂ))
  | _ => of fun _ _ => (1 : ℂ)

/-- Any `2n × 2n` block matrix `T = fromBlocks U1 U2 U3 U4` preserving all `minPoints n`
reference matrices `refMat k` is a scalar multiple of the identity `c • 1`. -/
private lemma block_preserve_refMat_imp_scalar {n : ℕ} (hn : 1 ≤ n)
    (U1 U2 U3 U4 : Matrix (Fin n) (Fin n) ℂ)
    (hpres : ∀ k : Fin (minPoints n), U1 * refMat k + U2 = refMat k * (U3 * refMat k + U4)) :
    ∃ c : ℂ, fromBlocks U1 U2 U3 U4 = c • 1 := by
  have hk0 : 0 < minPoints n := by unfold minPoints; split_ifs <;> omega
  have hk1 : 1 < minPoints n := by unfold minPoints; split_ifs <;> omega
  have hk2 : 2 < minPoints n := by unfold minPoints; split_ifs <;> omega
  have h0 := hpres ⟨0, hk0⟩
  have h1 := hpres ⟨1, hk1⟩
  have h2 := hpres ⟨2, hk2⟩
  simp only [refMat, mul_zero, zero_add, zero_mul] at h0
  simp only [refMat, mul_one, one_mul, h0, add_zero] at h1
  simp only [refMat, mul_neg, neg_mul, mul_one, one_mul, h0, add_zero,
    neg_add_rev, neg_neg] at h2
  have hU3 : U3 = 0 := by
    have hsum : U1 + (-U1) = (U3 + U4) + (-U4 + U3) := congrArg₂ (· + ·) h1 h2
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
    linear_combination -hij / 2
  have hU14 : U1 = U4 := by rw [h1, hU3, zero_add]
  have hU1_scalar : ∃ c : ℂ, U1 = c • 1 := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨U1 0 0, ?_⟩
      ext i j
      fin_cases i; fin_cases j
      simp
    · have hk3 : 3 < minPoints n := by unfold minPoints; simp [hn1]
      have hk4 : 4 < minPoints n := by unfold minPoints; simp [hn1]
      have h3 := hpres ⟨3, hk3⟩
      have h4 := hpres ⟨4, hk4⟩
      simp only [refMat, h0, hU3, zero_mul, zero_add, add_zero, ← hU14] at h3 h4
      have hdiag : ∀ i j : Fin n, i ≠ j → U1 i j = 0 := by
        intro i j hij
        have hij_entry := congrFun (congrFun h3 i) j
        simp only [mul_diagonal, diagonal_mul] at hij_entry
        have hne : (j.val : ℂ) - (i.val : ℂ) ≠ 0 := by
          intro hsub
          have hval : (j.val : ℂ) = (i.val : ℂ) := sub_eq_zero.mp hsub
          exact hij (Fin.ext (Nat.cast_injective hval).symm)
        have hmul : U1 i j * ((j.val : ℂ) - (i.val : ℂ)) = 0 := by linear_combination hij_entry
        exact (mul_eq_zero.mp hmul).resolve_right hne
      have hconst : ∀ i j : Fin n, U1 i i = U1 j j := by
        intro i j
        have hij_entry := congrFun (congrFun h4 i) j
        simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, one_mul] at hij_entry
        have hL : (∑ k : Fin n, U1 i k) = U1 i i := by
          rw [Finset.sum_eq_single i]
          · intro k _ hki; exact hdiag i k hki.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : (∑ k : Fin n, U1 k j) = U1 j j := by
          rw [Finset.sum_eq_single j]
          · intro k _ hkj; exact hdiag k j hkj
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR] at hij_entry
        exact hij_entry
      let i0 : Fin n := ⟨0, by omega⟩
      refine ⟨U1 i0 i0, ?_⟩
      ext i j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hconst i i0]
      · simp [hij, hdiag i j hij]
  obtain ⟨c, hc⟩ := hU1_scalar
  refine ⟨c, ?_⟩
  rw [h0, hU3, ← hU14, hc, ← fromBlocks_one, smul_fromBlocks]
  simp

/-- Helper: conjugation of preservation under affine transform `X = A + ε • (B * M)`. -/
private lemma block_preserve_affine_iff {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B)
    (ε : ℂ) (hε : ε ≠ 0) (M : Matrix (Fin n) (Fin n) ℂ)
    (T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    let G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks (ε • B) A 0 1
    let Ginv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fromBlocks (ε⁻¹ • B⁻¹) (-(ε⁻¹ • (B⁻¹ * A))) 0 1
    let T' := Ginv * T * G
    let X := A + ε • (B * M)
    T.toBlocks₁₁ * X + T.toBlocks₁₂ = X * (T.toBlocks₂₁ * X + T.toBlocks₂₂) ↔
      T'.toBlocks₁₁ * M + T'.toBlocks₁₂ = M * (T'.toBlocks₂₁ * M + T'.toBlocks₂₂) := by
  intro G Ginv T' X
  have hGGinv : G * Ginv = 1 := by
    simp only [G, Ginv, fromBlocks_multiply, ← fromBlocks_one, mul_zero,
      zero_mul, add_zero, zero_add, mul_one]
    congr 1
    · rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε, one_smul,
        mul_inv_of_isUnit hB]
    · rw [mul_neg, smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε,
        one_smul, ← mul_assoc, mul_inv_of_isUnit hB, one_mul, neg_add_cancel]
  let P1 := T.toBlocks₁₁ * X + T.toBlocks₁₂
  let P2 := T.toBlocks₂₁ * X + T.toBlocks₂₂
  let Q1 := T'.toBlocks₁₁ * M + T'.toBlocks₁₂
  let Q2 := T'.toBlocks₂₁ * M + T'.toBlocks₂₂
  let bX : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks X 0 1 0
  let bM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks M 0 1 0
  have hT_eq : T = fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ :=
    (fromBlocks_toBlocks T).symm
  have hT'_eq : T' = fromBlocks T'.toBlocks₁₁ T'.toBlocks₁₂ T'.toBlocks₂₁ T'.toBlocks₂₂ :=
    (fromBlocks_toBlocks T').symm
  have hprod : T * bX = G * (T' * bM) := by
    have hGM : G * bM = bX := by
      simp only [G, bM, bX, X, fromBlocks_multiply, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, smul_mul]
      congr 1; abel
    rw [← hGM, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [T', ← mul_assoc, hGGinv, one_mul]
  have hLHS : T * bX = fromBlocks P1 0 P2 0 := by
    conv_lhs => rw [hT_eq]
    simp [bX, fromBlocks_multiply, P1, P2]
  have hRHS : G * (T' * bM) = fromBlocks ((ε • B) * Q1 + A * Q2) 0 Q2 0 := by
    have h1 : T' * bM = fromBlocks Q1 0 Q2 0 := by
      conv_lhs => rw [hT'_eq]
      simp [bM, fromBlocks_multiply, Q1, Q2]
    rw [h1]
    simp [G, fromBlocks_multiply]
  rw [hLHS, hRHS] at hprod
  have hP1 : P1 = (ε • B) * Q1 + A * Q2 := by
    have := congrArg Matrix.toBlocks₁₁ hprod; simpa using this
  have hP2 : P2 = Q2 := by
    have := congrArg Matrix.toBlocks₂₁ hprod; simpa using this
  have hsub : P1 - X * P2 = (ε • B) * (Q1 - M * Q2) := by
    rw [hP1, hP2]
    simp only [X, add_mul, mul_sub, smul_mul, mul_assoc]
    abel
  constructor
  · intro h
    have h0 : (ε • B) * (Q1 - M * Q2) = 0 := by rw [← hsub]; exact sub_eq_zero.mpr h
    have h1 := congrArg ((ε⁻¹ • B⁻¹) * ·) h0
    rw [← mul_assoc, smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hε, one_smul, inv_mul_of_isUnit hB, one_mul, mul_zero] at h1
    exact sub_eq_zero.mp h1
  · intro h
    have h0 : P1 - X * P2 = 0 := by rw [hsub, sub_eq_zero.mpr h, mul_zero]
    exact sub_eq_zero.mp h0

/-- For any `n ≥ 2` and any 4 matrices `X 0, X 1, X 2, X 3 ∈ ℂ^{n × n}`, there exists a non-scalar
`2n × 2n` matrix `T` preserving all four `X i`. -/
private lemma exists_nonscalar_preserve_four {n : ℕ} (hn : 2 ≤ n)
    (X : Fin 4 → Matrix (Fin n) (Fin n) ℂ) :
    ∃ T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
      (∀ c : ℂ, T ≠ c • 1) ∧
      ∀ i : Fin 4, T.toBlocks₁₁ * X i + T.toBlocks₁₂ = X i * (T.toBlocks₂₁ * X i + T.toBlocks₂₂) := by
  let idx0 : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) := (Sum.inl ⟨0, by omega⟩, Sum.inl ⟨0, by omega⟩)
  let J := {p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) // p ≠ idx0}
  let I := Fin 4 × Fin n × Fin n
  let Ebasis (j : J) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    single j.val.1 j.val.2 1
  let matL (Y : Fin 4 → Matrix (Fin n) (Fin n) ℂ) : Matrix I J ℂ :=
    of fun ⟨k, r, s⟩ j =>
      ((Ebasis j).toBlocks₁₁ * Y k + (Ebasis j).toBlocks₁₂ -
        Y k * ((Ebasis j).toBlocks₂₁ * Y k + (Ebasis j).toBlocks₂₂)) r s
  let buildT (v : J → ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    of fun a b => if h : (a, b) = idx0 then 0 else v ⟨(a, b), h⟩
  have hmulVec_eq : ∀ (Y : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (v : J → ℂ),
      (matL Y).mulVec v = 0 ↔
        ∀ k : Fin 4, (buildT v).toBlocks₁₁ * Y k + (buildT v).toBlocks₁₂ =
          Y k * ((buildT v).toBlocks₂₁ * Y k + (buildT v).toBlocks₂₂) := by
    intro Y v
    have hT_sum : buildT v = ∑ j : J, v j • Ebasis j := by
      ext a b
      simp only [buildT, Ebasis, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.of_apply]
      by_cases h : (a, b) = idx0
      · rw [dif_pos h]
        symm; apply Finset.sum_eq_zero; intro j _
        have hne : ¬ (j.val.1 = a ∧ j.val.2 = b) := by
          rintro ⟨h1, h2⟩
          exact j.property (Prod.ext (h1.trans (congrArg Prod.fst h)) (h2.trans (congrArg Prod.snd h)))
        simp [hne]
      · rw [dif_neg h]
        let j0 : J := ⟨(a, b), h⟩
        rw [Finset.sum_eq_single j0]
        · simp [j0]
        · intro j _ hne
          have : ¬ (j.val.1 = a ∧ j.val.2 = b) := by
            rintro ⟨h1, h2⟩; exact hne (Subtype.ext (Prod.ext h1 h2))
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h11_sum : (buildT v).toBlocks₁₁ = ∑ j : J, v j • (Ebasis j).toBlocks₁₁ := by
      ext a b; rw [hT_sum]
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    have h12_sum : (buildT v).toBlocks₁₂ = ∑ j : J, v j • (Ebasis j).toBlocks₁₂ := by
      ext a b; rw [hT_sum]
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    have h21_sum : (buildT v).toBlocks₂₁ = ∑ j : J, v j • (Ebasis j).toBlocks₂₁ := by
      ext a b; rw [hT_sum]
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    have h22_sum : (buildT v).toBlocks₂₂ = ∑ j : J, v j • (Ebasis j).toBlocks₂₂ := by
      ext a b; rw [hT_sum]
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    have hlin : ∀ k r s,
        ((buildT v).toBlocks₁₁ * Y k + (buildT v).toBlocks₁₂ -
          Y k * ((buildT v).toBlocks₂₁ * Y k + (buildT v).toBlocks₂₂)) r s =
        (matL Y).mulVec v (k, r, s) := by
      intro k r s
      have hmat : (buildT v).toBlocks₁₁ * Y k + (buildT v).toBlocks₁₂ -
            Y k * ((buildT v).toBlocks₂₁ * Y k + (buildT v).toBlocks₂₂) =
          ∑ j : J, v j • ((Ebasis j).toBlocks₁₁ * Y k + (Ebasis j).toBlocks₁₂ -
            Y k * ((Ebasis j).toBlocks₂₁ * Y k + (Ebasis j).toBlocks₂₂)) := by
        rw [h11_sum, h12_sum, h21_sum, h22_sum]
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, smul_add, smul_sub,
          mul_add, Matrix.mul_smul]
      rw [hmat]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct,
        matL, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro j _; ring
    constructor
    · intro h0 k
      apply sub_eq_zero.mp
      ext r s
      rw [hlin k r s, h0]; rfl
    · intro hall
      ext ⟨k, r, s⟩
      rw [← hlin k r s, hall k, sub_self]; rfl
  -- Step 1: Generic 4-tuple has a nonzero kernel vector
  have hker_generic : ∀ Y : Fin 4 → Matrix (Fin n) (Fin n) ℂ,
      IsUnit (Y 0 - Y 1) → IsUnit (Y 2 - Y 0) → IsUnit (Y 2 - Y 1) → IsUnit (Y 3 - Y 0) →
      ∃ v : J → ℂ, v ≠ 0 ∧ (matL Y).mulVec v = 0 := by
    intro Y h01 h20 h21 h30
    let D01 := Y 0 - Y 1
    let C0 := D01⁻¹ * (Y 2 - Y 1)
    let C1 := D01⁻¹ * (Y 0 - Y 2)
    have h02 : IsUnit (Y 0 - Y 2) := by
      have : Y 0 - Y 2 = -(Y 2 - Y 0) := by abel
      rw [this]; exact h20.neg
    have hC0 : IsUnit C0 := (isUnit_inv_of_isUnit h01).mul h21
    have hC1 : IsUnit C1 := (isUnit_inv_of_isUnit h01).mul h02
    have hC01_add : C0 + C1 = 1 := by
      dsimp [C0, C1]
      rw [← mul_add]
      have h1 : (Y 2 - Y 1) + (Y 0 - Y 2) = D01 := by dsimp [D01]; abel
      rw [h1, inv_mul_of_isUnit h01]
    have hXC_add : Y 0 * C0 + Y 1 * C1 = Y 2 := by
      have hC1_eq : C1 = 1 - C0 := by rw [← hC01_add]; abel
      rw [hC1_eq, mul_sub, mul_one]
      have h1 : Y 0 * C0 + (Y 1 - Y 1 * C0) = D01 * C0 + Y 1 := by
        dsimp [D01]; rw [sub_mul]; abel
      rw [h1]
      dsimp [C0]
      rw [← mul_assoc, mul_inv_of_isUnit h01, one_mul]
      abel
    let G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fromBlocks (Y 0 * C0) (Y 1 * C1) C0 C1
    let Ginv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fromBlocks (C0⁻¹ * D01⁻¹) (-(C0⁻¹ * D01⁻¹ * Y 1))
        (-(C1⁻¹ * D01⁻¹)) (C1⁻¹ * D01⁻¹ * Y 0)
    have hGinvG : Ginv * G = 1 := by
      simp only [G, Ginv, fromBlocks_multiply, ← fromBlocks_one, neg_mul,
        mul_assoc]
      congr 1
      · have : C0⁻¹ * (D01⁻¹ * (Y 0 * C0)) + -(C0⁻¹ * (D01⁻¹ * (Y 1 * C0))) =
            C0⁻¹ * (D01⁻¹ * (D01 * C0)) := by
          simp only [D01, sub_mul, mul_sub]; abel
        rw [this, ← mul_assoc D01⁻¹, inv_mul_of_isUnit h01, one_mul,
          inv_mul_of_isUnit hC0]
      · abel
      · abel
      · have : -(C1⁻¹ * (D01⁻¹ * (Y 1 * C1))) + C1⁻¹ * (D01⁻¹ * (Y 0 * C1)) =
            C1⁻¹ * (D01⁻¹ * (D01 * C1)) := by
          simp only [D01, sub_mul, mul_sub]; abel
        rw [this, ← mul_assoc D01⁻¹, inv_mul_of_isUnit h01, one_mul,
          inv_mul_of_isUnit hC1]
    have hGGinv : G * Ginv = 1 := by
      have hunit : IsUnit G := isUnit_iff_exists_inv'.mpr ⟨Ginv, hGinvG⟩
      have hGinv_eq : Ginv = G⁻¹ := by
        calc Ginv = Ginv * (G * G⁻¹) := by rw [mul_inv_of_isUnit hunit, mul_one]
          _ = (Ginv * G) * G⁻¹ := (mul_assoc _ _ _).symm
          _ = G⁻¹ := by rw [hGinvG, one_mul]
      rw [hGinv_eq, mul_inv_of_isUnit hunit]
    let A3 := C0⁻¹ * D01⁻¹ * (Y 3 - Y 1)
    let B3 := C1⁻¹ * D01⁻¹ * (Y 0 - Y 3)
    have h03 : IsUnit (Y 0 - Y 3) := by
      have : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
      rw [this]; exact h30.neg
    have hB3 : IsUnit B3 := ((isUnit_inv_of_isUnit hC1).mul (isUnit_inv_of_isUnit h01)).mul h03
    let W4 := A3 * B3⁻¹
    have hex_U0 : ∃ U0 : Matrix (Fin n) (Fin n) ℂ, (∀ c : ℂ, U0 ≠ c • 1) ∧ U0 * W4 = W4 * U0 := by
      by_cases hsc : ∃ c : ℂ, W4 = c • 1
      · rcases hsc with ⟨c, hc⟩
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        refine ⟨single i0 i0 1, ?_, by rw [hc]; simp⟩
        intro d hd
        have h0 := congrFun (congrFun hd i0) i0
        have h1 := congrFun (congrFun hd i1) i1
        simp [i0, i1] at h0 h1
        rw [← h1] at h0; norm_num at h0
      · push Not at hsc
        exact ⟨W4, hsc, rfl⟩
    obtain ⟨U0, hU0_ns, hU0_comm⟩ := hex_U0
    let T0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      G * fromBlocks U0 0 0 U0 * Ginv
    have hT0_pres : ∀ k : Fin 4,
        T0.toBlocks₁₁ * Y k + T0.toBlocks₁₂ = Y k * (T0.toBlocks₂₁ * Y k + T0.toBlocks₂₂) := by
      have hcheck : ∀ (Z K : Matrix (Fin n) (Fin n) ℂ),
          T0 * (fromBlocks Z 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (Z * K) 0 K 0 →
          T0.toBlocks₁₁ * Z + T0.toBlocks₁₂ = Z * (T0.toBlocks₂₁ * Z + T0.toBlocks₂₂) := by
        intro Z K h
        have h1 : T0 * (fromBlocks Z 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (T0.toBlocks₁₁ * Z + T0.toBlocks₁₂) 0
              (T0.toBlocks₂₁ * Z + T0.toBlocks₂₂) 0 := by
          conv_lhs => rw [← fromBlocks_toBlocks T0]
          simp [fromBlocks_multiply]
        rw [h1] at h
        have htop := congrArg Matrix.toBlocks₁₁ h
        have hbot := congrArg Matrix.toBlocks₂₁ h
        simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁] at htop hbot
        rw [htop, hbot]
      intro k
      fin_cases k
      · apply hcheck (Y 0) (C0 * U0 * C0⁻¹)
        have hGY0 : G * (fromBlocks C0⁻¹ 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (Y 0) 0 1 0 := by
          simp [G, fromBlocks_multiply, mul_assoc, mul_inv_of_isUnit hC0]
        calc T0 * (fromBlocks (Y 0) 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
            = G * fromBlocks U0 0 0 U0 *
                (Ginv * (G * (fromBlocks C0⁻¹ 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))) := by
                rw [hGY0]; simp only [T0, mul_assoc]
          _ = G * (fromBlocks U0 0 0 U0 *
                (fromBlocks C0⁻¹ 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) := by
                rw [← mul_assoc Ginv, hGinvG, one_mul, mul_assoc]
          _ = fromBlocks (Y 0 * (C0 * U0 * C0⁻¹)) 0 (C0 * U0 * C0⁻¹) 0 := by
                simp [G, fromBlocks_multiply, mul_assoc]
      · apply hcheck (Y 1) (C1 * U0 * C1⁻¹)
        have hGY1 : G * (fromBlocks 0 0 C1⁻¹ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (Y 1) 0 1 0 := by
          simp [G, fromBlocks_multiply, mul_assoc, mul_inv_of_isUnit hC1]
        calc T0 * (fromBlocks (Y 1) 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
            = G * fromBlocks U0 0 0 U0 *
                (Ginv * (G * (fromBlocks 0 0 C1⁻¹ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))) := by
                rw [hGY1]; simp only [T0, mul_assoc]
          _ = G * (fromBlocks U0 0 0 U0 *
                (fromBlocks 0 0 C1⁻¹ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) := by
                rw [← mul_assoc Ginv, hGinvG, one_mul, mul_assoc]
          _ = fromBlocks (Y 1 * (C1 * U0 * C1⁻¹)) 0 (C1 * U0 * C1⁻¹) 0 := by
                simp [G, fromBlocks_multiply, mul_assoc]
      · apply hcheck (Y 2) U0
        have hGY2 : G * (fromBlocks 1 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (Y 2) 0 1 0 := by
          simp [G, fromBlocks_multiply, hXC_add, hC01_add]
        calc T0 * (fromBlocks (Y 2) 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
            = G * fromBlocks U0 0 0 U0 *
                (Ginv * (G * (fromBlocks 1 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))) := by
                rw [hGY2]; simp only [T0, mul_assoc]
          _ = G * (fromBlocks U0 0 0 U0 *
                (fromBlocks 1 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) := by
                rw [← mul_assoc Ginv, hGinvG, one_mul, mul_assoc]
          _ = fromBlocks (Y 2 * U0) 0 U0 0 := by
                simp only [G, fromBlocks_multiply, mul_zero,
                  add_zero, zero_add, mul_one]
                congr 1
                · rw [← add_mul, hXC_add]
                · rw [← add_mul, hC01_add, one_mul]
      · apply hcheck (Y 3) (B3⁻¹ * U0 * B3)
        have hGinvY3 : Ginv * (fromBlocks (Y 3) 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks A3 0 B3 0 := by
          simp only [Ginv, A3, B3, fromBlocks_multiply, mul_zero,
            add_zero, mul_one, neg_mul, mul_sub, mul_assoc]
          congr 1; abel
        have hGY3 : G * (fromBlocks A3 0 B3 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (Y 3) 0 1 0 := by
          rw [← hGinvY3, ← mul_assoc, hGGinv, one_mul]
        have hA3 : A3 = W4 * B3 := by
          dsimp [W4]; rw [mul_assoc, inv_mul_of_isUnit hB3, mul_one]
        have hcomm : U0 * A3 = A3 * (B3⁻¹ * U0 * B3) := by
          calc U0 * A3 = U0 * (W4 * B3) := by rw [hA3]
            _ = (U0 * W4) * B3 := (mul_assoc _ _ _).symm
            _ = (W4 * U0) * B3 := by rw [hU0_comm]
            _ = (A3 * B3⁻¹) * U0 * B3 := rfl
            _ = A3 * (B3⁻¹ * U0 * B3) := by simp only [mul_assoc]
        have hB3_comm : U0 * B3 = B3 * (B3⁻¹ * U0 * B3) := by
          simp only [← mul_assoc, mul_inv_of_isUnit hB3, one_mul]
        calc T0 * (fromBlocks (Y 3) 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
            = G * (fromBlocks U0 0 0 U0 *
                (Ginv * (fromBlocks (Y 3) 0 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))) := by
                simp only [T0, mul_assoc]
          _ = G * (fromBlocks U0 0 0 U0 *
                (fromBlocks A3 0 B3 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) := by
                rw [hGinvY3]
          _ = G * (fromBlocks (A3 * (B3⁻¹ * U0 * B3)) 0 (B3 * (B3⁻¹ * U0 * B3)) 0 :
                Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
                simp only [fromBlocks_multiply, mul_zero, zero_mul, add_zero,
                  zero_add, hcomm, hB3_comm]
          _ = (G * (fromBlocks A3 0 B3 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) *
                fromBlocks (B3⁻¹ * U0 * B3) 0 0 0 := by
                simp [fromBlocks_multiply, mul_assoc]
          _ = fromBlocks (Y 3 * (B3⁻¹ * U0 * B3)) 0 (B3⁻¹ * U0 * B3) 0 := by
                rw [hGY3]; simp [fromBlocks_multiply]
    let c0 : ℂ := T0 idx0.1 idx0.2
    let T1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := T0 - c0 • 1
    have hT1_ne0 : T1 ≠ 0 := by
      intro h0
      have hT0_sc : T0 = c0 • 1 := sub_eq_zero.mp h0
      have hS_sc : fromBlocks U0 0 0 U0 = c0 • 1 := by
        calc fromBlocks U0 0 0 U0
            = Ginv * T0 * G := by
                simp only [T0, mul_assoc, hGinvG, mul_one]
                rw [← mul_assoc Ginv, hGinvG, one_mul]
          _ = Ginv * (c0 • 1) * G := by rw [hT0_sc]
          _ = c0 • 1 := by simp [hGinvG]
      have hU0_eq : U0 = c0 • 1 := by
        have := congrArg Matrix.toBlocks₁₁ hS_sc
        rw [← fromBlocks_one, smul_fromBlocks] at this
        simpa using this
      exact hU0_ns c0 hU0_eq
    have hT1_idx0 : T1 idx0.1 idx0.2 = 0 := by simp [T1, c0, idx0]
    let v : J → ℂ := fun j => T1 j.val.1 j.val.2
    have hT1_eq : buildT v = T1 := by
      ext a b
      simp only [buildT, Matrix.of_apply, v]
      split_ifs with h
      · cases congrArg Prod.fst h; cases congrArg Prod.snd h; exact hT1_idx0.symm
      · rfl
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      apply hT1_ne0
      rw [← hT1_eq]
      ext a b
      simp only [buildT, Matrix.of_apply, Matrix.zero_apply, hv0, Pi.zero_apply]
      split_ifs <;> rfl
    · rw [hmulVec_eq Y v, hT1_eq]
      intro k
      have h11 : T1.toBlocks₁₁ = T0.toBlocks₁₁ - c0 • 1 := by
        ext a b; simp [T1, Matrix.toBlocks₁₁, Matrix.one_apply]
      have h12 : T1.toBlocks₁₂ = T0.toBlocks₁₂ := by
        ext a b; simp [T1, Matrix.toBlocks₁₂]
      have h21 : T1.toBlocks₂₁ = T0.toBlocks₂₁ := by
        ext a b; simp [T1, Matrix.toBlocks₂₁]
      have h22 : T1.toBlocks₂₂ = T0.toBlocks₂₂ - c0 • 1 := by
        ext a b; simp [T1, Matrix.toBlocks₂₂, Matrix.one_apply]
      rw [h11, h12, h21, h22]
      simp only [sub_mul, smul_mul, one_mul]
      have hk := hT0_pres k
      calc T0.toBlocks₁₁ * Y k - c0 • Y k + T0.toBlocks₁₂
          = (T0.toBlocks₁₁ * Y k + T0.toBlocks₁₂) - c0 • Y k := by abel
        _ = Y k * (T0.toBlocks₂₁ * Y k + T0.toBlocks₂₂) - c0 • Y k := by rw [hk]
        _ = Y k * (T0.toBlocks₂₁ * Y k + (T0.toBlocks₂₂ - c0 • 1)) := by
            simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one]; abel
  -- Step 2: 1-parameter deformation shows every J × J submatrix of matL X has det = 0
  have hsub_det0 : ∀ f : J → I, ((matL X).submatrix f id).det = 0 := by
    intro f
    let Yt (t : ℂ) (k : Fin 4) : Matrix (Fin n) (Fin n) ℂ := X k + ((k.val : ℂ) * t) • 1
    have hdet_poly : ∀ (A B : Matrix (Fin n) (Fin n) ℂ), IsUnit B →
        ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ t : ℂ, (A + t • B).det = p.eval t := by
      intro A B hB
      obtain ⟨p, hp⟩ := det_add_smul_eq_eval A B
      refine ⟨p, ?_, hp⟩
      intro h0
      obtain ⟨s, hs0, hsU⟩ := exists_ne_zero_forall_isUnit (fun _ : Unit => B) (fun _ : Unit => A) (fun _ => hB)
      have hU : IsUnit (A + s⁻¹ • B) := by
        have heq : A + s⁻¹ • B = s⁻¹ • (B + s • A) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul, add_comm]
        rw [heq]
        exact isUnit_smul (inv_ne_zero hs0) (hsU ())
      have hdet0 := hp s⁻¹
      rw [h0, Polynomial.eval_zero] at hdet0
      exact det_ne_zero_of_isUnit hU hdet0
    have hU_neg1 : IsUnit ((-1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      isUnit_smul (by norm_num) isUnit_one
    have hU_2 : IsUnit ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      isUnit_smul (by norm_num) isUnit_one
    have hU_1 : IsUnit ((1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      isUnit_smul (by norm_num) isUnit_one
    have hU_3 : IsUnit ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      isUnit_smul (by norm_num) isUnit_one
    obtain ⟨p01, hp01_ne, hp01⟩ := hdet_poly (X 0 - X 1) ((-1 : ℂ) • 1) hU_neg1
    obtain ⟨p20, hp20_ne, hp20⟩ := hdet_poly (X 2 - X 0) ((2 : ℂ) • 1) hU_2
    obtain ⟨p21, hp21_ne, hp21⟩ := hdet_poly (X 2 - X 1) ((1 : ℂ) • 1) hU_1
    obtain ⟨p30, hp30_ne, hp30⟩ := hdet_poly (X 3 - X 0) ((3 : ℂ) • 1) hU_3
    let Yp (k : Fin 4) : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      (X k).map Polynomial.C + (Polynomial.C (k.val : ℂ) * Polynomial.X) • 1
    let matLp : Matrix J J (Polynomial ℂ) :=
      of fun j1 j2 =>
        let ⟨k, r, s⟩ := f j1
        let E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Polynomial ℂ) :=
          single j2.val.1 j2.val.2 1
        (E.toBlocks₁₁ * Yp k + E.toBlocks₁₂ - Yp k * (E.toBlocks₂₁ * Yp k + E.toBlocks₂₂)) r s
    have hmap_matLp : ∀ t : ℂ, matLp.map (Polynomial.evalRingHom t) = (matL (Yt t)).submatrix f id := by
      intro t
      ext j1 j2
      simp only [Matrix.map_apply, matLp, submatrix_apply, matL, Ebasis, Matrix.of_apply, id_eq]
      let φ := Polynomial.evalRingHom t
      have hYp_map : ∀ k, (Yp k).map φ = Yt t k := by
        intro k; ext a b
        simp only [Yp, Yt, φ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Polynomial.coe_evalRingHom, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Polynomial.eval_add, Polynomial.eval_C]
        congr 1; split_ifs <;> simp
      let Ep : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Polynomial ℂ) :=
        single j2.val.1 j2.val.2 1
      let Ec : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
        single j2.val.1 j2.val.2 1
      have hEp_eq : Ep.map φ = Ec := by
        ext x y; simp only [Ep, Ec, φ, Matrix.map_apply, Matrix.single_apply, Polynomial.coe_evalRingHom]
        split_ifs <;> simp
      have h11 : Ep.toBlocks₁₁.map φ = Ec.toBlocks₁₁ := by rw [← hEp_eq]; ext x y; rfl
      have h12 : Ep.toBlocks₁₂.map φ = Ec.toBlocks₁₂ := by rw [← hEp_eq]; ext x y; rfl
      have h21 : Ep.toBlocks₂₁.map φ = Ec.toBlocks₂₁ := by rw [← hEp_eq]; ext x y; rfl
      have h22 : Ep.toBlocks₂₂.map φ = Ec.toBlocks₂₂ := by rw [← hEp_eq]; ext x y; rfl
      let k := (f j1).1
      let r := (f j1).2.1
      let s := (f j1).2.2
      have hmat : (Ep.toBlocks₁₁ * Yp k + Ep.toBlocks₁₂ -
            Yp k * (Ep.toBlocks₂₁ * Yp k + Ep.toBlocks₂₂)).map φ =
          Ec.toBlocks₁₁ * Yt t k + Ec.toBlocks₁₂ -
            Yt t k * (Ec.toBlocks₂₁ * Yt t k + Ec.toBlocks₂₂) := by
        change φ.mapMatrix (Ep.toBlocks₁₁ * Yp k + Ep.toBlocks₁₂ -
            Yp k * (Ep.toBlocks₂₁ * Yp k + Ep.toBlocks₂₂)) = _
        simp only [map_sub, map_add, map_mul]
        exact congrArg₂ (· - ·)
          (congrArg₂ (· + ·) (congrArg₂ (· * ·) h11 (hYp_map k)) h12)
          (congrArg₂ (· * ·) (hYp_map k)
            (congrArg₂ (· + ·) (congrArg₂ (· * ·) h21 (hYp_map k)) h22))
      exact congrFun (congrFun hmat r) s
    let q : Polynomial ℂ := matLp.det
    have hq_eval : ∀ t : ℂ, q.eval t = ((matL (Yt t)).submatrix f id).det := by
      intro t
      change Polynomial.evalRingHom t matLp.det = _
      rw [RingHom.map_det]
      change (matLp.map (Polynomial.evalRingHom t)).det = _
      rw [hmap_matLp t]
    have hq0 : q = 0 := by
      by_contra hq_ne
      let Pbad := q * p01 * p20 * p21 * p30
      have hPbad_ne : Pbad ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq_ne hp01_ne) hp20_ne) hp21_ne) hp30_ne
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff (Finset.finite_toSet Pbad.roots.toFinset)).nonempty
      have ht_ne : Pbad.eval t ≠ 0 := by
        intro h0; apply ht.2
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPbad_ne,
          Polynomial.IsRoot]
        exact h0
      simp only [Pbad, Polynomial.eval_mul] at ht_ne
      have hqt_ne : q.eval t ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht_ne)))
      have hp01t : p01.eval t ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht_ne)))
      have hp20t : p20.eval t ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht_ne))
      have hp21t : p21.eval t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht_ne)
      have hp30t : p30.eval t ≠ 0 := right_ne_zero_of_mul ht_ne
      have hd01 : IsUnit (Yt t 0 - Yt t 1) := by
        apply isUnit_of_det_ne_zero
        have heq : Yt t 0 - Yt t 1 = (X 0 - X 1) + t • ((-1 : ℂ) • 1) := by
          ext a b; simp [Yt]; ring
        rw [heq, hp01 t]; exact hp01t
      have hd20 : IsUnit (Yt t 2 - Yt t 0) := by
        apply isUnit_of_det_ne_zero
        have heq : Yt t 2 - Yt t 0 = (X 2 - X 0) + t • ((2 : ℂ) • 1) := by
          ext a b; simp [Yt]; ring
        rw [heq, hp20 t]; exact hp20t
      have hd21 : IsUnit (Yt t 2 - Yt t 1) := by
        apply isUnit_of_det_ne_zero
        have heq : Yt t 2 - Yt t 1 = (X 2 - X 1) + t • ((1 : ℂ) • 1) := by
          ext a b; simp [Yt]; ring
        rw [heq, hp21 t]; exact hp21t
      have hd30 : IsUnit (Yt t 3 - Yt t 0) := by
        apply isUnit_of_det_ne_zero
        have heq : Yt t 3 - Yt t 0 = (X 3 - X 0) + t • ((3 : ℂ) • 1) := by
          ext a b; simp [Yt]; ring
        rw [heq, hp30 t]; exact hp30t
      obtain ⟨v, hv_ne, hv_ker⟩ := hker_generic (Yt t) hd01 hd20 hd21 hd30
      have hsub_ker : ((matL (Yt t)).submatrix f id).mulVec v = 0 := by
        ext j
        have := congrFun hv_ker (f j)
        simpa [mulVec, dotProduct] using this
      have hdet0 : ((matL (Yt t)).submatrix f id).det = 0 :=
        exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hsub_ker⟩
      rw [← hq_eval t] at hdet0
      exact hqt_ne hdet0
    have h0 := hq_eval 0
    rw [hq0, Polynomial.eval_zero] at h0
    have hYt0 : Yt 0 = X := by ext k a b; simp [Yt]
    rw [hYt0] at h0
    exact h0.symm
  -- Step 3: Every J × J submatrix of matL X has det 0 ⇒ matL X has a nonzero kernel vector
  have hker0 : ∃ v : J → ℂ, v ≠ 0 ∧ (matL X).mulVec v = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (mulVecLin (matL X)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hno v hv0 hv
    have hcardI : Fintype.card I = 4 * (n * n) := by
      simp [I, Fintype.card_prod]
    have hcardJ : Fintype.card J + 1 = Fintype.card I := by
      have h1 : Fintype.card J = Fintype.card ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) - 1 := by
        simp [J]
      have h2 : Fintype.card ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) = 4 * (n * n) := by
        simp [Fintype.card_prod, Fintype.card_sum]; ring
      have hpos : 1 ≤ n * n := by nlinarith
      rw [h1, h2, hcardI]; omega
    have hrange_ne : LinearMap.range (mulVecLin (matL X)) ≠ ⊤ := by
      intro htop
      have hfin := LinearMap.finrank_range_of_inj hinj
      rw [htop, finrank_top, Module.finrank_pi, Module.finrank_pi] at hfin
      omega
    have hex_r : ∃ r : I, Pi.single r (1 : ℂ) ∉ LinearMap.range (mulVecLin (matL X)) := by
      by_contra hall
      push Not at hall
      apply hrange_ne
      rw [eq_top_iff]
      intro w _
      have hw : w = ∑ r : I, w r • Pi.single r (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hall r)
    obtain ⟨r, hr⟩ := hex_r
    have hcard_compl : Fintype.card {i : I // i ≠ r} = Fintype.card J := by
      have h1 : Fintype.card {i : I // i ≠ r} = Fintype.card I - 1 := by simp
      omega
    let eJ : J ≃ {i : I // i ≠ r} := Fintype.equivOfCardEq hcard_compl.symm
    let eOpt : Option J ≃ I :=
      { toFun := fun o => match o with | none => r | some j => (eJ j).val
        invFun := fun i => if h : i = r then none else some (eJ.symm ⟨i, h⟩)
        left_inv := fun o => by
          cases o with
          | none => simp
          | some j => simp [(eJ j).property]
        right_inv := fun i => by
          by_cases h : i = r
          · simp [h]
          · simp [h] }
    let Maug : Matrix (Option J) (Option J) ℂ :=
      of fun o1 o2 =>
        match o2 with
        | none => if o1 = none then 1 else 0
        | some j => matL X (eOpt o1) j
    have hMaug_ker : ∀ w : Option J → ℂ, Maug.mulVec w = 0 → w = 0 := by
      intro w hw
      have hcomb : mulVecLin (matL X) (fun j => w (some j)) = -(w none) • Pi.single r (1 : ℂ) := by
        ext i
        have hi := congrFun hw (eOpt.symm i)
        simp only [mulVec, dotProduct, Maug, Matrix.of_apply, Pi.zero_apply,
          Fintype.sum_option, eOpt.apply_symm_apply] at hi
        simp only [mulVecLin_apply, mulVec, dotProduct, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul]
        by_cases hir : i = r
        · rcases hir with rfl
          have hsymm : eOpt.symm i = none := by apply eOpt.injective; simp [eOpt]
          rw [hsymm] at hi
          simp only [↓reduceIte, mul_one] at hi ⊢
          linear_combination hi
        · have hsymm : eOpt.symm i ≠ none := by
            intro h0
            have h1 := congrArg eOpt h0
            rw [eOpt.apply_symm_apply] at h1
            exact hir h1
          rw [if_neg hsymm] at hi
          rw [if_neg hir]
          simp only [zero_mul, zero_add, mul_zero] at hi ⊢
          exact hi
      have hwnone : w none = 0 := by
        by_contra hne
        apply hr
        refine ⟨(-(w none))⁻¹ • (fun j => w (some j)), ?_⟩
        rw [map_smul, hcomb, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul]
      rw [hwnone, neg_zero, zero_smul] at hcomb
      have hwsome : (fun j => w (some j)) = 0 := hinj (by rw [hcomb, map_zero])
      ext o
      cases o with
      | none => exact hwnone
      | some j => exact congrFun hwsome j
    have hMaug_det_ne : Maug.det ≠ 0 := by
      intro h0
      obtain ⟨w, hw_ne, hw_ker⟩ := exists_mulVec_eq_zero_iff.mpr h0
      exact hw_ne (hMaug_ker w hw_ker)
    let eJF := Fintype.equivFin J
    let eFin : Fin (Fintype.card J + 1) ≃ Option J :=
      (finSuccEquiv (Fintype.card J)).trans (Equiv.optionCongr eJF.symm)
    have hdet_eq : Maug.det = (Maug.submatrix eFin eFin).det :=
      (det_reindex_self eFin.symm Maug).symm
    rw [hdet_eq, det_succ_column _ 0, Finset.sum_eq_single 0] at hMaug_det_ne
    · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, submatrix_apply] at hMaug_det_ne
      have heFin0 : eFin 0 = none := by simp [eFin, finSuccEquiv]
      have hdiag1 : Maug (eFin 0) (eFin 0) = 1 := by simp [Maug, heFin0]
      rw [hdiag1, one_mul] at hMaug_det_ne
      let f : J → I := fun j => (eJ j).val
      have hminor_eq : ((Maug.submatrix eFin eFin).submatrix (0 : Fin (Fintype.card J + 1)).succAbove
          (0 : Fin (Fintype.card J + 1)).succAbove) =
          reindex eJF eJF ((matL X).submatrix f id) := by
        ext a b
        simp only [submatrix_apply, Fin.succAbove_zero, Matrix.reindex_apply, id_eq]
        have ha : eFin a.succ = some (eJF.symm a) := by
          dsimp [eFin]; rw [finSuccEquiv_succ]; rfl
        have hb : eFin b.succ = some (eJF.symm b) := by
          dsimp [eFin]; rw [finSuccEquiv_succ]; rfl
        rw [ha, hb]
        simp [Maug, eOpt, f]
      rw [hminor_eq, det_reindex_self, hsub_det0 f] at hMaug_det_ne
      exact hMaug_det_ne rfl
    · intro a _ ha0
      simp only [submatrix_apply]
      have heFin0 : eFin 0 = none := by simp [eFin, finSuccEquiv]
      have ha_ne : eFin a ≠ none := fun h => ha0 (eFin.injective (h.trans heFin0.symm))
      simp [Maug, heFin0, ha_ne]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨v, hv_ne, hv_ker⟩ := hker0
  refine ⟨buildT v, ?_, (hmulVec_eq X v).mp hv_ker⟩
  intro c hc
  have h00 := congrFun (congrFun hc idx0.1) idx0.2
  simp only [buildT, Matrix.of_apply, ↓reduceDIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    idx0, ↓reduceIte, mul_one] at h00
  have hc0 : c = 0 := h00.symm
  rw [hc0, zero_smul] at hc
  apply hv_ne
  ext j
  have hj := congrFun (congrFun hc j.val.1) j.val.2
  simp only [buildT, Matrix.of_apply, Matrix.zero_apply] at hj
  rw [dif_neg j.property] at hj
  exact hj

/-- Core non-scalar preservation lemma for all `n ≥ 1` and `minPoints n - 1` points. -/
private lemma exists_nonscalar_preserve {n : ℕ} (hn : 1 ≤ n)
    (X : Fin (minPoints n - 1) → Matrix (Fin n) (Fin n) ℂ) :
    ∃ T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
      (∀ c : ℂ, T ≠ c • 1) ∧
      ∀ i : Fin (minPoints n - 1),
        T.toBlocks₁₁ * X i + T.toBlocks₁₂ = X i * (T.toBlocks₂₁ * X i + T.toBlocks₂₂) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hmp : minPoints 1 - 1 = 2 := by decide
    let i0 : Fin (minPoints 1 - 1) := ⟨0, by omega⟩
    let i1 : Fin (minPoints 1 - 1) := ⟨1, by omega⟩
    let x0 : ℂ := X i0 0 0
    let x1 : ℂ := X i1 0 0
    let T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      fromBlocks ((x0 + x1) • 1) ((-(x0 * x1)) • 1) 1 0
    refine ⟨T, ?_, ?_⟩
    · intro c hc
      have h := congrFun (congrFun hc (Sum.inr 0)) (Sum.inl 0)
      simp [T] at h
    · intro i
      have hi : i = i0 ∨ i = i1 := by
        have hlt : i.val < 2 := by have := i.isLt; omega
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      ext a b
      fin_cases a; fin_cases b
      simp only [T, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.add_apply,
        Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
        add_zero, one_mul, Fin.zero_eta]
      rcases hi with rfl | rfl
      · change (x0 + x1) * x0 + -(x0 * x1) = x0 * x0; ring
      · change (x0 + x1) * x1 + -(x0 * x1) = x1 * x1; ring
  · have hn2 : 2 ≤ n := by omega
    have hmp : minPoints n - 1 = 4 := by unfold minPoints; simp [hn1]
    let X4 : Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun i => X ⟨i.val, by omega⟩
    obtain ⟨T, hT_ns, hT_pres⟩ := exists_nonscalar_preserve_four hn2 X4
    refine ⟨T, hT_ns, fun i => ?_⟩
    exact hT_pres ⟨i.val, by omega⟩

theorem main_proof {n : ℕ} (hn : 1 ≤ n)
    (A B C D : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B) (hC : IsUnit C) :
    (∃ X : Fin (minPoints n) → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, InDomain A B C D (X i)) ∧
      (∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
        (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
        ∃ c : ℂ, P = c • B⁻¹ ∧ Q = c • (-(B⁻¹ * A)) ∧
          R = c • (D * B⁻¹) ∧ S = c • (C - D * B⁻¹ * A)) ∧
      (∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
        (P ≠ 0 ∨ Q ≠ 0 ∨ R ≠ 0 ∨ S ≠ 0) →
        (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
        ∀ Z : Matrix (Fin n) (Fin n) ℂ, InDomain A B C D Z →
          IsUnit (R * Z + S) ∧ mobius A B C D Z = (P * Z + Q) * (R * Z + S)⁻¹)) ∧
    (∀ X : Fin (minPoints n - 1) → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, InDomain A B C D (X i)) →
      ∃ A' B' C' D' : Matrix (Fin n) (Fin n) ℂ,
        IsUnit B' ∧ IsUnit C' ∧
        (∀ i, InDomain A' B' C' D' (X i) ∧
          mobius A' B' C' D' (X i) = mobius A B C D (X i)) ∧
        ∃ X0 : Matrix (Fin n) (Fin n) ℂ,
          InDomain A B C D X0 ∧ InDomain A' B' C' D' X0 ∧
          mobius A' B' C' D' X0 ≠ mobius A B C D X0) := by
  have hM0_mul : M0 A B C D * M0Inv A B C D = 1 := M0_mul_M0Inv A B C D hB hC
  -- Part 1: Sufficiency & linear reconstruction from minPoints n points
  have hpart1 : ∃ X : Fin (minPoints n) → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, InDomain A B C D (X i)) ∧
      (∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
        (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
        ∃ c : ℂ, P = c • B⁻¹ ∧ Q = c • (-(B⁻¹ * A)) ∧
          R = c • (D * B⁻¹) ∧ S = c • (C - D * B⁻¹ * A)) ∧
      (∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
        (P ≠ 0 ∨ Q ≠ 0 ∨ R ≠ 0 ∨ S ≠ 0) →
        (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
        ∀ Z : Matrix (Fin n) (Fin n) ℂ, InDomain A B C D Z →
          IsUnit (R * Z + S) ∧ mobius A B C D Z = (P * Z + Q) * (R * Z + S)⁻¹) := by
    obtain ⟨ε, hε0, hεU⟩ := exists_ne_zero_forall_isUnit
      (fun _ : Fin (minPoints n) => C) (fun i => D * refMat i) (fun _ => hC)
    let X : Fin (minPoints n) → Matrix (Fin n) (Fin n) ℂ := fun i => A + ε • (B * refMat i)
    have hXdom : ∀ i, InDomain A B C D (X i) := by
      intro i
      dsimp only [InDomain, X]
      have heq : D * B⁻¹ * (A + ε • (B * refMat i) - A) + C = C + ε • (D * refMat i) := by
        rw [add_sub_cancel_left, Matrix.mul_smul, ← mul_assoc (D * B⁻¹),
          mul_assoc D B⁻¹ B, inv_mul_of_isUnit hB, mul_one, add_comm]
      rw [heq]; exact hεU i
    have huniq : ∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
        (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
        ∃ c : ℂ, P = c • B⁻¹ ∧ Q = c • (-(B⁻¹ * A)) ∧
          R = c • (D * B⁻¹) ∧ S = c • (C - D * B⁻¹ * A) := by
      intro P Q R S hlin
      let N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks P Q R S
      let T := M0Inv A B C D * N
      have hM0T : M0 A B C D * T = N := by
        rw [← mul_assoc, hM0_mul, one_mul]
      have hT_pres : ∀ i : Fin (minPoints n),
          T.toBlocks₁₁ * X i + T.toBlocks₁₂ = X i * (T.toBlocks₂₁ * X i + T.toBlocks₂₂) := by
        intro i
        have heq := (linear_eq_iff_block_preserve A B C D hB hC (X i) (hXdom i)
          T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂)
        rw [fromBlocks_toBlocks, hM0T] at heq
        exact heq.mp (hlin i)
      let G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks (ε • B) A 0 1
      let Ginv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
        fromBlocks (ε⁻¹ • B⁻¹) (-(ε⁻¹ • (B⁻¹ * A))) 0 1
      let T' := Ginv * T * G
      have hT'_pres : ∀ i : Fin (minPoints n),
          T'.toBlocks₁₁ * refMat i + T'.toBlocks₁₂ =
          refMat i * (T'.toBlocks₂₁ * refMat i + T'.toBlocks₂₂) := fun i =>
        (block_preserve_affine_iff A B hB ε hε0 (refMat i) T).mp (hT_pres i)
      obtain ⟨c, hc⟩ := block_preserve_refMat_imp_scalar hn
        T'.toBlocks₁₁ T'.toBlocks₁₂ T'.toBlocks₂₁ T'.toBlocks₂₂ hT'_pres
      rw [fromBlocks_toBlocks] at hc
      have hGGinv : G * Ginv = 1 := by
        simp only [G, Ginv, fromBlocks_multiply, ← fromBlocks_one, mul_zero,
          zero_mul, add_zero, zero_add, mul_one]
        congr 1
        · rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε0, one_smul,
            mul_inv_of_isUnit hB]
        · rw [mul_neg, smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε0,
            one_smul, ← mul_assoc, mul_inv_of_isUnit hB, one_mul, neg_add_cancel]
      have hT_sc : T = c • 1 := by
        calc T = G * T' * Ginv := by
                simp only [T', mul_assoc, hGGinv, mul_one]
                rw [← mul_assoc G, hGGinv, one_mul]
          _ = G * (c • 1) * Ginv := by rw [hc]
          _ = c • 1 := by simp [hGGinv]
      have hN_sc : N = c • M0 A B C D := by
        rw [← hM0T, hT_sc, Matrix.mul_smul, mul_one]
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · have := congrArg Matrix.toBlocks₁₁ hN_sc; rw [M0, smul_fromBlocks] at this; simpa [N] using this
      · have := congrArg Matrix.toBlocks₁₂ hN_sc; rw [M0, smul_fromBlocks] at this; simpa [N] using this
      · have := congrArg Matrix.toBlocks₂₁ hN_sc; rw [M0, smul_fromBlocks] at this; simpa [N] using this
      · have := congrArg Matrix.toBlocks₂₂ hN_sc; rw [M0, smul_fromBlocks] at this; simpa [N] using this
    refine ⟨X, hXdom, huniq, ?_⟩
    intro P Q R S hne hlin Z hZdom
    obtain ⟨c, rfl, rfl, rfl, rfl⟩ := huniq P Q R S hlin
    have hc0 : c ≠ 0 := by
      intro h0; subst h0
      rcases hne with h | h | h | h <;> exact h (by simp)
    have hRZ : c • (D * B⁻¹) * Z + c • (C - D * B⁻¹ * A) = c • (D * B⁻¹ * (Z - A) + C) := by
      simp only [smul_mul, ← smul_add, mul_sub]
      congr 1; abel
    have hPZ : c • B⁻¹ * Z + c • (-(B⁻¹ * A)) = c • (B⁻¹ * (Z - A)) := by
      simp only [smul_mul, ← smul_add, mul_sub]
      congr 1
    rw [hRZ, hPZ]
    have hU : IsUnit (c • (D * B⁻¹ * (Z - A) + C)) := isUnit_smul hc0 hZdom
    refine ⟨hU, ?_⟩
    have hinv_smul : (c • (D * B⁻¹ * (Z - A) + C))⁻¹ = c⁻¹ • (D * B⁻¹ * (Z - A) + C)⁻¹ := by
      apply inv_eq_right_inv
      rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
        mul_inv_of_isUnit hZdom]
    rw [hinv_smul, smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rfl
  refine ⟨hpart1, ?_⟩
  -- Part 2: Strict minimality (minPoints n - 1 points NEVER suffice)
  intro X hXdom
  obtain ⟨T, hT_ns, hT_pres⟩ := exists_nonscalar_preserve hn X
  let N1 := M0 A B C D * T
  let P0 := B⁻¹
  let R0 := D * B⁻¹
  let S0 := C - D * B⁻¹ * A
  let P1 := N1.toBlocks₁₁
  let R1 := N1.toBlocks₂₁
  let S1 := N1.toBlocks₂₂
  let idx := Option (Option (Fin (minPoints n - 1)))
  let Cfam : idx → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
    | none => 1
    | some none => fromBlocks P0 0 0 1
    | some (some i) => fromBlocks (D * B⁻¹ * (X i - A) + C) 0 0 1
  let Dfam : idx → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
    | none => T
    | some none => fromBlocks P1 0 0 0
    | some (some i) => fromBlocks (R1 * X i + S1) 0 0 0
  have hCfam : ∀ j : idx, IsUnit (Cfam j) := by
    rintro (_ | _ | i)
    · exact isUnit_one
    · exact isUnit_iff_exists_inv.mpr ⟨fromBlocks B 0 0 1, by
        simp [Cfam, P0, fromBlocks_multiply, ← fromBlocks_one, inv_mul_of_isUnit hB]⟩
    · exact isUnit_iff_exists_inv.mpr ⟨fromBlocks (D * B⁻¹ * (X i - A) + C)⁻¹ 0 0 1, by
        simp [Cfam, fromBlocks_multiply, ← fromBlocks_one, mul_inv_of_isUnit (hXdom i)]⟩
  obtain ⟨ε, hε0, hεU⟩ := exists_ne_zero_forall_isUnit Cfam Dfam hCfam
  let Tε : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := 1 + ε • T
  have hTε_unit : IsUnit Tε := hεU none
  let Nε : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := M0 A B C D * Tε
  have hNε_eq : Nε = M0 A B C D + ε • N1 := by
    simp only [Nε, Tε, N1, mul_add, mul_one, Matrix.mul_smul]
  let Pε := Nε.toBlocks₁₁
  let Qε := Nε.toBlocks₁₂
  let Rε := Nε.toBlocks₂₁
  let Sε := Nε.toBlocks₂₂
  have hPε_eq : Pε = P0 + ε • P1 := by
    ext a b; simp [Pε, hNε_eq, M0, P0, P1, Matrix.toBlocks₁₁]
  have hRε_eq : Rε = R0 + ε • R1 := by
    ext a b; simp [Rε, hNε_eq, M0, R0, R1, Matrix.toBlocks₂₁]
  have hSε_eq : Sε = S0 + ε • S1 := by
    ext a b; simp [Sε, hNε_eq, M0, S0, S1, Matrix.toBlocks₂₂]
  have hPε_unit : IsUnit Pε := by
    have hU := hεU (some none)
    have heq : Cfam (some none) + ε • Dfam (some none) = fromBlocks Pε 0 0 1 := by
      simp only [Cfam, Dfam, smul_fromBlocks, fromBlocks_add, smul_zero, add_zero, hPε_eq]
    rw [heq] at hU
    apply isUnit_of_det_ne_zero
    have hdet := det_ne_zero_of_isUnit hU
    simpa [det_fromBlocks_zero₂₁] using hdet
  let B' := Pε⁻¹
  let A' := -(Pε⁻¹ * Qε)
  let D' := Rε * Pε⁻¹
  let C' := Sε - Rε * Pε⁻¹ * Qε
  have hB'_unit : IsUnit B' := isUnit_inv_of_isUnit hPε_unit
  have hB'_inv : B'⁻¹ = Pε := nonsing_inv_nonsing_inv Pε (hPε_unit.map detMonoidHom)
  have hM0'_eq : M0 A' B' C' D' = Nε := by
    have hNε_blk : Nε = fromBlocks Pε Qε Rε Sε := (fromBlocks_toBlocks Nε).symm
    rw [hNε_blk]
    simp only [M0, hB'_inv]
    congr 1
    · dsimp [A']; rw [mul_neg, neg_neg, ← mul_assoc, mul_inv_of_isUnit hPε_unit, one_mul]
    · dsimp [D']; rw [mul_assoc, inv_mul_of_isUnit hPε_unit, mul_one]
    · dsimp [C', D', A']
      rw [mul_assoc Rε Pε⁻¹ Pε, inv_mul_of_isUnit hPε_unit, mul_one, mul_neg,
        sub_neg_eq_add, ← mul_assoc Rε, sub_add_cancel]
  have hM0_unit : IsUnit (M0 A B C D) := isUnit_iff_exists_inv.mpr ⟨M0Inv A B C D, hM0_mul⟩
  have hNε_unit : IsUnit Nε := hM0_unit.mul hTε_unit
  have hC'_unit : IsUnit C' := by
    have hfac : Nε = fromBlocks 1 0 D' 1 * fromBlocks Pε 0 0 C' *
        fromBlocks 1 (-A') 0 1 := by
      rw [← hM0'_eq]
      simp only [M0, hB'_inv, fromBlocks_multiply, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, one_mul, mul_neg]
      congr 1
      abel
    have hdet := det_ne_zero_of_isUnit hNε_unit
    rw [hfac, det_mul, det_mul, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul,
      one_mul, mul_one] at hdet
    exact isUnit_of_det_ne_zero (right_ne_zero_of_mul hdet)
  have hdom_gen : ∀ Z : Matrix (Fin n) (Fin n) ℂ, D' * B'⁻¹ * (Z - A') + C' = Rε * Z + Sε := by
    intro Z
    rw [hB'_inv]
    dsimp [D', A', C']
    rw [mul_assoc Rε, inv_mul_of_isUnit hPε_unit, mul_one, mul_sub,
      mul_neg, sub_neg_eq_add, ← mul_assoc Rε]
    abel
  have hnum_gen : ∀ Z : Matrix (Fin n) (Fin n) ℂ, B'⁻¹ * (Z - A') = Pε * Z + Qε := by
    intro Z
    rw [hB'_inv]
    dsimp [A']
    rw [mul_sub, mul_neg, sub_neg_eq_add, ← mul_assoc,
      mul_inv_of_isUnit hPε_unit, one_mul]
  have hagree : ∀ i, InDomain A' B' C' D' (X i) ∧ mobius A' B' C' D' (X i) = mobius A B C D (X i) := by
    intro i
    have hRXS_eq : Rε * X i + Sε = (D * B⁻¹ * (X i - A) + C) + ε • (R1 * X i + S1) := by
      rw [hRε_eq, hSε_eq]
      simp only [R0, S0, add_mul, smul_mul, mul_sub, smul_add]
      abel
    have hUi : IsUnit (Rε * X i + Sε) := by
      have hU := hεU (some (some i))
      have heq : Cfam (some (some i)) + ε • Dfam (some (some i)) =
          fromBlocks (Rε * X i + Sε) 0 0 1 := by
        simp only [Cfam, Dfam, smul_fromBlocks, fromBlocks_add, smul_zero, add_zero, hRXS_eq]
      rw [heq] at hU
      apply isUnit_of_det_ne_zero
      have hdet := det_ne_zero_of_isUnit hU
      simpa [det_fromBlocks_zero₂₁] using hdet
    have hdom_i : InDomain A' B' C' D' (X i) := by dsimp [InDomain]; rw [hdom_gen (X i)]; exact hUi
    refine ⟨hdom_i, ?_⟩
    have hTε_pres : Tε.toBlocks₁₁ * X i + Tε.toBlocks₁₂ =
        X i * (Tε.toBlocks₂₁ * X i + Tε.toBlocks₂₂) := by
      have h11 : Tε.toBlocks₁₁ = 1 + ε • T.toBlocks₁₁ := by
        ext a b; simp [Tε, Matrix.toBlocks₁₁, Matrix.one_apply]
      have h12 : Tε.toBlocks₁₂ = ε • T.toBlocks₁₂ := by
        ext a b; simp [Tε, Matrix.toBlocks₁₂]
      have h21 : Tε.toBlocks₂₁ = ε • T.toBlocks₂₁ := by
        ext a b; simp [Tε, Matrix.toBlocks₂₁]
      have h22 : Tε.toBlocks₂₂ = 1 + ε • T.toBlocks₂₂ := by
        ext a b; simp [Tε, Matrix.toBlocks₂₂, Matrix.one_apply]
      rw [h11, h12, h21, h22]
      have h1 := hT_pres i
      calc (1 + ε • T.toBlocks₁₁) * X i + ε • T.toBlocks₁₂
          = X i + ε • (T.toBlocks₁₁ * X i + T.toBlocks₁₂) := by
              rw [add_mul, one_mul, smul_mul, smul_add]; abel
        _ = X i + ε • (X i * (T.toBlocks₂₁ * X i + T.toBlocks₂₂)) := by rw [h1]
        _ = X i * (ε • T.toBlocks₂₁ * X i + (1 + ε • T.toBlocks₂₂)) := by
              simp only [smul_mul, mul_add, mul_one, Matrix.mul_smul, smul_add]
              abel
    have hlin := (linear_eq_iff_block_preserve A B C D hB hC (X i) (hXdom i)
      Tε.toBlocks₁₁ Tε.toBlocks₁₂ Tε.toBlocks₂₁ Tε.toBlocks₂₂).mpr hTε_pres
    rw [fromBlocks_toBlocks] at hlin
    change mobius A B C D (X i) * (Rε * X i + Sε) = Pε * X i + Qε at hlin
    dsimp [mobius]
    rw [hnum_gen (X i), hdom_gen (X i), ← hlin, mul_assoc, mul_inv_of_isUnit hUi, mul_one]
    rfl
  refine ⟨A', B', C', D', hB'_unit, hC'_unit, hagree, ?_⟩
  have h0lt : 0 < minPoints n - 1 := by unfold minPoints; split_ifs <;> omega
  let Z0 := X ⟨0, h0lt⟩
  have hZ0_dom : InDomain A B C D Z0 := hXdom ⟨0, h0lt⟩
  have hZ0_dom' : InDomain A' B' C' D' Z0 := (hagree ⟨0, h0lt⟩).1
  let U0 := D * B⁻¹ * (Z0 - A) + C
  let U0' := D' * B'⁻¹ * (Z0 - A') + C'
  let C2 : Fin (minPoints n) × Bool → Matrix (Fin n) (Fin n) ℂ
    | (_, false) => U0
    | (_, true) => U0'
  let D2 : Fin (minPoints n) × Bool → Matrix (Fin n) (Fin n) ℂ
    | (j, false) => D * refMat j
    | (j, true) => D' * B'⁻¹ * (B * refMat j)
  have hC2 : ∀ p, IsUnit (C2 p) := by
    rintro ⟨j, b⟩
    cases b
    · exact hZ0_dom
    · exact hZ0_dom'
  obtain ⟨δ, hδ0, hδU⟩ := exists_ne_zero_forall_isUnit C2 D2 hC2
  let Y : Fin (minPoints n) → Matrix (Fin n) (Fin n) ℂ := fun j => Z0 + δ • (B * refMat j)
  have hY_dom : ∀ j, InDomain A B C D (Y j) := by
    intro j
    dsimp only [InDomain, Y]
    have heq : D * B⁻¹ * (Z0 + δ • (B * refMat j) - A) + C = U0 + δ • (D * refMat j) := by
      dsimp [U0]
      have h1 : Z0 + δ • (B * refMat j) - A = (Z0 - A) + δ • (B * refMat j) := by abel
      rw [h1, mul_add, Matrix.mul_smul, ← mul_assoc (D * B⁻¹),
        mul_assoc D B⁻¹ B, inv_mul_of_isUnit hB, mul_one]
      abel
    rw [heq]; exact hδU (j, false)
  have hY_dom' : ∀ j, InDomain A' B' C' D' (Y j) := by
    intro j
    dsimp only [InDomain, Y]
    have heq : D' * B'⁻¹ * (Z0 + δ • (B * refMat j) - A') + C' =
        U0' + δ • (D' * B'⁻¹ * (B * refMat j)) := by
      dsimp [U0']
      have h1 : Z0 + δ • (B * refMat j) - A' = (Z0 - A') + δ • (B * refMat j) := by abel
      rw [h1, mul_add, Matrix.mul_smul]
      abel
    rw [heq]; exact hδU (j, true)
  by_contra hall_eq
  push Not at hall_eq
  have hTε_Y : ∀ j : Fin (minPoints n),
      Tε.toBlocks₁₁ * Y j + Tε.toBlocks₁₂ = Y j * (Tε.toBlocks₂₁ * Y j + Tε.toBlocks₂₂) := by
    intro j
    have heq := hall_eq (Y j) (hY_dom j) (hY_dom' j)
    have hlin : mobius A B C D (Y j) * (Rε * Y j + Sε) = Pε * Y j + Qε := by
      rw [← heq]
      have hUj : IsUnit (Rε * Y j + Sε) := by rw [← hdom_gen (Y j)]; exact hY_dom' j
      dsimp [mobius]
      rw [hnum_gen (Y j), hdom_gen (Y j), mul_assoc, inv_mul_of_isUnit hUj, mul_one]
    have hiff := linear_eq_iff_block_preserve A B C D hB hC (Y j) (hY_dom j)
      Tε.toBlocks₁₁ Tε.toBlocks₁₂ Tε.toBlocks₂₁ Tε.toBlocks₂₂
    rw [fromBlocks_toBlocks] at hiff
    exact hiff.mp hlin
  let G2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks (δ • B) Z0 0 1
  let G2inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks (δ⁻¹ • B⁻¹) (-(δ⁻¹ • (B⁻¹ * Z0))) 0 1
  let Tε' := G2inv * Tε * G2
  have hTε'_pres : ∀ j : Fin (minPoints n),
      Tε'.toBlocks₁₁ * refMat j + Tε'.toBlocks₁₂ =
      refMat j * (Tε'.toBlocks₂₁ * refMat j + Tε'.toBlocks₂₂) := fun j =>
    (block_preserve_affine_iff Z0 B hB δ hδ0 (refMat j) Tε).mp (hTε_Y j)
  obtain ⟨c, hc⟩ := block_preserve_refMat_imp_scalar hn
    Tε'.toBlocks₁₁ Tε'.toBlocks₁₂ Tε'.toBlocks₂₁ Tε'.toBlocks₂₂ hTε'_pres
  rw [fromBlocks_toBlocks] at hc
  have hG2G2inv : G2 * G2inv = 1 := by
    simp only [G2, G2inv, fromBlocks_multiply, ← fromBlocks_one, mul_zero,
      zero_mul, add_zero, zero_add, mul_one]
    congr 1
    · rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδ0, one_smul,
        mul_inv_of_isUnit hB]
    · rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδ0,
        one_smul, ← mul_assoc, mul_inv_of_isUnit hB, one_mul, neg_add_cancel]
  have hTε_sc : Tε = c • 1 := by
    calc Tε = G2 * Tε' * G2inv := by
            simp only [Tε', mul_assoc, hG2G2inv, mul_one]
            rw [← mul_assoc G2, hG2G2inv, one_mul]
      _ = G2 * (c • 1) * G2inv := by rw [hc]
      _ = c • 1 := by simp [hG2G2inv]
  have hT_sc : T = (ε⁻¹ * (c - 1)) • 1 := by
    have h1 : ε • T = (c - 1) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
      rw [sub_smul, one_smul, ← hTε_sc]; dsimp [Tε]; abel
    have h2 := congrArg (ε⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hε0, one_smul] at h2
    exact h2
  exact hT_ns (ε⁻¹ * (c - 1)) hT_sc

end OMA.P_mo_375164

theorem OMA.solution : type_of% @OMA.S_mo_375164.main :=
  @OMA.P_mo_375164.main_proof
