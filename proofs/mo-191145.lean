import OMAStatements.S_mo_191145

open Matrix Filter Topology Set MeasureTheory
open scoped BigOperators ComplexOrder

namespace OMA.S_mo_191145.Proof

/-! ### Section 0: Helpers for `exchangeMatrix`, `symToeplitz`, and `Fin.rev` -/

lemma natDist_rev {n : ℕ} (i j : Fin n) :
    Nat.dist i.rev.val j.val = Nat.dist i.val j.rev.val := by
  simp only [Fin.val_rev, Nat.dist]
  omega

lemma natDist_rev_rev {n : ℕ} (i j : Fin n) :
    Nat.dist i.rev.val j.rev.val = Nat.dist i.val j.val := by
  simp only [Fin.val_rev, Nat.dist]
  omega

lemma exchangeMatrix_apply {n : ℕ} (i j : Fin n) :
    exchangeMatrix n i j = if i.rev = j then 1 else 0 := rfl

lemma exchangeMatrix_mulVec {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (exchangeMatrix n *ᵥ v) i = v i.rev := by
  simp [Matrix.mulVec, dotProduct, exchangeMatrix_apply]

lemma exchangeMatrix_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (exchangeMatrix n * A) i j = A i.rev j := by
  simp [Matrix.mul_apply, exchangeMatrix_apply]

lemma mul_exchangeMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (A * exchangeMatrix n) i j = A i j.rev := by
  have h : ∀ k : Fin n, (if k.rev = j then (1 : ℝ) else 0) = if k = j.rev then 1 else 0 := by
    intro k
    by_cases hk : k = j.rev
    · subst hk; simp
    · have hne : k.rev ≠ j := fun h => hk (by rw [← h, Fin.rev_rev])
      simp [hk, hne]
  simp [Matrix.mul_apply, exchangeMatrix_apply, h]

lemma exchangeMatrix_transpose (n : ℕ) : (exchangeMatrix n)ᵀ = exchangeMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, exchangeMatrix_apply]
  by_cases h : j.rev = i
  · subst h; simp
  · have h2 : i.rev ≠ j := fun h' => h (by rw [← h', Fin.rev_rev])
    simp [h, h2]

lemma exchangeMatrix_sq (n : ℕ) : exchangeMatrix n * exchangeMatrix n = 1 := by
  ext i j
  rw [exchangeMatrix_mul_apply, exchangeMatrix_apply, Fin.rev_rev, Matrix.one_apply]

lemma symToeplitz_transpose (n : ℕ) (t : ℕ → ℝ) :
    (symToeplitz n t)ᵀ = symToeplitz n t := by
  ext i j
  simp [symToeplitz, Nat.dist_comm]

lemma symToeplitz_isHermitian (n : ℕ) (t : ℕ → ℝ) :
    (symToeplitz n t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symToeplitz_transpose n t

lemma exchangeMatrix_mul_symToeplitz (n : ℕ) (t : ℕ → ℝ) :
    exchangeMatrix n * symToeplitz n t = symToeplitz n t * exchangeMatrix n := by
  ext i j
  rw [exchangeMatrix_mul_apply, mul_exchangeMatrix_apply]
  simp only [symToeplitz, Matrix.of_apply, natDist_rev]

/-! ### Section 1: Part 1 — Cantoni–Butler Centrosymmetry, Parity Eigenbasis, Block Reduction -/

lemma part1_basic (n : ℕ) (t : ℕ → ℝ) :
    let J := exchangeMatrix n
    let T := symToeplitz n t
    Jᵀ = J ∧ J * J = 1 ∧ Tᵀ = T ∧ J * T = T * J :=
  ⟨exchangeMatrix_transpose n, exchangeMatrix_sq n,
   symToeplitz_transpose n t, exchangeMatrix_mul_symToeplitz n t⟩

lemma isSymVec_iff {n : ℕ} (v : Fin n → ℝ) : IsSymVec v ↔ ∀ i : Fin n, v i.rev = v i := by
  constructor
  · intro h i
    have hi := congrFun h i
    simpa [exchangeMatrix_mulVec] using hi
  · intro h
    ext i
    rw [exchangeMatrix_mulVec]
    exact h i

lemma isSkewVec_iff {n : ℕ} (v : Fin n → ℝ) : IsSkewVec v ↔ ∀ i : Fin n, v i.rev = -v i := by
  constructor
  · intro h i
    have hi := congrFun h i
    simpa [exchangeMatrix_mulVec] using hi
  · intro h
    ext i
    rw [exchangeMatrix_mulVec]
    exact h i

lemma sym_skew_orthogonal {n : ℕ} (u v : Fin n → ℝ) (hu : IsSymVec u) (hv : IsSkewVec v) :
    dotProduct u v = 0 := by
  have hrev := Equiv.sum_comp Fin.revPerm (fun i : Fin n => u i * v i)
  have hneg : dotProduct u v = -dotProduct u v := by
    unfold dotProduct
    conv_lhs => rw [← hrev]
    simp only [Fin.revPerm_apply, (isSymVec_iff u).mp hu, (isSkewVec_iff v).mp hv,
      mul_neg, Finset.sum_neg_distrib]
  linarith

lemma sym_invariant {n : ℕ} (t : ℕ → ℝ) (v : Fin n → ℝ) (hv : IsSymVec v) :
    IsSymVec (symToeplitz n t *ᵥ v) := by
  unfold IsSymVec at hv ⊢
  rw [Matrix.mulVec_mulVec, exchangeMatrix_mul_symToeplitz, ← Matrix.mulVec_mulVec, hv]

lemma skew_invariant {n : ℕ} (t : ℕ → ℝ) (v : Fin n → ℝ) (hv : IsSkewVec v) :
    IsSkewVec (symToeplitz n t *ᵥ v) := by
  unfold IsSkewVec at hv ⊢
  rw [Matrix.mulVec_mulVec, exchangeMatrix_mul_symToeplitz, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_neg]

lemma sym_skew_decomp {n : ℕ} (v : Fin n → ℝ) :
    ∃ v_sym v_skew : Fin n → ℝ, IsSymVec v_sym ∧ IsSkewVec v_skew ∧ v = v_sym + v_skew := by
  refine ⟨(1 / 2 : ℝ) • (v + exchangeMatrix n *ᵥ v),
    (1 / 2 : ℝ) • (v - exchangeMatrix n *ᵥ v), ?_, ?_, ?_⟩
  · rw [isSymVec_iff]
    intro i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, exchangeMatrix_mulVec, Fin.rev_rev]
    ring
  · rw [isSkewVec_iff]
    intro i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, exchangeMatrix_mulVec,
      Fin.rev_rev]
    ring
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma simple_eigenvector_parity {n : ℕ} (t : ℕ → ℝ) (μ : ℝ) (v : Fin n → ℝ)
    (hv0 : v ≠ 0) (heig : symToeplitz n t *ᵥ v = μ • v)
    (hsimple : ∀ u : Fin n → ℝ, symToeplitz n t *ᵥ u = μ • u → ∃ c : ℝ, u = c • v) :
    IsSymVec v ∨ IsSkewVec v := by
  have hJv : symToeplitz n t *ᵥ (exchangeMatrix n *ᵥ v) = μ • (exchangeMatrix n *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← exchangeMatrix_mul_symToeplitz, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul]
  obtain ⟨c, hc⟩ := hsimple (exchangeMatrix n *ᵥ v) hJv
  have hsq : v = (c ^ 2) • v := by
    have h1 : exchangeMatrix n *ᵥ (exchangeMatrix n *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, exchangeMatrix_sq, Matrix.one_mulVec]
    rw [hc, Matrix.mulVec_smul, hc, smul_smul, ← pow_two] at h1
    exact h1.symm
  have hc2 : c ^ 2 = 1 := by
    have hsub : (c ^ 2 - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hsq, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 hv0
  have hc1 : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
  rcases hc1 with rfl | rfl
  · left; unfold IsSymVec; simpa using hc
  · right; unfold IsSkewVec; simpa using hc

lemma parity_orthonormal_eigenbasis (n : ℕ) (t : ℕ → ℝ) :
    ∃ (μ : Fin n → ℝ) (u : Fin n → (Fin n → ℝ)),
      (∀ a b : Fin n, dotProduct (u a) (u b) = if a = b then 1 else 0) ∧
      (∀ a : Fin n, symToeplitz n t *ᵥ u a = μ a • u a) ∧
      (∀ a : Fin n, IsSymVec (u a) ∨ IsSkewVec (u a)) := by
  set E := EuclideanSpace ℝ (Fin n)
  let eE : E ≃ₗ[ℝ] (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let Tlin : E →ₗ[ℝ] E := eE.symm.toLinearMap.comp ((symToeplitz n t).toLin'.comp eE.toLinearMap)
  have hTlin_apply : ∀ (x : E) (i : Fin n), (Tlin x) i = (symToeplitz n t *ᵥ (eE x)) i :=
    fun _ _ => rfl
  have hTlin_sym : Tlin.IsSymmetric := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change dotProduct (eE y) (symToeplitz n t *ᵥ eE x) =
      dotProduct (symToeplitz n t *ᵥ eE y) (eE x)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symToeplitz_transpose]
  -- Define symmetric and skew-symmetric submodules of E
  let Vpos : Submodule ℝ E :=
    { carrier := {x : E | IsSymVec (eE x)}
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq, isSymVec_iff] at hx hy ⊢
        intro i; simp [hx i, hy i]
      zero_mem' := by
        rw [Set.mem_ofPred_eq, isSymVec_iff]; intro i; simp
      smul_mem' := fun c {x} hx => by
        rw [Set.mem_ofPred_eq, isSymVec_iff] at hx ⊢
        intro i; simp [hx i] }
  let Vneg : Submodule ℝ E :=
    { carrier := {x : E | IsSkewVec (eE x)}
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq, isSkewVec_iff] at hx hy ⊢
        intro i; simp [hx i, hy i]; ring
      zero_mem' := by
        rw [Set.mem_ofPred_eq, isSkewVec_iff]; intro i; simp
      smul_mem' := fun c {x} hx => by
        rw [Set.mem_ofPred_eq, isSkewVec_iff] at hx ⊢
        intro i; simp [hx i] }
  have hVpos_inv : ∀ x ∈ Vpos, Tlin x ∈ Vpos := fun x hx => sym_invariant t (eE x) hx
  have hVneg_inv : ∀ x ∈ Vneg, Tlin x ∈ Vneg := fun x hx => skew_invariant t (eE x) hx
  have hinf : Vpos ⊓ Vneg = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨h1, h2⟩
    rw [Submodule.mem_bot]
    ext i
    have hp := (isSymVec_iff (eE x)).mp h1 i
    have hm := (isSkewVec_iff (eE x)).mp h2 i
    change (eE x) i = 0
    linarith
  have hsup : Vpos ⊔ Vneg = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨v1, v2, hv1, hv2, hv⟩ := sym_skew_decomp (eE x)
    have hx : x = eE.symm v1 + eE.symm v2 := eE.injective (by simp [hv])
    rw [hx]
    exact Submodule.add_mem_sup (show eE.symm v1 ∈ Vpos by simpa [Vpos] using hv1)
      (show eE.symm v2 ∈ Vneg by simpa [Vneg] using hv2)
  set d1 := Module.finrank ℝ Vpos
  set d2 := Module.finrank ℝ Vneg
  have hdim : d1 + d2 = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h
    exact h.symm
  -- Restrict Tlin to Vpos and Vneg and apply finite-dimensional spectral theorem
  let Tpos : Vpos →ₗ[ℝ] Vpos := Tlin.restrict hVpos_inv
  let Tneg : Vneg →ₗ[ℝ] Vneg := Tlin.restrict hVneg_inv
  have hTpos_sym : Tpos.IsSymmetric := fun x y => hTlin_sym x.val y.val
  have hTneg_sym : Tneg.IsSymmetric := fun x y => hTlin_sym x.val y.val
  let b1 : OrthonormalBasis (Fin d1) ℝ Vpos := hTpos_sym.eigenvectorBasis rfl
  let b2 : OrthonormalBasis (Fin d2) ℝ Vneg := hTneg_sym.eigenvectorBasis rfl
  let ev1 : Fin d1 → ℝ := hTpos_sym.eigenvalues rfl
  let ev2 : Fin d2 → ℝ := hTneg_sym.eigenvalues rfl
  let idxEquiv : Fin n ≃ Fin d1 ⊕ Fin d2 := (finCongr hdim.symm).trans finSumFinEquiv.symm
  let μ : Fin n → ℝ := fun a => Sum.elim ev1 ev2 (idxEquiv a)
  let u : Fin n → (Fin n → ℝ) := fun a =>
    Sum.elim (fun i => eE (b1 i).val) (fun j => eE (b2 j).val) (idxEquiv a)
  refine ⟨μ, u, ?_, ?_, ?_⟩
  · intro a b
    have hdot_inner : ∀ x y : E, dotProduct (eE x) (eE y) = @inner ℝ E _ x y := fun x y => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      exact dotProduct_comm (eE x) (eE y)
    rcases ha : idxEquiv a with i | i <;> rcases hb : idxEquiv b with j | j
    · simp only [u, ha, hb, Sum.elim_inl]
      rw [hdot_inner]
      have horth : @inner ℝ Vpos _ (b1 i) (b1 j) = if i = j then 1 else 0 := by
        rw [orthonormal_iff_ite.mp b1.orthonormal]
      have hiff : (a = b) ↔ (i = j) := by
        constructor
        · rintro rfl; have := ha.symm.trans hb; exact Sum.inl.inj this
        · rintro rfl; exact idxEquiv.injective (ha.trans hb.symm)
      simpa [hiff] using horth
    · simp only [u, ha, hb, Sum.elim_inl, Sum.elim_inr]
      have hne : a ≠ b := fun h => by subst h; cases ha.symm.trans hb
      rw [if_neg hne]
      exact sym_skew_orthogonal _ _ (b1 i).property (b2 j).property
    · simp only [u, ha, hb, Sum.elim_inl, Sum.elim_inr]
      have hne : a ≠ b := fun h => by subst h; cases ha.symm.trans hb
      rw [if_neg hne, dotProduct_comm]
      exact sym_skew_orthogonal _ _ (b1 j).property (b2 i).property
    · simp only [u, ha, hb, Sum.elim_inr]
      rw [hdot_inner]
      have horth : @inner ℝ Vneg _ (b2 i) (b2 j) = if i = j then 1 else 0 := by
        rw [orthonormal_iff_ite.mp b2.orthonormal]
      have hiff : (a = b) ↔ (i = j) := by
        constructor
        · rintro rfl; have := ha.symm.trans hb; exact Sum.inr.inj this
        · rintro rfl; exact idxEquiv.injective (ha.trans hb.symm)
      simpa [hiff] using horth
  · intro a
    rcases ha : idxEquiv a with i | j
    · simp only [u, μ, ha, Sum.elim_inl]
      have heig := hTpos_sym.apply_eigenvectorBasis rfl i
      have hval : Tlin (b1 i).val = ev1 i • (b1 i).val := congrArg Subtype.val heig
      ext k
      have hk := congrFun (congrArg eE hval) k
      simpa [Tlin] using hk
    · simp only [u, μ, ha, Sum.elim_inr]
      have heig := hTneg_sym.apply_eigenvectorBasis rfl j
      have hval : Tlin (b2 j).val = ev2 j • (b2 j).val := congrArg Subtype.val heig
      ext k
      have hk := congrFun (congrArg eE hval) k
      simpa [Tlin] using hk
  · intro a
    rcases ha : idxEquiv a with i | j
    · left; simp only [u, ha, Sum.elim_inl]; exact (b1 i).property
    · right; simp only [u, ha, Sum.elim_inr]; exact (b2 j).property

lemma part1_subspaces (n : ℕ) (t : ℕ → ℝ) :
    let T := symToeplitz n t
    (∀ u v : Fin n → ℝ, IsSymVec u → IsSkewVec v → dotProduct u v = 0) ∧
    (∀ v : Fin n → ℝ, IsSymVec v → IsSymVec (T *ᵥ v)) ∧
    (∀ v : Fin n → ℝ, IsSkewVec v → IsSkewVec (T *ᵥ v)) ∧
    (∀ v : Fin n → ℝ, ∃ v_sym v_skew : Fin n → ℝ,
      IsSymVec v_sym ∧ IsSkewVec v_skew ∧ v = v_sym + v_skew) ∧
    (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → T *ᵥ v = μ • v →
      (∀ u : Fin n → ℝ, T *ᵥ u = μ • u → ∃ c : ℝ, u = c • v) →
      IsSymVec v ∨ IsSkewVec v) ∧
    (∃ (μ : Fin n → ℝ) (u : Fin n → (Fin n → ℝ)),
      (∀ a b : Fin n, dotProduct (u a) (u b) = if a = b then 1 else 0) ∧
      (∀ a : Fin n, T *ᵥ u a = μ a • u a) ∧
      (∀ a : Fin n, IsSymVec (u a) ∨ IsSkewVec (u a))) :=
  ⟨sym_skew_orthogonal, sym_invariant t, skew_invariant t, sym_skew_decomp,
   simple_eigenvector_parity t, parity_orthonormal_eigenbasis n t⟩

lemma part1_cantoni_butler (m : ℕ) (t : ℕ → ℝ) :
    let Q := cantoniButlerQ m
    let A := toeplitzBlockA m t
    let B := toeplitzBlockB m t
    let Jm := exchangeMatrix m
    Qᵀ * Q = 1 ∧
    Q * Qᵀ = 1 ∧
    Qᵀ * symToeplitz (m + m) t * Q = cantoniButlerDiag m t ∧
    (A + B * Jm)ᵀ = A + B * Jm ∧
    (A - B * Jm)ᵀ = A - B * Jm ∧
    ((symToeplitz (m + m) t).PosDef → (A + B * Jm).PosDef ∧ (A - B * Jm).PosDef) := by
  intro Q A B Jm
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let Qblk : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    (1 / Real.sqrt 2) • Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 1 Jm (-Jm)
  let Tblk : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    Matrix.fromBlocks A B (Jm * B * Jm) (Jm * A * Jm)
  let Dblk : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (A + B * Jm) 0 0 (A - B * Jm)
  have hQ_eq : Q = Matrix.reindex e e Qblk := by
    ext i j; rfl
  have hD_eq : cantoniButlerDiag m t = Matrix.reindex e e Dblk := by
    ext i j; rfl
  have hT_eq : symToeplitz (m + m) t = Matrix.reindex e e Tblk := by
    ext i j
    have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
    have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
    conv_lhs => rw [hi, hj]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases e.symm i with i1 | i2 <;> rcases e.symm j with j1 | j2
    · rfl
    · rfl
    · simp only [Tblk, Matrix.fromBlocks_apply₂₁]
      rw [mul_exchangeMatrix_apply, exchangeMatrix_mul_apply]
      simp only [B, toeplitzBlockB, symToeplitz, Matrix.of_apply]
      congr 1
      have hi2 := i2.isLt; have hj1 := j1.isLt
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_castAdd, Fin.val_rev, Nat.dist]
      omega
    · simp only [Tblk, Matrix.fromBlocks_apply₂₂]
      rw [mul_exchangeMatrix_apply, exchangeMatrix_mul_apply]
      simp only [A, toeplitzBlockA, symToeplitz, Matrix.of_apply]
      congr 1
      have hi2 := i2.isLt; have hj2 := j2.isLt
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_castAdd, Fin.val_rev, Nat.dist]
      omega
  have hJ_tr : Jmᵀ = Jm := exchangeMatrix_transpose m
  have hJ_sq : Jm * Jm = 1 := exchangeMatrix_sq m
  have hsqrt2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hQblk_tr : Qblkᵀ = (1 / Real.sqrt 2) • Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) Jm 1 (-Jm) := by
    simp [Qblk, Matrix.fromBlocks_transpose, hJ_tr]
  have hQTQ_blk : Qblkᵀ * Qblk = 1 := by
    rw [hQblk_tr]
    simp only [Qblk, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt2,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, hJ_sq, add_neg_cancel]
    ext (i | i) (j | j)
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, Sum.inl.injEq]
      by_cases hij : i = j <;> simp [hij]
      norm_num
    · simp
    · simp
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, Sum.inr.injEq]
      by_cases hij : i = j <;> simp [hij]
      norm_num
  have hQQT_blk : Qblk * Qblkᵀ = 1 := by
    rw [hQblk_tr]
    simp only [Qblk, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt2,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, hJ_sq, add_neg_cancel]
    ext (i | i) (j | j)
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, Sum.inl.injEq]
      by_cases hij : i = j <;> simp [hij]
      norm_num
    · simp
    · simp
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, Sum.inr.injEq]
      by_cases hij : i = j <;> simp [hij]
      norm_num
  have hdiag_blk : Qblkᵀ * Tblk * Qblk = Dblk := by
    rw [hQblk_tr]
    have hmul_assoc_J : ∀ M : Matrix (Fin m) (Fin m) ℝ, M * Jm * Jm = M := fun M => by
      rw [Matrix.mul_assoc, hJ_sq, Matrix.mul_one]
    have hJ_mul_assoc : ∀ M : Matrix (Fin m) (Fin m) ℝ, Jm * (Jm * M) = M := fun M => by
      rw [← Matrix.mul_assoc, hJ_sq, Matrix.one_mul]
    simp only [Qblk, Tblk, Dblk, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt2,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc,
      hmul_assoc_J, hJ_mul_assoc]
    ext (i | i) (j | j)
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, smul_eq_mul]
      ring
  have hQ_tr : Qᵀ = Matrix.reindex e e Qblkᵀ := by
    ext i j; rfl
  have hreindex_mul : ∀ M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ,
      Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := fun M N => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => M (e.symm i) k * N k (e.symm j))
  have hreindex_one : Matrix.reindex e e (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) = 1 := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  have hQTQ : Qᵀ * Q = 1 := by
    rw [hQ_tr, hQ_eq, hreindex_mul, hQTQ_blk, hreindex_one]
  have hQQT : Q * Qᵀ = 1 := by
    rw [hQ_tr, hQ_eq, hreindex_mul, hQQT_blk, hreindex_one]
  have hdiag : Qᵀ * symToeplitz (m + m) t * Q = cantoniButlerDiag m t := by
    rw [hQ_tr, hQ_eq, hT_eq, hD_eq, hreindex_mul, hreindex_mul, hdiag_blk]
  have hA_sym : Aᵀ = A := by
    ext i j
    simp [A, toeplitzBlockA, symToeplitz, Nat.dist_comm]
  have hBJ_sym : (B * Jm)ᵀ = B * Jm := by
    ext i j
    rw [Matrix.transpose_apply, mul_exchangeMatrix_apply, mul_exchangeMatrix_apply]
    simp only [B, toeplitzBlockB, symToeplitz, Matrix.of_apply]
    congr 1
    have hi := i.isLt; have hj := j.isLt
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd,
      Fin.val_castAdd, Fin.val_rev, Nat.dist]
    omega
  have hplus_sym : (A + B * Jm)ᵀ = A + B * Jm := by
    rw [Matrix.transpose_add, hA_sym, hBJ_sym]
  have hminus_sym : (A - B * Jm)ᵀ = A - B * Jm := by
    rw [Matrix.transpose_sub, hA_sym, hBJ_sym]
  refine ⟨hQTQ, hQQT, hdiag, hplus_sym, hminus_sym, fun hPD => ?_⟩
  have hD_PD : (cantoniButlerDiag m t).PosDef := by
    rw [← hdiag]
    have hD_herm : (Qᵀ * symToeplitz (m + m) t * Q).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        symToeplitz_transpose, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hD_herm fun v hv => ?_
    have hQv_ne : Q *ᵥ v ≠ 0 := by
      intro h0
      have h1 : Qᵀ *ᵥ (Q *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec] at h1
      exact hv h1
    have hpos := hPD.dotProduct_mulVec_pos hQv_ne
    have hquad_eq : star v ⬝ᵥ ((Qᵀ * symToeplitz (m + m) t * Q) *ᵥ v) =
        star (Q *ᵥ v) ⬝ᵥ (symToeplitz (m + m) t *ᵥ (Q *ᵥ v)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [hquad_eq]
    exact hpos
  constructor
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hplus_sym)
      fun x hx => ?_
    let v : Fin (m + m) → ℝ := fun i => Sum.elim x 0 (e.symm i)
    have hv : v ≠ 0 := by
      intro h0
      apply hx; ext i
      have hi := congrFun h0 (e (Sum.inl i))
      simpa [v] using hi
    have hpos := hD_PD.dotProduct_mulVec_pos hv
    have heq : dotProduct v (cantoniButlerDiag m t *ᵥ v) = dotProduct x ((A + B * Jm) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, v, hD_eq, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      simp [Dblk]
    simpa [star_trivial, heq] using hpos
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hminus_sym)
      fun x hx => ?_
    let v : Fin (m + m) → ℝ := fun i => Sum.elim 0 x (e.symm i)
    have hv : v ≠ 0 := by
      intro h0
      apply hx; ext i
      have hi := congrFun h0 (e (Sum.inr i))
      simpa [v] using hi
    have hpos := hD_PD.dotProduct_mulVec_pos hv
    have heq : dotProduct v (cantoniButlerDiag m t *ᵥ v) = dotProduct x ((A - B * Jm) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, v, hD_eq, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      simp [Dblk]
    simpa [star_trivial, heq] using hpos

/-! ### Section 2: Part 2 — Exact Closed-Form Tridiagonal SPD Toeplitz (DST-I Basis) -/

private lemma sin_nat_mul_pi (m : ℕ) : Real.sin ((m : ℝ) * Real.pi) = 0 :=
  Real.sin_nat_mul_pi m

private lemma sin_nat_mul_pi_sub (m : ℕ) (x : ℝ) :
    Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi - x) = (-1 : ℝ) ^ m * Real.sin x := by
  induction m with
  | zero => simp [Real.sin_pi_sub]
  | succ m ih =>
    have heq : ((m + 1 + 1 : ℕ) : ℝ) * Real.pi - x =
        (((m + 1 : ℕ) : ℝ) * Real.pi - x) + Real.pi := by push_cast; ring
    rw [heq, Real.sin_add_pi, ih, pow_succ]
    ring

lemma dst_eigenvector (n : ℕ) (a b : ℝ) (k : Fin n) :
    symToeplitz n (tridiagSeq a b) *ᵥ dstVec n k = dstEig n a b k • dstVec n k := by
  ext j
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
  set c : ℝ := Real.sqrt (2 / ((n : ℝ) + 1))
  have hdst : ∀ l : Fin n, dstVec n k l = c * Real.sin (((l.val + 1 : ℕ) : ℝ) * θ) := fun l => by
    unfold dstVec
    congr 2
    dsimp [θ]; ring
  have hsum : (symToeplitz n (tridiagSeq a b) *ᵥ dstVec n k) j =
      a * dstVec n k j +
      b * (c * Real.sin ((j.val : ℝ) * θ)) +
      b * (c * Real.sin (((j.val + 2 : ℕ) : ℝ) * θ)) := by
    simp only [Matrix.mulVec, dotProduct, symToeplitz, Matrix.of_apply, tridiagSeq]
    -- Isolate l = j, l = j - 1 (if j > 0), l = j + 1 (if j + 1 < n)
    have hsplit : ∀ l : Fin n,
        (if Nat.dist j.val l.val = 0 then a else if Nat.dist j.val l.val = 1 then b else 0) *
          dstVec n k l =
        (if l = j then a * dstVec n k l else 0) +
        (if l.val + 1 = j.val then b * dstVec n k l else 0) +
        (if j.val + 1 = l.val then b * dstVec n k l else 0) := by
      intro l
      by_cases h0 : l = j
      · subst h0
        simp
      · have hne0 : Nat.dist j.val l.val ≠ 0 := by
          intro hd; exact h0 (Fin.ext (Nat.eq_of_dist_eq_zero hd).symm)
        by_cases hprev : l.val + 1 = j.val
        · have hd1 : Nat.dist j.val l.val = 1 := by simp [Nat.dist]; omega
          have hnotnext : ¬ j.val + 1 = l.val := by omega
          simp [h0, hd1, hprev, hnotnext]
        · by_cases hnext : j.val + 1 = l.val
          · have hd1 : Nat.dist j.val l.val = 1 := by simp [Nat.dist]; omega
            simp [h0, hd1, hprev, hnext]
          · have hne1 : Nat.dist j.val l.val ≠ 1 := by simp [Nat.dist]; omega
            simp [h0, hne0, hne1, hprev, hnext]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ l : Fin n, (if l = j then a * dstVec n k l else 0) = a * dstVec n k j := by
      simp
    have hprev_sum : ∑ l : Fin n, (if l.val + 1 = j.val then b * dstVec n k l else 0) =
        b * (c * Real.sin ((j.val : ℝ) * θ)) := by
      by_cases hj0 : j.val = 0
      · have h0 : ∀ l : Fin n, ¬ l.val + 1 = j.val := fun l => by omega
        simp [hj0]
      · set l0 : Fin n := ⟨j.val - 1, by omega⟩
        have huniq : ∀ l : Fin n, (l.val + 1 = j.val) ↔ l = l0 := fun l => by
          constructor
          · intro h; exact Fin.ext (by dsimp [l0]; omega)
          · rintro rfl; dsimp [l0]; omega
        simp_rw [huniq]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ l0), hdst l0]
        have heq : ((l0.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by
          exact_mod_cast (by dsimp [l0]; omega : l0.val + 1 = j.val)
        rw [heq]
    have hnext_sum : ∑ l : Fin n, (if j.val + 1 = l.val then b * dstVec n k l else 0) =
        b * (c * Real.sin (((j.val + 2 : ℕ) : ℝ) * θ)) := by
      by_cases hjn : j.val + 1 < n
      · set l1 : Fin n := ⟨j.val + 1, hjn⟩
        have huniq : ∀ l : Fin n, (j.val + 1 = l.val) ↔ l = l1 := fun l => by
          constructor
          · intro h; exact Fin.ext (by dsimp [l1]; omega)
          · rintro rfl; dsimp [l1]
        simp_rw [huniq]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ l1), hdst l1]
      · have h0 : ∀ l : Fin n, ¬ j.val + 1 = l.val := fun l => by omega
        have hlast : j.val + 2 = n + 1 := by omega
        have harg : ((j.val + 2 : ℕ) : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
          rw [hlast]; dsimp [θ]
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          rw [Nat.cast_add, Nat.cast_one]
          field_simp [hne]
        rw [harg, sin_nat_mul_pi, mul_zero, mul_zero]
        simp [h0]
    rw [hdiag, hprev_sum, hnext_sum]
  rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul, dstEig, hdst j]
  have htrig : Real.sin ((j.val : ℝ) * θ) + Real.sin (((j.val + 2 : ℕ) : ℝ) * θ) =
      2 * Real.sin (((j.val + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
    have h1 : (j.val : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have h2 : ((j.val + 2 : ℕ) : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  have hθ : ((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) = θ := rfl
  rw [hθ]
  linear_combination b * c * htrig

-- Helper: ∑_{j=1}^n cos(m * j * π / (n+1)) for nonzero integer m with |m| < 2(n+1)
private lemma sum_cos_pi_div (n : ℕ) (m : ℤ) (hm0 : m ≠ 0) (hm_lt : m.natAbs < 2 * (n + 1)) :
    ∑ j : Fin n, Real.cos ((m : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      if Even m then -1 else 0 := by
  let θ : ℝ := (m : ℝ) * Real.pi / ((n : ℝ) + 1)
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have hreal : θ = (q : ℝ) * (2 * Real.pi) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have h2 : (θ : ℂ) = ((q : ℝ) * (2 * Real.pi) : ℝ) := by
        apply mul_left_cancel₀ hI
        calc Complex.I * (θ : ℂ) = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = Complex.I * ((q : ℝ) * (2 * Real.pi) : ℝ) := by push_cast; ring
      exact_mod_cast h2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hmq : (m : ℝ) = (q : ℝ) * (2 * ((n : ℝ) + 1)) := by
      dsimp [θ] at hreal
      field_simp [hpi, hn1] at hreal
      linarith
    have hmq_int : m = q * (2 * ((n : ℤ) + 1)) := by exact_mod_cast hmq
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at hmq_int; exact hm0 hmq_int
    · have hge : 2 * (n + 1) ≤ m.natAbs := by
        rw [hmq_int, Int.natAbs_mul]
        have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
        have h2n : (2 * ((n : ℤ) + 1)).natAbs = 2 * (n + 1) := by omega
        rw [h2n]
        nlinarith
      omega
  have hz_pow : z ^ (n + 1) = if Even m then (1 : ℂ) else -1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : ((n + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) = ((m : ℂ) * Real.pi) * Complex.I := by
      dsimp [θ]
      have hn1 : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
      push_cast
      field_simp
    rw [harg]
    by_cases hev : Even m
    · rw [if_pos hev]
      obtain ⟨k, rfl⟩ := hev
      have : (((k + k : ℤ) : ℂ) * Real.pi) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    · rw [if_neg hev]
      rw [Int.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have : (((2 * k + 1 : ℤ) : ℂ) * Real.pi) * Complex.I =
          (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  have hgeom : ∑ j ∈ Finset.range (n + 1), z ^ j = (1 - z ^ (n + 1)) / (1 - z) := by
    have h := geom_sum_mul z (n + 1)
    have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
    have h2 : (∑ j ∈ Finset.range (n + 1), z ^ j) * (1 - z) = 1 - z ^ (n + 1) := by
      have : (∑ j ∈ Finset.range (n + 1), z ^ j) * (z - 1) = z ^ (n + 1) - 1 := h
      linear_combination -this
    exact eq_div_of_mul_eq hsub h2
  -- Real part of ∑_{j=0}^n z^j
  have hre_sum : (∑ j ∈ Finset.range (n + 1), z ^ j).re =
      1 + ∑ j : Fin n, Real.cos ((m : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm, Complex.add_re, Complex.one_re, Complex.re_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos ((m : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) n]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : ((j + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        (((j + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
    congr 1; dsimp [θ]; ring
  -- Real part of (1 - z^(n+1)) / (1 - z)
  have hre_rhs : ((1 - z ^ (n + 1)) / (1 - z)).re = if Even m then 0 else 1 := by
    rw [hz_pow]
    by_cases hev : Even m
    · simp [hev]
    · rw [if_neg hev, if_neg hev]
      have h2 : (1 - (-1 : ℂ)) / (1 - z) = 2 / (1 - z) := by ring
      rw [h2]
      -- For |z| = 1, z ≠ 1: (2/(1-z)).re = 1 since 1/(1-z) + 1/(1-conj z) = 1
      have hnorm : Complex.normSq z = 1 := by
        dsimp [z]
        rw [Complex.normSq_eq_norm_sq, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
        norm_num
      have hconj : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, hnorm, Complex.ofReal_one]
      have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
      have hsubc : 1 - starRingEnd ℂ z ≠ 0 := by
        intro hc
        have : starRingEnd ℂ (1 - z) = 0 := by simpa using hc
        exact hsub ((map_eq_zero (starRingEnd ℂ)).mp this)
      have hsum_conj : (1 : ℂ) / (1 - z) + 1 / (1 - starRingEnd ℂ z) = 1 := by
        field_simp [hsub, hsubc]
        linear_combination -hconj
      have hre2 : (2 / (1 - z)).re = ((1 : ℂ) / (1 - z) + 1 / (1 - starRingEnd ℂ z)).re := by
        have hcc : (1 : ℂ) / (1 - starRingEnd ℂ z) = starRingEnd ℂ (1 / (1 - z)) := by simp
        rw [hcc, Complex.add_re, Complex.conj_re]
        have : (2 : ℂ) / (1 - z) = (1 : ℂ) / (1 - z) + 1 / (1 - z) := by ring
        rw [this, Complex.add_re]
      rw [hre2, hsum_conj, Complex.one_re]
  have hcomb := congrArg Complex.re hgeom
  rw [hre_sum, hre_rhs] at hcomb
  split_ifs at hcomb ⊢ <;> linarith

lemma dst_orthonormal (n : ℕ) (k l : Fin n) :
    dotProduct (dstVec n k) (dstVec n l) = if k = l then 1 else 0 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprod : ∀ j : Fin n,
      dstVec n k j * dstVec n l j =
        (1 / ((n : ℝ) + 1)) *
          (Real.cos ((((k.val : ℤ) - (l.val : ℤ)) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) -
           Real.cos ((((k.val + l.val + 2 : ℕ) : ℤ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) := by
    intro j
    unfold dstVec
    have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) :=
      Real.mul_self_sqrt (by positivity)
    set α : ℝ := ((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
    set β : ℝ := ((l.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
    have hdiff : α - β = (((k.val : ℤ) - (l.val : ℤ)) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      dsimp [α, β]; push_cast; ring
    have hadd : α + β = (((k.val + l.val + 2 : ℕ) : ℤ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      dsimp [α, β]; push_cast; ring
    have htrig : 2 * (Real.sin α * Real.sin β) = Real.cos (α - β) - Real.cos (α + β) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [← hdiff, ← hadd]
    calc Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin α * (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin β)
        = (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1))) * (Real.sin α * Real.sin β) := by ring
      _ = (2 / ((n : ℝ) + 1)) * (Real.sin α * Real.sin β) := by rw [hsq]
      _ = (1 / ((n : ℝ) + 1)) * (2 * (Real.sin α * Real.sin β)) := by ring
      _ = (1 / ((n : ℝ) + 1)) * (Real.cos (α - β) - Real.cos (α + β)) := by rw [htrig]
  simp only [dotProduct]
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hm2_ne : ((k.val + l.val + 2 : ℕ) : ℤ) ≠ 0 := by omega
  have hm2_lt : (((k.val + l.val + 2 : ℕ) : ℤ)).natAbs < 2 * (n + 1) := by omega
  have hsum2 := sum_cos_pi_div n ((k.val + l.val + 2 : ℕ) : ℤ) hm2_ne hm2_lt
  rw [hsum2]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hev : Even ((k.val + k.val + 2 : ℕ) : ℤ) := ⟨(k.val + 1 : ℤ), by omega⟩
    rw [if_pos hev]
    simp only [sub_self, zero_mul, zero_div, Real.cos_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn1_pos.ne']
    ring
  · rw [if_neg hkl]
    have hm1_ne : ((k.val : ℤ) - (l.val : ℤ)) ≠ 0 := by
      intro h; apply hkl; exact Fin.ext (by omega)
    have hm1_lt : ((k.val : ℤ) - (l.val : ℤ)).natAbs < 2 * (n + 1) := by omega
    have hsum1 := sum_cos_pi_div n ((k.val : ℤ) - (l.val : ℤ)) hm1_ne hm1_lt
    simp only [Int.cast_sub, Int.cast_natCast] at hsum1 ⊢
    rw [hsum1]
    have hpar : Even ((k.val : ℤ) - (l.val : ℤ)) ↔ Even ((k.val + l.val + 2 : ℕ) : ℤ) := by
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q + l.val + 1, by omega⟩
      · rintro ⟨q, hq⟩; exact ⟨q - l.val - 1, by omega⟩
    by_cases hev : Even ((k.val : ℤ) - (l.val : ℤ))
    · rw [if_pos hev, if_pos (hpar.mp hev)]; ring
    · rw [if_neg hev, if_neg (mt hpar.mpr hev)]; ring

lemma dst_parity (n : ℕ) (k : Fin n) :
    exchangeMatrix n *ᵥ dstVec n k = ((-1 : ℝ) ^ k.val) • dstVec n k := by
  ext j
  rw [exchangeMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
  unfold dstVec
  have harg : ((k.val + 1 : ℕ) : ℝ) * ((j.rev.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) =
      ((k.val + 1 : ℕ) : ℝ) * Real.pi -
      ((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
    have hrev : j.rev.val + 1 + (j.val + 1) = n + 1 := by simp [Fin.val_rev]; omega
    have hrevR : ((j.rev.val + 1 : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      exact_mod_cast hrev
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    nlinarith
  rw [harg, sin_nat_mul_pi_sub]
  ring

lemma dst_posDef_iff (n : ℕ) (a b : ℝ) (hn : 1 ≤ n) :
    (symToeplitz n (tridiagSeq a b)).PosDef ↔
      2 * |b| * Real.cos (Real.pi / ((n : ℝ) + 1)) < a := by
  set T := symToeplitz n (tridiagSeq a b)
  -- Express quadratic form xᵀ T x in the DST-I orthonormal basis
  have hV_orth : (Matrix.of (fun i k => dstVec n k i))ᵀ * (Matrix.of (fun i k => dstVec n k i)) = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact dst_orthonormal n k l
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => dstVec n k i
  have hV_mul_tr : V * Vᵀ = 1 := mul_eq_one_comm.mp hV_orth
  have hTV : T * V = V * Matrix.diagonal (dstEig n a b) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, V, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h := congrFun (dst_eigenvector n a b k) i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  have hquad : ∀ x : Fin n → ℝ,
      dotProduct x (T *ᵥ x) = ∑ k : Fin n, dstEig n a b k * ((Vᵀ *ᵥ x) k) ^ 2 := by
    intro x
    have hT_decomp : T = V * Matrix.diagonal (dstEig n a b) * Vᵀ := by
      calc T = T * (V * Vᵀ) := by rw [hV_mul_tr, Matrix.mul_one]
        _ = (T * V) * Vᵀ := by rw [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (dstEig n a b) * Vᵀ := by rw [hTV]
    conv_lhs => rw [hT_decomp]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro hPD
    have hpos_eig : ∀ k : Fin n, 0 < dstEig n a b k := by
      intro k
      have hvk_ne : dstVec n k ≠ 0 := by
        intro h0
        have h1 := dst_orthonormal n k k
        simp [h0] at h1
      have hpos := hPD.dotProduct_mulVec_pos hvk_ne
      rw [star_trivial, dst_eigenvector, dotProduct_smul, dst_orthonormal, if_pos rfl,
        smul_eq_mul, mul_one] at hpos
      exact hpos
    have h0 := hpos_eig ⟨0, by omega⟩
    have hlast := hpos_eig ⟨n - 1, by omega⟩
    have hcos_last : Real.cos ((((n - 1) + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
        -Real.cos (Real.pi / ((n : ℝ) + 1)) := by
      have harg : (((n - 1) + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) =
          Real.pi - Real.pi / ((n : ℝ) + 1) := by
        have h1 : (n - 1) + 1 = n := by omega
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [h1]; field_simp [hn1]; ring
      rw [harg, Real.cos_pi_sub]
    unfold dstEig at h0 hlast
    simp only [zero_add, Nat.cast_one, one_mul] at h0
    rw [hcos_last] at hlast
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]; linarith
    · rw [abs_of_neg hb]; linarith
  · intro ha
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symToeplitz_isHermitian n _) fun x hx => ?_
    rw [star_trivial, hquad x]
    have hcos_bound : ∀ k : Fin n,
        |Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))| ≤
          Real.cos (Real.pi / ((n : ℝ) + 1)) := by
      intro k
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hle1 : Real.pi / ((n : ℝ) + 1) ≤ ((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn1_pos)
        have hk1 : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.val + 1)
        nlinarith
      have hle2 : ((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) ≤
          Real.pi - Real.pi / ((n : ℝ) + 1) := by
        have hk2 : ((k.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ n)
        rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn1_pos]
        nlinarith
      have hup : Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ≤
          Real.cos (Real.pi / ((n : ℝ) + 1)) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by rw [div_le_iff₀ hn1_pos]; nlinarith⟩
          ⟨by positivity, by linarith [div_pos hpi_pos hn1_pos]⟩ hle1
      have hlo : -Real.cos (Real.pi / ((n : ℝ) + 1)) ≤
          Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
        rw [← Real.cos_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by linarith [div_pos hpi_pos hn1_pos]⟩
          ⟨by rw [sub_nonneg, div_le_iff₀ hn1_pos]; nlinarith, by linarith [div_pos hpi_pos hn1_pos]⟩
          hle2
      exact abs_le.mpr ⟨hlo, hup⟩
    have heig_pos : ∀ k : Fin n, 0 < dstEig n a b k := by
      intro k
      unfold dstEig
      have h1 := hcos_bound k
      have h2 : |b * Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))| ≤
          |b| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
      have h3 : -(|b| * Real.cos (Real.pi / ((n : ℝ) + 1))) ≤
          b * Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
        (abs_le.mp h2).1
      linarith
    have hVtx_ne : Vᵀ *ᵥ x ≠ 0 := by
      intro h0
      have h1 : V *ᵥ (Vᵀ *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hV_mul_tr, Matrix.one_mulVec] at h1
      exact hx h1
    obtain ⟨k0, hk0⟩ : ∃ k0 : Fin n, (Vᵀ *ᵥ x) k0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hVtx_ne (funext hall)
    have hterm_pos : 0 < dstEig n a b k0 * ((Vᵀ *ᵥ x) k0) ^ 2 :=
      mul_pos (heig_pos k0) (sq_pos_of_ne_zero hk0)
    have hsum_ge : dstEig n a b k0 * ((Vᵀ *ᵥ x) k0) ^ 2 ≤
        ∑ k : Fin n, dstEig n a b k * ((Vᵀ *ᵥ x) k) ^ 2 :=
      Finset.single_le_sum (fun k _ => mul_nonneg (le_of_lt (heig_pos k)) (sq_nonneg _))
        (Finset.mem_univ k0)
    linarith

lemma part2_tridiagonal (n : ℕ) (a b : ℝ) :
    (∀ k : Fin n, symToeplitz n (tridiagSeq a b) *ᵥ dstVec n k = dstEig n a b k • dstVec n k) ∧
    (∀ k l : Fin n, dotProduct (dstVec n k) (dstVec n l) = if k = l then 1 else 0) ∧
    (∀ k : Fin n, exchangeMatrix n *ᵥ dstVec n k = ((-1 : ℝ) ^ k.val) • dstVec n k) ∧
    (1 ≤ n →
      ((symToeplitz n (tridiagSeq a b)).PosDef ↔
        2 * |b| * Real.cos (Real.pi / ((n : ℝ) + 1)) < a)) :=
  ⟨dst_eigenvector n a b, dst_orthonormal n, dst_parity n, dst_posDef_iff n a b⟩

/-! ### Section 3: Part 3 — Circulant Embedding and Unitary DFT Diagonalization -/

lemma part3_circulant_embed (n : ℕ) (t : ℕ → ℝ) (hn : 1 ≤ n) :
    let C := circulant (circEmbedSeq n t)
    Cᵀ = C ∧
    ∀ i j : Fin n,
      C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = symToeplitz n t i j := by
  intro C
  have : NeZero (2 * n) := ⟨by omega⟩
  have hsym_seq : ∀ r : Fin (2 * n), circEmbedSeq n t (-r) = circEmbedSeq n t r := by
    intro r
    unfold circEmbedSeq
    by_cases hr0 : r.val = 0
    · have h0 : r = 0 := Fin.ext hr0
      subst h0; simp
    · have hr_ne : r ≠ 0 := fun h => hr0 (by simp [h])
      have hneg_val : (-r).val = 2 * n - r.val := by
        rw [Fin.val_neg]; simp [hr_ne]
      rw [hneg_val]
      have hrlt := r.isLt
      by_cases hle : r.val ≤ n
      · by_cases heq : r.val = n
        · have : 2 * n - r.val = n := by omega
          rw [if_pos (by omega), if_pos hle, this, heq]
        · have hgt : ¬ 2 * n - r.val ≤ n := by omega
          have hsub : 2 * n - (2 * n - r.val) = r.val := by omega
          rw [if_neg hgt, if_pos hle, hsub]
      · have hle2 : 2 * n - r.val ≤ n := by omega
        rw [if_pos hle2, if_neg hle]
  constructor
  · ext i j
    simp only [C, Matrix.transpose_apply, circulant, Matrix.of_apply]
    rw [← neg_sub i j, hsym_seq]
  · intro i j
    simp only [C, circulant, Matrix.of_apply, circEmbedSeq, symToeplitz]
    set i' : Fin (2 * n) := ⟨i.val, by omega⟩
    set j' : Fin (2 * n) := ⟨j.val, by omega⟩
    by_cases hji : j.val ≤ i.val
    · have hsub_val : (i' - j').val = i.val - j.val := by
        rw [Fin.sub_def]
        dsimp [i', j']
        have h1 : 2 * n - j.val + i.val = 2 * n + (i.val - j.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub_val, if_pos (by omega)]
      congr 1; simp [Nat.dist]; omega
    · have hsub_val : (i' - j').val = 2 * n + i.val - j.val := by
        rw [Fin.sub_def]
        dsimp [i', j']
        have h1 : 2 * n - j.val + i.val = 2 * n + i.val - j.val := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hsub_val, if_neg (by omega)]
      congr 1; simp [Nat.dist]; omega

private lemma dft_root_sum {m : ℕ} (hm : 1 ≤ m) (d : ℤ) (hd0 : d ≠ 0) (hd_lt : d.natAbs < m) :
    ∑ j : Fin m, Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (d : ℝ) / (m : ℝ))) = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℝ) / (m : ℝ)))
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdm : ((d : ℝ) / (m : ℝ) : ℂ) = (q : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * Complex.I * ((d : ℝ) / (m : ℝ) : ℂ)
          = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
        _ = 2 * Real.pi * Complex.I * (q : ℂ) := by ring
    have hdmR : (d : ℝ) / (m : ℝ) = (q : ℝ) := by exact_mod_cast hdm
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hdq : d = q * (m : ℤ) := by
      have : (d : ℝ) = (q : ℝ) * (m : ℝ) := (div_eq_iff hm_ne).mp hdmR
      exact_mod_cast this
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at hdq; exact hd0 hdq
    · have hge : m ≤ d.natAbs := by
        rw [hdq, Int.natAbs_mul, Int.natAbs_natCast]
        have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
        nlinarith
      omega
  have hω_pow : ω ^ m = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / (m : ℂ))) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hm_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum_eq : ∑ j : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (d : ℝ) / (m : ℝ))) =
      ∑ j ∈ Finset.range m, ω ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * (d : ℝ) / (m : ℝ)))) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum_eq]
  have hgeom := geom_sum_mul ω m
  rw [hω_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

lemma part3_dft_diagonalization (m : ℕ) (c : Fin m → ℂ) (hm : 1 ≤ m) :
    let F := dftMatrix m
    Fᴴ * F = 1 ∧
    F * Fᴴ = 1 ∧
    Fᴴ * circulant c * F = Matrix.diagonal (circulantEig c) := by
  intro F
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_sq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt hm_pos), one_div]
  have hF_unitary : Fᴴ * F = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, dftMatrix, Matrix.of_apply,
      Matrix.one_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    let d : ℤ := (l.val : ℤ) - (k.val : ℤ)
    have hsum_rew :
        ∑ j : Fin m,
          ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ)))) *
            (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (l.val : ℝ) / (m : ℝ)))) =
        ((1 / (m : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (d : ℝ) / (m : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ)))) =
          Complex.exp (-(2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ)))) := by
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj]
      have hmul_c : ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) := by exact_mod_cast hsqrt_sq
      calc ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ)))) *
              (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (l.val : ℝ) / (m : ℝ))))
          = (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ)))) *
               Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (l.val : ℝ) / (m : ℝ)))) := by ring
        _ = ((1 / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (d : ℝ) / (m : ℝ))) := by
              rw [hmul_c, ← Complex.exp_add]
              congr 2; simp only [d]; push_cast; ring
    rw [hsum_rew]
    by_cases hkl : k = l
    · subst hkl
      have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      rw [if_pos rfl]
      simp only [d, sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
        Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      push_cast; field_simp
    · rw [if_neg hkl]
      have hd0 : d ≠ 0 := by
        intro h; apply hkl; exact Fin.ext (by omega)
      have hd_lt : d.natAbs < m := by omega
      rw [dft_root_sum hm d hd0 hd_lt, mul_zero]
  have hF_unitary' : F * Fᴴ = 1 := mul_eq_one_comm.mp hF_unitary
  have hCF : circulant c * F = F * Matrix.diagonal (circulantEig c) := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, circulant, Matrix.of_apply, circulantEig]
    rw [← Equiv.sum_comp (Equiv.subLeft j)]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [F, dftMatrix]
    rw [Matrix.of_apply, Matrix.of_apply]
    -- Compare exp(2πi (j - r).val * k / m) with exp(2πi (j.val - r.val) * k / m)
    have hmod : ∃ q : ℤ, ((j - r : Fin m).val : ℤ) = (j.val : ℤ) - (r.val : ℤ) + q * (m : ℤ) := by
      have hj := j.isLt; have hr := r.isLt
      by_cases hrj : r.val ≤ j.val
      · refine ⟨0, ?_⟩
        rw [Fin.val_sub]
        have h1 : m - r.val + j.val = m + (j.val - r.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · refine ⟨1, ?_⟩
        rw [Fin.val_sub]
        have h1 : m - r.val + j.val = m + j.val - r.val := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        omega
    obtain ⟨q, hq⟩ := hmod
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((j - r : Fin m).val : ℝ) * (k.val : ℝ) / (m : ℝ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((r.val : ℝ) * (k.val : ℝ) / (m : ℝ)))) := by
      rw [← Complex.exp_add]
      have hqR : ((j - r : Fin m).val : ℝ) = (j.val : ℝ) - (r.val : ℝ) + (q : ℝ) * (m : ℝ) := by
        exact_mod_cast hq
      have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have harg : 2 * Real.pi * Complex.I * (((j - r : Fin m).val : ℝ) * (k.val : ℝ) / (m : ℝ) : ℂ) =
          (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ) : ℂ) +
           -(2 * Real.pi * Complex.I * ((r.val : ℝ) * (k.val : ℝ) / (m : ℝ) : ℂ))) +
          ((q * (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hqR]; push_cast; field_simp; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp]; ring
  have hdiag : Fᴴ * circulant c * F = Matrix.diagonal (circulantEig c) := by
    rw [Matrix.mul_assoc, hCF, ← Matrix.mul_assoc, hF_unitary, Matrix.one_mul]
  exact ⟨hF_unitary, hF_unitary', hdiag⟩

/-! ### Section 4: Part 4 — Szegő Quadratic-Form Enclosure & Quantitative DFT Residual Bounds -/

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ)))
          (c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c)) θ := (h1.cexp).const_mul c⁻¹
      convert h2 using 1
      field_simp [hc]
    have hcont : Continuous (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      have : c * (1 : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, sub_self]

private lemma integral_cos_mul_exp_two_pi_I (r : ℕ) (hr : 1 ≤ r) (m : ℤ) :
    ∫ θ in (0 : ℝ)..1,
      ((2 * Real.cos (2 * Real.pi * (r : ℝ) * θ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m.natAbs = r then 1 else 0 := by
  have hcos : ∀ θ : ℝ, ((2 * Real.cos (2 * Real.pi * (r : ℝ) * θ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((m + (r : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * (((m - (r : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have hmul : (2 : ℂ) * ((Complex.exp (↑(2 * Real.pi * (r : ℝ) * θ) * Complex.I) +
        Complex.exp (-↑(2 * Real.pi * (r : ℝ) * θ) * Complex.I)) / 2) =
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (θ : ℂ)) +
        Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ) * (θ : ℂ))) := by
      have harg1 : (↑(2 * Real.pi * (r : ℝ) * θ) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (r : ℂ) * (θ : ℂ) := by push_cast; ring
      have harg2 : -(↑(2 * Real.pi * (r : ℝ) * θ) : ℂ) * Complex.I =
          -(2 * Real.pi * Complex.I * (r : ℂ) * (θ : ℂ)) := by push_cast; ring
      rw [harg1, harg2]; ring
    rw [hmul, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  simp_rw [hcos]
  have hint : ∀ k : ℤ, IntervalIntegrable
      (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) volume 0 1 :=
    fun k => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hint _) (hint _),
    integral_exp_two_pi_I_int (m + (r : ℤ)), integral_exp_two_pi_I_int (m - (r : ℤ))]
  by_cases h1 : m + (r : ℤ) = 0
  · have h2 : m - (r : ℤ) ≠ 0 := by omega
    have habs : m.natAbs = r := by omega
    simp [h1, h2, habs]
  · by_cases h2 : m - (r : ℤ) = 0
    · have habs : m.natAbs = r := by omega
      simp [h1, h2, habs]
    · have habs : m.natAbs ≠ r := by omega
      simp [h1, h2, habs]

private lemma szego_fourier_coeff {t : ℕ → ℝ} (ht : Summable (fun r : ℕ => |t r|)) (m : ℤ) :
    ∫ θ in (0 : ℝ)..1,
      ((szegoSymbol t θ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) = (t m.natAbs : ℂ) := by
  have ht_shift : Summable (fun r : ℕ => |t (r + 1)|) := ht.comp_injective Nat.succ_injective
  have hterm_eq : ∀ θ : ℝ, ((szegoSymbol t θ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) =
      (t 0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) +
      ∑' r : ℕ, (t (r + 1) : ℂ) *
        (((2 * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ))) := by
    intro θ
    unfold szegoSymbol
    have hsum_cos : Summable (fun r : ℕ => t (r + 1) * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ)) := by
      refine Summable.of_norm_bounded ht_shift fun r => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_tsum, add_mul, mul_assoc, ← tsum_mul_left, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun r => ?_
    push_cast; ring
  simp_rw [hterm_eq]
  have h0_int : IntervalIntegrable
      (fun θ : ℝ => (t 0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))
      volume 0 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  let f : ℕ → ℝ → ℂ := fun r θ => (t (r + 1) : ℂ) *
    (((2 * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))
  have hf_cont : ∀ r : ℕ, Continuous (f r) := fun r =>
    continuous_const.mul ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hf_norm : ∀ r θ, ‖f r θ‖ ≤ 2 * |t (r + 1)| := fun r θ => by
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ) =
          (((2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ), abs_nonneg (t (r + 1))]
  have hf_int_tsum : IntervalIntegrable (fun θ => ∑' r : ℕ, f r θ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have htsum_bound : ∀ θ, ‖∑' r : ℕ, f r θ‖ ≤ ∑' r : ℕ, (2 * |t (r + 1)|) := fun θ =>
      norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun r => hf_norm r θ) (ht_shift.mul_left 2)) |>.trans
        (Summable.tsum_le_tsum (fun r => hf_norm r θ)
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun r => hf_norm r θ) (ht_shift.mul_left 2)) (ht_shift.mul_left 2))
    refine (integrableOn_const (by simp)).mono' ?_ (Eventually.of_forall htsum_bound)
    exact (Measurable.tsum fun r => (hf_cont r).measurable).aestronglyMeasurable
  rw [intervalIntegral.integral_add h0_int hf_int_tsum, intervalIntegral.integral_const_mul,
    integral_exp_two_pi_I_int m]
  -- Swap integral and tsum via MeasureTheory.integral_tsum
  have hswap : ∫ θ in (0 : ℝ)..1, ∑' r : ℕ, f r θ = ∑' r : ℕ, ∫ θ in (0 : ℝ)..1, f r θ := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_tsum (fun r => (hf_cont r).measurable.aestronglyMeasurable) ?_
    have hle : ∀ r : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖f r θ‖ₑ ≤ ENNReal.ofReal (2 * |t (r + 1)|) := by
      intro r
      calc ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖f r θ‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * |t (r + 1)|) := by
            refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun θ _ => ?_)
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hf_norm r θ)
        _ = ENNReal.ofReal (2 * |t (r + 1)|) := by
            simp [Real.volume_Ioc]
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) (ht_shift.mul_left 2)]
    exact ENNReal.ofReal_lt_top
  rw [hswap]
  have hterm_val : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f r θ =
      if m.natAbs = r + 1 then (t (r + 1) : ℂ) else 0 := by
    intro r
    dsimp [f]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_mul_exp_two_pi_I (r + 1) (by omega) m]
    split_ifs <;> simp
  simp_rw [hterm_val]
  rcases Nat.eq_zero_or_pos m.natAbs with hm0 | hmpos
  · have hm_eq0 : m = 0 := Int.natAbs_eq_zero.mp hm0
    subst hm_eq0
    simp
  · have hm_ne0 : m ≠ 0 := fun h => by subst h; simp at hmpos
    rw [if_neg hm_ne0, mul_zero, zero_add]
    have htsum_single : (∑' r : ℕ, if m.natAbs = r + 1 then (t (r + 1) : ℂ) else 0) =
        (t m.natAbs : ℂ) := by
      rw [tsum_eq_single (m.natAbs - 1)]
      · have h1 : m.natAbs - 1 + 1 = m.natAbs := by omega
        simp [h1]
      · intro r hr
        have hne : m.natAbs ≠ r + 1 := by omega
        simp [hne]
    exact htsum_single

lemma continuous_szegoSymbol {t : ℕ → ℝ} (ht : Summable (fun r : ℕ => |t r|)) :
    Continuous (szegoSymbol t) := by
  unfold szegoSymbol
  refine continuous_const.add (continuous_const.mul ?_)
  have ht_shift : Summable (fun r : ℕ => |t (r + 1)|) := ht.comp_injective Nat.succ_injective
  refine continuous_tsum (fun r => continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))) ht_shift fun r θ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma szego_quadratic_form {t : ℕ → ℝ} (ht : Summable (fun r : ℕ => |t r|))
    (n : ℕ) (v : Fin n → ℝ) :
    dotProduct v (symToeplitz n t *ᵥ v) =
      ∫ θ in (0 : ℝ)..1, szegoSymbol t θ *
        ‖∑ j : Fin n, (v j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)‖ ^ 2 := by
  have hexpand : ∀ θ : ℝ,
      szegoSymbol t θ *
        ‖∑ j : Fin n, (v j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)‖ ^ 2 =
      (∑ j : Fin n, ∑ k : Fin n,
        (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ))).re := by
    intro θ
    set S : ℂ := ∑ j : Fin n, (v j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)
    have hnorm_sq : (‖S‖ ^ 2 : ℝ) = (starRingEnd ℂ S * S).re := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm_sq]
    have hmul_re : szegoSymbol t θ * (starRingEnd ℂ S * S).re =
        (((szegoSymbol t θ : ℝ) : ℂ) * (starRingEnd ℂ S * S)).re := by
      simp
    rw [hmul_re]
    congr 1
    have hconjS : starRingEnd ℂ S =
        ∑ j : Fin n, (v j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℝ) * θ)) := by
      dsimp [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconjS, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp_comb : Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℝ) * θ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) * θ) =
        Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((szegoSymbol t θ : ℝ) : ℂ) *
            ((v j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℝ) * θ)) *
             ((v k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) * θ)))
        = (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℝ) * θ)) *
             Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) * θ)) := by ring
      _ = (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ)) := by
          rw [hexp_comb]
  simp_rw [hexpand]
  have hcont_term : ∀ j k : Fin n, Continuous (fun θ : ℝ =>
      (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ))) :=
    fun j k =>
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_szegoSymbol ht))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hre_int : ∫ θ in (0 : ℝ)..1,
      (∑ j : Fin n, ∑ k : Fin n,
        (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ))).re =
      (∫ θ in (0 : ℝ)..1,
        ∑ j : Fin n, ∑ k : Fin n,
          (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ))).re := by
    have hcont_sum : Continuous (fun θ : ℝ =>
        ∑ j : Fin n, ∑ k : Fin n,
          (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ))) :=
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => hcont_term j k
    exact (Complex.reCLM.intervalIntegral_comp_comm (hcont_sum.intervalIntegrable 0 1))
  rw [hre_int, intervalIntegral.integral_finsetSum fun j _ =>
    (continuous_finsetSum _ fun k _ => hcont_term j k).intervalIntegrable 0 1]
  simp_rw [intervalIntegral.integral_finsetSum fun k _ => (hcont_term _ k).intervalIntegrable 0 1]
  have heval : ∀ j k : Fin n,
      ∫ θ in (0 : ℝ)..1,
        (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ)) =
      ((v j * (t (Nat.dist j.val k.val) * v k) : ℝ) : ℂ) := by
    intro j k
    have hpull : (fun θ : ℝ =>
        (v j : ℂ) * (v k : ℂ) * ((szegoSymbol t θ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ)) : ℂ) * (θ : ℂ))) =
        fun θ : ℝ => ((v j : ℂ) * (v k : ℂ)) * (((szegoSymbol t θ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((((k.val : ℤ) - (j.val : ℤ)) : ℤ) : ℂ) * (θ : ℂ))) := by
      funext θ; push_cast; ring
    rw [hpull, intervalIntegral.integral_const_mul, szego_fourier_coeff ht ((k.val : ℤ) - (j.val : ℤ))]
    have hdist : ((k.val : ℤ) - (j.val : ℤ)).natAbs = Nat.dist j.val k.val := by
      simp [Nat.dist]; omega
    rw [hdist]; push_cast; ring
  simp_rw [heval]
  rw [Complex.re_sum]
  simp only [Complex.re_sum, Complex.ofReal_re, dotProduct, Matrix.mulVec, symToeplitz,
    Matrix.of_apply, Finset.mul_sum]

lemma part4_szego (t : ℕ → ℝ) (ht : Summable (fun r : ℕ => |t r|)) :
    (∀ (n : ℕ) (v : Fin n → ℝ),
      dotProduct v (symToeplitz n t *ᵥ v) =
        ∫ θ in (0 : ℝ)..1, szegoSymbol t θ *
          ‖∑ j : Fin n, (v j : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)‖ ^ 2) ∧
    (∀ (m M : ℝ), (∀ θ ∈ Set.Icc (0 : ℝ) 1, m ≤ szegoSymbol t θ ∧ szegoSymbol t θ ≤ M) →
      ∀ (n : ℕ) (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → symToeplitz n t *ᵥ v = μ • v →
        m ≤ μ ∧ μ ≤ M) ∧
    ((∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < szegoSymbol t θ) →
      ∀ n : ℕ, (symToeplitz n t).PosDef) := by
  -- Parseval identity as the delta-sequence special case of szego_quadratic_form
  have hparseval : ∀ (n : ℕ) (v : Fin n → ℝ),
      dotProduct v v =
        ∫ θ in (0 : ℝ)..1,
          ‖∑ j : Fin n, (v j : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)‖ ^ 2 := by
    intro n v
    let δ : ℕ → ℝ := fun r => if r = 0 then 1 else 0
    have hδ_sum : Summable (fun r : ℕ => |δ r|) := by
      refine summable_of_ne_finset_zero (s := {0}) fun r hr => ?_
      simp [δ, Finset.mem_singleton.not.mp hr]
    have hδ_sym : ∀ θ : ℝ, szegoSymbol δ θ = 1 := fun θ => by
      simp [szegoSymbol, δ]
    have hδ_mat : symToeplitz n δ = 1 := by
      ext i j
      simp only [symToeplitz, Matrix.of_apply, δ, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp [Nat.dist_self]
      · have hne : Nat.dist i.val j.val ≠ 0 := fun hd => h (Fin.ext (Nat.eq_of_dist_eq_zero hd))
        simp [h, hne]
    have hq := szego_quadratic_form hδ_sum n v
    simpa [hδ_mat, hδ_sym] using hq
  have henclose : ∀ (m M : ℝ), (∀ θ ∈ Set.Icc (0 : ℝ) 1, m ≤ szegoSymbol t θ ∧ szegoSymbol t θ ≤ M) →
      ∀ (n : ℕ) (v : Fin n → ℝ),
        m * dotProduct v v ≤ dotProduct v (symToeplitz n t *ᵥ v) ∧
        dotProduct v (symToeplitz n t *ᵥ v) ≤ M * dotProduct v v := by
    intro m M hMM n v
    rw [szego_quadratic_form ht n v, hparseval n v, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hcont_p : Continuous (fun θ : ℝ =>
        ‖∑ j : Fin n, (v j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)‖ ^ 2) :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2
    have hcont_f : Continuous (szegoSymbol t) := continuous_szegoSymbol ht
    constructor
    · refine intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.mul hcont_p |>.intervalIntegrable 0 1)
        (hcont_f.mul hcont_p |>.intervalIntegrable 0 1) fun θ hθ => ?_
      exact mul_le_mul_of_nonneg_right (hMM θ hθ).1 (sq_nonneg _)
    · refine intervalIntegral.integral_mono_on zero_le_one
        (hcont_f.mul hcont_p |>.intervalIntegrable 0 1)
        (continuous_const.mul hcont_p |>.intervalIntegrable 0 1) fun θ hθ => ?_
      exact mul_le_mul_of_nonneg_right (hMM θ hθ).2 (sq_nonneg _)
  refine ⟨szego_quadratic_form ht, ?_, ?_⟩
  · intro m M hMM n μ v hv0 heig
    have hvv : 0 < dotProduct v v := by
      obtain ⟨j0, hj0⟩ : ∃ j0 : Fin n, v j0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      have h1 : 0 < v j0 * v j0 := mul_self_pos.mpr hj0
      have h2 : v j0 * v j0 ≤ ∑ j : Fin n, v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ j0)
      unfold dotProduct; linarith
    have ⟨h1, h2⟩ := henclose m M hMM n v
    rw [heig, dotProduct_smul, smul_eq_mul] at h1 h2
    exact ⟨le_of_mul_le_mul_right h1 hvv, le_of_mul_le_mul_right h2 hvv⟩
  · intro hpos n
    obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr zero_le_one) (continuous_szegoSymbol ht).continuousOn
    obtain ⟨θ₁, hθ₁, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr zero_le_one) (continuous_szegoSymbol ht).continuousOn
    have hm_pos : 0 < szegoSymbol t θ₀ := hpos θ₀ hθ₀
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symToeplitz_isHermitian n t) fun v hv => ?_
    rw [star_trivial]
    have hvv : 0 < dotProduct v v := by
      obtain ⟨j0, hj0⟩ : ∃ j0 : Fin n, v j0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      have h1 : 0 < v j0 * v j0 := mul_self_pos.mpr hj0
      have h2 : v j0 * v j0 ≤ ∑ j : Fin n, v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ j0)
      unfold dotProduct; linarith
    have hlo := (henclose (szegoSymbol t θ₀) (szegoSymbol t θ₁)
      (fun θ hθ => ⟨hmin hθ, hmax hθ⟩) n v).1
    nlinarith

-- Helper: l2NormC equals norm in EuclideanSpace ℂ (Fin n)
private lemma l2NormC_eq_euclidean_norm {n : ℕ} (v : Fin n → ℂ) :
    l2NormC v = ‖WithLp.toLp 2 v‖ := by
  unfold l2NormC
  rw [EuclideanSpace.norm_eq]

lemma part4_dft_residual_trunc (n : ℕ) (t : ℕ → ℝ) (k : Fin n) (hn : 1 ≤ n) :
    let Tc : Matrix (Fin n) (Fin n) ℂ := (symToeplitz n t).map Complex.ofReal
    let fk : ℂ := (truncSymbol n t ((k.val : ℝ) / (n : ℝ)) : ℂ)
    l2NormC (Tc *ᵥ dftMode n k - fk • dftMode n k) ≤
      (2 / Real.sqrt (n : ℝ)) * ∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r| := by
  intro Tc fk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ek : ℤ → ℂ := fun m =>
    ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (m : ℝ) / (n : ℝ)))
  have hek_norm : ∀ m : ℤ, ‖ek m‖ = 1 / Real.sqrt (n : ℝ) := fun m => by
    dsimp [ek]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have harg : 2 * Real.pi * Complex.I * ((k.val : ℂ) * (m : ℂ) / (n : ℂ)) =
        (((2 * Real.pi * ((k.val : ℝ) * (m : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hek_shift : ∀ (j : Fin n) (r : ℕ),
      ((2 * Real.cos (2 * Real.pi * (r : ℝ) * ((k.val : ℝ) / (n : ℝ))) : ℝ) : ℂ) * dftMode n k j =
        ek ((j.val : ℤ) + (r : ℤ)) + ek ((j.val : ℤ) - (r : ℤ)) := by
    intro j r
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    dsimp [dftMode, ek]
    have h2 : (2 : ℂ) * ((Complex.exp (↑(2 * Real.pi * (r : ℝ) * ((k.val : ℝ) / (n : ℝ))) * Complex.I) +
        Complex.exp (-↑(2 * Real.pi * (r : ℝ) * ((k.val : ℝ) / (n : ℝ))) * Complex.I)) / 2) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (r : ℝ) / (n : ℝ) : ℂ)) +
        Complex.exp (-(2 * Real.pi * Complex.I * ((k.val : ℝ) * (r : ℝ) / (n : ℝ) : ℂ))) := by
      have harg1 : (↑(2 * Real.pi * (r : ℝ) * ((k.val : ℝ) / (n : ℝ))) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * ((k.val : ℝ) * (r : ℝ) / (n : ℝ) : ℂ) := by push_cast; ring
      have harg2 : -(↑(2 * Real.pi * (r : ℝ) * ((k.val : ℝ) / (n : ℝ))) : ℂ) * Complex.I =
          -(2 * Real.pi * Complex.I * ((k.val : ℝ) * (r : ℝ) / (n : ℝ) : ℂ)) := by push_cast; ring
      rw [harg1, harg2]; ring
    rw [h2]
    have hplus : Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (r : ℝ) / (n : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (j.val : ℝ) / (n : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (((j.val : ℤ) + (r : ℤ)) : ℝ) / (n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hminus : Complex.exp (-(2 * Real.pi * Complex.I * ((k.val : ℝ) * (r : ℝ) / (n : ℝ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (j.val : ℝ) / (n : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (((j.val : ℤ) - (r : ℤ)) : ℝ) / (n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at hplus hminus ⊢
    linear_combination ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (hplus + hminus)
  -- Express residual vector as boundary sum over r ∈ Ico 1 n
  let uVec : ℕ → EuclideanSpace ℂ (Fin n) := fun r =>
    WithLp.toLp 2 (fun j : Fin n => if n ≤ j.val + r then ek ((j.val : ℤ) + (r : ℤ)) else 0)
  let wVec : ℕ → EuclideanSpace ℂ (Fin n) := fun r =>
    WithLp.toLp 2 (fun j : Fin n => if j.val < r then ek ((j.val : ℤ) - (r : ℤ)) else 0)
  have hres_eq : WithLp.toLp 2 (Tc *ᵥ dftMode n k - fk • dftMode n k) =
      -(∑ r ∈ Finset.Ico 1 n, (t r : ℂ) • (uVec r + wVec r)) := by
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.neg_apply, WithLp.ofLp_neg, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add, uVec, wVec, Pi.add_apply]
    -- Expand (Tc *ᵥ dftMode n k) j by splitting l = j, l > j, l < j
    have hTc_j : (Tc *ᵥ dftMode n k) j =
        (t 0 : ℂ) * dftMode n k j +
        ∑ r ∈ Finset.Ico 1 n, (t r : ℂ) *
          ((if j.val + r < n then ek ((j.val : ℤ) + (r : ℤ)) else 0) +
           (if r ≤ j.val then ek ((j.val : ℤ) - (r : ℤ)) else 0)) := by
      simp only [Matrix.mulVec, dotProduct, Tc, Matrix.map_apply, symToeplitz, Matrix.of_apply]
      have hsplit : ∑ l : Fin n, (t (Nat.dist j.val l.val) : ℂ) * dftMode n k l =
          (t 0 : ℂ) * dftMode n k j +
          (∑ l ∈ Finset.univ.filter (fun l : Fin n => j.val < l.val),
            (t (l.val - j.val) : ℂ) * dftMode n k l) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < j.val),
            (t (j.val - l.val) : ℂ) * dftMode n k l) := by
        have hpart : ∀ l : Fin n,
            (t (Nat.dist j.val l.val) : ℂ) * dftMode n k l =
            (if l = j then (t 0 : ℂ) * dftMode n k l else 0) +
            (if j.val < l.val then (t (l.val - j.val) : ℂ) * dftMode n k l else 0) +
            (if l.val < j.val then (t (j.val - l.val) : ℂ) * dftMode n k l else 0) := by
          intro l
          rcases lt_trichotomy j.val l.val with hlt | heq | hgt
          · have hne : l ≠ j := fun h => by subst h; omega
            have hd : Nat.dist j.val l.val = l.val - j.val := by simp [Nat.dist]; omega
            simp [hne, hlt, hd, not_lt.mpr (le_of_lt hlt)]
          · have hlj : l = j := Fin.ext heq.symm
            subst hlj
            simp [Nat.dist_self]
          · have hne : l ≠ j := fun h => by subst h; omega
            have hd : Nat.dist j.val l.val = j.val - l.val := by simp [Nat.dist]; omega
            simp [hne, hgt, hd, not_lt.mpr (le_of_lt hgt)]
        simp_rw [hpart, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
      rw [hsplit]
      have hhi : ∑ l ∈ Finset.univ.filter (fun l : Fin n => j.val < l.val),
          (t (l.val - j.val) : ℂ) * dftMode n k l =
          ∑ r ∈ Finset.Ico 1 n, (t r : ℂ) * (if j.val + r < n then ek ((j.val : ℤ) + (r : ℤ)) else 0) := by
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun l : Fin n => l.val - j.val) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hl ⊢
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          exact Fin.ext (by omega)
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr
          refine ⟨⟨j.val + r, hr.2⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          congr 1
          dsimp [dftMode, ek]
          congr 2; push_cast
          have hC : (j.val : ℂ) + ((l.val - j.val : ℕ) : ℂ) = (l.val : ℂ) := by
            exact_mod_cast (by omega : j.val + (l.val - j.val) = l.val)
          rw [hC]
      have hlo : ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < j.val),
          (t (j.val - l.val) : ℂ) * dftMode n k l =
          ∑ r ∈ Finset.Ico 1 n, (t r : ℂ) * (if r ≤ j.val then ek ((j.val : ℤ) - (r : ℤ)) else 0) := by
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun l : Fin n => j.val - l.val) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hl ⊢
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          exact Fin.ext (by omega)
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr
          refine ⟨⟨j.val - r, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          congr 1
          dsimp [dftMode, ek]
          congr 2; push_cast
          have hC : (j.val : ℂ) - ((j.val - l.val : ℕ) : ℂ) = (l.val : ℂ) := by
            exact_mod_cast (by omega : (j.val : ℤ) - ((j.val - l.val : ℕ) : ℤ) = (l.val : ℤ))
          rw [hC]
      rw [hhi, hlo, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    have hfk_j : fk * dftMode n k j =
        (t 0 : ℂ) * dftMode n k j +
        ∑ r ∈ Finset.Ico 1 n, (t r : ℂ) * (ek ((j.val : ℤ) + (r : ℤ)) + ek ((j.val : ℤ) - (r : ℤ))) := by
      dsimp [fk, truncSymbol]
      push_cast
      rw [add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hek_shift j r]
      push_cast; ring
    rw [hTc_j, hfk_j]
    have hcancel : ((t 0 : ℂ) * dftMode n k j +
        ∑ r ∈ Finset.Ico 1 n, (t r : ℂ) *
          ((if j.val + r < n then ek ((j.val : ℤ) + (r : ℤ)) else 0) +
           (if r ≤ j.val then ek ((j.val : ℤ) - (r : ℤ)) else 0))) -
        ((t 0 : ℂ) * dftMode n k j +
        ∑ r ∈ Finset.Ico 1 n, (t r : ℂ) * (ek ((j.val : ℤ) + (r : ℤ)) + ek ((j.val : ℤ) - (r : ℤ)))) =
        -(∑ r ∈ Finset.Ico 1 n, (t r : ℂ) *
          ((if n ≤ j.val + r then ek ((j.val : ℤ) + (r : ℤ)) else 0) +
           (if j.val < r then ek ((j.val : ℤ) - (r : ℤ)) else 0))) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : j.val + r < n <;> by_cases h2 : r ≤ j.val
      · simp [h1, h2, not_le.mpr h1, not_lt.mpr h2]
      · simp [h1, h2, not_le.mpr h1, lt_of_not_ge h2]; ring
      · simp [h1, h2, le_of_not_gt h1, not_lt.mpr h2]; ring
      · simp [h1, h2, le_of_not_gt h1, lt_of_not_ge h2]
    exact hcancel
  -- Compute ‖uVec r‖ and ‖wVec r‖ for 1 ≤ r < n
  have hu_norm : ∀ r ∈ Finset.Ico 1 n, ‖uVec r‖ = Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin n, ‖(uVec r) j‖ ^ 2 = (r : ℝ) / (n : ℝ) := by
      have hterm : ∀ j : Fin n, ‖(uVec r) j‖ ^ 2 = if n ≤ j.val + r then 1 / (n : ℝ) else 0 := by
        intro j
        dsimp [uVec]
        split_ifs
        · rw [hek_norm, one_div, inv_pow, Real.sq_sqrt (le_of_lt hn_pos), one_div]
        · simp
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin n => n ≤ j.val + r)).card = r := by
        have heq : (Finset.univ.filter (fun j : Fin n => n ≤ j.val + r)).card =
            (Finset.Ico (n - r) n).card := by
          refine Finset.card_nbij (fun j : Fin n => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico] at hj ⊢
            omega
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_Ico] at hm
            refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq, Nat.card_Ico]; omega
      rw [hcard]; ring
    rw [hsum, Real.sqrt_div (by positivity)]
  have hw_norm : ∀ r ∈ Finset.Ico 1 n, ‖wVec r‖ = Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin n, ‖(wVec r) j‖ ^ 2 = (r : ℝ) / (n : ℝ) := by
      have hterm : ∀ j : Fin n, ‖(wVec r) j‖ ^ 2 = if j.val < r then 1 / (n : ℝ) else 0 := by
        intro j
        dsimp [wVec]
        split_ifs
        · rw [hek_norm, one_div, inv_pow, Real.sq_sqrt (le_of_lt hn_pos), one_div]
        · simp
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin n => j.val < r)).card = r := by
        have heq : (Finset.univ.filter (fun j : Fin n => j.val < r)).card =
            (Finset.range r).card := by
          refine Finset.card_nbij (fun j : Fin n => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hj ⊢
            exact hj
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_range] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm
        rw [heq, Finset.card_range]
      rw [hcard]; ring
    rw [hsum, Real.sqrt_div (by positivity)]
  rw [l2NormC_eq_euclidean_norm, hres_eq, norm_neg]
  calc ‖∑ r ∈ Finset.Ico 1 n, (t r : ℂ) • (uVec r + wVec r)‖
      ≤ ∑ r ∈ Finset.Ico 1 n, ‖(t r : ℂ) • (uVec r + wVec r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Ico 1 n, (2 / Real.sqrt (n : ℝ)) * (Real.sqrt (r : ℝ) * |t r|) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have htri : ‖uVec r + wVec r‖ ≤ ‖uVec r‖ + ‖wVec r‖ := norm_add_le _ _
        rw [hu_norm r hr, hw_norm r hr] at htri
        calc |t r| * ‖uVec r + wVec r‖
            ≤ |t r| * (Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ) +
                Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left htri (abs_nonneg _)
          _ = (2 / Real.sqrt (n : ℝ)) * (Real.sqrt (r : ℝ) * |t r|) := by ring
    _ = (2 / Real.sqrt (n : ℝ)) * ∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r| := by
        rw [← Finset.mul_sum]

lemma part4_dft_residual_full (t : ℕ → ℝ) (ht : Summable (fun r : ℕ => Real.sqrt (r : ℝ) * |t r|))
    (n : ℕ) (k : Fin n) (hn : 1 ≤ n) :
    let Tc : Matrix (Fin n) (Fin n) ℂ := (symToeplitz n t).map Complex.ofReal
    let fk : ℂ := (szegoSymbol t ((k.val : ℝ) / (n : ℝ)) : ℂ)
    l2NormC (Tc *ᵥ dftMode n k - fk • dftMode n k) ≤
      (2 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt (r : ℝ) * |t r| := by
  intro Tc fk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set θ : ℝ := (k.val : ℝ) / (n : ℝ)
  set fkn : ℂ := (truncSymbol n t θ : ℂ)
  have ht_abs : Summable (fun r : ℕ => |t r|) := by
    have hshift : Summable (fun r : ℕ => |t (r + 1)|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
        (ht.comp_injective Nat.succ_injective)
      have h1 : (1 : ℝ) ≤ Real.sqrt ((r + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ r + 1))
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      nlinarith [abs_nonneg (t (r + 1))]
    exact (summable_nat_add_iff 1).mp hshift
  have ht_abs_shift : Summable (fun r : ℕ => |t (r + 1)|) := ht_abs.comp_injective Nat.succ_injective
  -- Norm of dftMode n k is 1
  have he_norm : ‖WithLp.toLp 2 (dftMode n k)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hterm : ∀ j : Fin n, ‖dftMode n k j‖ ^ 2 = 1 / (n : ℝ) := fun j => by
      dsimp [dftMode]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have harg : 2 * Real.pi * Complex.I * ((k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) =
          (((2 * Real.pi * ((k.val : ℝ) * (j.val : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, one_div, inv_pow,
        Real.sq_sqrt (le_of_lt hn_pos), one_div]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hn_pos.ne', Real.sqrt_one]
  -- Bound |szegoSymbol t θ - truncSymbol n t θ| ≤ (2 / √n) * ∑'_{r ≥ n} √r * |t r|
  have htail_bound : |szegoSymbol t θ - truncSymbol n t θ| ≤
      (2 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)| := by
    have hsum_cos : Summable (fun r : ℕ => t (r + 1) * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ)) := by
      refine Summable.of_norm_bounded ht_abs_shift fun r => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsplit : ∑' r : ℕ, t (r + 1) * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ) =
        (∑ r ∈ Finset.range (n - 1), t (r + 1) * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ)) +
        ∑' r : ℕ, t (r + (n - 1) + 1) * Real.cos (2 * Real.pi * ((r + (n - 1) + 1 : ℕ) : ℝ) * θ) :=
      (Summable.sum_add_tsum_nat_add (n - 1) hsum_cos).symm
    have hrange_eq : ∑ r ∈ Finset.range (n - 1),
        t (r + 1) * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ) =
        ∑ r ∈ Finset.Ico 1 n, t r * Real.cos (2 * Real.pi * (r : ℝ) * θ) := by
      refine Finset.sum_nbij (fun r => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_Ico] at hr
        exact ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro r _; rfl
    have hsub_eq : szegoSymbol t θ - truncSymbol n t θ =
        2 * ∑' r : ℕ, t (r + n) * Real.cos (2 * Real.pi * ((r + n : ℕ) : ℝ) * θ) := by
      unfold szegoSymbol truncSymbol
      rw [hsplit, hrange_eq]
      have hidx : ∀ r : ℕ, r + (n - 1) + 1 = r + n := fun r => by omega
      simp_rw [hidx]
      ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have ht_tail : Summable (fun r : ℕ => Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) :=
      (summable_nat_add_iff n).mpr ht
    have ht_tail_div : Summable (fun r : ℕ =>
        (1 / Real.sqrt (n : ℝ)) * (Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|)) :=
      ht_tail.mul_left _
    have hterm_le : ∀ r : ℕ,
        ‖t (r + n) * Real.cos (2 * Real.pi * ((r + n : ℕ) : ℝ) * θ)‖ ≤
          (1 / Real.sqrt (n : ℝ)) * (Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) := by
      intro r
      rw [Real.norm_eq_abs, abs_mul]
      have hcos1 : |Real.cos (2 * Real.pi * ((r + n : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
      have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((r + n : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ r + n))
      have h1_le : 1 ≤ (1 / Real.sqrt (n : ℝ)) * Real.sqrt ((r + n : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hn_pos)]
        exact hsq_le
      calc |t (r + n)| * |Real.cos (2 * Real.pi * ((r + n : ℕ) : ℝ) * θ)|
          ≤ |t (r + n)| * 1 := mul_le_mul_of_nonneg_left hcos1 (abs_nonneg _)
        _ = |t (r + n)| := mul_one _
        _ ≤ ((1 / Real.sqrt (n : ℝ)) * Real.sqrt ((r + n : ℕ) : ℝ)) * |t (r + n)| :=
            le_mul_of_one_le_left (abs_nonneg _) h1_le
        _ = (1 / Real.sqrt (n : ℝ)) * (Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) := by ring
    have htsum_le : |∑' r : ℕ, t (r + n) * Real.cos (2 * Real.pi * ((r + n : ℕ) : ℝ) * θ)| ≤
        (1 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)| := by
      rw [← Real.norm_eq_abs, ← tsum_mul_left]
      exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le ht_tail_div)).trans
        (Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le ht_tail_div)
          ht_tail_div)
    calc 2 * |∑' r : ℕ, t (r + n) * Real.cos (2 * Real.pi * ((r + n : ℕ) : ℝ) * θ)|
        ≤ 2 * ((1 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) := by
          linarith
      _ = (2 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)| := by ring
  -- Combine truncated bound and tail bound
  have htrunc := part4_dft_residual_trunc n t k hn
  have htri : l2NormC (Tc *ᵥ dftMode n k - fk • dftMode n k) ≤
      l2NormC (Tc *ᵥ dftMode n k - fkn • dftMode n k) +
        |szegoSymbol t θ - truncSymbol n t θ| := by
    rw [l2NormC_eq_euclidean_norm, l2NormC_eq_euclidean_norm]
    have hdecomp : WithLp.toLp 2 (Tc *ᵥ dftMode n k - fk • dftMode n k) =
        WithLp.toLp 2 (Tc *ᵥ dftMode n k - fkn • dftMode n k) -
        ((fk - fkn) • WithLp.toLp 2 (dftMode n k)) := by
      ext j; simp; ring
    rw [hdecomp]
    calc ‖WithLp.toLp 2 (Tc *ᵥ dftMode n k - fkn • dftMode n k) -
            (fk - fkn) • WithLp.toLp 2 (dftMode n k)‖
        ≤ ‖WithLp.toLp 2 (Tc *ᵥ dftMode n k - fkn • dftMode n k)‖ +
            ‖(fk - fkn) • WithLp.toLp 2 (dftMode n k)‖ := norm_sub_le _ _
      _ = ‖WithLp.toLp 2 (Tc *ᵥ dftMode n k - fkn • dftMode n k)‖ +
            |szegoSymbol t θ - truncSymbol n t θ| := by
          rw [norm_smul, he_norm, mul_one]
          congr 1
          dsimp [fk, fkn]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsum_split : (∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r|) +
      (∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) =
      ∑' r : ℕ, Real.sqrt (r : ℝ) * |t r| := by
    have h0 : ∑ r ∈ Finset.range n, Real.sqrt (r : ℝ) * |t r| =
        ∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r| := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
      simp
    rw [← h0]
    exact Summable.sum_add_tsum_nat_add n ht
  calc l2NormC (Tc *ᵥ dftMode n k - fk • dftMode n k)
      ≤ (2 / Real.sqrt (n : ℝ)) * (∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r|) +
        (2 / Real.sqrt (n : ℝ)) * (∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) := by
        linarith
    _ = (2 / Real.sqrt (n : ℝ)) *
          ((∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r|) +
           ∑' r : ℕ, Real.sqrt ((r + n : ℕ) : ℝ) * |t (r + n)|) := by ring
    _ = (2 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt (r : ℝ) * |t r| := by
        rw [hsum_split]

/-! ### Section 5: Part 5 — Persymmetry of `T⁻¹` and Non-Toeplitz Inverse Counterexample -/

lemma part5_persymmetry (n : ℕ) (t : ℕ → ℝ) :
    let T := symToeplitz n t
    let J := exchangeMatrix n
    IsUnit T.det → T⁻¹ᵀ = T⁻¹ ∧ J * T⁻¹ * J = T⁻¹ := by
  intro T J hdet
  constructor
  · rw [Matrix.transpose_nonsing_inv, symToeplitz_transpose]
  · have hmul : T * (J * T⁻¹ * J) = 1 := by
      calc T * (J * T⁻¹ * J) = (T * J) * T⁻¹ * J := by simp [Matrix.mul_assoc]
        _ = (J * T) * T⁻¹ * J := by rw [← exchangeMatrix_mul_symToeplitz]
        _ = J * (T * T⁻¹) * J := by simp [Matrix.mul_assoc]
        _ = J * 1 * J := by rw [Matrix.mul_nonsing_inv T hdet]
        _ = J * J := by rw [Matrix.mul_one]
        _ = 1 := exchangeMatrix_sq n
    calc J * T⁻¹ * J = 1 * (J * T⁻¹ * J) := by rw [Matrix.one_mul]
      _ = (T⁻¹ * T) * (J * T⁻¹ * J) := by rw [Matrix.nonsing_inv_mul T hdet]
      _ = T⁻¹ * (T * (J * T⁻¹ * J)) := by rw [Matrix.mul_assoc]
      _ = T⁻¹ * 1 := by rw [hmul]
      _ = T⁻¹ := Matrix.mul_one _

lemma part5_non_toeplitz_counterexample :
    ∃ t : ℕ → ℝ,
      (symToeplitz 3 t).PosDef ∧
      ¬ ∃ s : ℕ → ℝ, (symToeplitz 3 t)⁻¹ = symToeplitz 3 s := by
  refine ⟨tridiagSeq 2 1, ?_, ?_⟩
  · -- Direct positive definiteness of [[2,1,0],[1,2,1],[0,1,2]]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symToeplitz_isHermitian 3 _) fun x hx => ?_
    have hq : star x ⬝ᵥ (symToeplitz 3 (tridiagSeq 2 1) *ᵥ x) =
        x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 := by
      simp [star_trivial, dotProduct, Matrix.mulVec, symToeplitz, tridiagSeq,
        Fin.sum_univ_three, Nat.dist]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have hsq0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x 1 + x 2) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ x 2 ^ 2 := sq_nonneg _
    have hx0 : x 0 = 0 := by nlinarith
    have hx2 : x 2 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    exact hx (funext fun i => by fin_cases i <;> assumption)
  · -- Explicit inverse M has M 0 0 = 3/4 ≠ 1 = M 1 1, so cannot be Toeplitz
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![3 / 4, -1 / 2, 1 / 4],
        ![-1 / 2, 1, -1 / 2],
        ![1 / 4, -1 / 2, 3 / 4]]
    have hTM : symToeplitz 3 (tridiagSeq 2 1) * M = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]
         simp [symToeplitz, tridiagSeq, M, Nat.dist]
         norm_num)
    have hinv : (symToeplitz 3 (tridiagSeq 2 1))⁻¹ = M := Matrix.inv_eq_right_inv hTM
    rintro ⟨s, hs⟩
    rw [hinv] at hs
    have h00 : M 0 0 = s 0 := by
      have := congrFun (congrFun hs 0) 0
      simpa [symToeplitz, Nat.dist_self] using this
    have h11 : M 1 1 = s 0 := by
      have := congrFun (congrFun hs 1) 1
      simpa [symToeplitz, Nat.dist_self] using this
    have hM00 : M 0 0 = 3 / 4 := by norm_num [M]
    have hM11 : M 1 1 = 1 := by norm_num [M]
    linarith

end OMA.S_mo_191145.Proof

theorem OMA.solution : type_of% @OMA.S_mo_191145.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_191145.Proof.part1_basic
  · exact OMA.S_mo_191145.Proof.part1_subspaces
  · exact OMA.S_mo_191145.Proof.part1_cantoni_butler
  · exact OMA.S_mo_191145.Proof.part2_tridiagonal
  · exact OMA.S_mo_191145.Proof.part3_circulant_embed
  · exact OMA.S_mo_191145.Proof.part3_dft_diagonalization
  · exact OMA.S_mo_191145.Proof.part4_szego
  · exact OMA.S_mo_191145.Proof.part4_dft_residual_trunc
  · exact OMA.S_mo_191145.Proof.part4_dft_residual_full
  · exact OMA.S_mo_191145.Proof.part5_persymmetry
  · exact OMA.S_mo_191145.Proof.part5_non_toeplitz_counterexample
