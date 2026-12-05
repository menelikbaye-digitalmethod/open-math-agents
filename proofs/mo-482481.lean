import OMAStatements.S_mo_482481
import Mathlib

open scoped Polynomial Matrix

namespace OMA.Mo482481

private def adMat {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) - (if p.1 = q.1 then A q.2 p.2 else 0)

private lemma stdBasis_repr_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n) :
    (Matrix.stdBasis R (Fin n) (Fin n)).repr M p = M p.1 p.2 := by
  rcases p with ⟨i, j⟩
  have h := (Matrix.stdBasis R (Fin n) (Fin n)).sum_repr M
  have h' := congr_fun (congr_fun h.symm i) j
  rw [Matrix.sum_apply] at h'
  have hsum :
      ∑ x : Fin n × Fin n,
        (((Matrix.stdBasis R (Fin n) (Fin n)).repr M x) •
          Matrix.stdBasis R (Fin n) (Fin n) x) i j =
      (Matrix.stdBasis R (Fin n) (Fin n)).repr M (i, j) := by
    rw [Finset.sum_eq_single (i, j)]
    · simp [Matrix.stdBasis_eq_single, Matrix.single]
    · rintro ⟨x₁, x₂⟩ _ hxp
      simp only [Matrix.smul_apply, Matrix.stdBasis_eq_single, Matrix.single, smul_eq_mul]
      have hne : ¬(x₁ = i ∧ x₂ = j) := by
        rintro ⟨rfl, rfl⟩
        exact hxp rfl
      simp [hne]
    · intro hp
      exact absurd (Finset.mem_univ (i, j)) hp
  exact hsum.symm.trans h'.symm

private lemma toMatrix_ad {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrix (Matrix.stdBasis R (Fin n) (Fin n)) (Matrix.stdBasis R (Fin n) (Fin n))
      (LinearMap.mulLeft R A - LinearMap.mulRight R A) = adMat A := by
  ext ⟨i', j'⟩ ⟨i, j⟩
  rw [LinearMap.toMatrix_apply, stdBasis_repr_apply]
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Matrix.sub_apply, Matrix.stdBasis_eq_single, Matrix.mul_apply, adMat]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp only [Matrix.single, Matrix.of_apply, true_and]
      by_cases h : j' = j <;> simp [h, eq_comm]
    · intro k _ hk
      have : ¬(i = k ∧ j = j') := fun h => hk h.1.symm
      simp [Matrix.single, this]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [Finset.sum_eq_single j]
    · simp only [Matrix.single, Matrix.of_apply, and_true]
      by_cases h : i' = i <;> simp [h, eq_comm]
    · intro k _ hk
      have : ¬(i = i' ∧ j = k) := fun h => hk h.2.symm
      simp [Matrix.single, this]
    · intro h
      exact absurd (Finset.mem_univ j) h

private lemma charpoly_ad_eq {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (LinearMap.mulLeft R A - LinearMap.mulRight R A).charpoly = (adMat A).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis R (Fin n) (Fin n)), toMatrix_ad]

private lemma charpoly_ad_map {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    (LinearMap.mulLeft F A - LinearMap.mulRight F A).charpoly.map (algebraMap F K) =
      (LinearMap.mulLeft K (A.map (algebraMap F K)) -
        LinearMap.mulRight K (A.map (algebraMap F K))).charpoly := by
  rw [charpoly_ad_eq, charpoly_ad_eq, ← Matrix.charpoly_map]
  congr 1
  ext p q
  simp only [Matrix.map_apply, adMat, map_sub]
  split_ifs <;> simp

private def conjEquiv {K : Type*} [CommRing K] {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun X := P⁻¹.val * X * P.val
  invFun X := P.val * X * P⁻¹.val
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp
  left_inv X := by
    calc
      P.val * (P⁻¹.val * X * P.val) * P⁻¹.val
          = (P.val * P⁻¹.val) * X * (P.val * P⁻¹.val) := by simp [mul_assoc]
      _ = X := by simp
  right_inv X := by
    calc
      P⁻¹.val * (P.val * X * P⁻¹.val) * P.val
          = (P⁻¹.val * P.val) * X * (P⁻¹.val * P.val) := by simp [mul_assoc]
      _ = X := by simp

private lemma charpoly_ad_conj {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    (LinearMap.mulLeft K (P⁻¹.val * A * P.val) -
      LinearMap.mulRight K (P⁻¹.val * A * P.val)).charpoly =
      (LinearMap.mulLeft K A - LinearMap.mulRight K A).charpoly := by
  have hconj :
      (conjEquiv P).conj (LinearMap.mulLeft K A - LinearMap.mulRight K A) =
        LinearMap.mulLeft K (P⁻¹.val * A * P.val) -
          LinearMap.mulRight K (P⁻¹.val * A * P.val) := by
    refine LinearMap.ext fun X => ?_
    change P⁻¹.val * (A * (P.val * X * P⁻¹.val) - (P.val * X * P⁻¹.val) * A) * P.val =
      (P⁻¹.val * A * P.val) * X - X * (P⁻¹.val * A * P.val)
    rw [mul_sub, sub_mul]
    congr 1
    · calc
        P⁻¹.val * (A * (P.val * X * P⁻¹.val)) * P.val
            = P⁻¹.val * A * P.val * X * (P⁻¹.val * P.val) := by simp [mul_assoc]
        _ = P⁻¹.val * A * P.val * X := by simp
    · calc
        P⁻¹.val * ((P.val * X * P⁻¹.val) * A) * P.val
            = (P⁻¹.val * P.val) * X * (P⁻¹.val * A * P.val) := by simp [mul_assoc]
        _ = X * (P⁻¹.val * A * P.val) := by simp
  rw [← hconj, LinearEquiv.charpoly_conj]

private lemma charpoly_ad_of_isUpperTriangular {K : Type*} [CommRing K] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) K) (hT : T.IsUpperTriangular) :
    (LinearMap.mulLeft K T - LinearMap.mulRight K T).charpoly =
      ∏ i : Fin n, ∏ j : Fin n, (Polynomial.X - Polynomial.C (T i i - T j j)) := by
  rw [charpoly_ad_eq]
  let e : Fin n × Fin n ≃ Lex ((Fin n)ᵒᵈ × Fin n) :=
    { toFun := fun p => toLex (OrderDual.toDual p.2, p.1)
      invFun := fun x => ((ofLex x).2, OrderDual.ofDual (ofLex x).1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hU : (Matrix.reindex e e (adMat T)).IsUpperTriangular := by
    intro x y hxy
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (Prod.Lex.lt_iff.mp hxy) with h1 | ⟨_, h2⟩
    · have hj : (e.symm x).2 < (e.symm y).2 := h1
      simp only [adMat, ne_of_lt hj, ↓reduceIte, hT hj, ite_self, sub_self]
    · have hi : (e.symm y).1 < (e.symm x).1 := h2
      simp only [adMat, ne_of_gt hi, ↓reduceIte, hT hi, ite_self, sub_self]
  rw [← Matrix.charpoly_reindex e (adMat T), Matrix.charpoly_of_isUpperTriangular _ hU]
  rw [← Fintype.prod_equiv e (fun p => Polynomial.X - Polynomial.C (adMat T p p)) _ (fun p => by simp)]
  simp only [adMat, ↓reduceIte, Fintype.prod_prod_type]

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := by
    rintro (i | i)
    · fin_cases i; rfl
    · rfl
  right_inv := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

private lemma charpoly_conj_unit {K : Type*} [CommRing K] {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) K)ˣ) (A : Matrix (Fin n) (Fin n) K) :
    (P⁻¹.val * A * P.val).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc]
  have : P.val * P⁻¹.val = 1 := P.mul_inv
  rw [this, one_mul]

private lemma exists_upperTriangular_conj {K : Type*} [Field K] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K),
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ev i)) →
      ∃ (P : (Matrix (Fin n) (Fin n) K)ˣ) (T : Matrix (Fin n) (Fin n) K),
        T.IsUpperTriangular ∧ T = P⁻¹.val * A * P.val := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    exact ⟨1, A, fun i _ _ => Fin.elim0 i, by simp⟩
  | succ n ih =>
    intro A ev hchar
    have hroot : A.mulVecLin.charpoly.IsRoot (ev 0) := by
      rw [Polynomial.IsRoot.def, Matrix.charpoly_mulVecLin, hchar, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    have heig : Module.End.HasEigenvalue A.mulVecLin (ev 0) :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin (ev 0)).2 hroot
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hv_eq : A *ᵥ v = ev 0 • v := by
      simpa [Matrix.mulVecLin_apply] using hv.apply_eq_smul
    obtain ⟨k, hvk⟩ : ∃ k : Fin (n + 1), v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
    have hσ0 : σ 0 = k := Equiv.swap_apply_left 0 k
    let P₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j => if j = 0 then v i else if i = σ j then 1 else 0
    let Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j =>
        if i = 0 then (if j = k then (v k)⁻¹ else 0)
        else if j = σ i then 1
        else if j = k then -(v k)⁻¹ * v (σ i) else 0
    have hQ₁P₁ : Q₁ * P₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single k]
        · by_cases hj : j = 0
          · subst hj
            simp [Q₁, P₁, inv_mul_cancel₀ hvk]
          · have hne : k ≠ σ j := by
              rw [← hσ0]
              exact fun h => hj (σ.injective h).symm
            simp [Q₁, P₁, hj, Ne.symm hj, hne]
        · intro r _ hr
          simp [Q₁, hr]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      · have hσi_ne_k : σ i ≠ k := by
          rw [← hσ0]
          exact fun h => hi (σ.injective h)
        have hsum :
            ∑ r : Fin (n + 1), Q₁ i r * P₁ r j =
              Q₁ i (σ i) * P₁ (σ i) j + Q₁ i k * P₁ k j := by
          rw [← Finset.sum_subset (s₁ := {σ i, k}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hσi_ne_k]
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp [Q₁, hi, hr.1, hr.2]
        rw [hsum]
        by_cases hj : j = 0
        · subst hj
          simp only [Q₁, P₁, hi, ↓reduceIte, hσi_ne_k.symm, one_mul, mul_assoc]
          calc
            v (σ i) + -(v k)⁻¹ * (v (σ i) * v k)
                = v (σ i) - v (σ i) * ((v k)⁻¹ * v k) := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hvk]; ring
        · have hne : k ≠ σ j := by
            rw [← hσ0]
            exact fun h => hj (σ.injective h).symm
          have heq_iff : (σ i = σ j) ↔ (i = j) := σ.injective.eq_iff
          simp only [Q₁, P₁, hi, hj, ↓reduceIte, hσi_ne_k.symm, hne, one_mul, mul_zero, add_zero,
            heq_iff]
    have hP₁Q₁ : P₁ * Q₁ = 1 := mul_eq_one_comm.1 hQ₁P₁
    let u₁ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ := ⟨P₁, Q₁, hP₁Q₁, hQ₁P₁⟩
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := u₁⁻¹.val * A * u₁.val
    have hP₁_col0 : P₁ *ᵥ Pi.single 0 1 = v := by
      ext i
      simp [Matrix.mulVec, dotProduct, P₁, Pi.single_apply]
    have hM₁_col0 : ∀ i : Fin (n + 1), M₁ i 0 = if i = 0 then ev 0 else 0 := by
      intro i
      have h1 : M₁ *ᵥ Pi.single 0 1 = ev 0 • Pi.single 0 1 := by
        calc
          M₁ *ᵥ Pi.single 0 1 = Q₁ *ᵥ (A *ᵥ (P₁ *ᵥ Pi.single 0 1)) := by
            change (Q₁ * A * P₁) *ᵥ Pi.single 0 1 = _
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = Q₁ *ᵥ (ev 0 • v) := by rw [hP₁_col0, hv_eq]
          _ = ev 0 • (Q₁ *ᵥ (P₁ *ᵥ Pi.single 0 1)) := by rw [Matrix.mulVec_smul, hP₁_col0]
          _ = ev 0 • ((Q₁ * P₁) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
          _ = ev 0 • Pi.single 0 1 := by rw [hQ₁P₁, Matrix.one_mulVec]
      have h2 := congr_fun h1 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
    let e := finOneSumEquiv n
    let B : Matrix (Fin n) (Fin n) K := fun i j => M₁ i.succ j.succ
    let R : Matrix (Fin 1) (Fin n) K := fun _ j => M₁ 0 j.succ
    let D : Matrix (Fin 1) (Fin 1) K := fun _ _ => ev 0
    have hM₁_blocks : Matrix.reindex e.symm e.symm M₁ = Matrix.fromBlocks D R 0 B := by
      ext (i | i) (j | j)
      · fin_cases i; fin_cases j
        simpa [e, finOneSumEquiv, D, Matrix.fromBlocks] using hM₁_col0 0
      · fin_cases i
        rfl
      · fin_cases j
        simp [e, finOneSumEquiv, hM₁_col0 i.succ]
      · rfl
    have hD_char : D.charpoly = Polynomial.X - Polynomial.C (ev 0) := by
      have hDU : D.IsUpperTriangular := by
        intro i j h
        fin_cases i; fin_cases j
        exact absurd h (lt_irrefl 0)
      rw [Matrix.charpoly_of_isUpperTriangular D hDU]
      simp [D]
    have hB_char : B.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (ev i.succ)) := by
      have hM₁_char : M₁.charpoly = (Polynomial.X - Polynomial.C (ev 0)) * B.charpoly := by
        rw [← Matrix.charpoly_reindex e.symm M₁, hM₁_blocks,
          Matrix.charpoly_fromBlocks_zero₂₁, hD_char]
      have hA_char : M₁.charpoly = A.charpoly := charpoly_conj_unit u₁ A
      rw [hA_char, hchar, Fin.prod_univ_succ] at hM₁_char
      exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (ev 0)) hM₁_char.symm
    obtain ⟨u₂, T₂, hT₂U, hT₂_eq⟩ := ih B (fun i => ev i.succ) hB_char
    let lift : Matrix (Fin n) (Fin n) K → Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun U => Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 U)
    have hlift_mul : ∀ U V, lift U * lift V = lift (U * V) := by
      intro U V
      simp [lift, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    have hlift_one : lift 1 = 1 := by
      simp [lift, Matrix.fromBlocks_one]
    let u₂' : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ :=
      ⟨lift u₂.val, lift u₂⁻¹.val,
        by rw [hlift_mul, u₂.mul_inv, hlift_one],
        by rw [hlift_mul, u₂.inv_mul, hlift_one]⟩
    let P := u₁ * u₂'
    let T := u₂'⁻¹.val * M₁ * u₂'.val
    have hT_conj : T = P⁻¹.val * A * P.val := by
      simp [T, P, M₁, mul_assoc]
    have hT_blocks :
        Matrix.reindex e.symm e.symm T = Matrix.fromBlocks D (R * u₂.val) 0 T₂ := by
      have hre : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
          Matrix.reindex e.symm e.symm (u₂'⁻¹.val * X * u₂'.val) =
            Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 u₂⁻¹.val *
              Matrix.reindex e.symm e.symm X *
              Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 u₂.val := by
        intro X
        simp only [u₂', lift, Matrix.reindex_apply, Equiv.symm_symm]
        rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
        simp
      rw [show T = u₂'⁻¹.val * M₁ * u₂'.val from rfl, hre M₁, hM₁_blocks]
      simp [Matrix.fromBlocks_multiply, hT₂_eq]
    have hTU : T.IsUpperTriangular := by
      intro i j hji
      have hval : T i j = (Matrix.reindex e.symm e.symm T) (e.symm i) (e.symm j) := by
        simp [Matrix.reindex_apply]
      rw [hval, hT_blocks]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact absurd hji (Fin.not_lt_zero j)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp [e, finOneSumEquiv]
        · simp only [e, finOneSumEquiv, Equiv.coe_fn_symm_mk, Fin.cases_succ,
            Matrix.fromBlocks_apply₂₂]
          exact hT₂U (Fin.succ_lt_succ_iff.1 hji)
    exact ⟨P, T, hTU, hT_conj⟩

private lemma multiset_map_eq_of_prod_X_sub_C_eq {K : Type*} [Field K] {n : ℕ}
    (d₁ d₂ : Fin n → K)
    (h : ∏ i : Fin n, (Polynomial.X - Polynomial.C (d₁ i)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (d₂ i))) :
    Finset.univ.val.map d₁ = Finset.univ.val.map d₂ := by
  have hroots : ∀ d : Fin n → K,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
    intro d
    have hne : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero (d i)
    rw [Polynomial.roots_prod _ Finset.univ hne]
    simp [Polynomial.roots_X_sub_C]
  rw [← hroots d₁, ← hroots d₂, h]

private lemma prod_prod_eq_of_multiset_map_eq {K M : Type*} [CommMonoid M] {n : ℕ}
    (d₁ d₂ : Fin n → K) (h : Finset.univ.val.map d₁ = Finset.univ.val.map d₂)
    (g : K → K → M) :
    ∏ i : Fin n, ∏ j : Fin n, g (d₁ i) (d₁ j) =
      ∏ i : Fin n, ∏ j : Fin n, g (d₂ i) (d₂ j) := by
  have hrewrite : ∀ d : Fin n → K,
      ∏ i : Fin n, ∏ j : Fin n, g (d i) (d j) =
        ((Finset.univ.val.map d).map fun a => ((Finset.univ.val.map d).map fun b => g a b).prod).prod := by
    intro d
    simp only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [hrewrite d₁, hrewrite d₂, h]

end OMA.Mo482481

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev hchar
  let A_K : Matrix (Fin n) (Fin n) K := A.map (algebraMap F K)
  have hchar_K : A_K.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ev i)) := by
    rw [Matrix.charpoly_map, hchar]
  obtain ⟨P, T, hTU, hT_eq⟩ := OMA.Mo482481.exists_upperTriangular_conj n A_K ev hchar_K
  rw [OMA.Mo482481.charpoly_ad_map]
  rw [← OMA.Mo482481.charpoly_ad_conj A_K P, ← hT_eq]
  rw [OMA.Mo482481.charpoly_ad_of_isUpperTriangular T hTU]
  have hT_char : ∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (ev i)) := by
    rw [← Matrix.charpoly_of_isUpperTriangular T hTU, hT_eq,
      OMA.Mo482481.charpoly_conj_unit P A_K, hchar_K]
  have hmap := OMA.Mo482481.multiset_map_eq_of_prod_X_sub_C_eq (fun i => T i i) ev hT_char
  exact OMA.Mo482481.prod_prod_eq_of_multiset_map_eq (fun i => T i i) ev hmap
    (fun a b => Polynomial.X - Polynomial.C (a - b))
