import OMAReductions.R_arxiv_1807_06436_R1
import Mathlib

/-!
# Proof of arxiv-1807.06436.R1.H1 (Levene-Oblak-Smigoc Conjecture for n <= 7)

This file proves `OMA.R_arxiv_1807_06436_R1.H1`: for every simple graph `G` on `Fin n` with
`n <= 7` that is not isomorphic to `P_4`, `P_5`, `P_5^c`, or `T_{2,2}`, we have
`q G + q G^c <= n + 2`.

The proof is completely structural:
1. Spectral annihilator bounds for real and integer matrices, plus isolated-vertex reduction.
2. Twin contraction via an explicit block-orthogonal involution, giving twin induction.
3. The Strong Spectral Property (SSP) supergraph theorem via the Cayley transform and the
   surjective inverse function theorem (`HasStrictFDerivAt.map_nhds_eq_of_surj`), plus SSP
   padding by isolated vertices.
4. Explicit matrix witnesses: five pure-integer SSP cycle matrices (`C_3` through `C_7`),
   two quadratic-radical orthogonal witnesses (`P_6^c` and the SSP witness `H_7^c`), and
   ten pure-integer residual matrices.
5. Structural graph-theoretic classification for `n <= 7`: twin-killing lemma, unified
   minimum-degree-2 cycle theorem for twin-free graphs on 6 and 7 vertices, dense-cycle
   corollaries, and sparse cycle-free/triangle-only classifications for `n = 6, 7`.
6. Sequential assembly for `n = 0, 1, ..., 7`.
-/

-- Credit: @carterleffen

namespace OMA.P_arxiv_1807_06436_R1_H1

open OMA.S_arxiv_1807_06436 OMA.R_arxiv_1807_06436_R1
open SimpleGraph Polynomial Matrix

/- ============================================================================
   SECTION 1: Basic Spectral & Annihilator Machinery
   ============================================================================ -/

lemma card_roots_le_of_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (p : ℝ[X]) (hp : p ≠ 0) (hzero : aeval A p = 0) :
    A.charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hH := isHermitian_of_isSymm hA
  have hD : aeval (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) p = 0 := by
    rw [hH.spectral_theorem, aeval_algHom_apply] at hzero
    exact (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary).injective
      (by rw [map_zero]; exact hzero)
  have hroot : ∀ i, p.eval (hH.eigenvalues i) = 0 := by
    intro i
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ)
        = diagonalAlgHom ℝ (RCLike.ofReal ∘ hH.eigenvalues) := rfl
    rw [hdiag, aeval_algHom_apply, aeval_pi_apply] at hD
    have hentry := congrFun (congrFun hD i) i
    simpa [Matrix.diagonal_apply, aeval_def, eval₂_eq_eval_map] using hentry
  have hsub : A.charpoly.roots.toFinset ⊆ p.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues] at hr
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hroot i
  calc A.charpoly.roots.toFinset.card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma q_le_of_annihilator {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ S G) (p : ℝ[X]) (hp : p ≠ 0) (hzero : aeval A p = 0) :
    q G ≤ p.natDegree :=
  (q_le G A hA).trans (card_roots_le_of_annihilator A hA.1 p hp hzero)

lemma aeval_mapMatrix_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : ℤ[X]) :
    aeval (A.map (Int.castRingHom ℝ)) (p.map (Int.castRingHom ℝ)) =
      (aeval A p).map (Int.castRingHom ℝ) := by
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    RingHom.mapMatrix (Int.castRingHom ℝ)
  change aeval (f A) (p.map (Int.castRingHom ℝ)) = f (aeval A p)
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ => ?_) (fun k a => ?_)
  · simp [Polynomial.map_add, map_add, hp₁, hp₂]
  · simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow]
    congr 1
    ext i j
    simp [f]

lemma card_roots_le_of_int_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (p : ℤ[X]) (hmonic : p.Monic) (hzero : aeval A p = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hsymR : (A.map (Int.castRingHom ℝ)).IsSymm := by
    ext i j
    simpa [Matrix.transpose_apply] using congrArg (Int.castRingHom ℝ) (congrFun (congrFun hsym i) j)
  have hmonicR : (p.map (Int.castRingHom ℝ)).Monic := hmonic.map (Int.castRingHom ℝ)
  have hzeroR : aeval (A.map (Int.castRingHom ℝ)) (p.map (Int.castRingHom ℝ)) = 0 := by
    rw [aeval_mapMatrix_int, hzero]
    ext i j
    simp
  have hdeg : (p.map (Int.castRingHom ℝ)).natDegree = p.natDegree :=
    hmonic.natDegree_map (Int.castRingHom ℝ)
  rw [← hdeg]
  exact card_roots_le_of_annihilator _ hsymR _ hmonicR.ne_zero hzeroR

lemma int_matrix_mem_S {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpat : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) :
    A.map (Int.castRingHom ℝ) ∈ S G := by
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [Matrix.transpose_apply] using congrArg (Int.castRingHom ℝ) (congrFun (congrFun hsym i) j)
  · intro i j hij
    simp only [Matrix.map_apply, eq_intCast, ne_eq, Int.cast_eq_zero]
    exact hpat i j hij

lemma q_le_of_int_annihilator {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpat : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j))
    (p : ℤ[X]) (hmonic : p.Monic) (hzero : aeval A p = 0) :
    q G ≤ p.natDegree :=
  (q_le G _ (int_matrix_mem_S G A hsym hpat)).trans
    (card_roots_le_of_int_annihilator A hsym p hmonic hzero)

lemma q_le_card {n : ℕ} (G : SimpleGraph (Fin n)) : q G ≤ n := by
  obtain ⟨A, _, hk⟩ := q_spec G
  calc q G = A.charpoly.roots.toFinset.card := hk.symm
    _ ≤ A.charpoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ A.charpoly.natDegree := Polynomial.card_roots' _
    _ = n := by simp [Matrix.charpoly_natDegree_eq_dim]

lemma q_zero_n (G : SimpleGraph (Fin 0)) : q G = 0 :=
  Nat.eq_zero_of_le_zero (q_le_card G)

lemma q_bot_le {n : ℕ} : q (⊥ : SimpleGraph (Fin n)) ≤ 1 := by
  have h := q_le_of_annihilator ⊥ (0 : Matrix (Fin n) (Fin n) ℝ)
    ⟨by ext i j; rfl, fun i j _ => by simp⟩ X X_ne_zero (by simp)
  simpa using h

lemma q_top_le {n : ℕ} : q (⊤ : SimpleGraph (Fin n)) ≤ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
  have hA : A ∈ S (⊤ : SimpleGraph (Fin n)) := by
    refine ⟨by ext i j; rfl, fun i j hij => ?_⟩
    simp [A, hij]
  have hAA : A * A = (n : ℝ) • A := by
    ext i j
    simp [A, Matrix.mul_apply]
  have hp : (X ^ 2 - C (n : ℝ) * X : ℝ[X]).Monic := by
    have h1 : (C (n : ℝ) * X : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      calc (C (n : ℝ) * X : ℝ[X]).degree
          ≤ (C (n : ℝ) : ℝ[X]).degree + (X : ℝ[X]).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < (X ^ 2 : ℝ[X]).degree := by simp
    exact (Polynomial.monic_X_pow 2).sub_of_left h1
  have hdeg : (X ^ 2 - C (n : ℝ) * X : ℝ[X]).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [natDegree_pow, natDegree_X, mul_one, max_le_iff, le_refl, true_and]
    exact (Polynomial.natDegree_C_mul_le (n : ℝ) X).trans (by simp)
  have hzero : aeval A (X ^ 2 - C (n : ℝ) * X) = 0 := by
    simp [sq, hAA, Algebra.smul_def]
  exact (q_le_of_annihilator ⊤ A hA _ hp.ne_zero hzero).trans hdeg

lemma two_le_q_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (huv : G.Adj u v) :
    2 ≤ q G := by
  obtain ⟨A, hA, hk⟩ := q_spec G
  by_contra hlt
  have hcard : A.charpoly.roots.toFinset.card < 2 := by omega
  have hae := aeval_prod A hA.1
  rcases Nat.eq_zero_or_pos A.charpoly.roots.toFinset.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, map_one] at hae
    have h10 := congrFun (congrFun hae u) u
    simp at h10
  · have h1 : A.charpoly.roots.toFinset.card = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
    rw [hr, Finset.prod_singleton, map_sub, aeval_X, aeval_C] at hae
    have hsub := sub_eq_zero.mp hae
    have hne : u ≠ v := G.ne_of_adj huv
    have hzero : A u v = 0 := by
      have := congrFun (congrFun hsub u) v
      simpa [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hne] using this
    exact (hA.2 u v hne).2 huv hzero

/-- Delete vertex `v` from a graph on `Fin (m + 1)`. -/
def delVert {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) : SimpleGraph (Fin m) :=
  G.comap v.succAbove

/-- Equivalence splitting `Fin (m + 1)` into `Fin m` (via `v.succAbove`) and `Fin 1` (at `v`). -/
def splitEquiv {m : ℕ} (v : Fin (m + 1)) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) where
  toFun
    | Sum.inl i => v.succAbove i
    | Sum.inr _ => v
  invFun x :=
    if h : x = v then Sum.inr 0
    else if hlt : x.val < v.val then Sum.inl ⟨x.val, by omega⟩
    else Sum.inl ⟨x.val - 1, by
      have hx : x.val ≠ v.val := fun heq => h (Fin.ext heq)
      omega⟩
  left_inv := by
    rintro (i | j)
    · have hne : v.succAbove i ≠ v := Fin.succAbove_ne v i
      simp only [hne, ↓reduceDIte]
      by_cases hi : i.castSucc < v
      · have hval : (v.succAbove i).val = i.val := by
          rw [Fin.succAbove_of_castSucc_lt v i hi]; rfl
        have hlt : (v.succAbove i).val < v.val := by rw [hval]; exact hi
        simp only [hlt, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext hval
      · have hle : v ≤ i.castSucc := not_lt.mp hi
        have hval : (v.succAbove i).val = i.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v i hle]; rfl
        have hnlt : ¬ (v.succAbove i).val < v.val := by
          have : v.val ≤ i.val := hle
          omega
        simp only [hnlt, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext (by change (v.succAbove i).val - 1 = i.val; omega)
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp
  right_inv x := by
    by_cases h : x = v
    · simp [h]
    · simp only [h, ↓reduceDIte]
      by_cases hlt : x.val < v.val
      · simp only [hlt, ↓reduceDIte]
        have hi : (⟨x.val, by omega⟩ : Fin m).castSucc < v := hlt
        rw [Fin.succAbove_of_castSucc_lt v _ hi]
        exact Fin.ext rfl
      · simp only [hlt, ↓reduceDIte]
        have hxne : x.val ≠ v.val := fun heq => h (Fin.ext heq)
        have hle : v ≤ (⟨x.val - 1, by omega⟩ : Fin m).castSucc := by
          change v.val ≤ x.val - 1
          omega
        rw [Fin.succAbove_of_le_castSucc v _ hle]
        exact Fin.ext (by change x.val - 1 + 1 = x.val; omega)

lemma splitEquiv_inl {m : ℕ} (v : Fin (m + 1)) (i : Fin m) :
    splitEquiv v (Sum.inl i) = v.succAbove i := rfl

lemma splitEquiv_inr {m : ℕ} (v : Fin (m + 1)) (j : Fin 1) :
    splitEquiv v (Sum.inr j) = v := rfl

lemma exists_succAbove_eq {m : ℕ} (u v : Fin (m + 1)) (huv : u ≠ v) :
    ∃ u' : Fin m, v.succAbove u' = u := by
  let e := splitEquiv v
  rcases h : e.symm u with u' | j
  · refine ⟨u', ?_⟩
    calc v.succAbove u' = e (Sum.inl u') := rfl
      _ = e (e.symm u) := by rw [h]
      _ = u := e.apply_symm_apply u
  · exfalso
    exact huv (by
      calc u = e (e.symm u) := (e.apply_symm_apply u).symm
        _ = e (Sum.inr j) := by rw [h]
        _ = v := rfl)

lemma delVert_compl {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) :
    (delVert G v)ᶜ = delVert Gᶜ v := by
  ext i j
  simp [delVert, SimpleGraph.compl_adj, (Fin.succAbove_right_injective).ne_iff]

lemma q_le_of_isolated {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    (hiso : ∀ w, ¬ G.Adj v w) : q G ≤ q (delVert G v) := by
  obtain ⟨B, hB, hcard⟩ := q_spec (delVert G v)
  have hH := isHermitian_of_isSymm hB.1
  let r : ℝ := hH.eigenvalues ⟨0, by omega⟩
  have hr_mem : r ∈ B.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues]
    simp [r]
  let M : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks B 0 0 (Matrix.of fun _ _ => r)
  let e := splitEquiv v
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.reindex e e M
  have hM_sym : M.IsSymm := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simpa [M] using congrFun (congrFun hB.1 i) j
    · simp [M]
    · simp [M]
    · simp [M]
  have hA_mem : A ∈ S G := by
    refine ⟨?_, ?_⟩
    · ext i j
      simpa [A, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
        congrFun (congrFun hM_sym (e.symm i)) (e.symm j)
    · intro x y hxy
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases hx' : e.symm x with i | i <;> rcases hy' : e.symm y with j | j
      · rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inl]
        have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        simpa [M, delVert] using hB.2 i j hij
      · rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inr]
        simp [M, G.adj_comm, hiso]
      · rw [hx, hy, hx', hy', splitEquiv_inr, splitEquiv_inl]
        simp [M, hiso]
      · exfalso
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        exact hne (by rw [hx', hy', hi, hj])
  have hcp : A.charpoly = B.charpoly * (X - C r) := by
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    have hdiag : (Matrix.of fun (_ _ : Fin 1) => r) = Matrix.diagonal (fun _ : Fin 1 => r) := by
      ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_one]
  have hBne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  have hXne : (X - C r : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C r).ne_zero
  have hroots : A.charpoly.roots.toFinset = B.charpoly.roots.toFinset := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero hBne hXne), Polynomial.roots_X_sub_C,
      Multiset.toFinset_add, Multiset.toFinset_singleton]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, or_iff_left_iff_imp]
    rintro rfl
    exact hr_mem
  calc q G ≤ A.charpoly.roots.toFinset.card := q_le G A hA_mem
    _ = B.charpoly.roots.toFinset.card := by rw [hroots]
    _ = q (delVert G v) := hcard

lemma q_single_edge_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v)
    (hedge : ∀ i j, G.Adj i j ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
    q G ≤ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then 1
    else if i = j ∧ i ≠ u ∧ i ≠ v then 1
    else 0
  have hA : A ∈ S G := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, A]
      by_cases h1 : (j = u ∧ i = v) ∨ (j = v ∧ i = u)
      · have h2 : (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by tauto
        simp [h1, h2]
      · have h2 : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by tauto
        simp only [h1, h2, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro i j hij
      rw [hedge i j]
      simp only [Matrix.of_apply, A, hij, false_and, ↓reduceIte]
      split_ifs with h <;> simp [h]
  have hAA : A * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hiu : i = u
    · rw [hiu, Finset.sum_eq_single v]
      · by_cases hju : u = j
        · rw [← hju]; simp [A, huv]
        · simp [A, huv, huv.symm, hju, Ne.symm hju]
      · intro k _ hkv
        have h0 : A u k = 0 := by simp [A, hkv, huv]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ v) h
    · by_cases hiv : i = v
      · rw [hiv, Finset.sum_eq_single u]
        · by_cases hjv : v = j
          · rw [← hjv]; simp [A, huv, huv.symm]
          · simp [A, huv, huv.symm, hjv, Ne.symm hjv]
        · intro k _ hku
          have h0 : A v k = 0 := by simp [A, hku, huv.symm]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ u) h
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · rw [← hij]; simp [A, hiu, hiv]
          · simp [A, hiu, hiv, hij]
        · intro k _ hki
          have h0 : A i k = 0 := by simp [A, hiu, hiv, Ne.symm hki]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ i) h
  have hp : (X ^ 2 - 1 : ℝ[X]).Monic := by
    have h1 : (1 : ℝ[X]).degree < ((X ^ 2 : ℝ[X]).degree) := by simp
    exact (Polynomial.monic_X_pow 2).sub_of_left h1
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hzero : aeval A (X ^ 2 - 1 : ℝ[X]) = 0 := by
    simp [sq, hAA]
  exact (q_le_of_annihilator G A hA _ hp.ne_zero hzero).trans hdeg

/- ============================================================================
   SECTION 2: Twin Contraction & Twin Induction
   ============================================================================ -/

def IsTrueTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ G.Adj u v ∧ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

def IsFalseTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

def IsTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  IsTrueTwin G u v ∨ IsFalseTwin G u v

def HasTwin {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, IsTwin G u v

lemma isTrueTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    IsTrueTwin Gᶜ u v ↔ IsFalseTwin G u v := by
  constructor
  · rintro ⟨hne, hadj, h⟩
    rw [SimpleGraph.compl_adj] at hadj
    refine ⟨hne, hadj.2, fun w hwu hwv => ?_⟩
    have := h w hwu hwv
    simp only [SimpleGraph.compl_adj, hwu.symm, hwv.symm, ne_eq, not_false_eq_true, true_and,
      not_iff_not] at this
    exact this
  · rintro ⟨hne, hnadj, h⟩
    refine ⟨hne, ⟨hne, hnadj⟩, fun w hwu hwv => ?_⟩
    simp only [SimpleGraph.compl_adj, hwu.symm, hwv.symm, ne_eq, not_false_eq_true, true_and,
      not_iff_not]
    exact h w hwu hwv

lemma isFalseTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    IsFalseTwin Gᶜ u v ↔ IsTrueTwin G u v := by
  simpa [compl_compl] using (@isTrueTwin_compl n Gᶜ u v).symm

lemma isTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    IsTwin Gᶜ u v ↔ IsTwin G u v := by
  simp only [IsTwin, isTrueTwin_compl, isFalseTwin_compl, or_comm]

lemma hasTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} :
    HasTwin Gᶜ ↔ HasTwin G := by
  simp only [HasTwin, isTwin_compl]

lemma isTwin_symm {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : IsTwin G u v) :
    IsTwin G v u := by
  rcases h with ⟨hne, hadj, h⟩ | ⟨hne, hnadj, h⟩
  · exact Or.inl ⟨hne.symm, hadj.symm, fun w h1 h2 => (h w h2 h1).symm⟩
  · exact Or.inr ⟨hne.symm, fun h1 => hnadj h1.symm, fun w h1 h2 => (h w h2 h1).symm⟩

/-- Explicit orthogonal involution mixing `inl u'` and `inr 0`. -/
noncomputable def twinQ {k : ℕ} (u' : Fin (k + 1)) :
    Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) ℝ :=
  let s : ℝ := (Real.sqrt 2)⁻¹
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j =>
      if i = u' ∧ j = u' then s
      else if i ≠ u' ∧ j ≠ u' ∧ i = j then 1
      else 0
    | Sum.inl i, Sum.inr _ => if i = u' then s else 0
    | Sum.inr _, Sum.inl j => if j = u' then s else 0
    | Sum.inr _, Sum.inr _ => -s

lemma twinQ_isSymm {k : ℕ} (u' : Fin (k + 1)) : (twinQ u').IsSymm := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [twinQ]
  by_cases hi : i = u' <;> by_cases hj : j = u' <;> simp [hi, hj, eq_comm]

lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma twinQ_mul_self {k : ℕ} (u' : Fin (k + 1)) : twinQ u' * twinQ u' = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
  rcases x with i | i <;> rcases y with j | j
  · by_cases hi : i = u'
    · rw [hi, Finset.sum_eq_single u']
      · by_cases hj : j = u'
        · rw [hj]
          simp only [twinQ, Matrix.of_apply, and_self, ↓reduceIte, Matrix.one_apply_eq]
          rw [inv_sqrt_two_mul_self]; ring
        · simp [twinQ, hj, Ne.symm hj]
      · intro r _ hru
        simp [twinQ, hru]
      · intro h; exact absurd (Finset.mem_univ u') h
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · rw [hij]; simp [twinQ, hij ▸ hi]
        · simp [twinQ, hi, hij]
      · intro r _ hri
        simp [twinQ, hi, Ne.symm hri]
      · intro h; exact absurd (Finset.mem_univ i) h
  · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    rw [Finset.sum_eq_single u']
    · by_cases hi : i = u'
      · rw [hi]; simp [twinQ]
      · simp [twinQ, hi]
    · intro r _ hru
      simp [twinQ, hru]
    · intro h; exact absurd (Finset.mem_univ u') h
  · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    rw [Finset.sum_eq_single u']
    · by_cases hj : j = u'
      · rw [hj]; simp [twinQ]
      · simp [twinQ, hj]
    · intro r _ hru
      simp [twinQ, hru]
    · intro h; exact absurd (Finset.mem_univ u') h
  · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    rw [Finset.sum_eq_single u']
    · simp only [twinQ, Matrix.of_apply, ↓reduceIte, Matrix.one_apply_eq, neg_mul, mul_neg, neg_neg]
      rw [inv_sqrt_two_mul_self]; ring
    · intro r _ hru
      simp [twinQ, hru]
    · intro h; exact absurd (Finset.mem_univ u') h

lemma twin_split_step {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hB : B.IsSymm)
    (u' : Fin (k + 1)) (lam : ℝ) :
    let M : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks B 0 0 (Matrix.of fun _ _ => lam)
    let A := twinQ u' * M * twinQ u'
    A.IsSymm ∧
    A.charpoly = B.charpoly * (X - C lam) ∧
    (∀ i j, i ≠ u' → j ≠ u' → A (Sum.inl i) (Sum.inl j) = B i j) ∧
    (∀ j, j ≠ u' → A (Sum.inl u') (Sum.inl j) = (Real.sqrt 2)⁻¹ * B u' j) ∧
    (∀ j, j ≠ u' → A (Sum.inr 0) (Sum.inl j) = (Real.sqrt 2)⁻¹ * B u' j) ∧
    A (Sum.inl u') (Sum.inr 0) = (B u' u' - lam) / 2 := by
  intro M A
  have hMsym : M.IsSymm := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simpa [M] using congrFun (congrFun hB i) j
    · simp [M]
    · simp [M]
    · simp [M]
  have hQsym := twinQ_isSymm u'
  have hQQ := twinQ_mul_self u'
  have hAsym : A.IsSymm := by
    change (twinQ u' * M * twinQ u')ᵀ = twinQ u' * M * twinQ u'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQsym.eq, hMsym.eq, Matrix.mul_assoc]
  have hAcp : A.charpoly = B.charpoly * (X - C lam) := by
    change (twinQ u' * M * twinQ u').charpoly = _
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul,
      Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    have hdiag : (Matrix.of fun (_ _ : Fin 1) => lam) = Matrix.diagonal (fun _ : Fin 1 => lam) := by
      ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_one]
  have hQM_inl_inl : ∀ i j, (twinQ u' * M) (Sum.inl i) (Sum.inl j) =
      if i = u' then (Real.sqrt 2)⁻¹ * B u' j else B i j := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    by_cases hi : i = u'
    · rw [hi, Finset.sum_eq_single u']
      · simp [twinQ, M]
      · intro r _ hru; simp [twinQ, hru]
      · intro h; exact absurd (Finset.mem_univ u') h
    · rw [Finset.sum_eq_single i]
      · simp [twinQ, M, hi]
      · intro r _ hri; simp [twinQ, hi, Ne.symm hri]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hQM_inl_inr : ∀ i, (twinQ u' * M) (Sum.inl i) (Sum.inr 0) =
      if i = u' then (Real.sqrt 2)⁻¹ * lam else 0 := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [twinQ, M]
  have hQM_inr_inl : ∀ j, (twinQ u' * M) (Sum.inr 0) (Sum.inl j) =
      (Real.sqrt 2)⁻¹ * B u' j := by
    intro j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single u']
    · simp [twinQ, M]
    · intro r _ hru; simp [twinQ, hru]
    · intro h; exact absurd (Finset.mem_univ u') h
  refine ⟨hAsym, hAcp, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    change ((twinQ u' * M) * twinQ u') (Sum.inl i) (Sum.inl j) = B i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_single j]
    · rw [hQM_inl_inl, hQM_inl_inr]; simp [twinQ, hi, hj]
    · intro r _ hrj; simp [twinQ, hj, hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro j hj
    change ((twinQ u' * M) * twinQ u') (Sum.inl u') (Sum.inl j) = (Real.sqrt 2)⁻¹ * B u' j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_single j]
    · rw [hQM_inl_inl, hQM_inl_inr]; simp [twinQ, hj]
    · intro r _ hrj; simp [twinQ, hj, hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro j hj
    change ((twinQ u' * M) * twinQ u') (Sum.inr 0) (Sum.inl j) = (Real.sqrt 2)⁻¹ * B u' j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_single j]
    · rw [hQM_inr_inl]; simp [twinQ, hj]
    · intro r _ hrj; simp [twinQ, hj, hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · change ((twinQ u' * M) * twinQ u') (Sum.inl u') (Sum.inr 0) = (B u' u' - lam) / 2
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_single u']
    · rw [hQM_inl_inl, hQM_inl_inr]
      simp only [twinQ, Matrix.of_apply, ↓reduceIte]
      have hsq := inv_sqrt_two_mul_self
      calc (Real.sqrt 2)⁻¹ * B u' u' * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * lam * -(Real.sqrt 2)⁻¹
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (B u' u' - lam) := by ring
        _ = (B u' u' - lam) / 2 := by rw [hsq]; ring
    · intro r _ hru; simp [twinQ, hru]
    · intro h; exact absurd (Finset.mem_univ u') h

lemma twin_split_mem_S {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (u' : Fin (k + 1)) (heu' : v.succAbove u' = u)
    (htwin : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hB : B ∈ S (delVert G v)) (lam : ℝ)
    (hlam : (B u' u' - lam ≠ 0) ↔ G.Adj u v) :
    ∃ A ∈ S G, A.charpoly = B.charpoly * (X - C lam) := by
  let e := splitEquiv v
  set M : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks B 0 0 (Matrix.of fun _ _ => lam)
  set A₀ := twinQ u' * M * twinQ u'
  obtain ⟨hAsym, hAcp, h11, h01, h21, h02⟩ := twin_split_step B hB.1 u' lam
  change A₀.IsSymm at hAsym
  change A₀.charpoly = B.charpoly * (X - C lam) at hAcp
  change ∀ i j, i ≠ u' → j ≠ u' → A₀ (Sum.inl i) (Sum.inl j) = B i j at h11
  change ∀ j, j ≠ u' → A₀ (Sum.inl u') (Sum.inl j) = (Real.sqrt 2)⁻¹ * B u' j at h01
  change ∀ j, j ≠ u' → A₀ (Sum.inr 0) (Sum.inl j) = (Real.sqrt 2)⁻¹ * B u' j at h21
  change A₀ (Sum.inl u') (Sum.inr 0) = (B u' u' - lam) / 2 at h02
  let A := Matrix.reindex e e A₀
  have hsne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simpa [A, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hAsym (e.symm i)) (e.symm j)
  · intro x y hxy
    have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hx' : e.symm x with i | i <;> rcases hy' : e.symm y with j | j
    · rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inl]
      have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
      by_cases hi : i = u'
      · rw [hi, h01 j (hi ▸ hij).symm, mul_ne_zero_iff, and_iff_right hsne]
        simpa [delVert] using hB.2 u' j (hi ▸ hij)
      · by_cases hj : j = u'
        · have hsym_ij : A₀ (Sum.inl i) (Sum.inl u') = A₀ (Sum.inl u') (Sum.inl i) :=
            hAsym.apply (Sum.inl u') (Sum.inl i)
          rw [hj, hsym_ij, h01 i hi, mul_ne_zero_iff, and_iff_right hsne]
          simpa [delVert, G.adj_comm] using hB.2 u' i (Ne.symm hi)
        · rw [h11 i j hi hj]
          simpa [delVert] using hB.2 i j hij
    · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inr]
      by_cases hi : i = u'
      · rw [hi, h02, heu', div_ne_zero_iff, and_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
        exact hlam
      · have hsym_i0 : A₀ (Sum.inl i) (Sum.inr 0) = A₀ (Sum.inr 0) (Sum.inl i) :=
          hAsym.apply (Sum.inr 0) (Sum.inl i)
        rw [hsym_i0, h21 i hi, mul_ne_zero_iff, and_iff_right hsne]
        have h1 : B u' i ≠ 0 ↔ G.Adj u (v.succAbove i) := by
          simpa [delVert, heu'] using hB.2 u' i (Ne.symm hi)
        have hwu : v.succAbove i ≠ u := by
          rw [← heu']; exact Fin.succAbove_right_injective.ne hi
        have hwv : v.succAbove i ≠ v := Fin.succAbove_ne v i
        rw [h1, htwin (v.succAbove i) hwu hwv, G.adj_comm]
    · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      rw [hx, hy, hx', hy', splitEquiv_inr, splitEquiv_inl]
      by_cases hj : j = u'
      · have hsym_0u : A₀ (Sum.inr 0) (Sum.inl u') = A₀ (Sum.inl u') (Sum.inr 0) :=
          hAsym.apply (Sum.inl u') (Sum.inr 0)
        rw [hj, hsym_0u, h02, heu', G.adj_comm, div_ne_zero_iff,
          and_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
        exact hlam
      · rw [h21 j hj, mul_ne_zero_iff, and_iff_right hsne]
        have h1 : B u' j ≠ 0 ↔ G.Adj u (v.succAbove j) := by
          simpa [delVert, heu'] using hB.2 u' j (Ne.symm hj)
        have hwu : v.succAbove j ≠ u := by
          rw [← heu']; exact Fin.succAbove_right_injective.ne hj
        have hwv : v.succAbove j ≠ v := Fin.succAbove_ne v j
        rw [h1, htwin (v.succAbove j) hwu hwv]
    · exfalso
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hj0 : j = 0 := Subsingleton.elim j 0
      exact hne (by rw [hx', hy', hi0, hj0])
  · rw [Matrix.charpoly_reindex]
    exact hAcp

lemma q_le_of_true_twin {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (ht : IsTrueTwin G u v) (hq : 2 ≤ q (delVert G v)) :
    q G ≤ q (delVert G v) := by
  obtain ⟨B, hB, hcard⟩ := q_spec (delVert G v)
  have hcard2 : 2 ≤ B.charpoly.roots.toFinset.card := by omega
  obtain ⟨u', heu'⟩ := exists_succAbove_eq u v ht.1
  have hex : ∃ lam ∈ B.charpoly.roots.toFinset, lam ≠ B u' u' := by
    by_contra hall
    push Not at hall
    have hsub : B.charpoly.roots.toFinset ⊆ {B u' u'} := fun x hx =>
      Finset.mem_singleton.mpr (hall x hx)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨lam, hlam_mem, hlam_ne⟩ := hex
  have hcond : (B u' u' - lam ≠ 0) ↔ G.Adj u v := by
    simp only [ht.2.1, iff_true]
    exact sub_ne_zero.mpr (Ne.symm hlam_ne)
  obtain ⟨A, hA, hcp⟩ := twin_split_mem_S G u v u' heu' ht.2.2 B hB lam hcond
  have hBne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  have hXne : (X - C lam : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C lam).ne_zero
  have hroots : A.charpoly.roots.toFinset = B.charpoly.roots.toFinset := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero hBne hXne), Polynomial.roots_X_sub_C,
      Multiset.toFinset_add, Multiset.toFinset_singleton]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, or_iff_left_iff_imp]
    rintro rfl
    exact hlam_mem
  calc q G ≤ A.charpoly.roots.toFinset.card := q_le G A hA
    _ = B.charpoly.roots.toFinset.card := by rw [hroots]
    _ = q (delVert G v) := hcard

lemma q_le_of_false_twin {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (hf : IsFalseTwin G u v) :
    q G ≤ q (delVert G v) + 1 := by
  obtain ⟨B, hB, hcard⟩ := q_spec (delVert G v)
  obtain ⟨u', heu'⟩ := exists_succAbove_eq u v hf.1
  let lam := B u' u'
  have hcond : (B u' u' - lam ≠ 0) ↔ G.Adj u v := by
    simp [lam, hf.2.1]
  obtain ⟨A, hA, hcp⟩ := twin_split_mem_S G u v u' heu' hf.2.2 B hB lam hcond
  have hBne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  have hXne : (X - C lam : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C lam).ne_zero
  have hroots : A.charpoly.roots.toFinset ⊆ insert lam B.charpoly.roots.toFinset := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero hBne hXne), Polynomial.roots_X_sub_C,
      Multiset.toFinset_add, Multiset.toFinset_singleton]
    intro z hz
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hz ⊢
    tauto
  calc q G ≤ A.charpoly.roots.toFinset.card := q_le G A hA
    _ ≤ (insert lam B.charpoly.roots.toFinset).card := Finset.card_le_card hroots
    _ ≤ B.charpoly.roots.toFinset.card + 1 := Finset.card_insert_le _ _
    _ = q (delVert G v) + 1 := by rw [hcard]

lemma twin_induction_true {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (ht : IsTrueTwin G u v)
    (hIH : q (delVert G v) + q (delVert G v)ᶜ ≤ (k + 1) + 2) :
    q G + q Gᶜ ≤ (k + 2) + 2 := by
  by_cases hadj : ∃ a b, (delVert G v).Adj a b
  · obtain ⟨a, b, hab⟩ := hadj
    have hq2 : 2 ≤ q (delVert G v) := two_le_q_of_adj hab
    have h1 : q G ≤ q (delVert G v) := q_le_of_true_twin G u v ht hq2
    have hfc : IsFalseTwin Gᶜ u v := isFalseTwin_compl.mpr ht
    have h2 : q Gᶜ ≤ q (delVert Gᶜ v) + 1 := q_le_of_false_twin Gᶜ u v hfc
    rw [← delVert_compl] at h2
    omega
  · push Not at hadj
    have hedge : ∀ i j, G.Adj i j ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
      intro i j
      constructor
      · intro hij
        by_cases hiv : i = v
        · by_cases hju : j = u
          · exact Or.inr ⟨hiv, hju⟩
          · exfalso
            have hjv : j ≠ v := fun h => G.ne_of_adj hij (hiv.trans h.symm)
            have hiu : G.Adj u j := (ht.2.2 j hju hjv).mpr (hiv ▸ hij)
            obtain ⟨u', hu'⟩ := exists_succAbove_eq u v ht.1
            obtain ⟨j', hj'⟩ := exists_succAbove_eq j v hjv
            exact hadj u' j' (by simpa [delVert, hu', hj'] using hiu)
        · by_cases hjv : j = v
          · by_cases hiu : i = u
            · exact Or.inl ⟨hiu, hjv⟩
            · exfalso
              have hui : G.Adj u i := (ht.2.2 i hiu hiv).mpr (hjv ▸ hij.symm)
              obtain ⟨u', hu'⟩ := exists_succAbove_eq u v ht.1
              obtain ⟨i', hi'⟩ := exists_succAbove_eq i v hiv
              exact hadj u' i' (by simpa [delVert, hu', hi'] using hui)
          · exfalso
            obtain ⟨i', hi'⟩ := exists_succAbove_eq i v hiv
            obtain ⟨j', hj'⟩ := exists_succAbove_eq j v hjv
            exact hadj i' j' (by simpa [delVert, hi', hj'] using hij)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ht.2.1
        · exact ht.2.1.symm
    have hq1 : q G ≤ 2 := q_single_edge_le_two G u v ht.1 hedge
    have hq2 : q Gᶜ ≤ k + 2 := q_le_card Gᶜ
    omega

lemma twin_induction {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (ht : IsTwin G u v)
    (hIH : q (delVert G v) + q (delVert G v)ᶜ ≤ (k + 1) + 2) :
    q G + q Gᶜ ≤ (k + 2) + 2 := by
  rcases ht with htrue | hfalse
  · exact twin_induction_true G u v htrue hIH
  · have htc : IsTrueTwin Gᶜ u v := isTrueTwin_compl.mpr hfalse
    have hIHc : q (delVert Gᶜ v) + q (delVert Gᶜ v)ᶜ ≤ (k + 1) + 2 := by
      rw [← delVert_compl, compl_compl]
      omega
    have := twin_induction_true Gᶜ u v htc hIHc
    rw [compl_compl] at this
    omega

/- ============================================================================
   SECTION 3: The Strong Spectral Property (SSP) Supergraph Theorem
   ============================================================================ -/

def HasSSP {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : Prop :=
  ∀ X : Matrix α α ℝ, X.IsSymm →
    (∀ i, X i i = 0) → (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0

lemma hasSSP_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℝ} (hSSP : HasSSP A) :
    HasSSP (Matrix.reindex e e A) := by
  intro X hXsym hXdiag hXzero hcomm
  let Y : Matrix α α ℝ := Matrix.reindex e.symm e.symm X
  have hYsym : Y.IsSymm := by
    ext i j
    simpa [Y, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      hXsym.apply (e i) (e j)
  have hYdiag : ∀ i, Y i i = 0 := fun i => by
    simpa [Y, Matrix.reindex_apply, Matrix.submatrix_apply] using hXdiag (e i)
  have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := fun i j hij => by
    have hA' : Matrix.reindex e e A (e i) (e j) ≠ 0 := by
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij
    simpa [Y, Matrix.reindex_apply, Matrix.submatrix_apply] using hXzero (e i) (e j) hA'
  have hYcomm : A * Y = Y * A := by
    ext i j
    have h := congrFun (congrFun hcomm (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply] at h ⊢
    have hL : ∑ x : β, A (e.symm (e i)) (e.symm x) * X x (e j) = ∑ k : α, A i k * Y k j :=
      Fintype.sum_equiv e.symm _ _ fun x => by simp [Y, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hR : ∑ x : β, X (e i) x * A (e.symm x) (e.symm (e j)) = ∑ k : α, Y i k * A k j :=
      Fintype.sum_equiv e.symm _ _ fun x => by simp [Y, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← hL, ← hR]
    exact h
  have hY0 : Y = 0 := hSSP Y hYsym hYdiag hYzero hYcomm
  ext i j
  have := congrFun (congrFun hY0 (e.symm i)) (e.symm j)
  simpa [Y, Matrix.reindex_apply, Matrix.submatrix_apply] using this

/-- Upper-triangular off-diagonal index type for skew-symmetric matrices on `Fin n`. -/
abbrev SkewIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Upper-triangular zero-entry index type for a matrix `A` on `Fin n`. -/
abbrev ZeroIdx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ A p.1 p.2 = 0 }

def toSkew {n : ℕ} (k : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h1 : i < j then k ⟨(i, j), h1⟩
    else if h2 : j < i then -k ⟨(j, i), h2⟩
    else 0

lemma toSkew_transpose {n : ℕ} (k : SkewIdx n → ℝ) : (toSkew k)ᵀ = -toSkew k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, toSkew, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt h)
    simp [h, hnot]
  · simp
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt h)
    simp [h, hnot]

lemma toSkew_zero {n : ℕ} : toSkew (0 : SkewIdx n → ℝ) = 0 := by
  ext i j
  simp only [toSkew, Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply, neg_zero]
  split_ifs <;> rfl

lemma toSkew_smul {n : ℕ} (t : ℝ) (k : SkewIdx n → ℝ) : toSkew (t • k) = t • toSkew k := by
  ext i j
  simp only [toSkew, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma toSkew_neg {n : ℕ} (k : SkewIdx n → ℝ) : toSkew (-k) = -toSkew k := by
  ext i j
  simp only [toSkew, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> ring

lemma det_one_sub_skew_ne_zero {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    (1 - K).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - K)).mpr hdet
  have hKv : K *ᵥ v = v := by
    have h1 : (1 - K) *ᵥ v = v - K *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1] at hv
    exact (sub_eq_zero.mp hv).symm
  have hdot : v ⬝ᵥ (K *ᵥ v) = 0 := by
    have hsym : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      calc v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec v K v
        _ = (Kᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((-K) *ᵥ v) ⬝ᵥ v := by rw [hK]
        _ = -(K *ᵥ v ⬝ᵥ v) := by rw [Matrix.neg_mulVec, neg_dotProduct]
        _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [dotProduct_comm]
    linarith
  rw [hKv] at hdot
  have hsum : ∑ i : Fin n, v i * v i = 0 := hdot
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hsum
  apply hv_ne
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

noncomputable def cayleyQ {n : ℕ} (k : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - toSkew k).det⁻¹ • ((1 + toSkew k) * (1 - toSkew k).adjugate)

lemma cayleyQ_zero {n : ℕ} : cayleyQ (0 : SkewIdx n → ℝ) = 1 := by
  simp [cayleyQ, toSkew_zero]

lemma one_sub_mul_cayleyQ {n : ℕ} (k : SkewIdx n → ℝ) :
    (1 - toSkew k) * cayleyQ k = 1 + toSkew k := by
  set K := toSkew k
  have hd : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hcomm : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by noncomm_ring
  calc (1 - K) * cayleyQ k
      = (1 - K).det⁻¹ • ((1 - K) * ((1 + K) * (1 - K).adjugate)) := by
          rw [cayleyQ, Matrix.mul_smul]
    _ = (1 - K).det⁻¹ • (((1 + K) * (1 - K)) * (1 - K).adjugate) := by
          rw [← Matrix.mul_assoc, hcomm]
    _ = (1 - K).det⁻¹ • ((1 + K) * ((1 - K).det • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [Matrix.mul_assoc, Matrix.mul_adjugate]
    _ = ((1 - K).det⁻¹ * (1 - K).det) • (1 + K) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    _ = 1 + K := by rw [inv_mul_cancel₀ hd, one_smul]

lemma cayleyQ_mul_one_sub {n : ℕ} (k : SkewIdx n → ℝ) :
    cayleyQ k * (1 - toSkew k) = 1 + toSkew k := by
  set K := toSkew k
  have hd : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  calc cayleyQ k * (1 - K)
      = (1 - K).det⁻¹ • (((1 + K) * (1 - K).adjugate) * (1 - K)) := by
          rw [cayleyQ, Matrix.smul_mul]
    _ = (1 - K).det⁻¹ • ((1 + K) * ((1 - K).det • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [Matrix.mul_assoc, Matrix.adjugate_mul]
    _ = ((1 - K).det⁻¹ * (1 - K).det) • (1 + K) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    _ = 1 + K := by rw [inv_mul_cancel₀ hd, one_smul]

lemma cayleyQ_transpose {n : ℕ} (k : SkewIdx n → ℝ) :
    (cayleyQ k)ᵀ = cayleyQ (-k) := by
  set K := toSkew k
  have h1 : (cayleyQ k)ᵀ * (1 + K) = 1 - K := by
    have h := congrArg Matrix.transpose (one_sub_mul_cayleyQ k)
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      toSkew_transpose k, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have h2 : cayleyQ (-k) * (1 + K) = 1 - K := by
    have h := cayleyQ_mul_one_sub (-k)
    rw [toSkew_neg k, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have hd : (1 + K).det ≠ 0 := by
    have h := det_one_sub_skew_ne_zero (toSkew_transpose (-k))
    rwa [toSkew_neg k, sub_neg_eq_add] at h
  have hcancel : ∀ M N : Matrix (Fin n) (Fin n) ℝ, M * (1 + K) = N * (1 + K) → M = N := by
    intro M N hMN
    have := congrArg (fun X => (1 + K).det⁻¹ • (X * (1 + K).adjugate)) hMN
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hd, one_smul] at this
    exact this
  exact hcancel _ _ (h1.trans h2.symm)

lemma cayleyQ_mul_transpose {n : ℕ} (k : SkewIdx n → ℝ) :
    cayleyQ k * (cayleyQ k)ᵀ = 1 := by
  set K := toSkew k
  have hd1 : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hd2 : (1 + K).det ≠ 0 := by
    have h := det_one_sub_skew_ne_zero (toSkew_transpose (-k))
    rwa [toSkew_neg k, sub_neg_eq_add] at h
  have hT : (cayleyQ k)ᵀ * (1 + K) = 1 - K := by
    rw [cayleyQ_transpose]
    have h := cayleyQ_mul_one_sub (-k)
    rwa [toSkew_neg k, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hmid : (1 - K) * (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K) = (1 - K) * (1 : Matrix (Fin n) (Fin n) ℝ) * (1 + K) := by
    calc (1 - K) * (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K)
        = ((1 - K) * cayleyQ k) * ((cayleyQ k)ᵀ * (1 + K)) := by simp [Matrix.mul_assoc]
      _ = (1 + K) * (1 - K) := by rw [one_sub_mul_cayleyQ, hT]
      _ = (1 - K) * (1 + K) := by noncomm_ring
      _ = (1 - K) * 1 * (1 + K) := by simp
  have hleft : (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K) = 1 + K := by
    have := congrArg (fun X => (1 - K).det⁻¹ • ((1 - K).adjugate * X)) hmid
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hd1, one_smul] at this
    exact this
  have hright := congrArg (fun X => (1 + K).det⁻¹ • (X * (1 + K).adjugate)) hleft
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ hd2, one_smul] at hright
  exact hright

lemma cayleyQ_transpose_mul {n : ℕ} (k : SkewIdx n → ℝ) :
    (cayleyQ k)ᵀ * cayleyQ k = 1 := by
  have h := cayleyQ_mul_transpose (-k)
  rwa [cayleyQ_transpose, neg_neg, ← cayleyQ_transpose] at h

noncomputable def cayleyPhi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : SkewIdx n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cayleyQ k * A * (cayleyQ k)ᵀ

lemma cayleyPhi_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : cayleyPhi A 0 = A := by
  simp [cayleyPhi, cayleyQ_zero]

lemma cayleyPhi_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (k : SkewIdx n → ℝ) : (cayleyPhi A k).IsSymm := by
  change (cayleyQ k * A * (cayleyQ k)ᵀ)ᵀ = cayleyQ k * A * (cayleyQ k)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

lemma cayleyPhi_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : SkewIdx n → ℝ) :
    (cayleyPhi A k).charpoly = A.charpoly := by
  change (cayleyQ k * A * (cayleyQ k)ᵀ).charpoly = A.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, cayleyQ_transpose_mul, Matrix.one_mul]

lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j)) :
    ContDiff ℝ 1 (fun x => (M x).det) := by
  have hdet : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_finset_prod Finset.univ (fun i x => M x (σ i) i) (fun i _ => hM (σ i) i)

lemma contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j))
    (i j : Fin n) :
    ContDiff ℝ 1 (fun x => (M x).adjugate i j) := by
  have hadj : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i 1)).det := by
    funext x; exact Matrix.adjugate_apply (M x) i j
  rw [hadj]
  refine contDiff_matrix_det (fun x => (M x).updateRow j (Pi.single i 1)) fun r s => ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne hr] using hM r s

lemma contDiff_toSkew_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => toSkew k i j) := by
  simp only [toSkew, Matrix.of_apply]
  split_ifs with h1 h2
  · exact contDiff_apply ℝ ℝ (⟨(i, j), h1⟩ : SkewIdx n)
  · exact (contDiff_apply ℝ ℝ (⟨(j, i), h2⟩ : SkewIdx n)).neg
  · exact contDiff_const

lemma contDiff_cayleyQ_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => cayleyQ k i j) := by
  have h1sub : ∀ r s, ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k) r s) := fun r s =>
    contDiff_const.sub (contDiff_toSkew_entry r s)
  have h1add : ∀ r s, ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 + toSkew k) r s) := fun r s =>
    contDiff_const.add (contDiff_toSkew_entry r s)
  have hdet : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k).det) :=
    contDiff_matrix_det (fun k => 1 - toSkew k) h1sub
  have hdet_inv : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k).det⁻¹) :=
    hdet.inv fun k => det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hprod : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ =>
      ((1 + toSkew k) * (1 - toSkew k).adjugate) i j) := by
    have heq : (fun k : SkewIdx n → ℝ => ((1 + toSkew k) * (1 - toSkew k).adjugate) i j) =
        fun k => ∑ r : Fin n, (1 + toSkew k) i r * (1 - toSkew k).adjugate r j := by
      funext k; exact Matrix.mul_apply
    rw [heq]
    exact ContDiff.sum fun r _ => (h1add i r).mul (contDiff_matrix_adjugate _ h1sub r j)
  simpa [cayleyQ, Matrix.smul_apply, smul_eq_mul] using hdet_inv.mul hprod

lemma contDiff_cayleyPhi_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => cayleyPhi A k i j) := by
  have heq : (fun k : SkewIdx n → ℝ => cayleyPhi A k i j) =
      fun k => ∑ r : Fin n, ∑ s : Fin n, cayleyQ k i r * A r s * cayleyQ k j s := by
    funext k
    simp only [cayleyPhi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
    ((contDiff_cayleyQ_entry i r).mul contDiff_const).mul (contDiff_cayleyQ_entry j s)

lemma hasDerivAt_cayleyQ_line {n : ℕ} (h : SkewIdx n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cayleyQ (t • h) i j) (2 * toSkew h i j) 0 := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • h) := contDiff_id.smul contDiff_const
  have hdiff : ∀ r s, DifferentiableAt ℝ (fun t : ℝ => cayleyQ (t • h) r s) 0 := fun r s =>
    ((contDiff_cayleyQ_entry r s).comp hline).differentiable one_ne_zero 0
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s => deriv (fun t : ℝ => cayleyQ (t • h) r s) 0
  have hD : ∀ r s, HasDerivAt (fun t : ℝ => cayleyQ (t • h) r s) (D r s) 0 := fun r s =>
    (hdiff r s).hasDerivAt
  have hH : ∀ r s, HasDerivAt (fun t : ℝ => (1 - t • toSkew h) r s) (-toSkew h r s) 0 := fun r s => by
    have h0 : (fun t : ℝ => (1 - t • toSkew h) r s) =
        fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) r s - t * toSkew h r s := by
      funext t; simp [smul_eq_mul]
    rw [h0]
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) r s)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (toSkew h r s))
  have hlhs : HasDerivAt
      (fun t : ℝ => ∑ r : Fin n, (1 - t • toSkew h) i r * cayleyQ (t • h) r j)
      (∑ r : Fin n, (-toSkew h i r * cayleyQ 0 r j +
        (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j)) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    simpa [zero_smul] using (hH i r).fun_mul (hD r j)
  have hfun_eq : (fun t : ℝ => ∑ r : Fin n, (1 - t • toSkew h) i r * cayleyQ (t • h) r j) =
      fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * toSkew h i j := by
    funext t
    have hmul := congrFun (congrFun (one_sub_mul_cayleyQ (t • h)) i) j
    rw [toSkew_smul] at hmul
    simpa [Matrix.mul_apply, smul_eq_mul] using hmul
  have hrhs : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * toSkew h i j)
      (toSkew h i j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (toSkew h i j))
  rw [hfun_eq] at hlhs
  have heq := hlhs.unique hrhs
  have hsum : ∑ r : Fin n, (-toSkew h i r * cayleyQ 0 r j +
      (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j) = -toSkew h i j + D i j := by
    rw [Finset.sum_add_distrib, cayleyQ_zero]
    have h1 : ∑ r : Fin n, -toSkew h i r * (1 : Matrix (Fin n) (Fin n) ℝ) r j = -toSkew h i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [Matrix.one_apply_ne hrj]
      · intro h0; exact absurd (Finset.mem_univ j) h0
    have h2 : ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j = D i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Matrix.one_apply_ne (Ne.symm hri)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [h1, h2]
  have hDij : D i j = 2 * toSkew h i j := by linarith
  rw [← hDij]
  exact hD i j

lemma hasDerivAt_cayleyPhi_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : SkewIdx n → ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cayleyPhi A (t • h) i j)
      (2 * (toSkew h * A - A * toSkew h) i j) 0 := by
  have heq : (fun t : ℝ => cayleyPhi A (t • h) i j) =
      fun t => ∑ r : Fin n, ∑ s : Fin n,
        (cayleyQ (t • h) i r * A r s) * cayleyQ (t • h) j s := by
    funext t
    simp only [cayleyPhi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (cayleyQ (t • h) i r * A r s) * cayleyQ (t • h) j s)
      (∑ r : Fin n, ∑ s : Fin n,
        ((2 * toSkew h i r * A r s) * (1 : Matrix (Fin n) (Fin n) ℝ) j s +
          ((1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s) * (2 * toSkew h j s))) 0 := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => cayleyQ (t • h) i r * A r s)
        (2 * toSkew h i r * A r s) 0 :=
      (hasDerivAt_cayleyQ_line h i r).mul_const (A r s)
    have h2 : HasDerivAt (fun t : ℝ => cayleyQ (t • h) j s) (2 * toSkew h j s) 0 :=
      hasDerivAt_cayleyQ_line h j s
    simpa [zero_smul, cayleyQ_zero] using h1.fun_mul h2
  have hval : (∑ r : Fin n, ∑ s : Fin n,
      ((2 * toSkew h i r * A r s) * (1 : Matrix (Fin n) (Fin n) ℝ) j s +
        ((1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s) * (2 * toSkew h j s))) =
      2 * (toSkew h * A - A * toSkew h) i j := by
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ r : Fin n, ∑ s : Fin n,
        2 * toSkew h i r * A r s * (1 : Matrix (Fin n) (Fin n) ℝ) j s =
        2 * (toSkew h * A) i j := by
      have hinner : ∀ r : Fin n, ∑ s : Fin n,
          2 * toSkew h i r * A r s * (1 : Matrix (Fin n) (Fin n) ℝ) j s =
          2 * (toSkew h i r * A r j) := fun r => by
        rw [Finset.sum_eq_single j]
        · simp [mul_assoc]
        · intro s _ hsj; simp [Matrix.one_apply_ne (Ne.symm hsj)]
        · intro h0; exact absurd (Finset.mem_univ j) h0
      simp_rw [hinner, ← Finset.mul_sum, Matrix.mul_apply]
    have h2 : ∑ r : Fin n, ∑ s : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s * (2 * toSkew h j s) =
        -(2 * (A * toSkew h) i j) := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, one_mul]
        have hskew : ∀ s : Fin n, toSkew h j s = -toSkew h s j := fun s => by
          have := congrFun (congrFun (toSkew_transpose h) s) j
          simpa [Matrix.transpose_apply] using this
        simp_rw [hskew]
        rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      · intro r _ hri
        simp [Matrix.one_apply_ne (Ne.symm hri)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [h1, h2, Matrix.sub_apply]
    ring
  rwa [hval] at hd

lemma q_le_of_ssp_subgraph {n : ℕ} {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S G₀) (hSSP : HasSSP A) :
    q G ≤ A.charpoly.roots.toFinset.card := by
  classical
  let f : (SkewIdx n → ℝ) → (ZeroIdx A → ℝ) := fun k p => cayleyPhi A k p.1.1 p.1.2
  have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun p => contDiff_cayleyPhi_entry A p.1.1 p.1.2
  have hf_strict : HasStrictFDerivAt f (fderiv ℝ f 0) 0 :=
    hf_cd.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hderiv : ∀ (h : SkewIdx n → ℝ) (p : ZeroIdx A),
      fderiv ℝ f 0 h p = 2 * (toSkew h * A - A * toSkew h) p.1.1 p.1.2 := by
    intro h p
    have hcomp : HasDerivAt (fun t : ℝ => f (t • h)) (fderiv ℝ f 0 h) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • h) h 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
      have hf0' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • h) := by
        simpa [zero_smul] using hf_strict.hasFDerivAt
      exact hf0'.comp_hasDerivAt (0 : ℝ) h1
    have hp1 : HasDerivAt (fun t : ℝ => cayleyPhi A (t • h) p.1.1 p.1.2) (fderiv ℝ f 0 h p) 0 :=
      (hasDerivAt_pi.mp hcomp) p
    have hp2 := hasDerivAt_cayleyPhi_line A h p.1.1 p.1.2
    exact hp1.unique hp2
  have hsurj : LinearMap.range (fderiv ℝ f 0).toLinearMap = ⊤ := by
    by_contra hne
    have hlt : LinearMap.range (fderiv ℝ f 0).toLinearMap < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    let w : ZeroIdx A → ℝ := fun p => φ (Pi.single p 1)
    have hφ_eq : ∀ y : ZeroIdx A → ℝ, φ y = ∑ p : ZeroIdx A, w p * y p := by
      intro y
      have hy : y = ∑ p : ZeroIdx A, y p • Pi.single p (1 : ℝ) := by
        ext q
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hφ_ne
      ext p
      exact congrFun hw0 p
    let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if h1 : i < j then
        if h0 : A i j = 0 then w ⟨(i, j), ⟨h1, h0⟩⟩ else 0
      else if h2 : j < i then
        if h0 : A j i = 0 then w ⟨(j, i), ⟨h2, h0⟩⟩ else 0
      else 0
    have hYsym : Y.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Y, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
        simp [h, hn]
      · simp
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        simp [h, hn]
    have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y]
    have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := by
      intro i j hij
      simp only [Y, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, hij]
      · simp
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        have hji : A j i ≠ 0 := by rwa [hA.1.apply i j]
        simp [h, hn, hji]
    have htr : ∀ h : SkewIdx n → ℝ, Matrix.trace ((A * Y - Y * A) * toSkew h) = 0 := by
      intro h
      let H := toSkew h
      let M := H * A - A * H
      have hMsym : M.IsSymm := by
        change (H * A - A * H)ᵀ = H * A - A * H
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          toSkew_transpose h, hA.1.eq]
        noncomm_ring
      have htr_eq : Matrix.trace ((A * Y - Y * A) * H) = Matrix.trace (Y * M) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
        have h1 : Matrix.trace (A * Y * H) = Matrix.trace (Y * (H * A)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (Y * H), Matrix.mul_assoc]
        have h2 : Matrix.trace (Y * A * H) = Matrix.trace (Y * (A * H)) := by
          rw [Matrix.mul_assoc]
        rw [h1, h2]
      rw [htr_eq]
      simp only [Matrix.trace, Matrix.diag_apply]
      have hsum_eq : ∑ i : Fin n, (Y * M) i i = ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) := by
        simp_rw [Matrix.mul_apply]
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, Y i j * M j i =
            ∑ x : Fin n × Fin n, Y x.1 x.2 * M x.1 x.2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hMsym.apply i j]
        rw [hsplit]
        have hpoint : ∀ x : Fin n × Fin n, Y x.1 x.2 * M x.1 x.2 =
            (if x.1 < x.2 ∧ A x.1 x.2 = 0 then Y x.1 x.2 * M x.1 x.2 else 0) +
            (if x.2 < x.1 ∧ A x.2 x.1 = 0 then Y x.1 x.2 * M x.1 x.2 else 0) := by
          intro ⟨i, j⟩
          rcases lt_trichotomy i j with h | rfl | h
          · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
            by_cases h0 : A i j = 0
            · simp [h, hn, h0]
            · have hY0 : Y i j = 0 := by dsimp [Y]; simp [h, h0]
              simp [h, hn, h0, hY0]
          · have hY0 : Y i i = 0 := hYdiag i
            simp [hY0]
          · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
            by_cases h0 : A j i = 0
            · simp [h, hn, h0]
            · have hY0 : Y i j = 0 := by dsimp [Y]; simp [h, hn, h0]
              simp [h, hn, h0, hY0]
        rw [Finset.sum_congr rfl fun x _ => hpoint x]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2 ∧ A x.1 x.2 = 0),
            Y x.1 x.2 * M x.1 x.2 = ∑ p : ZeroIdx A, w p * M p.1.1 p.1.2 := by
          symm
          refine Finset.sum_bij (fun p _ => p.1)
            (fun p _ => by simp [p.2.1, p.2.2])
            (fun p₁ _ p₂ _ heq => Subtype.ext heq)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ => by simp [Y, p.2.1, p.2.2])
        have hsum2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1 ∧ A x.2 x.1 = 0),
            Y x.1 x.2 * M x.1 x.2 = ∑ p : ZeroIdx A, w p * M p.1.1 p.1.2 := by
          symm
          refine Finset.sum_bij (fun p _ => (p.1.2, p.1.1))
            (fun p _ => by simp [p.2.1, p.2.2])
            (fun p₁ _ p₂ _ heq => by
              apply Subtype.ext
              rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩
              rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.2 heq.1)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨⟨(x.2, x.1), hx⟩, Finset.mem_univ _, Prod.ext rfl rfl⟩)
            (fun p _ => by
              have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2.1)
              rw [hMsym.apply p.1.1 p.1.2]
              simp [Y, p.2.1, hn, p.2.2])
        rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hφ0 : φ (fderiv ℝ f 0 h) = 0 := by
        have hmem : φ (fderiv ℝ f 0 h) ∈ Submodule.map φ (LinearMap.range (fderiv ℝ f 0).toLinearMap) :=
          ⟨fderiv ℝ f 0 h, ⟨h, rfl⟩, rfl⟩
        rw [hφ_zero] at hmem
        exact (Submodule.mem_bot ℝ).mp hmem
      rw [hφ_eq] at hφ0
      have heq0 : ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) = 0 := by
        simpa [hderiv h, M, H] using hφ0
      rw [hsum_eq, heq0]
    let C := A * Y - Y * A
    have hCskew : Cᵀ = -C := by
      change (A * Y - Y * A)ᵀ = -(A * Y - Y * A)
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA.1.eq, hYsym.eq]
      noncomm_ring
    let h₀ : SkewIdx n → ℝ := fun p => -C p.1.1 p.1.2
    have hh₀ : toSkew h₀ = -C := by
      ext i j
      simp only [toSkew, Matrix.of_apply, Matrix.neg_apply, h₀]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h]
      · have hdiag : C i i = -C i i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) i
        simp; linarith
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        have hji : C j i = -C i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) j
        simp [h, hn, hji]
    have htr0 := htr h₀
    change Matrix.trace (C * toSkew h₀) = 0 at htr0
    rw [hh₀, Matrix.trace] at htr0
    have hsq : ∑ i : Fin n, ∑ j : Fin n, C i j * C i j = 0 := by
      have h1 : ∀ i : Fin n, (C * -C) i i = ∑ j : Fin n, C i j * C i j := fun i => by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : C j i = -C i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) j
        simp [hji]
      have h2 : ∑ i : Fin n, (C * -C) i i = ∑ i : Fin n, ∑ j : Fin n, C i j * C i j :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [← h2]
      exact htr0
    have hC0 : C = 0 := by
      have hall1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (C i j))).mp hsq
      ext i j
      have hall2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_self_nonneg (C i j))).mp (hall1 i (Finset.mem_univ i))
      exact mul_self_eq_zero.mp (hall2 j (Finset.mem_univ j))
    have hY0 : Y = 0 := hSSP Y hYsym hYdiag hYzero (sub_eq_zero.mp hC0)
    apply hw_ne
    funext p
    have := congrFun (congrFun hY0 p.1.1) p.1.2
    simpa [Y, p.2.1, p.2.2] using this
  have hmap : Filter.map f (nhds (0 : SkewIdx n → ℝ)) = nhds (f 0) :=
    hf_strict.map_nhds_eq_of_surj hsurj
  have hf0 : f 0 = 0 := by
    funext p
    simp [f, cayleyPhi_zero, p.2.2]
  rw [hf0] at hmap
  let U : Set (SkewIdx n → ℝ) := { k | ∀ i j, A i j ≠ 0 → cayleyPhi A k i j ≠ 0 }
  have hU_open : IsOpen U := by
    have hUeq : U = ⋂ i : Fin n, ⋂ j : Fin n,
        { k : SkewIdx n → ℝ | A i j ≠ 0 → cayleyPhi A k i j ≠ 0 } := by
      ext k; simp [U]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hAij : A i j = 0
    · convert isOpen_univ; ext k; simp [hAij]
    · have hcont : Continuous (fun k => cayleyPhi A k i j) :=
        (contDiff_cayleyPhi_entry A i j).continuous
      convert isOpen_ne_fun hcont (continuous_const (y := (0 : ℝ))) using 1
      ext k; simp [hAij]
  have h0U : (0 : SkewIdx n → ℝ) ∈ U := fun i j hij => by
    rwa [cayleyPhi_zero]
  have hfU : f '' U ∈ nhds (0 : ZeroIdx A → ℝ) := by
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds h0U)
  let v : ℝ → (ZeroIdx A → ℝ) := fun t p => if G.Adj p.1.1 p.1.2 then t else 0
  have hv_cont : Continuous v :=
    continuous_pi fun p => by
      by_cases hadj : G.Adj p.1.1 p.1.2
      · simp only [v, hadj, ↓reduceIte]; exact continuous_id
      · simp only [v, hadj, ↓reduceIte]; exact continuous_const
  have hv0 : v 0 = 0 := by funext p; simp [v]
  have hpre : v ⁻¹' (f '' U) ∈ nhds (0 : ℝ) :=
    hv_cont.continuousAt.preimage_mem_nhds (by rwa [hv0])
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
    linarith
  obtain ⟨k, hkU, hfk⟩ := hball ht_mem
  have hBmem : cayleyPhi A k ∈ S G := by
    refine ⟨cayleyPhi_isSymm hA.1 k, fun i j hij => ?_⟩
    by_cases hAij : A i j = 0
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · let p : ZeroIdx A := ⟨(i, j), ⟨hlt, hAij⟩⟩
        have heq : cayleyPhi A k i j = v (ε / 2) p := congrFun hfk p
        rw [heq]
        simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
      · exact absurd rfl hij
      · have hAji : A j i = 0 := by rwa [← hA.1.apply j i]
        let p : ZeroIdx A := ⟨(j, i), ⟨hgt, hAji⟩⟩
        have heq : cayleyPhi A k j i = v (ε / 2) p := congrFun hfk p
        have hsym_ij : cayleyPhi A k i j = cayleyPhi A k j i :=
          (cayleyPhi_isSymm hA.1 k).apply j i
        rw [hsym_ij, heq, G.adj_comm]
        simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
    · have hG0 : G₀.Adj i j := (hA.2 i j hij).mp hAij
      have hG : G.Adj i j := hle hG0
      exact ⟨fun _ => hG, fun _ => hkU i j hAij⟩
  have hq := q_le G (cayleyPhi A k) hBmem
  rwa [cayleyPhi_charpoly] at hq

lemma ssp_fromBlocks_diag {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hSSP : HasSSP A) (d : Fin m → ℝ) (hd_inj : Function.Injective d)
    (hd_disj : ∀ j, d j ∉ A.charpoly.roots.toFinset) :
    HasSSP (Matrix.fromBlocks A 0 0 (Matrix.diagonal d)) := by
  intro X hXsym hXdiag hXzero hcomm
  set D := Matrix.diagonal d
  set A' := Matrix.fromBlocks A 0 0 D
  have h11_comm : A * X.toBlocks₁₁ = X.toBlocks₁₁ * A := by
    ext i j
    have h := congrFun (congrFun hcomm (Sum.inl i)) (Sum.inl j)
    simp only [A', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    simpa [Matrix.mul_apply, Matrix.toBlocks₁₁] using h
  have h11_zero : X.toBlocks₁₁ = 0 := by
    refine hSSP X.toBlocks₁₁ ?_ ?_ ?_ h11_comm
    · ext i j
      simpa [Matrix.toBlocks₁₁, Matrix.transpose_apply] using hXsym.apply (Sum.inl i) (Sum.inl j)
    · intro i; exact hXdiag (Sum.inl i)
    · intro i j hij
      exact hXzero (Sum.inl i) (Sum.inl j) (by simpa [A'] using hij)
  have h22_zero : X.toBlocks₂₂ = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hXdiag (Sum.inr i)
    · have h := congrFun (congrFun hcomm (Sum.inr i)) (Sum.inr j)
      simp only [A', D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.diagonal_apply] at h
      have hl : ∑ x : Fin m, (if i = x then d i else 0) * X (Sum.inr x) (Sum.inr j) =
          d i * X (Sum.inr i) (Sum.inr j) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro h0; exact absurd (Finset.mem_univ i) h0
      have hr : ∑ x : Fin m, X (Sum.inr i) (Sum.inr x) * (if x = j then d x else 0) =
          X (Sum.inr i) (Sum.inr j) * d j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro h0; exact absurd (Finset.mem_univ j) h0
      rw [hl, hr] at h
      have hdiff : (d i - d j) * X (Sum.inr i) (Sum.inr j) = 0 := by linarith
      have hdne : d i - d j ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hd_inj heq))
      exact (mul_eq_zero.mp hdiff).resolve_left hdne
  have h12_zero : X.toBlocks₁₂ = 0 := by
    ext i j
    let v : Fin k → ℝ := fun r => X (Sum.inl r) (Sum.inr j)
    have hmul : (Matrix.scalar (Fin k) (d j) - A) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.scalar_apply]
      ext r
      have h := congrFun (congrFun hcomm (Sum.inl r)) (Sum.inr j)
      simp only [A', D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, Matrix.diagonal_apply] at h
      have hr : ∑ x : Fin m, X (Sum.inl r) (Sum.inr x) * (if x = j then d x else 0) =
          X (Sum.inl r) (Sum.inr j) * d j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro h0; exact absurd (Finset.mem_univ j) h0
      rw [hr] at h
      rw [Pi.sub_apply, Matrix.mulVec_diagonal]
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
      change d j * X (Sum.inl r) (Sum.inr j) - ∑ x : Fin k, A r x * X (Sum.inl x) (Sum.inr j) = 0
      linarith
    have hdet : (Matrix.scalar (Fin k) (d j) - A).det ≠ 0 := by
      rw [← Matrix.eval_charpoly]
      intro heval
      apply hd_disj j
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
        Polynomial.IsRoot.def]
      exact heval
    have hv0 : v = 0 := by
      by_contra hvne
      exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := Matrix.scalar (Fin k) (d j) - A)).mp
        ⟨v, hvne, hmul⟩)
    exact congrFun hv0 i
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · exact congrFun (congrFun h11_zero i) j
  · exact congrFun (congrFun h12_zero i) j
  · rw [hXsym.apply (Sum.inl j) (Sum.inr i)]
    exact congrFun (congrFun h12_zero j) i
  · exact congrFun (congrFun h22_zero i) j

/-- Extend a vertex embedding `f : Fin k ↪ Fin n` to an equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n`. -/
noncomputable def extendEmbeddingEquiv {k n : ℕ} (f : Fin k ↪ Fin n) :
    Fin k ⊕ Fin (n - k) ≃ Fin n := by
  classical
  let s : Finset (Fin n) := Finset.univ.image f
  have hcard_s : s.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hcard_c : (Finset.univ \ s).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_s]
  let e1 : Fin k ≃ s :=
    { toFun := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun i => by
        have h := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
        exact f.injective h
      right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  let e2 : Fin (n - k) ≃ { x : Fin n // x ∉ s } :=
    (Finset.equivFinOfCardEq hcard_c).symm.trans
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ s))

lemma extendEmbeddingEquiv_inl {k n : ℕ} (f : Fin k ↪ Fin n) (i : Fin k) :
    extendEmbeddingEquiv f (Sum.inl i) = f i := rfl

lemma q_le_of_subgraph_ssp_pad {k n : ℕ}
    {H : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (f : Fin k ↪ Fin n) (hf : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A ∈ S H) (hSSP : HasSSP A) :
    q G ≤ A.charpoly.roots.toFinset.card + (n - k) := by
  let M : ℝ := 1 + ∑ r ∈ A.charpoly.roots.toFinset, |r|
  let d : Fin (n - k) → ℝ := fun j => M + (j.val : ℝ)
  have hd_inj : Function.Injective d := by
    intro i j hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by dsimp [d] at hij; linarith
    exact Fin.ext (Nat.cast_injective hval)
  have hd_disj : ∀ j, d j ∉ A.charpoly.roots.toFinset := by
    intro j hj
    have hle1 : d j ≤ |d j| := le_abs_self _
    have hle2 : |d j| ≤ ∑ r ∈ A.charpoly.roots.toFinset, |r| :=
      Finset.single_le_sum (fun r _ => abs_nonneg r) hj
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    dsimp [d, M] at hle1 hle2
    linarith
  let A_blk : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ :=
    Matrix.fromBlocks A 0 0 (Matrix.diagonal d)
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := extendEmbeddingEquiv f
  let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e e A_blk
  let G₀ : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y =>
    ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b
  have hG0_adj : ∀ x y : Fin n, G₀.Adj x y ↔ ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b := by
    intro x y
    simp only [G₀, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)⟩
      · exact ⟨a, b, rfl, rfl, hab⟩
      · exact ⟨b, a, rfl, rfl, hab.symm⟩
    · rintro ⟨a, b, rfl, rfl, hab⟩
      exact ⟨fun h => H.ne_of_adj hab (f.injective h), Or.inl ⟨a, b, rfl, rfl, hab⟩⟩
  have hle : G₀ ≤ G := by
    intro x y hxy
    obtain ⟨a, b, rfl, rfl, hab⟩ := (hG0_adj x y).mp hxy
    exact hf a b hab
  have hA'_mem : A' ∈ S G₀ := by
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [A', Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e.symm x with i | i <;> rcases e.symm y with j | j
      · exact hA.1.apply i j
      · simp [A_blk]
      · simp [A_blk]
      · by_cases hij : i = j
        · subst hij; simp [A_blk]
        · simp [A_blk, hij, Ne.symm hij]
    · intro x y hxy
      rw [hG0_adj]
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases hx' : e.symm x with i | i <;> rcases hy' : e.symm y with j | j
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        have hfx : f i = x := by rw [hx, hx', extendEmbeddingEquiv_inl]
        have hfy : f j = y := by rw [hy, hy', extendEmbeddingEquiv_inl]
        simp only [A_blk, Matrix.fromBlocks_apply₁₁]
        rw [hA.2 i j hij]
        constructor
        · intro hab; exact ⟨i, j, hfx, hfy, hab⟩
        · rintro ⟨a, b, ha, hb, hab⟩
          have hai : a = i := f.injective (ha.trans hfx.symm)
          have hbj : b = j := f.injective (hb.trans hfy.symm)
          rwa [hai, hbj] at hab
      · simp only [A_blk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ne_eq, not_true_eq_false,
          false_iff]
        rintro ⟨a, b, _, hb, _⟩
        have : e (Sum.inl b) = e (Sum.inr j) := by
          rw [extendEmbeddingEquiv_inl, hb, hy, hy']
        exact Sum.inl_ne_inr (e.injective this)
      · simp only [A_blk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ne_eq, not_true_eq_false,
          false_iff]
        rintro ⟨a, b, ha, _, _⟩
        have : e (Sum.inl a) = e (Sum.inr i) := by
          rw [extendEmbeddingEquiv_inl, ha, hx, hx']
        exact Sum.inl_ne_inr (e.injective this)
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        simp only [A_blk, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, hij, ↓reduceIte,
          ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, ha, _, _⟩
        have : e (Sum.inl a) = e (Sum.inr i) := by
          rw [extendEmbeddingEquiv_inl, ha, hx, hx']
        exact Sum.inl_ne_inr (e.injective this)
  have hSSP' : HasSSP A' :=
    hasSSP_reindex e (ssp_fromBlocks_diag A hSSP d hd_inj hd_disj)
  have hq := q_le_of_ssp_subgraph hle A' hA'_mem hSSP'
  have hcp : A'.charpoly = A.charpoly * ∏ j : Fin (n - k), (X - C (d j)) := by
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal]
  have hprod_ne : (∏ j : Fin (n - k), (X - C (d j)) : ℝ[X]) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (d j))).ne_zero
  have hroots_le : A'.charpoly.roots.toFinset.card ≤ A.charpoly.roots.toFinset.card + (n - k) := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic A).ne_zero hprod_ne),
      Multiset.toFinset_add]
    calc (A.charpoly.roots.toFinset ∪ (∏ j : Fin (n - k), (X - C (d j))).roots.toFinset).card
        ≤ A.charpoly.roots.toFinset.card +
            (∏ j : Fin (n - k), (X - C (d j))).roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ A.charpoly.roots.toFinset.card + (∏ j : Fin (n - k), (X - C (d j))).roots.card := by
            gcongr; exact Multiset.toFinset_card_le _
      _ ≤ A.charpoly.roots.toFinset.card + (∏ j : Fin (n - k), (X - C (d j))).natDegree := by
            gcongr; exact Polynomial.card_roots' _
      _ = A.charpoly.roots.toFinset.card + (n - k) := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (d j))]
            simp
  exact hq.trans hroots_le

lemma q_compl_le_of_spanning_subgraph_ssp {n : ℕ} {G H : SimpleGraph (Fin n)}
    (e : Fin n ≃ Fin n) (hsub : ∀ u v, G.Adj u v → H.Adj (e u) (e v))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S Hᶜ) (hSSP : HasSSP A) :
    q Gᶜ ≤ A.charpoly.roots.toFinset.card := by
  have hle : Hᶜ ≤ Gᶜ.comap e.symm := by
    intro x y hxy
    rw [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
    rw [SimpleGraph.compl_adj] at hxy
    refine ⟨fun h => hxy.1 (e.symm.injective h), fun hadj => hxy.2 ?_⟩
    simpa [e.apply_symm_apply] using hsub (e.symm x) (e.symm y) hadj
  have hq := q_le_of_ssp_subgraph hle A hA hSSP
  have hiso : Gᶜ ≃g Gᶜ.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.comap_adj] }
  rwa [← q_iso hiso] at hq

/- ============================================================================
   SECTION 4: The 17 Explicit Verified Matrix Witnesses
   ============================================================================ -/

lemma card_roots_le_2_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c1 c0 : ℤ)
    (hzero : A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 2 := by
  let p : ℤ[X] := X ^ 2 + C c1 * X + C c0
  have hdeg_tail : (C c1 * X + C c0 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · calc (C c1 * X : ℤ[X]).degree
          ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < (X ^ 2 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 2 + (C c1 * X + C c0) := by ring
    rw [hp]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_3_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c2 c1 c0 : ℤ)
    (hzero : A ^ 3 + c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 3 := by
  let p : ℤ[X] := X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail : (C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · calc (C c2 * X ^ 2 : ℤ[X]).degree
            ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 3 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 3 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 3 + (C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (Polynomial.monic_X_pow 3).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le c2 (X ^ 2)).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_4_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c3 c2 c1 c0 : ℤ)
    (hzero : A ^ 4 + c3 • A ^ 3 + c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 4 := by
  let p : ℤ[X] := X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail :
      (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · calc (C c3 * X ^ 3 : ℤ[X]).degree
              ≤ (C c3 : ℤ[X]).degree + (X ^ 3 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by simp)
            _ < (X ^ 4 : ℤ[X]).degree := by simp; norm_num
        · calc (C c2 * X ^ 2 : ℤ[X]).degree
              ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
            _ < (X ^ 4 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 4 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 4 + (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (Polynomial.monic_X_pow 4).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le c3 (X ^ 3)).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le c2 (X ^ 2)).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_5_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c4 c3 c2 c1 c0 : ℤ)
    (hzero : A ^ 5 + c4 • A ^ 4 + c3 • A ^ 3 + c2 • A ^ 2 + c1 • A +
      c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 5 := by
  let p : ℤ[X] := X ^ 5 + C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail :
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree <
        (X ^ 5 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · calc (C c4 * X ^ 4 : ℤ[X]).degree
                ≤ (C c4 : ℤ[X]).degree + (X ^ 4 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 4 := add_le_add Polynomial.degree_C_le (by simp)
              _ < (X ^ 5 : ℤ[X]).degree := by simp; norm_num
          · calc (C c3 * X ^ 3 : ℤ[X]).degree
                ≤ (C c3 : ℤ[X]).degree + (X ^ 3 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by simp)
              _ < (X ^ 5 : ℤ[X]).degree := by simp; norm_num
        · calc (C c2 * X ^ 2 : ℤ[X]).degree
              ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
            _ < (X ^ 5 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 5 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 5 + (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (Polynomial.monic_X_pow 5).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 5 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le c4 (X ^ 4)).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le c3 (X ^ 3)).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le c2 (X ^ 2)).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

/-- Graph defined by the off-diagonal support of a symmetric integer matrix. -/
def graphOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ M i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hsym.apply i j]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma mapMatrix_nsmul {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    (RingHom.mapMatrix (Int.castRingHom ℝ)) (k • M) =
      (k : ℝ) • (RingHom.mapMatrix (Int.castRingHom ℝ)) M := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp

lemma int_mat_mem_graphOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm) :
    M.map (Int.castRingHom ℝ) ∈ S (graphOfMat M hsym) :=
  int_matrix_mem_S (graphOfMat M hsym) M hsym (fun i j hij => by simp [graphOfMat, hij])

/-- Cycle graph `C_k` on `Fin k`. -/
def cycleGraph (k : ℕ) [NeZero k] : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` contains a `k`-cycle as a subgraph. -/
def HasCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k] : Prop :=
  ∃ f : Fin k ↪ Fin n, ∀ i : Fin k, G.Adj (f i) (f (i + 1))

lemma hasCycle_to_cycleGraph {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)} (h : HasCycle G k) :
    ∃ f : Fin k ↪ Fin n, ∀ a b : Fin k, (cycleGraph k).Adj a b → G.Adj (f a) (f b) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun a b hab => ?_⟩
  rcases hab.2 with rfl | rfl
  · exact hf a
  · exact (hf b).symm

-- ---- 4A. Five Pure-Integer Cycle SSP Matrices (C_3 .. C_7) ----

def matC3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun _ _ => 1

lemma q_le_of_cycle3 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 3) :
    q G ≤ 2 + (n - 3) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC3.IsSymm := by decide
  have hpat : ∀ i j : Fin 3, i ≠ j → (matC3 i j ≠ 0 ↔ (cycleGraph 3).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC3, cycleGraph] at hij ⊢
  have hmem : matC3.map (Int.castRingHom ℝ) ∈ S (cycleGraph 3) :=
    int_matrix_mem_S (cycleGraph 3) matC3 hsym hpat
  have hcard : (matC3.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 2 :=
    card_roots_le_2_int matC3 hsym (-3) 0 (by decide)
  have hSSP : HasSSP (matC3.map (Int.castRingHom ℝ)) := by
    intro X _ hdiag hzero _
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · exact hzero i j (by simp [matC3])
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1
  | 0, 3 | 3, 0 => -1
  | _, _ => 0

lemma q_le_of_cycle4 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 4) :
    q G ≤ 2 + (n - 4) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC4.IsSymm := by decide
  have hpat : ∀ i j : Fin 4, i ≠ j → (matC4 i j ≠ 0 ↔ (cycleGraph 4).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC4, cycleGraph] at hij ⊢
  have hmem : matC4.map (Int.castRingHom ℝ) ∈ S (cycleGraph 4) :=
    int_matrix_mem_S (cycleGraph 4) matC4 hsym hpat
  have hcard : (matC4.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 2 :=
    card_roots_le_2_int matC4 hsym 0 (-2) (by decide)
  have hSSP : HasSSP (matC4.map (Int.castRingHom ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 4, matC4 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have x00 := hdiag 0; have x11 := hdiag 1; have x22 := hdiag 2; have x33 := hdiag 3
    have x01 := hz 0 1 (by decide); have x10 := hz 1 0 (by decide)
    have x12 := hz 1 2 (by decide); have x21 := hz 2 1 (by decide)
    have x23 := hz 2 3 (by decide); have x32 := hz 3 2 (by decide)
    have x03 := hz 0 3 (by decide); have x30 := hz 3 0 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have e01 := congrFun (congrFun hcomm 0) 1
    have e03 := congrFun (congrFun hcomm 0) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply, eq_intCast, matC4,
      Matrix.of_apply] at e01 e03
    simp only [x00, x11, x33, x01, x21, x23, x03, s31] at e01 e03
    norm_num at e01 e03
    have x02 : X 0 2 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x00, x11, x22, x33, x01, x10, x12, x21, x23, x32,
      x03, x30, s20, s31, x02, x13]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 | 2, 2 | 3, 3 => 3
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 | 2, 3 | 3, 2 => 1
  | 1, 2 | 2, 1 | 3, 4 | 4, 3 => 2
  | _, _ => 0

lemma q_le_of_cycle5 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 5) :
    q G ≤ 3 + (n - 5) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC5.IsSymm := by decide
  have hpat : ∀ i j : Fin 5, i ≠ j → (matC5 i j ≠ 0 ↔ (cycleGraph 5).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC5, cycleGraph] at hij ⊢
  have hmem : matC5.map (Int.castRingHom ℝ) ∈ S (cycleGraph 5) :=
    int_matrix_mem_S (cycleGraph 5) matC5 hsym hpat
  have hcard : (matC5.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 3 :=
    card_roots_le_3_int matC5 hsym (-7) 6 20 (by decide)
  have hSSP : HasSSP (matC5.map (Int.castRingHom ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 5, matC5 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
    have d3 := hdiag 3; have d4 := hdiag 4
    have z01 := hz 0 1 (by decide); have z10 := hz 1 0 (by decide)
    have z12 := hz 1 2 (by decide); have z21 := hz 2 1 (by decide)
    have z23 := hz 2 3 (by decide); have z32 := hz 3 2 (by decide)
    have z34 := hz 3 4 (by decide); have z43 := hz 4 3 (by decide)
    have z04 := hz 0 4 (by decide); have z40 := hz 4 0 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
    have e01 := congrFun (congrFun hcomm 0) 1
    have e02 := congrFun (congrFun hcomm 0) 2
    have e03 := congrFun (congrFun hcomm 0) 3
    have e04 := congrFun (congrFun hcomm 0) 4
    have e13 := congrFun (congrFun hcomm 1) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.map_apply, eq_intCast, matC5,
      Matrix.of_apply] at e01 e02 e03 e04 e13
    norm_num [d0, d1, d2, d3, d4, z01, z10, z12, z21, z23, z32, z34, z43, z04, z40,
      s20, s30, s31, s41, s42] at e01 e02 e03 e04 e13
    have x02 : X 0 2 = 0 := by linarith
    have x03 : X 0 3 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    have x14 : X 1 4 = 0 := by linarith
    have x24 : X 2 4 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d0, d1, d2, d3, d4, z01, z10, z12, z21, z23, z32,
      z34, z43, z04, z40, s20, s30, s31, s41, s42, x02, x03, x13, x14, x24]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 1 | 1, 0 | 0, 5 | 5, 0 | 1, 1 | 1, 2 | 2, 1 | 3, 4 | 4, 3 | 4, 4 | 4, 5 | 5, 4 => 1
  | 2, 3 | 3, 2 => -1
  | _, _ => 0

lemma q_le_of_cycle6 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 6) :
    q G ≤ 3 + (n - 6) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC6.IsSymm := by decide
  have hpat : ∀ i j : Fin 6, i ≠ j → (matC6 i j ≠ 0 ↔ (cycleGraph 6).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC6, cycleGraph] at hij ⊢
  have hmem : matC6.map (Int.castRingHom ℝ) ∈ S (cycleGraph 6) :=
    int_matrix_mem_S (cycleGraph 6) matC6 hsym hpat
  have hcard : (matC6.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 3 :=
    card_roots_le_3_int matC6 hsym (-1) (-3) 1 (by decide)
  have hSSP : HasSSP (matC6.map (Int.castRingHom ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 6, matC6 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
    have d3 := hdiag 3; have d4 := hdiag 4; have d5 := hdiag 5
    have z01 := hz 0 1 (by decide); have z10 := hz 1 0 (by decide)
    have z12 := hz 1 2 (by decide); have z21 := hz 2 1 (by decide)
    have z23 := hz 2 3 (by decide); have z32 := hz 3 2 (by decide)
    have z34 := hz 3 4 (by decide); have z43 := hz 4 3 (by decide)
    have z45 := hz 4 5 (by decide); have z54 := hz 5 4 (by decide)
    have z05 := hz 0 5 (by decide); have z50 := hz 5 0 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s40 : X 4 0 = X 0 4 := hXsym.apply 0 4
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
    have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
    have s52 : X 5 2 = X 2 5 := hXsym.apply 2 5
    have s53 : X 5 3 = X 3 5 := hXsym.apply 3 5
    have e01 := congrFun (congrFun hcomm 0) 1
    have e02 := congrFun (congrFun hcomm 0) 2
    have e04 := congrFun (congrFun hcomm 0) 4
    have e05 := congrFun (congrFun hcomm 0) 5
    have e12 := congrFun (congrFun hcomm 1) 2
    have e13 := congrFun (congrFun hcomm 1) 3
    have e15 := congrFun (congrFun hcomm 1) 5
    have e23 := congrFun (congrFun hcomm 2) 3
    have e34 := congrFun (congrFun hcomm 3) 4
    simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.map_apply, eq_intCast, matC6,
      Matrix.of_apply] at e01 e02 e04 e05 e12 e13 e15 e23 e34
    norm_num [d0, d1, d2, d3, d4, d5, z01, z10, z12, z21, z23, z32, z34, z43, z45, z54, z05, z50,
      s20, s30, s40, s31, s41, s51, s42, s52, s53] at e01 e02 e04 e05 e12 e13 e15 e23 e34
    have x02 : X 0 2 = 0 := by linarith
    have x15 : X 1 5 = 0 := by linarith
    have x04 : X 0 4 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    have x24 : X 2 4 = 0 := by linarith
    have x35 : X 3 5 = 0 := by linarith
    have x03 : X 0 3 = 0 := by linarith
    have x14 : X 1 4 = 0 := by linarith
    have x25 : X 2 5 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d0, d1, d2, d3, d4, d5, z01, z10, z12, z21, z23, z32,
      z34, z43, z45, z54, z05, z50, s20, s30, s40, s31, s41, s51, s42, s52, s53,
      x02, x15, x04, x13, x24, x35, x03, x14, x25]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC7 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 1 | 1, 0 | 0, 6 | 6, 0 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 => 1
  | 1, 2 | 2, 1 | 5, 6 | 6, 5 => 2
  | 2, 2 | 5, 5 => -3
  | _, _ => 0

lemma matC7_mul_row (X : Matrix (Fin 7) (Fin 7) ℝ) (j : Fin 7) :
    ((matC7.map (Int.castRingHom ℝ) * X) 0 j = X 1 j + X 6 j) ∧
    ((matC7.map (Int.castRingHom ℝ) * X) 1 j = X 0 j + 2 * X 2 j) ∧
    ((matC7.map (Int.castRingHom ℝ) * X) 2 j = 2 * X 1 j - 3 * X 2 j + X 3 j) ∧
    ((matC7.map (Int.castRingHom ℝ) * X) 3 j = X 2 j + X 4 j) ∧
    ((matC7.map (Int.castRingHom ℝ) * X) 4 j = X 3 j + X 5 j) ∧
    ((matC7.map (Int.castRingHom ℝ) * X) 5 j = X 4 j - 3 * X 5 j + 2 * X 6 j) ∧
    ((matC7.map (Int.castRingHom ℝ) * X) 6 j = X 0 j + 2 * X 5 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_seven, Matrix.map_apply, eq_intCast, matC7,
      Matrix.of_apply]; ring_nf)

lemma q_le_of_cycle7 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 7) :
    q G ≤ 4 + (n - 7) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC7.IsSymm := by decide
  have hpat : ∀ i j : Fin 7, i ≠ j → (matC7 i j ≠ 0 ↔ (cycleGraph 7).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC7, cycleGraph] at hij ⊢
  have hmem : matC7.map (Int.castRingHom ℝ) ∈ S (cycleGraph 7) :=
    int_matrix_mem_S (cycleGraph 7) matC7 hsym hpat
  have hcard : (matC7.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 4 :=
    card_roots_le_4_int matC7 hsym 2 (-10) 0 8 (by decide)
  have hSSP : HasSSP (matC7.map (Int.castRingHom ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hsymR : (matC7.map (Int.castRingHom ℝ)).IsSymm := hmem.1
    have hsym_comm : ∀ i j : Fin 7,
        (matC7.map (Int.castRingHom ℝ) * X) i j = (matC7.map (Int.castRingHom ℝ) * X) j i := by
      intro i j
      have h1 := congrFun (congrFun hcomm i) j
      have h2 : (X * matC7.map (Int.castRingHom ℝ)) i j =
          (matC7.map (Int.castRingHom ℝ) * X) j i := by
        have ht : (matC7.map (Int.castRingHom ℝ) * X)ᵀ = X * matC7.map (Int.castRingHom ℝ) := by
          rw [Matrix.transpose_mul, hXsym.eq, hsymR.eq]
        exact (congrFun (congrFun ht i) j).symm
      rw [h1, h2]
    have hz : ∀ i j : Fin 7, matC7 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3
    have d4 := hdiag 4; have d5 := hdiag 5; have d6 := hdiag 6
    have z01 := hz 0 1 (by decide); have z12 := hz 1 2 (by decide)
    have z23 := hz 2 3 (by decide); have z34 := hz 3 4 (by decide)
    have z45 := hz 4 5 (by decide); have z56 := hz 5 6 (by decide)
    have z06 := hz 0 6 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s40 : X 4 0 = X 0 4 := hXsym.apply 0 4
    have s50 : X 5 0 = X 0 5 := hXsym.apply 0 5
    have s60 : X 6 0 = X 0 6 := hXsym.apply 0 6
    have s10 : X 1 0 = X 0 1 := hXsym.apply 0 1
    have s21 : X 2 1 = X 1 2 := hXsym.apply 1 2
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
    have s61 : X 6 1 = X 1 6 := hXsym.apply 1 6
    have s32 : X 3 2 = X 2 3 := hXsym.apply 2 3
    have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
    have s52 : X 5 2 = X 2 5 := hXsym.apply 2 5
    have s62 : X 6 2 = X 2 6 := hXsym.apply 2 6
    have s43 : X 4 3 = X 3 4 := hXsym.apply 3 4
    have s53 : X 5 3 = X 3 5 := hXsym.apply 3 5
    have s63 : X 6 3 = X 3 6 := hXsym.apply 3 6
    have s54 : X 5 4 = X 4 5 := hXsym.apply 4 5
    have s64 : X 6 4 = X 4 6 := hXsym.apply 4 6
    have s65 : X 6 5 = X 5 6 := hXsym.apply 5 6
    have r := matC7_mul_row X
    have e01 : -(2 * X 0 2) + X 1 6 = 0 := by
      have := hsym_comm 0 1; rw [(r 1).1, (r 0).2.1] at this
      linarith only [this, d0, d1, s20, s61]
    have e02 : 3 * X 0 2 - X 0 3 + X 2 6 = 0 := by
      have := hsym_comm 0 2; rw [(r 2).1, (r 0).2.2.1] at this
      linarith only [this, z12, s10, z01, s20, s30, s62]
    have e05 : -X 0 4 + 3 * X 0 5 + X 1 5 = 0 := by
      have := hsym_comm 0 5; rw [(r 5).1, (r 0).2.2.2.2.2.1] at this
      linarith only [this, z56, s65, z06, s60, s40, s50]
    have e06 : -(2 * X 0 5) + X 1 6 = 0 := by
      have := hsym_comm 0 6; rw [(r 6).1, (r 0).2.2.2.2.2.2] at this
      linarith only [this, d0, d6, s50]
    have e12 : X 0 2 - X 1 3 = 0 := by
      have := hsym_comm 1 2; rw [(r 2).2.1, (r 1).2.2.1] at this
      linarith only [this, d1, d2, z12, s21, s31]
    have e13 : X 0 3 - X 1 4 = 0 := by
      have := hsym_comm 1 3; rw [(r 3).2.1, (r 1).2.2.2.1] at this
      linarith only [this, z23, z12, s21, s41]
    have e15 : X 0 5 - X 1 4 + 3 * X 1 5 - 2 * X 1 6 + 2 * X 2 5 = 0 := by
      have := hsym_comm 1 5; rw [(r 5).2.1, (r 1).2.2.2.2.2.1] at this
      linarith only [this, s41, s51, s61]
    have e16 : -(2 * X 1 5) + 2 * X 2 6 = 0 := by
      have := hsym_comm 1 6; rw [(r 6).2.1, (r 1).2.2.2.2.2.2] at this
      linarith only [this, z06, z01, s10, s51]
    have e23 : 2 * X 1 3 - X 2 4 = 0 := by
      have := hsym_comm 2 3; rw [(r 3).2.2.1, (r 2).2.2.2.1] at this
      linarith only [this, d2, d3, z23, s32, s42]
    have e24 : 2 * X 1 4 - 3 * X 2 4 - X 2 5 = 0 := by
      have := hsym_comm 2 4; rw [(r 4).2.2.1, (r 2).2.2.2.2.1] at this
      linarith only [this, z34, z23, s32, s52]
    have e34 : X 2 4 - X 3 5 = 0 := by
      have := hsym_comm 3 4; rw [(r 4).2.2.2.1, (r 3).2.2.2.2.1] at this
      linarith only [this, d3, d4, s53]
    have e36 : -X 0 3 + X 2 6 - 2 * X 3 5 + X 4 6 = 0 := by
      have := hsym_comm 3 6; rw [(r 6).2.2.2.1, (r 3).2.2.2.2.2.2] at this
      linarith only [this, s30, s53]
    have e45 : X 3 5 - 2 * X 4 6 = 0 := by
      have := hsym_comm 4 5; rw [(r 5).2.2.2.2.1, (r 4).2.2.2.2.2.1] at this
      linarith only [this, d4, d5, z45, s54, s64]
    have e46 : -X 0 4 + X 3 6 = 0 := by
      have := hsym_comm 4 6; rw [(r 6).2.2.2.2.1, (r 4).2.2.2.2.2.2] at this
      linarith only [this, z56, z45, s54, s40]
    have x02 : X 0 2 = 0 := by
      linarith only [e01, e02, e06, e12, e16, e23, e34, e36, e45]
    have x16 : X 1 6 = 0 := by linarith only [e01, x02]
    have x05 : X 0 5 = 0 := by linarith only [e06, x16]
    have x13 : X 1 3 = 0 := by linarith only [e12, x02]
    have x24 : X 2 4 = 0 := by linarith only [e23, x13]
    have x35 : X 3 5 = 0 := by linarith only [e34, x24]
    have x46 : X 4 6 = 0 := by linarith only [e45, x35]
    have x15 : X 1 5 = 0 := by
      linarith only [e02, e13, e15, e16, e24, x02, x05, x16, x24]
    have x26 : X 2 6 = 0 := by linarith only [e16, x15]
    have x04 : X 0 4 = 0 := by linarith only [e05, x05, x15]
    have x36 : X 3 6 = 0 := by linarith only [e46, x04]
    have x03 : X 0 3 = 0 := by linarith only [e02, x02, x26]
    have x14 : X 1 4 = 0 := by linarith only [e13, x03]
    have x25 : X 2 5 = 0 := by linarith only [e24, x14, x24]
    have hupper : ∀ i j : Fin 7, i < j → X i j = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hupper i j hlt
    · exact hdiag i
    · rw [hXsym.apply j i]; exact hupper j i hgt
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

-- ---- 4B. Two Quadratic-Radical Orthogonal Witnesses (P_6^c and H_7^c) ----

lemma sqrt2_mul_sqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma sqrt3_mul_sqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
lemma sqrt6_mul_sqrt6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
lemma sqrt6_ne_zero : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)

def matP6c_0 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 | 0, 3 | 3, 0 => 3
  | 3, 3 => -3
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 | 1, 3 | 3, 1 => 2
  | 3, 4 | 4, 3 => -2
  | 2, 2 => 1
  | 2, 5 | 5, 2 | 5, 5 => -1
  | _, _ => 0

def matP6c_6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 2 | 2, 0 => 1
  | 3, 5 | 5, 3 => -1
  | 1, 2 | 2, 1 => -2
  | 4, 5 | 5, 4 => 2
  | _, _ => 0

noncomputable def matP6c : Matrix (Fin 6) (Fin 6) ℝ :=
  matP6c_0.map (Int.castRingHom ℝ) + Real.sqrt 6 • matP6c_6.map (Int.castRingHom ℝ)

lemma matP6c_sq : matP6c * matP6c = (32 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  let f : Matrix (Fin 6) (Fin 6) ℤ →+* Matrix (Fin 6) (Fin 6) ℝ :=
    RingHom.mapMatrix (Int.castRingHom ℝ)
  have h1 : matP6c_0 * matP6c_0 + (6 : ℕ) • (matP6c_6 * matP6c_6) = (32 : ℕ) • 1 := by decide
  have h2 : matP6c_0 * matP6c_6 + matP6c_6 * matP6c_0 = 0 := by decide
  have h1R : f matP6c_0 * f matP6c_0 + (6 : ℝ) • (f matP6c_6 * f matP6c_6) = (32 : ℝ) • 1 := by
    have := congrArg f h1
    rw [map_add, mapMatrix_nsmul, mapMatrix_nsmul, map_mul, map_mul, map_one] at this
    exact this
  have h2R : f matP6c_0 * f matP6c_6 + f matP6c_6 * f matP6c_0 = 0 := by
    have := congrArg f h2
    simpa [f, map_add, map_mul, map_zero] using this
  change (f matP6c_0 + Real.sqrt 6 • f matP6c_6) * (f matP6c_0 + Real.sqrt 6 • f matP6c_6) = _
  rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sqrt6_mul_sqrt6]
  calc f matP6c_0 * f matP6c_0 + Real.sqrt 6 • (f matP6c_0 * f matP6c_6) +
        (Real.sqrt 6 • (f matP6c_6 * f matP6c_0) + (6 : ℝ) • (f matP6c_6 * f matP6c_6))
      = (f matP6c_0 * f matP6c_0 + (6 : ℝ) • (f matP6c_6 * f matP6c_6)) +
        Real.sqrt 6 • (f matP6c_0 * f matP6c_6 + f matP6c_6 * f matP6c_0) := by
          rw [smul_add]; abel
    _ = (32 : ℝ) • 1 := by rw [h1R, h2R, smul_zero, add_zero]

lemma q_P6c_le_two : q (pathGraph 6)ᶜ ≤ 2 := by
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 5, 1, 4, 2, 3]
      invFun := ![0, 2, 4, 5, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.reindex e.symm e.symm matP6c
  have hsym0 : matP6c_0.IsSymm := by decide
  have hsym6 : matP6c_6.IsSymm := by decide
  have hsym : matP6c.IsSymm := by
    ext i j
    simp only [matP6c, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, eq_intCast, smul_eq_mul]
    rw [hsym0.apply i j, hsym6.apply i j]
  have hmem0 : matP6c ∈ S ((pathGraph 6)ᶜ.comap e.symm) := by
    refine ⟨hsym, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [matP6c, matP6c_0, matP6c_6, e, SimpleGraph.comap_adj, SimpleGraph.compl_adj,
        pathGraph_adj] at hij ⊢
  have hA_mem : A ∈ S (pathGraph 6)ᶜ := by
    let hiso : (pathGraph 6)ᶜ.comap e.symm ≃g (pathGraph 6)ᶜ :=
      { toEquiv := e.symm
        map_rel_iff' := by intro a b; rfl }
    exact reindex_mem hiso matP6c hmem0
  have hAsq : A * A = (32 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext i j
    have h := congrFun (congrFun matP6c_sq (e i)) (e j)
    simp only [A, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    have hsum : ∑ k : Fin 6, matP6c (e i) (e k) * matP6c (e k) (e j) =
        ∑ r : Fin 6, matP6c (e i) r * matP6c r (e j) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  have hp : (X ^ 2 - C (32 : ℝ) : ℝ[X]).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left (lt_of_le_of_lt Polynomial.degree_C_le (by simp))
  have hdeg : (X ^ 2 - C (32 : ℝ) : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hzero : aeval A (X ^ 2 - C (32 : ℝ) : ℝ[X]) = 0 := by
    simp [sq, hAsq, Algebra.algebraMap_eq_smul_one]
  exact (q_le_of_annihilator (pathGraph 6)ᶜ A hA_mem _ hp.ne_zero hzero).trans hdeg

/-- The 7-vertex graph `H_7` (C_7 with one chord): non-edges of `matH7c`. -/
def graphH7 : SimpleGraph (Fin 7) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 6)) ∨
    (i = 1 ∧ (j = 0 ∨ j = 5 ∨ j = 6)) ∨
    (i = 2 ∧ (j = 4 ∨ j = 5)) ∨
    (i = 3 ∧ (j = 0 ∨ j = 4)) ∨
    (i = 4 ∧ (j = 2 ∨ j = 3)) ∨
    (i = 5 ∧ (j = 1 ∨ j = 2)) ∨
    (i = 6 ∧ (j = 0 ∨ j = 1))
  symm := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

def matH7c_0 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 2 | 2, 0 => 4
  | 1, 1 => -3
  | 1, 3 | 3, 1 | 4, 4 | 6, 6 => 3
  | 3, 3 => 1
  | 4, 6 | 6, 4 => -1
  | 5, 5 => 2
  | _, _ => 0

def matH7c_2 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 4 | 4, 0 | 2, 6 | 6, 2 | 3, 5 | 5, 3 => 2
  | _, _ => 0

def matH7c_3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 5 | 5, 0 | 1, 4 | 4, 1 | 3, 6 | 6, 3 => 2
  | _, _ => 0

def matH7c_6 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j =>
  match i, j with
  | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 4, 5 | 5, 4 | 5, 6 | 6, 5 => -1
  | _, _ => 0

noncomputable def matH7c : Matrix (Fin 7) (Fin 7) ℝ :=
  matH7c_0.map (Int.castRingHom ℝ) +
    Real.sqrt 2 • matH7c_2.map (Int.castRingHom ℝ) +
    Real.sqrt 3 • matH7c_3.map (Int.castRingHom ℝ) +
    Real.sqrt 6 • matH7c_6.map (Int.castRingHom ℝ)

lemma matH7c_isSymm : matH7c.IsSymm := by
  have s0 : matH7c_0.IsSymm := by decide
  have s2 : matH7c_2.IsSymm := by decide
  have s3 : matH7c_3.IsSymm := by decide
  have s6 : matH7c_6.IsSymm := by decide
  ext i j
  simp only [matH7c, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, eq_intCast, smul_eq_mul]
  rw [s0.apply i j, s2.apply i j, s3.apply i j, s6.apply i j]

lemma matH7c_mem_S : matH7c ∈ S graphH7ᶜ := by
  refine ⟨matH7c_isSymm, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [matH7c, matH7c_0, matH7c_2, matH7c_3, matH7c_6, graphH7, SimpleGraph.compl_adj] at hij ⊢

lemma matH7c_sq : matH7c * matH7c = (36 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
  let f : Matrix (Fin 7) (Fin 7) ℤ →+* Matrix (Fin 7) (Fin 7) ℝ :=
    RingHom.mapMatrix (Int.castRingHom ℝ)
  set A0 := f matH7c_0
  set A2 := f matH7c_2
  set A3 := f matH7c_3
  set A6 := f matH7c_6
  have h1 : matH7c_0 * matH7c_0 + (2 : ℕ) • (matH7c_2 * matH7c_2) +
      (3 : ℕ) • (matH7c_3 * matH7c_3) + (6 : ℕ) • (matH7c_6 * matH7c_6) = (36 : ℕ) • 1 := by decide
  have h2 : matH7c_0 * matH7c_2 + matH7c_2 * matH7c_0 +
      (3 : ℕ) • (matH7c_3 * matH7c_6 + matH7c_6 * matH7c_3) = 0 := by decide
  have h3 : matH7c_0 * matH7c_3 + matH7c_3 * matH7c_0 +
      (2 : ℕ) • (matH7c_2 * matH7c_6 + matH7c_6 * matH7c_2) = 0 := by decide
  have h6 : matH7c_0 * matH7c_6 + matH7c_6 * matH7c_0 +
      matH7c_2 * matH7c_3 + matH7c_3 * matH7c_2 = 0 := by decide
  have h1R : A0 * A0 + (2 : ℝ) • (A2 * A2) + (3 : ℝ) • (A3 * A3) + (6 : ℝ) • (A6 * A6) =
      (36 : ℝ) • 1 := by
    have := congrArg f h1
    rw [map_add, map_add, map_add, mapMatrix_nsmul, mapMatrix_nsmul, mapMatrix_nsmul,
      mapMatrix_nsmul, map_mul, map_mul, map_mul, map_mul, map_one] at this
    exact this
  have h2R : A0 * A2 + A2 * A0 + (3 : ℝ) • (A3 * A6 + A6 * A3) = 0 := by
    have := congrArg f h2
    rw [map_add, map_add, mapMatrix_nsmul, map_add, map_mul, map_mul, map_mul, map_mul,
      map_zero] at this
    exact this
  have h3R : A0 * A3 + A3 * A0 + (2 : ℝ) • (A2 * A6 + A6 * A2) = 0 := by
    have := congrArg f h3
    rw [map_add, map_add, mapMatrix_nsmul, map_add, map_mul, map_mul, map_mul, map_mul,
      map_zero] at this
    exact this
  have h6R : A0 * A6 + A6 * A0 + A2 * A3 + A3 * A2 = 0 := by
    have := congrArg f h6
    simpa [A0, A2, A3, A6, f, map_add, map_mul, map_zero] using this
  have hs23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := sqrt6_eq.symm
  have hs32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by rw [mul_comm, hs23]
  have hs26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [sqrt6_eq, ← mul_assoc, sqrt2_mul_sqrt2]
  have hs62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by rw [mul_comm, hs26]
  have hs36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [sqrt6_eq, mul_comm (Real.sqrt 2), ← mul_assoc, sqrt3_mul_sqrt3]
  have hs63 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by rw [mul_comm, hs36]
  have hmat : matH7c = A0 + Real.sqrt 2 • A2 + Real.sqrt 3 • A3 + Real.sqrt 6 • A6 := rfl
  rw [hmat]
  trans ((A0 * A0 + (2 : ℝ) • (A2 * A2) + (3 : ℝ) • (A3 * A3) + (6 : ℝ) • (A6 * A6)) +
      Real.sqrt 2 • (A0 * A2 + A2 * A0 + (3 : ℝ) • (A3 * A6 + A6 * A3)) +
      Real.sqrt 3 • (A0 * A3 + A3 * A0 + (2 : ℝ) • (A2 * A6 + A6 * A2)) +
      Real.sqrt 6 • (A0 * A6 + A6 * A0 + A2 * A3 + A3 * A2))
  · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
      sqrt2_mul_sqrt2, sqrt3_mul_sqrt3, sqrt6_mul_sqrt6, hs23, hs32, hs26, hs62, hs36, hs63]
    have c1 : Real.sqrt 2 * 3 = 3 * Real.sqrt 2 := mul_comm _ _
    have c2 : Real.sqrt 3 * 2 = 2 * Real.sqrt 3 := mul_comm _ _
    rw [c1, c2]
    abel
  · rw [h1R, h2R, h3R, h6R, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]

lemma matH7c_card_roots : matH7c.charpoly.roots.toFinset.card ≤ 2 := by
  have hp : (X ^ 2 - C (36 : ℝ) : ℝ[X]).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left (lt_of_le_of_lt Polynomial.degree_C_le (by simp))
  have hdeg : (X ^ 2 - C (36 : ℝ) : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hzero : aeval matH7c (X ^ 2 - C (36 : ℝ) : ℝ[X]) = 0 := by
    simp [sq, matH7c_sq, Algebra.algebraMap_eq_smul_one]
  exact (card_roots_le_of_annihilator matH7c matH7c_isSymm _ hp.ne_zero hzero).trans hdeg

lemma matH7c_mul_row (X : Matrix (Fin 7) (Fin 7) ℝ) (j : Fin 7) :
    ((matH7c * X) 0 j = 4 * X 2 j + 2 * Real.sqrt 2 * X 4 j + 2 * Real.sqrt 3 * X 5 j) ∧
    ((matH7c * X) 1 j = -3 * X 1 j - Real.sqrt 6 * X 2 j + 3 * X 3 j + 2 * Real.sqrt 3 * X 4 j) ∧
    ((matH7c * X) 2 j = 4 * X 0 j - Real.sqrt 6 * X 1 j - Real.sqrt 6 * X 3 j + 2 * Real.sqrt 2 * X 6 j) ∧
    ((matH7c * X) 3 j = 3 * X 1 j - Real.sqrt 6 * X 2 j + X 3 j + 2 * Real.sqrt 2 * X 5 j + 2 * Real.sqrt 3 * X 6 j) ∧
    ((matH7c * X) 4 j = 2 * Real.sqrt 2 * X 0 j + 2 * Real.sqrt 3 * X 1 j + 3 * X 4 j - Real.sqrt 6 * X 5 j - X 6 j) ∧
    ((matH7c * X) 5 j = 2 * Real.sqrt 3 * X 0 j + 2 * Real.sqrt 2 * X 3 j - Real.sqrt 6 * X 4 j + 2 * X 5 j - Real.sqrt 6 * X 6 j) ∧
    ((matH7c * X) 6 j = 2 * Real.sqrt 2 * X 2 j + 2 * Real.sqrt 3 * X 3 j - X 4 j - Real.sqrt 6 * X 5 j + 3 * X 6 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_seven, matH7c, matH7c_0, matH7c_2, matH7c_3,
      matH7c_6, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      eq_intCast, smul_eq_mul]; norm_num; ring)

lemma matH7c_hasSSP : HasSSP matH7c := by
  intro X hXsym hdiag hzero hcomm
  have hsym_comm : ∀ i j : Fin 7, (matH7c * X) i j = (matH7c * X) j i := by
    intro i j
    have h1 := congrFun (congrFun hcomm i) j
    have h2 : (X * matH7c) i j = (matH7c * X) j i := by
      have ht : (matH7c * X)ᵀ = X * matH7c := by
        rw [Matrix.transpose_mul, hXsym.eq, matH7c_isSymm.eq]
      exact (congrFun (congrFun ht i) j).symm
    rw [h1, h2]
  have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3
  have d4 := hdiag 4; have d5 := hdiag 5; have d6 := hdiag 6
  have hz : ∀ i j : Fin 7, i ≠ j → ¬ graphH7.Adj i j → X i j = 0 := fun i j hij h =>
    hzero i j ((matH7c_mem_S.2 i j hij).mpr ⟨hij, h⟩)
  have z02 := hz 0 2 (by decide) (by simp [graphH7])
  have z20 := hz 2 0 (by decide) (by simp [graphH7])
  have z04 := hz 0 4 (by decide) (by simp [graphH7])
  have z40 := hz 4 0 (by decide) (by simp [graphH7])
  have z05 := hz 0 5 (by decide) (by simp [graphH7])
  have z50 := hz 5 0 (by decide) (by simp [graphH7])
  have z12 := hz 1 2 (by decide) (by simp [graphH7])
  have z21 := hz 2 1 (by decide) (by simp [graphH7])
  have z13 := hz 1 3 (by decide) (by simp [graphH7])
  have z31 := hz 3 1 (by decide) (by simp [graphH7])
  have z14 := hz 1 4 (by decide) (by simp [graphH7])
  have z41 := hz 4 1 (by decide) (by simp [graphH7])
  have z23 := hz 2 3 (by decide) (by simp [graphH7])
  have z32 := hz 3 2 (by decide) (by simp [graphH7])
  have z26 := hz 2 6 (by decide) (by simp [graphH7])
  have z62 := hz 6 2 (by decide) (by simp [graphH7])
  have z35 := hz 3 5 (by decide) (by simp [graphH7])
  have z53 := hz 5 3 (by decide) (by simp [graphH7])
  have z36 := hz 3 6 (by decide) (by simp [graphH7])
  have z63 := hz 6 3 (by decide) (by simp [graphH7])
  have z45 := hz 4 5 (by decide) (by simp [graphH7])
  have z54 := hz 5 4 (by decide) (by simp [graphH7])
  have z46 := hz 4 6 (by decide) (by simp [graphH7])
  have z64 := hz 6 4 (by decide) (by simp [graphH7])
  have z56 := hz 5 6 (by decide) (by simp [graphH7])
  have z65 := hz 6 5 (by decide) (by simp [graphH7])
  have s10 : X 1 0 = X 0 1 := hXsym.apply 0 1
  have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
  have s60 : X 6 0 = X 0 6 := hXsym.apply 0 6
  have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
  have s61 : X 6 1 = X 1 6 := hXsym.apply 1 6
  have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
  have s52 : X 5 2 = X 2 5 := hXsym.apply 2 5
  have s43 : X 4 3 = X 3 4 := hXsym.apply 3 4
  have r := matH7c_mul_row X
  have e06 : -(2 * Real.sqrt 3 * X 0 3) - 3 * X 0 6 = 0 := by
    have := hsym_comm 0 6; rw [(r 6).1, (r 0).2.2.2.2.2.2] at this
    rw [z26, z46, z56, z20, s30, z40, z50, s60] at this; linarith only [this]
  have e23 : 4 * X 0 3 - 2 * Real.sqrt 2 * X 2 5 = 0 := by
    have := hsym_comm 2 3; rw [(r 3).2.2.1, (r 2).2.2.2.1] at this
    rw [z13, d3, z63, z12, d2, z32, z62, s52] at this; linarith only [this]
  have e56 : 2 * Real.sqrt 3 * X 0 6 - 2 * Real.sqrt 2 * X 2 5 = 0 := by
    have := hsym_comm 5 6; rw [(r 6).2.2.2.2.2.1, (r 5).2.2.2.2.2.2] at this
    rw [z36, z46, z56, d6, z35, z45, d5, z65] at this; linarith only [this]
  have e16 : Real.sqrt 6 * X 1 5 - 6 * X 1 6 = 0 := by
    have := hsym_comm 1 6; rw [(r 6).2.1, (r 1).2.2.2.2.2.2] at this
    rw [z26, z36, z46, z21, z31, z41, s51, s61] at this; linarith only [this]
  have e36 : 3 * X 1 6 + X 3 4 = 0 := by
    have := hsym_comm 3 6; rw [(r 6).2.2.2.1, (r 3).2.2.2.2.2.2] at this
    rw [z26, z36, z56, d6, z23, d3, z53, z63, s43] at this; linarith only [this]
  have e45 : 2 * Real.sqrt 3 * X 1 5 - 2 * Real.sqrt 2 * X 3 4 = 0 := by
    have := hsym_comm 4 5; rw [(r 5).2.2.2.2.1, (r 4).2.2.2.2.2.1] at this
    rw [z05, z45, d5, z65, z04, d4, z54, z64] at this; linarith only [this]
  have e01 : 3 * X 0 1 - 3 * X 0 3 + 2 * Real.sqrt 3 * X 1 5 = 0 := by
    have := hsym_comm 0 1; rw [(r 1).1, (r 0).2.1] at this
    rw [z21, z41, z20, z40, s10, s30, s51] at this; linarith only [this]
  have e04 : -(2 * Real.sqrt 3 * X 0 1) + X 0 6 + 4 * X 2 4 = 0 := by
    have := hsym_comm 0 4; rw [(r 4).1, (r 0).2.2.2.2.1] at this
    rw [d4, z54, d0, z40, z50, s10, s60] at this; linarith only [this]
  have h_s3_x06 : Real.sqrt 3 * X 0 6 = 2 * X 0 3 := by linarith only [e23, e56]
  have h_3x06 : 3 * X 0 6 = -(2 * Real.sqrt 3 * X 0 3) := by linarith only [e06]
  have hx03 : X 0 3 = 0 := by
    have hmul := congrArg (fun t => Real.sqrt 3 * t) h_3x06
    have hsq3 := sqrt3_mul_sqrt3
    nlinarith only [hmul, h_s3_x06, hsq3]
  have hx06 : X 0 6 = 0 := by
    have h1 : 3 * X 0 6 = 0 := by rw [hx03] at h_3x06; linarith only [h_3x06]
    linarith only [h1]
  have hx25 : X 2 5 = 0 := by
    have hne : (2 : ℝ) * Real.sqrt 2 ≠ 0 := mul_ne_zero (by norm_num) sqrt2_ne_zero
    have h1 : (2 * Real.sqrt 2) * X 2 5 = 0 := by rw [hx03] at e23; linarith only [e23]
    exact (mul_eq_zero.mp h1).resolve_left hne
  have hx34_eq : X 3 4 = -(3 * X 1 6) := by linarith only [e36]
  have h_s3_x15 : Real.sqrt 3 * X 1 5 = -(3 * Real.sqrt 2 * X 1 6) := by
    rw [hx34_eq] at e45; linarith only [e45]
  have hx16 : X 1 6 = 0 := by
    have h1 : Real.sqrt 6 * X 1 5 = -(6 * X 1 6) := by
      calc Real.sqrt 6 * X 1 5
          = Real.sqrt 2 * (Real.sqrt 3 * X 1 5) := by rw [sqrt6_eq, mul_assoc]
        _ = Real.sqrt 2 * -(3 * Real.sqrt 2 * X 1 6) := by rw [h_s3_x15]
        _ = -(3 * (Real.sqrt 2 * Real.sqrt 2) * X 1 6) := by ring
        _ = -(6 * X 1 6) := by rw [sqrt2_mul_sqrt2]; ring
    linarith only [h1, e16]
  have hx34 : X 3 4 = 0 := by rw [hx16] at hx34_eq; linarith only [hx34_eq]
  have hx15 : X 1 5 = 0 := by
    have h1 : Real.sqrt 3 * X 1 5 = 0 := by rw [hx16] at h_s3_x15; linarith only [h_s3_x15]
    exact (mul_eq_zero.mp h1).resolve_left sqrt3_ne_zero
  have hx01 : X 0 1 = 0 := by
    rw [hx03, hx15] at e01; linarith only [e01]
  have hx24 : X 2 4 = 0 := by
    rw [hx01, hx06] at e04; linarith only [e04]
  have hupper : ∀ i j : Fin 7, i < j → X i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hupper i j hlt
  · exact hdiag i
  · rw [hXsym.apply j i]; exact hupper j i hgt

lemma q_compl_le_two_of_sub_H7 {G : SimpleGraph (Fin 7)}
    (e : Fin 7 ≃ Fin 7) (hsub : ∀ u v, G.Adj u v → graphH7.Adj (e u) (e v)) :
    q Gᶜ ≤ 2 :=
  (q_compl_le_of_spanning_subgraph_ssp e hsub matH7c matH7c_mem_S matH7c_hasSSP).trans
    matH7c_card_roots

-- ---- 4C. Ten Pure-Integer Residual Witnesses ----

-- 1. n=5, S^2_{2,1} (mask 836), deg 4
def matS221 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2,  0,  0,  2,  0;
      0, -2,  0,  0,  1;
      0,  0, -2,  0,  1;
      2,  0,  0, -1, -1;
      0,  1,  1, -1, -2]

lemma matS221_isSymm : matS221.IsSymm := by decide
def graphS221 : SimpleGraph (Fin 5) := graphOfMat matS221 matS221_isSymm

lemma q_graphS221_le_four : q graphS221 ≤ 4 :=
  (q_le graphS221 _ (int_mat_mem_graphOfMat matS221 matS221_isSymm)).trans
    (card_roots_le_4_int matS221 matS221_isSymm 3 (-9) (-26) (-8) (by decide))

-- 2. n=5, T_{2,2} (deg 4)
def matT22 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1;
     0, 0, 0, 1, 0;
     0, 0, 0, 1, 1;
     0, 1, 1, 1, 1;
     1, 0, 1, 1, 1]

lemma matT22_isSymm : matT22.IsSymm := by decide

lemma q_T22_le_four : q T22 ≤ 4 := by
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 4, 2, 3, 1]
      invFun := ![0, 4, 2, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  have hiso : T22 ≃g graphOfMat matT22 matT22_isSymm :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [T22, e, graphOfMat, matT22, pathGraph_adj, SimpleGraph.edge_adj] }
  rw [q_iso hiso]
  exact (q_le _ _ (int_mat_mem_graphOfMat matT22 matT22_isSymm)).trans
    (card_roots_le_4_int matT22 matT22_isSymm (-3) (-1) 3 0 (by decide))

-- 3. n=6, S^3_{2,1} (mask 22788), deg 5
def matS321 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 1;
     0, 1, 1, 0, 1, 0]

lemma matS321_isSymm : matS321.IsSymm := by decide
def graphS321 : SimpleGraph (Fin 6) := graphOfMat matS321 matS321_isSymm

lemma q_graphS321_le_five : q graphS321 ≤ 5 :=
  (q_le graphS321 _ (int_mat_mem_graphOfMat matS321 matS321_isSymm)).trans
    (card_roots_le_5_int matS321 matS321_isSymm 0 (-5) 0 5 0 (by decide))

-- 4. n=6, W(2,1) (mask 26696), deg 5
def matW21 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0,  0,  0,  2,  0;
     0, 2,  0,  2,  0,  0;
     0, 0, -2,  0,  0,  1;
     0, 2,  0, -1,  0, -1;
     2, 0,  0,  0, -1, -1;
     0, 0,  1, -1, -1, -2]

lemma matW21_isSymm : matW21.IsSymm := by decide
def graphW21 : SimpleGraph (Fin 6) := graphOfMat matW21 matW21_isSymm

lemma q_graphW21_le_five : q graphW21 ≤ 5 :=
  (q_le graphW21 _ (int_mat_mem_graphOfMat matW21 matW21_isSymm)).trans
    (card_roots_le_5_int matW21 matW21_isSymm 0 (-18) 0 71 30 (by decide))

-- 5. n=6, dup(T_{2,2}) (mask 30984), deg 4
def matDupT22 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 5, 0;
     0, 0, 0, 0, 0, 3;
     0, 0, 0, 0, 0, 4;
     0, 0, 0, 0, 5, 5;
     5, 0, 0, 5, 5, 5;
     0, 3, 4, 5, 5, 5]

lemma matDupT22_isSymm : matDupT22.IsSymm := by decide
def graphDupT22 : SimpleGraph (Fin 6) := graphOfMat matDupT22 matDupT22_isSymm

lemma q_graphDupT22_le_four : q graphDupT22 ≤ 4 :=
  (q_le graphDupT22 _ (int_mat_mem_graphOfMat matDupT22 matDupT22_isSymm)).trans
    (card_roots_le_4_int matDupT22 matDupT22_isSymm (-15) (-25) 375 0 (by decide))

-- 6. n=7, W(3,0) (mask 1706256), deg 5
def matW30 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 1;
     0, 1, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 1, 1, 0]

lemma matW30_isSymm : matW30.IsSymm := by decide
def graphW30 : SimpleGraph (Fin 7) := graphOfMat matW30 matW30_isSymm

lemma q_graphW30_le_five : q graphW30 ≤ 5 :=
  (q_le graphW30 _ (int_mat_mem_graphOfMat matW30 matW30_isSymm)).trans
    (card_roots_le_5_int matW30 matW30_isSymm 0 (-5) 0 4 0 (by decide))

-- 7. n=7, K_1 + net (mask 1876992), deg 5
def matK1Net : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 1, 1;
     0, 0, 1, 0, 1, 0, 1;
     0, 1, 0, 0, 1, 1, 0]

lemma matK1Net_isSymm : matK1Net.IsSymm := by decide
def graphK1Net : SimpleGraph (Fin 7) := graphOfMat matK1Net matK1Net_isSymm

lemma q_graphK1Net_le_five : q graphK1Net ≤ 5 :=
  (q_le graphK1Net _ (int_mat_mem_graphOfMat matK1Net matK1Net_isSymm)).trans
    (card_roots_le_5_int matK1Net matK1Net_isSymm (-1) (-4) 1 1 0 (by decide))

-- 8. n=7, 2-triangle + 2 leaves (mask 1761552), deg 5
def matG1761552 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, 0, 0,  0, -2, 0;
      0,  2, 0, 0, -2,  0, 0;
      0,  0, 2, 0,  0,  2, 2;
      0,  0, 0, 2,  2,  0, 2;
      0, -2, 0, 2,  0,  0, 1;
     -2,  0, 2, 0,  0,  0, 1;
      0,  0, 2, 2,  1,  1, 0]

lemma matG1761552_isSymm : matG1761552.IsSymm := by decide
def graphG1761552 : SimpleGraph (Fin 7) := graphOfMat matG1761552 matG1761552_isSymm

lemma q_graphG1761552_le_five : q graphG1761552 ≤ 5 :=
  (q_le graphG1761552 _ (int_mat_mem_graphOfMat matG1761552 matG1761552_isSymm)).trans
    (card_roots_le_5_int matG1761552 matG1761552_isSymm (-12) 42 (-8) (-184) 224 (by decide))

-- 9. n=7, triangle + P_2 + 2 leaves (mask 1970692), deg 5
def matG1970692 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 1,  0,  0, -1,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0;
      0,  0,  0,  0, -1,  0,  0;
     -1,  0,  0,  0,  0,  0, -1;
      0,  0, -1,  0, -2, -2,  2;
      0, -1,  0,  0, -2, -2,  2;
      0,  0,  0, -1,  2,  2, -1]

lemma matG1970692_isSymm : matG1970692.IsSymm := by decide
def graphG1970692 : SimpleGraph (Fin 7) := graphOfMat matG1970692 matG1970692_isSymm

lemma q_graphG1970692_le_five : q graphG1970692 ≤ 5 :=
  (q_le graphG1970692 _ (int_mat_mem_graphOfMat matG1970692 matG1970692_isSymm)).trans
    (card_roots_le_5_int matG1970692 matG1970692_isSymm 4 (-12) (-4) 11 0 (by decide))

-- 10. n=7, triangle + P_2 + leaf + leaf (mask 1982980), deg 5
def matG1982980 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 1, 0,  0,  0;
     0, 0, 0, 0, 0,  1,  0;
     0, 0, 0, 0, 0,  0,  1;
     1, 0, 0, 1, 0,  0,  1;
     0, 0, 0, 0, 0,  1,  1;
     0, 1, 0, 0, 1, -1, -1;
     0, 0, 1, 1, 1, -1, -1]

lemma matG1982980_isSymm : matG1982980.IsSymm := by decide
def graphG1982980 : SimpleGraph (Fin 7) := graphOfMat matG1982980 matG1982980_isSymm

lemma q_graphG1982980_le_five : q graphG1982980 ≤ 5 :=
  (q_le graphG1982980 _ (int_mat_mem_graphOfMat matG1982980 matG1982980_isSymm)).trans
    (card_roots_le_5_int matG1982980 matG1982980_isSymm 1 (-8) (-2) 8 0 (by decide))

/- ============================================================================
   SECTION 5A: Graph Utilities, Twin-Killing Lemma, and Cases n = 0..5
   ============================================================================ -/

section GraphTheory
open Classical

noncomputable def nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (G.Adj v)

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := (nbhd G v).card

noncomputable def edgeSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (edgeSet G).card

lemma not_adj_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) : ¬ G.Adj v u :=
  fun h' => h h'.symm

lemma mem_nbhd {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ nbhd G v ↔ G.Adj v w := by
  simp [nbhd]

lemma mem_edgeSet {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
    p ∈ edgeSet G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  simp [edgeSet]

lemma deg_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v + deg Gᶜ v = n - 1 := by
  have hdisj : Disjoint (nbhd G v) (nbhd Gᶜ v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_nbhd] at hw1 hw2
    exact hw2.2 hw1
  have hunion : nbhd G v ∪ nbhd Gᶜ v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_nbhd, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.compl_adj]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp only [hvw, Ne.symm hvw, ne_eq, not_false_eq_true, true_and, iff_true]
      exact Classical.em (G.Adj v w)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

lemma edgeCount_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCount G + edgeCount Gᶜ = n * (n - 1) / 2 := by
  let sall := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hdisj : Disjoint (edgeSet G) (edgeSet Gᶜ) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_edgeSet] at hp1 hp2
    exact hp2.2.2 hp1.2
  have hunion : edgeSet G ∪ edgeSet Gᶜ = sall := by
    ext p
    simp only [sall, Finset.mem_union, mem_edgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.compl_adj]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hadj : G.Adj p.1 p.2
      · exact Or.inl ⟨h, hadj⟩
      · exact Or.inr ⟨h, ne_of_lt h, hadj⟩
  have hcard_all : 2 * sall.card = n * (n - 1) := by
    let sgt := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
    have hbij : sall.card = sgt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [sall, sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun p₁ _ p₂ _ h => by
          rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun p hp => ⟨(p.2, p.1), by
          simp only [sall, sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
    have hdisj' : Disjoint sall sgt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sall, sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hunion' : sall ∪ sgt = Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 := by
      ext p
      simp only [sall, sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ne_iff_lt_or_gt).symm
    have hoff : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card = n * (n - 1) := by
      let sd := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
      let sn := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
      have hdiag : sd.card = n := by
        refine (Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp1 p₂ hp2 h => by
            simp only [sd, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Prod.ext h (hp1.symm.trans (h.trans hp2)))
          (fun a _ => ⟨(a, a), by simp [sd], rfl⟩)).trans (by simp)
      have hdisj_d : Disjoint sd sn := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [sd, sn, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
      have hunion_d : sd ∪ sn = Finset.univ := by
        ext p; simp only [sd, sn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact Classical.em _
      have htot := Finset.card_union_of_disjoint hdisj_d
      rw [hunion_d, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
      have hmul : n * n = n + n * (n - 1) := by
        cases n with
        | zero => simp
        | succ m => simp [Nat.mul_succ]; ring
      change sn.card = n * (n - 1)
      omega
    have hu := Finset.card_union_of_disjoint hdisj'
    rw [hunion', hoff, ← hbij] at hu
    omega
  have hu := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hu
  change (edgeSet G).card + (edgeSet Gᶜ).card = n * (n - 1) / 2
  omega

lemma sum_deg_eq_two_mul_edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, deg G v = 2 * edgeCount G := by
  let sgt := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ G.Adj p.1 p.2
  let sadj := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  have hsum : ∑ v : Fin n, deg G v = sadj.card := by
    simp only [deg, nbhd, sadj, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hbij : (edgeSet G).card = sgt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        rw [mem_edgeSet] at hp
        simp only [sgt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.1, hp.2.symm⟩)
      (fun p₁ _ p₂ _ h => by
        rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun p hp => ⟨(p.2, p.1), by
        simp only [sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [mem_edgeSet]; exact ⟨hp.1, hp.2.symm⟩, rfl⟩)
  have hdisj : Disjoint (edgeSet G) sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_edgeSet] at hp1
    simp only [sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    exact lt_asymm hp1.1 hp2.1
  have hunion : edgeSet G ∪ sgt = sadj := by
    ext p
    simp only [sgt, sadj, Finset.mem_union, mem_edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact absurd heq (G.ne_of_adj h)
      · exact Or.inr ⟨hgt, h⟩
  have hu := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← hbij] at hu
  change ∑ v : Fin n, deg G v = 2 * (edgeSet G).card
  omega

lemma edgeCount_delVert {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) :
    edgeCount G = edgeCount (delVert G v) + deg G v := by
  let sAvoid := (edgeSet G).filter fun p => p.1 ≠ v ∧ p.2 ≠ v
  let sHit := (edgeSet G).filter fun p => p.1 = v ∨ p.2 = v
  have hdisj : Disjoint sAvoid sHit := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [sAvoid, sHit, Finset.mem_filter] at h1 h2
    tauto
  have hunion : sAvoid ∪ sHit = edgeSet G := by
    ext p
    simp only [sAvoid, sHit, Finset.mem_union, Finset.mem_filter]
    tauto
  have hAvoid : sAvoid.card = (edgeSet (delVert G v)).card := by
    symm
    refine Finset.card_bij (fun p _ => (v.succAbove p.1, v.succAbove p.2))
      (fun p hp => by
        rw [mem_edgeSet] at hp
        simp only [sAvoid, Finset.mem_filter, mem_edgeSet]
        exact ⟨⟨Fin.succAbove_lt_succAbove_iff.mpr hp.1, hp.2⟩,
          Fin.succAbove_ne v p.1, Fin.succAbove_ne v p.2⟩)
      (fun p₁ _ p₂ _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2))
      (fun p hp => by
        simp only [sAvoid, Finset.mem_filter, mem_edgeSet] at hp
        obtain ⟨a, ha⟩ := exists_succAbove_eq p.1 v hp.2.1
        obtain ⟨b, hb⟩ := exists_succAbove_eq p.2 v hp.2.2
        refine ⟨(a, b), ?_, Prod.ext ha hb⟩
        rw [mem_edgeSet]
        refine ⟨Fin.succAbove_lt_succAbove_iff.mp (by rw [ha, hb]; exact hp.1.1),
          by change G.Adj (v.succAbove a) (v.succAbove b); rw [ha, hb]; exact hp.1.2⟩)
  have hHit : sHit.card = deg G v := by
    refine Finset.card_bij (fun p _ => if p.1 = v then p.2 else p.1)
      (fun p hp => by
        simp only [sHit, Finset.mem_filter, mem_edgeSet] at hp
        rw [mem_nbhd]
        split_ifs with h1
        · rw [← h1]; exact hp.1.2
        · rcases hp.2 with h | h
          · exact absurd h h1
          · rw [← h]; exact hp.1.2.symm)
      (fun p₁ hp1 p₂ hp2 h => by
        simp only [sHit, Finset.mem_filter, mem_edgeSet] at hp1 hp2
        by_cases h1 : p₁.1 = v <;> by_cases h2 : p₂.1 = v
        · simp only [h1, h2, ↓reduceIte] at h
          exact Prod.ext (h1.trans h2.symm) h
        · simp only [h1, h2, ↓reduceIte] at h
          rcases hp2.2 with h2' | h2'
          · exact absurd h2' h2
          · exfalso
            have ha : v < p₁.2 := h1 ▸ hp1.1.1
            have hb : p₁.2 < v := h ▸ h2' ▸ hp2.1.1
            exact lt_asymm ha hb
        · simp only [h1, h2, ↓reduceIte] at h
          rcases hp1.2 with h1' | h1'
          · exact absurd h1' h1
          · exfalso
            have ha : p₁.1 < v := h1' ▸ hp1.1.1
            have hb : v < p₁.1 := h.symm ▸ h2 ▸ hp2.1.1
            exact lt_asymm ha hb
        · simp only [h1, h2, ↓reduceIte] at h
          rcases hp1.2 with h1' | h1'
          · exact absurd h1' h1
          · rcases hp2.2 with h2' | h2'
            · exact absurd h2' h2
            · exact Prod.ext h (h1'.trans h2'.symm))
      (fun w hw => by
        rw [mem_nbhd] at hw
        rcases lt_trichotomy v w with hlt | heq | hgt
        · exact ⟨(v, w), by simp [sHit, mem_edgeSet, hlt, hw], by simp⟩
        · exact absurd heq (G.ne_of_adj hw)
        · exact ⟨(w, v), by simp [sHit, mem_edgeSet, hgt, hw.symm], by simp [ne_of_lt hgt]⟩)
  have hu := Finset.card_union_of_disjoint hdisj
  rw [hunion, hAvoid, hHit] at hu
  change (edgeSet G).card = (edgeSet (delVert G v)).card + deg G v
  exact hu

lemma isTwin_trans {n : ℕ} {G : SimpleGraph (Fin n)} {u a b : Fin n}
    (hua : IsTwin G u a) (hub : IsTwin G u b) (hab : a ≠ b) :
    IsTwin G a b := by
  rcases hua with ⟨hna, hadja, ha⟩ | ⟨hna, hnadja, ha⟩
  · rcases hub with ⟨hnb, hadjb, hb⟩ | ⟨hnb, hnadjb, hb⟩
    · refine Or.inl ⟨hab, (ha b hnb.symm hab.symm).mp hadjb, fun w hwa hwb => ?_⟩
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun _ => hadjb.symm, fun _ => hadja.symm⟩
      · exact (ha w hwu hwa).symm.trans (hb w hwu hwb)
    · exfalso
      have h1 : ¬ G.Adj a b := fun h => hnadjb ((ha b hnb.symm hab.symm).mpr h)
      have h2 : G.Adj b a := (hb a hna.symm hab).mp hadja
      exact h1 h2.symm
  · rcases hub with ⟨hnb, hadjb, hb⟩ | ⟨hnb, hnadjb, hb⟩
    · exfalso
      have h1 : ¬ G.Adj b a := fun h => hnadja ((hb a hna.symm hab).mpr h)
      have h2 : G.Adj a b := (ha b hnb.symm hab.symm).mp hadjb
      exact h1 h2.symm
    · refine Or.inr ⟨hab, fun h => hnadjb ((ha b hnb.symm hab.symm).mpr h), fun w hwa hwb => ?_⟩
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun h => absurd h.symm hnadja, fun h => absurd h.symm hnadjb⟩
      · exact (ha w hwu hwa).symm.trans (hb w hwu hwb)

lemma lift_twin_avoiding {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {v : Fin (m + 1)}
    {a b : Fin m} (ht : IsTwin (delVert G v) a b)
    (heq_v : G.Adj (v.succAbove a) v ↔ G.Adj (v.succAbove b) v) :
    IsTwin G (v.succAbove a) (v.succAbove b) := by
  have hne : v.succAbove a ≠ v.succAbove b := by
    rcases ht with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact Fin.succAbove_right_injective.ne h
  have hcomm : ∀ w, w ≠ v.succAbove a → w ≠ v.succAbove b →
      (G.Adj (v.succAbove a) w ↔ G.Adj (v.succAbove b) w) := by
    intro w hwa hwb
    by_cases hwv : w = v
    · subst hwv; exact heq_v
    · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
      have hwa' : w' ≠ a := fun h => hwa (by rw [h])
      have hwb' : w' ≠ b := fun h => hwb (by rw [h])
      rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h w' hwa' hwb'
      · exact h w' hwa' hwb'
  rcases ht with ⟨_, hadj, _⟩ | ⟨_, hnadj, _⟩
  · exact Or.inl ⟨hne, hadj, hcomm⟩
  · exact Or.inr ⟨hne, hnadj, hcomm⟩

lemma twin_killing {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    (hdeg : ∀ x y, G.Adj v x → G.Adj v y → x = y)
    (a b c d : Fin m)
    (hab : IsTwin (delVert G v) a b) (hcd : IsTwin (delVert G v) c d)
    (hdiff : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    HasTwin G := by
  by_cases h1 : G.Adj (v.succAbove a) v ↔ G.Adj (v.succAbove b) v
  · exact ⟨v.succAbove a, v.succAbove b, lift_twin_avoiding hab h1⟩
  · by_cases h2 : G.Adj (v.succAbove c) v ↔ G.Adj (v.succAbove d) v
    · exact ⟨v.succAbove c, v.succAbove d, lift_twin_avoiding hcd h2⟩
    · have hex_ab : ∃ x y : Fin m, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
          G.Adj v (v.succAbove x) ∧ ¬ G.Adj v (v.succAbove y) := by
        by_cases ha : G.Adj v (v.succAbove a)
        · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, ha, fun hb => h1 ⟨fun _ => hb.symm, fun _ => ha.symm⟩⟩
        · have hb : G.Adj v (v.succAbove b) := by
            by_contra hnb; exact h1 ⟨fun h => absurd h.symm ha, fun h => absurd h.symm hnb⟩
          exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hb, ha⟩
      have hex_cd : ∃ x y : Fin m, (x = c ∧ y = d ∨ x = d ∧ y = c) ∧
          G.Adj v (v.succAbove x) ∧ ¬ G.Adj v (v.succAbove y) := by
        by_cases hc : G.Adj v (v.succAbove c)
        · exact ⟨c, d, Or.inl ⟨rfl, rfl⟩, hc, fun hd => h2 ⟨fun _ => hd.symm, fun _ => hc.symm⟩⟩
        · have hd : G.Adj v (v.succAbove d) := by
            by_contra hnd; exact h2 ⟨fun h => absurd h.symm hc, fun h => absurd h.symm hnd⟩
          exact ⟨d, c, Or.inr ⟨rfl, rfl⟩, hd, hc⟩
      obtain ⟨w1, y1, hxy1, hw1, hy1⟩ := hex_ab
      obtain ⟨w2, y2, hxy2, hw2, hy2⟩ := hex_cd
      have hw : w1 = w2 := Fin.succAbove_right_injective (hdeg _ _ hw1 hw2)
      subst hw
      have ht1 : IsTwin (delVert G v) w1 y1 := by
        rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact isTwin_symm hab
      have ht2 : IsTwin (delVert G v) w1 y2 := by
        rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcd
        · exact isTwin_symm hcd
      have hyne : y1 ≠ y2 := by
        intro heq; subst heq
        rcases hxy1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hxy2 with ⟨h2c, h2d⟩ | ⟨h2c, h2d⟩
        · exact hdiff (Or.inl ⟨h1a.symm.trans h2c, h1b.symm.trans h2d⟩)
        · exact hdiff (Or.inr ⟨h1a.symm.trans h2c, h1b.symm.trans h2d⟩)
        · exact hdiff (Or.inr ⟨h1b.symm.trans h2d, h1a.symm.trans h2c⟩)
        · exact hdiff (Or.inl ⟨h1b.symm.trans h2d, h1a.symm.trans h2c⟩)
      have ht12 : IsTwin (delVert G v) y1 y2 := isTwin_trans ht1 ht2 hyne
      refine ⟨v.succAbove y1, v.succAbove y2, lift_twin_avoiding ht12 ?_⟩
      exact ⟨fun h => absurd h.symm hy1, fun h => absurd h.symm hy2⟩

-- ---- Helper constructors for equivalences and cycles ----

noncomputable def equivOfInj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

lemma mkCycle3 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 : Fin n)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e20 : G.Adj v2 v0) :
    HasCycle G 3 := by
  let f : Fin 3 → Fin n := ![v0, v1, v2]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
            | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
  refine ⟨⟨f, hf⟩, fun i => ?_⟩
  fin_cases i <;> simpa [f] using (by first | exact e01 | exact e12 | exact e20)

lemma mkCycle4 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 : Fin n)
    (hinj : Function.Injective ![v0, v1, v2, v3])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e30 : G.Adj v3 v0) :
    HasCycle G 4 := by
  refine ⟨⟨![v0, v1, v2, v3], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by first | exact e01 | exact e12 | exact e23 | exact e30)

lemma mkCycle5 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 v4 : Fin n)
    (hinj : Function.Injective ![v0, v1, v2, v3, v4])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0) :
    HasCycle G 5 := by
  refine ⟨⟨![v0, v1, v2, v3, v4], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by first | exact e01 | exact e12 | exact e23 | exact e34 | exact e40)

lemma mkCycle6 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 v4 v5 : Fin n)
    (hinj : Function.Injective ![v0, v1, v2, v3, v4, v5])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0) :
    HasCycle G 6 := by
  refine ⟨⟨![v0, v1, v2, v3, v4, v5], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by
    first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e50)

lemma mkCycle7 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 v4 v5 v6 : Fin n)
    (hinj : Function.Injective ![v0, v1, v2, v3, v4, v5, v6])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e60 : G.Adj v6 v0) :
    HasCycle G 7 := by
  refine ⟨⟨![v0, v1, v2, v3, v4, v5, v6], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by
    first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56 | exact e60)

lemma hasCycle_of_iso {n k : ℕ} [NeZero k] {G H : SimpleGraph (Fin n)}
    (e : G ≃g H) (h : HasCycle G k) : HasCycle H k := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans e.toEquiv.toEmbedding, fun i => e.map_adj_iff.mpr (hf i)⟩

lemma inj_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hac | exact absurd h.symm hac
          | exact absurd h had | exact absurd h.symm had | exact absurd h hbc | exact absurd h.symm hbc
          | exact absurd h hbd | exact absurd h.symm hbd | exact absurd h hcd | exact absurd h.symm hcd

lemma inj_vec5 {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hac | exact absurd h.symm hac
          | exact absurd h had | exact absurd h.symm had | exact absurd h hae | exact absurd h.symm hae
          | exact absurd h hbc | exact absurd h.symm hbc | exact absurd h hbd | exact absurd h.symm hbd
          | exact absurd h hbe | exact absurd h.symm hbe | exact absurd h hcd | exact absurd h.symm hcd
          | exact absurd h hce | exact absurd h.symm hce | exact absurd h hde | exact absurd h.symm hde

lemma inj_vec6 {α : Type*} {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hac | exact absurd h.symm hac
          | exact absurd h had | exact absurd h.symm had | exact absurd h hae | exact absurd h.symm hae
          | exact absurd h haf | exact absurd h.symm haf | exact absurd h hbc | exact absurd h.symm hbc
          | exact absurd h hbd | exact absurd h.symm hbd | exact absurd h hbe | exact absurd h.symm hbe
          | exact absurd h hbf | exact absurd h.symm hbf | exact absurd h hcd | exact absurd h.symm hcd
          | exact absurd h hce | exact absurd h.symm hce | exact absurd h hcf | exact absurd h.symm hcf
          | exact absurd h hde | exact absurd h.symm hde | exact absurd h hdf | exact absurd h.symm hdf
          | exact absurd h hef | exact absurd h.symm hef

lemma mkCycle4_comp {n m : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m → Fin n)
    (hf : Function.Injective f) (i0 i1 i2 i3 : Fin m)
    (hi : Function.Injective ![i0, i1, i2, i3])
    (e0 : G.Adj (f i0) (f i1)) (e1 : G.Adj (f i1) (f i2))
    (e2 : G.Adj (f i2) (f i3)) (e3 : G.Adj (f i3) (f i0)) : HasCycle G 4 := by
  refine mkCycle4 (f i0) (f i1) (f i2) (f i3) ?_ e0 e1 e2 e3
  have heq : (![f i0, f i1, f i2, f i3] : Fin 4 → Fin n) = f ∘ ![i0, i1, i2, i3] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; exact hf.comp hi

lemma mkCycle5_comp {n m : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m → Fin n)
    (hf : Function.Injective f) (i0 i1 i2 i3 i4 : Fin m)
    (hi : Function.Injective ![i0, i1, i2, i3, i4])
    (e0 : G.Adj (f i0) (f i1)) (e1 : G.Adj (f i1) (f i2)) (e2 : G.Adj (f i2) (f i3))
    (e3 : G.Adj (f i3) (f i4)) (e4 : G.Adj (f i4) (f i0)) : HasCycle G 5 := by
  refine mkCycle5 (f i0) (f i1) (f i2) (f i3) (f i4) ?_ e0 e1 e2 e3 e4
  have heq : (![f i0, f i1, f i2, f i3, f i4] : Fin 5 → Fin n) = f ∘ ![i0, i1, i2, i3, i4] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; exact hf.comp hi

lemma mkCycle6_comp {n m : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m → Fin n)
    (hf : Function.Injective f) (i0 i1 i2 i3 i4 i5 : Fin m)
    (hi : Function.Injective ![i0, i1, i2, i3, i4, i5])
    (e0 : G.Adj (f i0) (f i1)) (e1 : G.Adj (f i1) (f i2)) (e2 : G.Adj (f i2) (f i3))
    (e3 : G.Adj (f i3) (f i4)) (e4 : G.Adj (f i4) (f i5)) (e5 : G.Adj (f i5) (f i0)) :
    HasCycle G 6 := by
  refine mkCycle6 (f i0) (f i1) (f i2) (f i3) (f i4) (f i5) ?_ e0 e1 e2 e3 e4 e5
  have heq : (![f i0, f i1, f i2, f i3, f i4, f i5] : Fin 6 → Fin n) = f ∘ ![i0, i1, i2, i3, i4, i5] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; exact hf.comp hi

lemma card_three_of_ne {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_three_of_ne hbc hbd hcd]

lemma surj_vec7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 : α)
    (h : ∀ w : α, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = v5 ∨ w = v6) :
    Function.Surjective (![v0, v1, v2, v3, v4, v5, v6] : Fin 7 → α) := fun w => by
  rcases h w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

lemma nodup_append_singleton {α : Type*} {L : List α} {u : α} (hnd : L.Nodup) (hu : u ∉ L) :
    (L ++ [u]).Nodup :=
  List.nodup_append.mpr ⟨hnd, List.nodup_singleton u, fun _ ha _ hb hab =>
    hu ((hab.trans (List.mem_singleton.mp hb)) ▸ ha)⟩

-- ---- Base cases n = 0, 1, 2, 3, 4 ----

lemma H1_at_0 (G : SimpleGraph (Fin 0)) : q G + q Gᶜ ≤ 0 + 2 := by
  rw [q_zero_n G, q_zero_n Gᶜ]; omega

lemma H1_at_1 (G : SimpleGraph (Fin 1)) : q G + q Gᶜ ≤ 1 + 2 := by
  have := q_le_card G; have := q_le_card Gᶜ; omega

lemma H1_at_2 (G : SimpleGraph (Fin 2)) : q G + q Gᶜ ≤ 2 + 2 := by
  have := q_le_card G; have := q_le_card Gᶜ; omega

lemma n3_hasTwin (G : SimpleGraph (Fin 3)) : HasTwin G := by
  by_cases h01 : G.Adj 0 1 <;> by_cases h02 : G.Adj 0 2 <;> by_cases h12 : G.Adj 1 2
  · refine ⟨0, 1, Or.inl ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun _ => h12, fun _ => h02⟩
  · refine ⟨1, 2, Or.inr ⟨by decide, h12, fun w hw1 hw2 => ?_⟩⟩
    fin_cases w
    · exact ⟨fun _ => h02.symm, fun _ => h01.symm⟩
    · exact absurd rfl hw1
    · exact absurd rfl hw2
  · refine ⟨0, 2, Or.inr ⟨by decide, h02, fun w hw0 hw2 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact ⟨fun _ => h12.symm, fun _ => h01⟩
    · exact absurd rfl hw2
  · refine ⟨0, 1, Or.inl ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun h => absurd h h02, fun h => absurd h h12⟩
  · refine ⟨0, 1, Or.inr ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun _ => h12, fun _ => h02⟩
  · refine ⟨0, 2, Or.inl ⟨by decide, h02, fun w hw0 hw2 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact ⟨fun h => absurd h h01, fun h => absurd h.symm h12⟩
    · exact absurd rfl hw2
  · refine ⟨1, 2, Or.inl ⟨by decide, h12, fun w hw1 hw2 => ?_⟩⟩
    fin_cases w
    · exact ⟨fun h => absurd h.symm h01, fun h => absurd h.symm h02⟩
    · exact absurd rfl hw1
    · exact absurd rfl hw2
  · refine ⟨0, 1, Or.inr ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun h => absurd h h02, fun h => absurd h h12⟩

lemma H1_at_3 (G : SimpleGraph (Fin 3)) : q G + q Gᶜ ≤ 3 + 2 := by
  obtain ⟨u, v, ht⟩ := n3_hasTwin G
  exact twin_induction G u v ht (H1_at_2 (delVert G v))

def complBool {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  (i != j) && !(adj i j)

def adjPath (n : ℕ) (i j : Fin n) : Bool := (i.val + 1 == j.val) || (j.val + 1 == i.val)

lemma adjPath_symm (n : ℕ) (i j : Fin n) : adjPath n i j = adjPath n j i := by
  unfold adjPath; exact Bool.or_comm _ _

lemma adjPath_irrefl (n : ℕ) (i : Fin n) : adjPath n i i = false := by
  unfold adjPath; simp

lemma adjPath_iff (n : ℕ) (i j : Fin n) : (pathGraph n).Adj i j ↔ adjPath n i j = true := by
  simp [pathGraph_adj, adjPath]

def adjT22 (i j : Fin 5) : Bool := adjPath 5 i j || (i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1)

lemma adjT22_symm (i j : Fin 5) : adjT22 i j = adjT22 j i := by fin_cases i <;> fin_cases j <;> decide
lemma adjT22_irrefl (i : Fin 5) : adjT22 i i = false := by fin_cases i <;> decide
lemma adjT22_iff (i j : Fin 5) : T22.Adj i j ↔ adjT22 i j = true := by
  fin_cases i <;> fin_cases j <;> simp [T22, pathGraph_adj, SimpleGraph.edge_adj, adjT22, adjPath]

lemma hasCycle_of_bool {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (v : Fin k → Fin n)
    (hinj : Function.Injective v) (hc : ∀ i : Fin k, adj (v i) (v (i + 1)) = true) :
    HasCycle G k :=
  ⟨⟨v, hinj⟩, fun i => (hG _ _).mpr (hc i)⟩

lemma compl_iff_complBool {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (i j : Fin n) :
    Gᶜ.Adj i j ↔ complBool adj i j = true := by
  simp [SimpleGraph.compl_adj, complBool, hG]

def iso_graphOfMat_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm)
    (f g : Fin n → Fin n) (hgf : ∀ i, g (f i) = i) (hfg : ∀ i, f (g i) = i)
    (hrel : ∀ a b : Fin n, ((f a != f b) && (M (f a) (f b) != 0)) = adj a b) :
    G ≃g graphOfMat M hsym :=
  { toEquiv := ⟨f, g, hgf, hfg⟩
    map_rel_iff' := fun {a b} => by
      change (f a ≠ f b ∧ M (f a) (f b) ≠ 0) ↔ G.Adj a b
      rw [hG, ← hrel a b]; simp }

lemma isTrueTwin_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (u v : Fin n)
    (hne : u ≠ v) (huv : adj u v = true)
    (hcomm : ∀ w : Fin n, w ≠ u → w ≠ v → adj u w = adj v w) : IsTrueTwin G u v :=
  ⟨hne, (hG u v).mpr huv, fun w hwu hwv => by rw [hG, hG, hcomm w hwu hwv]⟩

def isTwinB {n : ℕ} (a : Fin n → Fin n → Bool) (u v : Fin n) : Bool :=
  (u != v) && (List.finRange n).all fun w => w == u || w == v || a u w == a v w

def hasTwinB {n : ℕ} (a : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun u => (List.finRange n).any fun v => Nat.ble (u.val + 1) v.val && isTwinB a u v

def isInjB {n : ℕ} (p : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => (p i != p j) || (i == j)

def isIsoB {n : ℕ} (a b : Fin n → Fin n → Bool) (p : Fin n → Fin n) : Bool :=
  isInjB p && (List.finRange n).all fun i => (List.finRange n).all fun j => a (p i) (p j) == b i j

def isCycB {n k : ℕ} [NeZero k] (a : Fin n → Fin n → Bool) (p : Fin k → Fin n) : Bool :=
  ((List.finRange k).all fun i => (List.finRange k).all fun j => (p i != p j) || (i == j)) &&
  (List.finRange k).all fun i => a (p i) (p (i + 1))

def isIsoVertB {n : ℕ} (a : Fin n → Fin n → Bool) (v : Fin n) : Bool :=
  (List.finRange n).all fun w => !(a v w)

def degB {n : ℕ} (a : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  ((List.finRange n).filter fun w => a v w).length

def firstB {n : ℕ} [NeZero n] (p : Fin n → Bool) : Fin n :=
  ((List.finRange n).find? p).getD 0

lemma isTwin_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) {u v : Fin n} (ht : isTwinB a u v = true) :
    IsTwin G u v := by
  simp only [isTwinB, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, beq_iff_eq, forall_const] at ht
  have hcomm : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := fun w hwu hwv => by
    rcases ht.2 w with (h | h) | h
    · exact absurd h hwu
    · exact absurd h hwv
    · rw [hG, hG, h]
  by_cases huv : G.Adj u v
  · exact Or.inl ⟨ht.1, huv, hcomm⟩
  · exact Or.inr ⟨ht.1, huv, hcomm⟩

lemma hasTwin_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) (ht : hasTwinB a = true) : HasTwin G := by
  simp only [hasTwinB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at ht
  obtain ⟨u, v, _, huv⟩ := ht; exact ⟨u, v, isTwin_of_bool hG huv⟩

lemma iso_of_bool {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) (hH : ∀ i j, H.Adj i j ↔ b i j = true)
    (p : Fin n → Fin n) (h : isIsoB a b p = true) : Nonempty (G ≃g H) := by
  simp only [isIsoB, isInjB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq, forall_const] at h
  have hinj : Function.Injective p := fun i j hij => by
    rcases h.1 i j with hne | heq
    · exact absurd hij hne
    · exact heq
  let e : H ≃g G :=
    { toEquiv := equivOfInj p hinj
      map_rel_iff' := fun {i j} => by
        change G.Adj (p i) (p j) ↔ H.Adj i j
        rw [hG, hH, h.2 i j] }
  exact ⟨e.symm⟩

lemma hasCycle_of_isCycB {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) (p : Fin k → Fin n) (h : isCycB a p = true) :
    HasCycle G k := by
  simp only [isCycB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, forall_const] at h
  refine hasCycle_of_bool hG p (fun i j hij => ?_) h.2
  rcases h.1 i j with hne | heq
  · exact absurd hij hne
  · exact heq

lemma isoVert_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) {v : Fin n} (h : isIsoVertB a v = true) :
    ∀ w, ¬ G.Adj v w := fun w hw => by
  simp only [isIsoVertB, List.all_eq_true, List.mem_finRange, Bool.not_eq_true', forall_const] at h
  rw [hG, h w] at hw; exact Bool.false_ne_true hw

def adj4 (b0 b1 b2 b3 b4 b5 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => b0 | 0, 2 | 2, 0 => b1 | 0, 3 | 3, 0 => b2
  | 1, 2 | 2, 1 => b3 | 1, 3 | 3, 1 => b4 | 2, 3 | 3, 2 => b5
  | _, _ => false

def walkP4 (a : Fin 4 → Fin 4 → Bool) : Fin 4 → Fin 4 :=
  let v0 := firstB fun i => degB a i == 1
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => (i != v0) && a v1 i
  let v3 := firstB fun i => (i != v1) && a v2 i
  ![v0, v1, v2, v3]

lemma adj4_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let a := adj4 b0 b1 b2 b3 b4 b5
    (hasTwinB a || isIsoB a (adjPath 4) (walkP4 a)) = true := by decide

lemma n4_hasTwin_or_P4 (G : SimpleGraph (Fin 4)) :
    HasTwin G ∨ Nonempty (G ≃g pathGraph 4) := by
  let a := adj4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  have hG : ∀ i j, G.Adj i j ↔ a i j = true := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [a, adj4] <;> exact G.adj_comm _ _
  have h := adj4_ok (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  rw [Bool.or_eq_true] at h
  rcases h with ht | hp
  · exact Or.inl (hasTwin_of_bool hG ht)
  · exact Or.inr (iso_of_bool hG (adjPath_iff 4) (walkP4 a) hp)

lemma H1_at_4 (G : SimpleGraph (Fin 4)) (hne : ¬ Nonempty (G ≃g pathGraph 4)) :
    q G + q Gᶜ ≤ 4 + 2 := by
  rcases n4_hasTwin_or_P4 G with ⟨u, v, ht⟩ | hP4
  · exact twin_induction G u v ht (H1_at_3 (delVert G v))
  · exact absurd hP4 hne

-- ---- Case n = 5 ----

lemma iso_T22_compl : Nonempty (T22 ≃g T22ᶜ) := by
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := ![1, 4, 2, 0, 3]
      invFun := ![3, 0, 2, 4, 1]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  fin_cases a <;> fin_cases b <;>
    simp [T22, e, SimpleGraph.compl_adj, pathGraph_adj, SimpleGraph.edge_adj]

def twinExtAdj {n : ℕ} (adj0 : Fin n → Fin n → Bool) (t0 : Fin n) (isTrue : Bool)
    (i j : Fin (n + 1)) : Bool :=
  if hi : i.val < n then
    if hj : j.val < n then adj0 ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else if ⟨i.val, hi⟩ = t0 then isTrue else adj0 t0 ⟨i.val, hi⟩
  else
    if hj : j.val < n then
      if ⟨j.val, hj⟩ = t0 then isTrue else adj0 t0 ⟨j.val, hj⟩
    else false

def twinExtGraph {n : ℕ} (adj0 : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj0 i j = adj0 j i) (hirr : ∀ i, adj0 i i = false)
    (t0 : Fin n) (isTrue : Bool) : SimpleGraph (Fin (n + 1)) where
  Adj i j := twinExtAdj adj0 t0 isTrue i j = true
  symm := ⟨fun i j h => by
    unfold twinExtAdj at h ⊢
    split_ifs at h ⊢ with hi hj <;> first | exact h | (rw [hsym]; exact h)⟩
  loopless := ⟨fun i h => by
    unfold twinExtAdj at h; split_ifs at h with hi; rw [hirr] at h; exact Bool.false_ne_true h⟩

lemma iso_twinExtGraph {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {G0 : SimpleGraph (Fin n)}
    (adj0 : Fin n → Fin n → Bool) (hsym : ∀ i j, adj0 i j = adj0 j i) (hirr : ∀ i, adj0 i i = false)
    (hadj : ∀ i j : Fin n, G0.Adj i j ↔ adj0 i j = true)
    (u v : Fin (n + 1)) (ht : IsTwin G u v) (e0 : delVert G v ≃g G0) :
    ∃ (t0 : Fin n) (isTrue : Bool), Nonempty (twinExtGraph adj0 hsym hirr t0 isTrue ≃g G) := by
  obtain ⟨u', heu'⟩ := exists_succAbove_eq u v (by rcases ht with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h)
  let φ : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : i.val < n then v.succAbove (e0.symm ⟨i.val, h⟩) else v
  have hφ_inj : Function.Injective φ := fun a b hab => by
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [φ, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (e0.symm.injective (Fin.succAbove_right_injective hab)))
    · simp only [φ, ha, hb, ↓reduceDIte] at hab; exact absurd hab (Fin.succAbove_ne v _)
    · simp only [φ, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (Fin.succAbove_ne v _)
    · exact Fin.ext (by omega)
  have hlink : ∀ (i : Fin (n + 1)) (hi : i.val < n),
      G.Adj (v.succAbove (e0.symm ⟨i.val, hi⟩)) v ↔
      (if ⟨i.val, hi⟩ = e0 u' then decide (G.Adj u v) else adj0 (e0 u') ⟨i.val, hi⟩) = true := fun i hi => by
    split_ifs with hit
    · have hEq : e0.symm ⟨i.val, hi⟩ = u' := by rw [hit]; exact e0.symm_apply_apply u'
      rw [hEq, heu', decide_eq_true_eq]
    · have hne_u' : e0.symm ⟨i.val, hi⟩ ≠ u' := fun h => hit (by have := congrArg e0 h; simpa using this)
      have hne_u : v.succAbove (e0.symm ⟨i.val, hi⟩) ≠ u := by rw [← heu']; exact Fin.succAbove_right_injective.ne hne_u'
      have htw : G.Adj u (v.succAbove (e0.symm ⟨i.val, hi⟩)) ↔ G.Adj v (v.succAbove (e0.symm ⟨i.val, hi⟩)) := by
        rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h _ hne_u (Fin.succAbove_ne v _)
      rw [G.adj_comm, ← htw, ← heu', ← hadj]
      change (delVert G v).Adj u' (e0.symm ⟨i.val, hi⟩) ↔ _
      rw [← e0.map_adj_iff, e0.apply_symm_apply]
  refine ⟨e0 u', decide (G.Adj u v), ⟨{ toEquiv := equivOfInj φ hφ_inj, map_rel_iff' := fun {a b} => ?_ }⟩⟩
  change G.Adj (φ a) (φ b) ↔ twinExtAdj adj0 (e0 u') (decide (G.Adj u v)) a b = true
  unfold twinExtAdj; simp only [φ]
  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> simp only [ha, hb, ↓reduceDIte]
  · change (delVert G v).Adj (e0.symm ⟨a.val, ha⟩) (e0.symm ⟨b.val, hb⟩) ↔ _
    rw [← hadj, ← e0.map_adj_iff, e0.apply_symm_apply, e0.apply_symm_apply]
  · exact hlink a ha
  · rw [G.adj_comm]; exact hlink b hb
  · simp

lemma twinExt_P4 (G : SimpleGraph (Fin 5)) (u v : Fin 5) (ht : IsTwin G u v)
    (eP4 : delVert G v ≃g pathGraph 4) : q G + q Gᶜ ≤ 5 + 2 := by
  obtain ⟨t0, isTrue, ⟨hiso⟩⟩ :=
    iso_twinExtGraph (adjPath 4) (adjPath_symm 4) (adjPath_irrefl 4) (adjPath_iff 4) u v ht eP4
  rw [← q_iso hiso, ← q_iso (Classical.choice (iso_compl hiso))]
  let K := twinExtGraph (adjPath 4) (adjPath_symm 4) (adjPath_irrefl 4) t0 isTrue
  have hK : ∀ i j, K.Adj i j ↔ twinExtAdj (adjPath 4) t0 isTrue i j = true := fun _ _ => Iff.rfl
  have hKc : ∀ i j, Kᶜ.Adj i j ↔ complBool (twinExtAdj (adjPath 4) t0 isTrue) i j = true := compl_iff_complBool hK
  change q K + q Kᶜ ≤ 5 + 2
  cases isTrue
  · fin_cases t0
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS221 matS221_isSymm ![1, 4, 3, 0, 2] ![3, 0, 4, 2, 1] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 3, 4, 2] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 4] (by decide) (by decide))
      have := q_le_of_cycle3 (hasCycle_of_bool hKc ![1, 3, 4] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 4] (by decide) (by decide))
      have := q_le_of_cycle3 (hasCycle_of_bool hKc ![0, 2, 4] (by decide) (by decide)); omega
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS221 matS221_isSymm ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 3, 1, 4] (by decide) (by decide)); omega
  · fin_cases t0
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![0, 1, 4] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 2, 4, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 4] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matS221 matS221_isSymm ![3, 1, 0, 4, 2] ![2, 1, 4, 0, 3] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 4] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matS221 matS221_isSymm ![4, 0, 1, 3, 2] ![1, 2, 4, 3, 0] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      omega
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![2, 3, 4] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 3, 1, 4] (by decide) (by decide)); omega

def adj5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => b0 | 0, 2 | 2, 0 => b1 | 0, 3 | 3, 0 => b2 | 0, 4 | 4, 0 => b3
  | 1, 2 | 2, 1 => b4 | 1, 3 | 3, 1 => b5 | 1, 4 | 4, 1 => b6
  | 2, 3 | 3, 2 => b7 | 2, 4 | 4, 2 => b8 | 3, 4 | 4, 3 => b9
  | _, _ => false

def walkP5 (a : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 :=
  let v0 := firstB fun i => degB a i == 1
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => (i != v0) && a v1 i
  let v3 := firstB fun i => (i != v1) && a v2 i
  let v4 := firstB fun i => (i != v2) && a v3 i
  ![v0, v1, v2, v3, v4]

def walkT22 (a : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 :=
  let v0 := firstB fun i => degB a i == 1
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => degB a i == 2
  let v3 := firstB fun i => (i != v1) && a v2 i
  let v4 := firstB fun i => (i != v0) && (degB a i == 1)
  ![v0, v1, v2, v3, v4]

def walkC5 (a : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 :=
  let v0 : Fin 5 := 0
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => (i != v0) && a v1 i
  let v3 := firstB fun i => (i != v1) && a v2 i
  let v4 := firstB fun i => (i != v2) && a v3 i
  ![v0, v1, v2, v3, v4]

def walkIsoC5c (a : Fin 5 → Fin 5 → Bool) : Fin 5 × (Fin 5 → Fin 5) :=
  let v0 := firstB fun i => degB a i == 0
  let u0 := firstB fun i => degB a i == 1
  let u1 := firstB fun i => a u0 i
  let u2 := firstB fun i => (i != u0) && a u1 i
  let u3 := firstB fun i => (i != u1) && a u2 i
  (v0, ![v0, u1, u3, u0, u2])

def adj5Check (a : Fin 5 → Fin 5 → Bool) : Bool :=
  let ac := complBool a
  let w1 := walkIsoC5c a
  let w2 := walkIsoC5c ac
  let c := walkC5 a
  hasTwinB a ||
  (isIsoVertB a w1.1 && isCycB ac w1.2) ||
  (isIsoVertB ac w2.1 && isCycB a w2.2) ||
  (isCycB a c && isCycB ac ![c 0, c 2, c 4, c 1, c 3]) ||
  isIsoB a (adjPath 5) (walkP5 a) ||
  isIsoB a (complBool (adjPath 5)) (walkP5 ac) ||
  isIsoB a adjT22 (walkT22 a)

lemma adj5_ok_ff : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 false false b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide
lemma adj5_ok_ft : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 false true b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide
lemma adj5_ok_tf : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 true false b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide
lemma adj5_ok_tt : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 true true b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide

lemma adj5_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) = true := fun b0 b1 => by
  cases b0 <;> cases b1
  · exact adj5_ok_ff
  · exact adj5_ok_ft
  · exact adj5_ok_tf
  · exact adj5_ok_tt

lemma H1_at_5 (G : SimpleGraph (Fin 5))
    (hne5 : ¬ Nonempty (G ≃g pathGraph 5))
    (hne5c : ¬ Nonempty (G ≃g (pathGraph 5)ᶜ))
    (hneT : ¬ Nonempty (G ≃g T22)) :
    q G + q Gᶜ ≤ 5 + 2 := by
  let a := adj5 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
    (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
  have hG : ∀ i j, G.Adj i j ↔ a i j = true := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [a, adj5] <;> exact G.adj_comm _ _
  have hGc : ∀ i j, Gᶜ.Adj i j ↔ complBool a i j = true := compl_iff_complBool hG
  have h := adj5_ok (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
    (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
  change adj5Check a = true at h
  simp only [adj5Check, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((((ht | ⟨hi1, hc1⟩) | ⟨hi2, hc2⟩) | ⟨hc5, hc5c⟩) | h5) | h5c) | hT
  · obtain ⟨u, v, htw⟩ := hasTwin_of_bool hG ht
    by_cases hP4 : Nonempty (delVert G v ≃g pathGraph 4)
    · obtain ⟨eP4⟩ := hP4; exact twinExt_P4 G u v htw eP4
    · exact twin_induction G u v htw (H1_at_4 (delVert G v) hP4)
  · have hq4 : q G ≤ 4 := (q_le_of_isolated (by omega) G _ (isoVert_of_bool hG hi1)).trans (q_le_card _)
    have := q_le_of_cycle5 (hasCycle_of_isCycB hGc _ hc1); omega
  · have hq4 : q Gᶜ ≤ 4 := (q_le_of_isolated (by omega) Gᶜ _ (isoVert_of_bool hGc hi2)).trans (q_le_card _)
    have := q_le_of_cycle5 (hasCycle_of_isCycB hG _ hc2); omega
  · have := q_le_of_cycle5 (hasCycle_of_isCycB hG _ hc5)
    have := q_le_of_cycle5 (hasCycle_of_isCycB hGc _ hc5c); omega
  · exact absurd (iso_of_bool hG (adjPath_iff 5) _ h5) hne5
  · exact absurd (iso_of_bool hG (compl_iff_complBool (adjPath_iff 5)) _ h5c) hne5c
  · exact absurd (iso_of_bool hG adjT22_iff _ hT) hneT

/- ============================================================================
   SECTION 5B: Twin Extensions of P_5 and T_{2,2} at n = 6
   ============================================================================ -/

lemma twinExt_P5 (G : SimpleGraph (Fin 6)) (u v : Fin 6) (ht : IsTwin G u v)
    (eP5 : delVert G v ≃g pathGraph 5) : q G + q Gᶜ ≤ 6 + 2 := by
  obtain ⟨t0, isTrue, ⟨hiso⟩⟩ :=
    iso_twinExtGraph (adjPath 5) (adjPath_symm 5) (adjPath_irrefl 5) (adjPath_iff 5) u v ht eP5
  rw [← q_iso hiso, ← q_iso (Classical.choice (iso_compl hiso))]
  let K := twinExtGraph (adjPath 5) (adjPath_symm 5) (adjPath_irrefl 5) t0 isTrue
  have hK : ∀ i j, K.Adj i j ↔ twinExtAdj (adjPath 5) t0 isTrue i j = true := fun _ _ => Iff.rfl
  have hKc : ∀ i j, Kᶜ.Adj i j ↔ complBool (twinExtAdj (adjPath 5) t0 isTrue) i j = true := compl_iff_complBool hK
  change q K + q Kᶜ ≤ 6 + 2
  cases isTrue
  · fin_cases t0
    · have : q K ≤ 5 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS321 matS321_isSymm ![1, 5, 4, 3, 0, 2] ![4, 0, 5, 3, 2, 1] (by decide) (by decide) (by decide))]
        exact q_graphS321_le_five
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3, 5] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 5, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![2, 3, 4, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5, 3] (by decide) (by decide)); omega
    · have : q K ≤ 5 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS321 matS321_isSymm ![0, 3, 4, 5, 1, 2] ![0, 4, 5, 1, 2, 3] (by decide) (by decide) (by decide))]
        exact q_graphS321_le_five
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 5, 1, 3] (by decide) (by decide)); omega
  · fin_cases t0
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![0, 1, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 5, 3, 1, 4] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 5] (by decide) (by decide))
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![2, 3, 4, 5] (by decide) (by decide))
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![3, 4, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 3, 1, 5, 2, 4] (by decide) (by decide)); omega

lemma twinExt_T22 (G : SimpleGraph (Fin 6)) (u v : Fin 6) (ht : IsTwin G u v)
    (eT : delVert G v ≃g T22) : q G + q Gᶜ ≤ 6 + 2 := by
  obtain ⟨t0, isTrue, ⟨hiso⟩⟩ := iso_twinExtGraph adjT22 adjT22_symm adjT22_irrefl adjT22_iff u v ht eT
  rw [← q_iso hiso, ← q_iso (Classical.choice (iso_compl hiso))]
  let K := twinExtGraph adjT22 adjT22_symm adjT22_irrefl t0 isTrue
  have hK : ∀ i j, K.Adj i j ↔ twinExtAdj adjT22 t0 isTrue i j = true := fun _ _ => Iff.rfl
  have hKc : ∀ i j, Kᶜ.Adj i j ↔ complBool (twinExtAdj adjT22 t0 isTrue) i j = true := compl_iff_complBool hK
  change q K + q Kᶜ ≤ 6 + 2
  have hdelT : delVert K 5 ≃g T22 :=
    { toEquiv := Equiv.refl (Fin 5)
      map_rel_iff' := fun {a b} => by
        change T22.Adj a b ↔ K.Adj ((5 : Fin 6).succAbove a) ((5 : Fin 6).succAbove b)
        rw [show (5 : Fin 6) = Fin.last 5 from rfl, Fin.succAbove_last, adjT22_iff]
        simp [K, twinExtGraph, twinExtAdj] }
  have hq_del : q (delVert K 5) ≤ 4 := by rw [q_iso hdelT]; exact q_T22_le_four
  have hq_del_ge2 : 2 ≤ q (delVert K 5) :=
    two_le_q_of_adj ((hdelT.symm.map_adj_iff (v := 0) (w := 1)).mpr (by simp [T22, pathGraph_adj]))
  have hdelTc : (delVert K 5)ᶜ ≃g T22 :=
    (Classical.choice (iso_compl hdelT)).trans (Classical.choice iso_T22_compl).symm
  have hq_delc : q (delVert Kᶜ 5) ≤ 4 := by rw [← delVert_compl, q_iso hdelTc]; exact q_T22_le_four
  have hq_delc_ge2 : 2 ≤ q (delVert Kᶜ 5) := by
    rw [← delVert_compl]
    exact two_le_q_of_adj ((hdelTc.symm.map_adj_iff (v := 0) (w := 1)).mpr (by simp [T22, pathGraph_adj]))
  cases isTrue
  · fin_cases t0
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matDupT22 matDupT22_isSymm ![1, 5, 3, 4, 0, 2] ![4, 0, 5, 2, 3, 1] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 5, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![0, 1, 2, 3, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := (q_le_of_true_twin Kᶜ 1 5 (isTrueTwin_of_bool hKc 1 5 (by decide) (by decide) (by decide)) hq_delc_ge2).trans hq_delc; omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 2, 4, 5] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![1, 2, 3, 4, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := (q_le_of_true_twin Kᶜ 3 5 (isTrueTwin_of_bool hKc 3 5 (by decide) (by decide) (by decide)) hq_delc_ge2).trans hq_delc; omega
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matDupT22 matDupT22_isSymm ![0, 4, 3, 5, 1, 2] ![0, 4, 5, 2, 1, 3] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5] (by decide) (by decide)); omega
  · fin_cases t0
    · have : q K ≤ 4 := (q_le_of_true_twin K 0 5 (isTrueTwin_of_bool hK 0 5 (by decide) (by decide) (by decide)) hq_del_ge2).trans hq_del
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 5, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![0, 1, 2, 3, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matDupT22 matDupT22_isSymm ![4, 1, 3, 0, 5, 2] ![3, 1, 5, 2, 0, 4] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 2, 4, 5] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![1, 2, 3, 4, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matDupT22 matDupT22_isSymm ![5, 0, 3, 1, 4, 2] ![1, 3, 5, 2, 4, 0] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      omega
    · have : q K ≤ 4 := (q_le_of_true_twin K 4 5 (isTrueTwin_of_bool hK 4 5 (by decide) (by decide) (by decide)) hq_del_ge2).trans hq_del
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5] (by decide) (by decide)); omega

/- ============================================================================
   SECTION 5C: Unified min-degree >= 2 Cycle Theorem and Dense-Cycle Lemmas
   ============================================================================ -/

def NoEdgesBetween {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

lemma noEdgesBetween_symm {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (h : NoEdgesBetween G A B) : NoEdgesBetween G B A :=
  fun b hb a ha hadj => h a ha b hb hadj.symm

lemma no_sep0_small {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (A B : Finset (Fin n)) (hA_le : A.card ≤ 3)
    (hA_ne : A.Nonempty) (_hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hno : NoEdgesBetween G A B) : False := by
  have hnb_sub : ∀ a ∈ A, nbhd G a ⊆ A.erase a := by
    intro a ha w hw
    rw [mem_nbhd] at hw
    rw [Finset.mem_erase]
    refine ⟨(G.ne_of_adj hw).symm, ?_⟩
    have hmem : w ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ w
    rcases Finset.mem_union.mp hmem with hwA | hwB
    · exact hwA
    · exact absurd hw (hno a ha w hwB)
  have hcard3 : A.card = 3 := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have h1 := Finset.card_le_card (hnb_sub a0 ha0)
    rw [Finset.card_erase_of_mem ha0] at h1
    change deg G a0 ≤ A.card - 1 at h1
    have h2 := hdeg a0
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := Finset.card_eq_three.mp hcard3
  have haA : a ∈ A := by rw [hAeq]; simp
  have hbA : b ∈ A := by rw [hAeq]; simp
  have hnb_a : nbhd G a = {b, c} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      have := hnb_sub a haA hw
      rw [hAeq] at this
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · rw [Finset.card_pair hbc]; exact hdeg a
  have hnb_b : nbhd G b = {a, c} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      have := hnb_sub b hbA hw
      rw [hAeq] at this
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · rw [Finset.card_pair hac]; exact hdeg b
  have eab : G.Adj a b := mem_nbhd.mp (by rw [hnb_a]; simp)
  have eac : G.Adj a c := mem_nbhd.mp (by rw [hnb_a]; simp)
  have ebc : G.Adj b c := mem_nbhd.mp (by rw [hnb_b]; simp)
  refine htw ⟨a, b, Or.inl ⟨hab, eab, fun w hwa hwb => ?_⟩⟩
  by_cases hwc : w = c
  · rw [hwc]; exact ⟨fun _ => ebc, fun _ => eac⟩
  · constructor
    · intro h; have hm : w ∈ nbhd G a := mem_nbhd.mpr h; rw [hnb_a] at hm; simp [hwb, hwc] at hm
    · intro h; have hm : w ∈ nbhd G b := mem_nbhd.mpr h; rw [hnb_b] at hm; simp [hwa, hwc] at hm

lemma no_sep0_of_twinFree_minDeg2 {n : ℕ} (hn : n ≤ 7) (G : SimpleGraph (Fin n))
    (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v)
    (A B : Finset (Fin n)) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hno : NoEdgesBetween G A B) : False := by
  have hsum : A.card + B.card = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  by_cases hle : A.card ≤ 3
  · exact no_sep0_small G htw hdeg A B hle hA_ne hdisj hunion hno
  · exact no_sep0_small G htw hdeg B A (by omega) hB_ne hdisj.symm
      (by rw [Finset.union_comm]; exact hunion) (noEdgesBetween_symm hno)

lemma no_sep1_small {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (v : Fin n) (A B : Finset (Fin n)) (hA_le : A.card ≤ 3)
    (hA_ne : A.Nonempty) (_hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ.erase v)
    (hno : NoEdgesBetween G A B) : False := by
  have hv_notA : v ∉ A := fun hv => by
    have : v ∈ Finset.univ.erase v := by rw [← hunion]; exact Finset.mem_union_left B hv
    simp at this
  have hnb_sub : ∀ a ∈ A, nbhd G a ⊆ insert v (A.erase a) := by
    intro a ha w hw
    rw [mem_nbhd] at hw
    rw [Finset.mem_insert, Finset.mem_erase]
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      refine ⟨(G.ne_of_adj hw).symm, ?_⟩
      have hmem : w ∈ A ∪ B := by rw [hunion]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
      rcases Finset.mem_union.mp hmem with hwA | hwB
      · exact hwA
      · exact absurd hw (hno a ha w hwB)
  have hcard_ge2 : 2 ≤ A.card := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have h1 := Finset.card_le_card (hnb_sub a0 ha0)
    have hv_notE : v ∉ A.erase a0 := fun h => hv_notA (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hv_notE, Finset.card_erase_of_mem ha0] at h1
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a0, ha0⟩
    change deg G a0 ≤ A.card - 1 + 1 at h1
    have h2 := hdeg a0
    omega
  have hcard_cases : A.card = 2 ∨ A.card = 3 := by omega
  rcases hcard_cases with hcard2 | hcard3
  · obtain ⟨a, b, hab, hAeq⟩ := Finset.card_eq_two.mp hcard2
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hva : v ≠ a := fun h => hv_notA (h ▸ haA)
    have hvb : v ≠ b := fun h => hv_notA (h ▸ hbA)
    have hnb_a : nbhd G a = {v, b} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        have := hnb_sub a haA hw
        rw [hAeq] at this
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at this ⊢
        tauto
      · rw [Finset.card_pair hvb]; exact hdeg a
    have hnb_b : nbhd G b = {v, a} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        have := hnb_sub b hbA hw
        rw [hAeq] at this
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at this ⊢
        tauto
      · rw [Finset.card_pair hva]; exact hdeg b
    have eab : G.Adj a b := mem_nbhd.mp (by rw [hnb_a]; simp)
    have eav : G.Adj a v := mem_nbhd.mp (by rw [hnb_a]; simp)
    have ebv : G.Adj b v := mem_nbhd.mp (by rw [hnb_b]; simp)
    refine htw ⟨a, b, Or.inl ⟨hab, eab, fun w hwa hwb => ?_⟩⟩
    by_cases hwv : w = v
    · rw [hwv]; exact ⟨fun _ => ebv, fun _ => eav⟩
    · constructor
      · intro h; have hm : w ∈ nbhd G a := mem_nbhd.mpr h; rw [hnb_a] at hm; simp [hwv, hwb] at hm
      · intro h; have hm : w ∈ nbhd G b := mem_nbhd.mpr h; rw [hnb_b] at hm; simp [hwv, hwa] at hm
  · obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := Finset.card_eq_three.mp hcard3
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    have hva : v ≠ a := fun h => hv_notA (h ▸ haA)
    have hvb : v ≠ b := fun h => hv_notA (h ▸ hbA)
    have hvc : v ≠ c := fun h => hv_notA (h ▸ hcA)
    have hfalse_of_nadj : ∀ x y z : Fin n, A = {x, y, z} → x ≠ y → v ≠ z → ¬ G.Adj x y → False := by
      intro x y z hAx hxy hvz hnxy
      have hxA : x ∈ A := by rw [hAx]; simp
      have hyA : y ∈ A := by rw [hAx]; simp
      have hnb_x : nbhd G x = {v, z} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          have hm := hnb_sub x hxA hw
          rw [hAx] at hm
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | ⟨_, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd (mem_nbhd.mp hw) (G.irrefl)
          · exact absurd (mem_nbhd.mp hw) hnxy
          · exact Or.inr rfl
        · rw [Finset.card_pair hvz]; exact hdeg x
      have hnb_y : nbhd G y = {v, z} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          have hm := hnb_sub y hyA hw
          rw [hAx] at hm
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | ⟨_, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd (mem_nbhd.mp hw).symm hnxy
          · exact absurd (mem_nbhd.mp hw) (G.irrefl)
          · exact Or.inr rfl
        · rw [Finset.card_pair hvz]; exact hdeg y
      refine htw ⟨x, y, Or.inr ⟨hxy, hnxy, fun w _ _ => ?_⟩⟩
      rw [← mem_nbhd, ← mem_nbhd, hnb_x, hnb_y]
    by_cases eab : G.Adj a b
    · by_cases ebc : G.Adj b c
      · by_cases eac : G.Adj a c
        · have htrue_pair : ∀ x y z : Fin n, A = {x, y, z} → x ≠ y →
              G.Adj x y → G.Adj x z → G.Adj y z → (G.Adj x v ↔ G.Adj y v) → False := by
            intro x y z hAx hxy exy exz eyz hxv
            have hxA : x ∈ A := by rw [hAx]; simp
            have hyA : y ∈ A := by rw [hAx]; simp
            refine htw ⟨x, y, Or.inl ⟨hxy, exy, fun w hwx hwy => ?_⟩⟩
            by_cases hwv : w = v
            · rw [hwv]; exact hxv
            · by_cases hwz : w = z
              · rw [hwz]; exact ⟨fun _ => eyz, fun _ => exz⟩
              · have hw_notA : w ∉ A := by rw [hAx]; simp [hwx, hwy, hwz]
                have hwB : w ∈ B := by
                  have hmem : w ∈ A ∪ B := by
                    rw [hunion]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
                  exact (Finset.mem_union.mp hmem).resolve_left hw_notA
                exact ⟨fun h => absurd h (hno x hxA w hwB), fun h => absurd h (hno y hyA w hwB)⟩
          by_cases hav : G.Adj a v <;> by_cases hbv : G.Adj b v <;> by_cases hcv : G.Adj c v
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
          · exact htrue_pair a c b (by rw [hAeq]; ext w; simp; tauto) hac eac eab ebc.symm (by simp [hav, hcv])
          · exact htrue_pair b c a (by rw [hAeq]; ext w; simp; tauto) hbc ebc eab.symm eac.symm (by simp [hbv, hcv])
          · exact htrue_pair b c a (by rw [hAeq]; ext w; simp; tauto) hbc ebc eab.symm eac.symm (by simp [hbv, hcv])
          · exact htrue_pair a c b (by rw [hAeq]; ext w; simp; tauto) hac eac eab ebc.symm (by simp [hav, hcv])
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
        · exact hfalse_of_nadj a c b (by rw [hAeq]; ext w; simp; tauto) hac hvb eac
      · exact hfalse_of_nadj b c a (by rw [hAeq]; ext w; simp; tauto) hbc hva ebc
    · exact hfalse_of_nadj a b c hAeq hab hvc eab

lemma no_sep1_of_twinFree_minDeg2 {n : ℕ} (hn : n ≤ 7) (G : SimpleGraph (Fin n))
    (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v) (v : Fin n)
    (A B : Finset (Fin n)) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ.erase v)
    (hno : NoEdgesBetween G A B) : False := by
  have hsum : A.card + B.card = n - 1 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  by_cases hle : A.card ≤ 3
  · exact no_sep1_small G htw hdeg v A B hle hA_ne hdisj hunion hno
  · exact no_sep1_small G htw hdeg v B A (by omega) hB_ne hdisj.symm
      (by rw [Finset.union_comm]; exact hunion) (noEdgesBetween_symm hno)

-- ---- Simple paths via AdjChain ----

def AdjChain {n : ℕ} (G : SimpleGraph (Fin n)) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => G.Adj a b ∧ AdjChain G (b :: t)

lemma adjChain_concat {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (a b : Fin n), AdjChain G L → L.getLast? = some a → G.Adj a b →
      AdjChain G (L ++ [b])
  | [], _, _, _, hlast, _ => by simp at hlast
  | [x], a, b, _, hlast, hab => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast; exact ⟨hab, trivial⟩
  | x :: y :: t, a, b, ⟨hxy, hch⟩, hlast, hab => by
    have hlast' : (y :: t).getLast? = some a := by simpa using hlast
    exact ⟨hxy, adjChain_concat (y :: t) a b hch hlast' hab⟩

lemma adjChain_mem_prefix {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (u y : Fin n),
      L.Nodup → L.head? = some u → AdjChain G L → y ∈ L →
      ∃ P : List (Fin n), P.Nodup ∧ P.head? = some u ∧ P.getLast? = some y ∧
        (∀ z ∈ P, z ∈ L) ∧ AdjChain G P
  | [], _, _, _, hhead, _, _ => by simp at hhead
  | [a], u, y, _, hhead, _, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.mem_singleton] at hy
    rw [← hhead, hy]
    exact ⟨[a], by simp, rfl, rfl, fun z hz => hz, trivial⟩
  | a :: b :: t, u, y, hnd, hhead, ⟨hab, hch⟩, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [← hhead]
    rcases List.mem_cons.mp hy with hya | hy'
    · rw [hya]; exact ⟨[a], by simp, rfl, rfl, fun z hz => by simp at hz; simp [hz], trivial⟩
    · rw [List.nodup_cons] at hnd
      obtain ⟨P', hPnd, hPhead, hPlast, hPsub, hPch⟩ :=
        adjChain_mem_prefix (b :: t) b y hnd.2 rfl hch hy'
      have ha_notP : a ∉ P' := fun h => hnd.1 (hPsub a h)
      cases P' with
      | nil => simp at hPhead
      | cons c P'' =>
        simp only [List.head?_cons, Option.some.injEq] at hPhead
        rw [hPhead] at hPnd hPlast hPsub hPch ha_notP
        refine ⟨a :: b :: P'', List.nodup_cons.mpr ⟨ha_notP, hPnd⟩, rfl, by simpa using hPlast, ?_,
          ⟨hab, hPch⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hPsub z hz')

lemma exists_simple_path_in {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u w : Fin n) (hu : u ∈ S) (hw : w ∈ S)
    (hconn : ∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = S → u ∈ A → w ∈ B →
      ¬ NoEdgesBetween G A B) :
    ∃ L : List (Fin n), L.Nodup ∧ L.head? = some u ∧ L.getLast? = some w ∧
      (∀ x ∈ L, x ∈ S) ∧ AdjChain G L := by
  let Reach (x : Fin n) : Prop :=
    ∃ L : List (Fin n), L.Nodup ∧ L.head? = some u ∧ L.getLast? = some x ∧
      (∀ z ∈ L, z ∈ S) ∧ AdjChain G L
  let A : Finset (Fin n) := S.filter Reach
  let B : Finset (Fin n) := S \ A
  have huA : u ∈ A := by
    rw [Finset.mem_filter]
    exact ⟨hu, [u], by simp, rfl, rfl, fun z hz => by simp at hz; exact hz ▸ hu, trivial⟩
  by_cases hwA : w ∈ A
  · rw [Finset.mem_filter] at hwA; exact hwA.2
  · exfalso
    have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨hw, hwA⟩
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hnotno := hconn A B hdisj hunion huA hwB
    unfold NoEdgesBetween at hnotno
    push Not at hnotno
    obtain ⟨a, haA, b, hbB, hab⟩ := hnotno
    rw [Finset.mem_filter] at haA
    rw [Finset.mem_sdiff] at hbB
    obtain ⟨L, hLnd, hLhead, hLlast, hLsub, hLch⟩ := haA.2
    have hb_notL : b ∉ L := fun hbL => by
      obtain ⟨P, hPnd, hPhead, hPlast, hPsub, hPch⟩ :=
        adjChain_mem_prefix L u b hLnd hLhead hLch hbL
      exact hbB.2 (Finset.mem_filter.mpr ⟨hbB.1, P, hPnd, hPhead, hPlast,
        fun z hz => hLsub z (hPsub z hz), hPch⟩)
    have hLne : L ≠ [] := fun h => by simp [h] at hLhead
    have hnd' : (L ++ [b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hLnd, by simp, fun x hx y hy hxy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy; exact hb_notL hx
    have hhead' : (L ++ [b]).head? = some u := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons c t => simpa using hLhead
    have hlast' : (L ++ [b]).getLast? = some b := by simp
    have hsub' : ∀ z ∈ L ++ [b], z ∈ S := fun z hz => by
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hLsub z hz
      · exact hbB.1
    have hch' : AdjChain G (L ++ [b]) := adjChain_concat L a b hLch hLlast hab
    exact hbB.2 (Finset.mem_filter.mpr ⟨hbB.1, L ++ [b], hnd', hhead', hlast', hsub', hch'⟩)

lemma internal_deg_ge2_of_path {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (x : Fin n),
      L.Nodup → AdjChain G L → x ∈ L → L.head? ≠ some x → L.getLast? ≠ some x →
      ∃ a b : Fin n, a ≠ b ∧ a ∈ L ∧ b ∈ L ∧ G.Adj x a ∧ G.Adj x b
  | [], _, _, _, hx, _, _ => by simp at hx
  | [a], x, _, _, hx, hhead, _ => by
    simp only [List.mem_singleton] at hx
    subst hx; exact absurd rfl hhead
  | a :: b :: t, x, hnd, ⟨hab, hch⟩, hx, hhead, hlast => by
    have hxa : x ≠ a := fun h => hhead (by simp [h])
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hxa
    · by_cases hxb : x = b
      · subst hxb
        cases t with
        | nil => exact absurd rfl hlast
        | cons c t' =>
          rw [List.nodup_cons] at hnd
          have hac : a ≠ c := fun h => hnd.1 (by simp [h])
          exact ⟨a, c, hac, by simp, by simp, hab.symm, hch.1⟩
      · rw [List.nodup_cons] at hnd
        have hhead' : (b :: t).head? ≠ some x := fun h => by
          have : b = x := by simpa using h
          exact hxb this.symm
        have hlast' : (b :: t).getLast? ≠ some x := by simpa using hlast
        obtain ⟨p, q, hpq, hp, hq, hxp, hxq⟩ :=
          internal_deg_ge2_of_path (b :: t) x hnd.2 hch hx' hhead' hlast'
        exact ⟨p, q, hpq, by simp [hp], by simp [hq], hxp, hxq⟩

lemma adjChain_getElem {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)), AdjChain G L →
      ∀ (i : ℕ) (h : i + 1 < L.length), G.Adj L[i] L[i + 1]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: t, ⟨hab, hch⟩, 0, _ => hab
  | a :: b :: t, ⟨_, hch⟩, i + 1, h => adjChain_getElem (b :: t) hch i (by simpa using h)

lemma adjChain_take {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (m : ℕ), AdjChain G L → AdjChain G (L.take m)
  | [], _, _ => by simp [AdjChain]
  | [a], m, _ => by cases m <;> simp [AdjChain]
  | a :: b :: t, 0, _ => by simp [AdjChain]
  | a :: b :: t, 1, _ => by simp [AdjChain]
  | a :: b :: t, m + 2, ⟨hab, hch⟩ => ⟨hab, adjChain_take (b :: t) (m + 1) hch⟩

lemma getElem_zero_of_head? {α : Type*} :
    ∀ (L : List α) (u : α) (h : 0 < L.length), L.head? = some u → L[0] = u
  | [], _, h, _ => by simp at h
  | a :: _, _, _, hu => by simpa using hu

lemma getElem_last_of_getLast? {α : Type*} :
    ∀ (L : List α) (w : α) (h : 0 < L.length), L.getLast? = some w → L[L.length - 1] = w
  | [], _, h, _ => by simp at h
  | [a], _, _, hw => by simpa using hw
  | _ :: b :: t, w, _, hw => by
    have h' : (b :: t).getLast? = some w := by simpa using hw
    simpa using getElem_last_of_getLast? (b :: t) w (by simp) h'

lemma hasCycle_of_simple_path {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)}
    (L : List (Fin n)) (hlen : L.length = k) (hk : 3 ≤ k)
    (hnodup : L.Nodup) (hch : AdjChain G L)
    (u w : Fin n) (hu : L.head? = some u) (hw : L.getLast? = some w)
    (hback : G.Adj w u) : HasCycle G k := by
  let f : Fin k → Fin n := fun i => L[i.val]'(by omega)
  have hf : Function.Injective f := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext this
  refine ⟨⟨f, hf⟩, fun i => ?_⟩
  dsimp only [Function.Embedding.coeFn_mk, f]
  have h1val : (1 : Fin k).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hi : i.val + 1 < k
  · have hsucc : (i + 1 : Fin k).val = i.val + 1 := by
      rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt hi
    simp only [hsucc]
    exact adjChain_getElem L hch i.val (by omega)
  · have hlast_i : i.val = k - 1 := by omega
    have hsucc : (i + 1 : Fin k).val = 0 := by
      rw [Fin.val_add, h1val, hlast_i, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hlast_i, hsucc]
    have h0 : L[0]'(by omega) = u := getElem_zero_of_head? L u (by omega) hu
    have hl : L[k - 1]'(by omega) = w := by
      have := getElem_last_of_getLast? L w (by omega) hw
      simpa [hlen] using this
    rw [h0, hl]
    exact hback

lemma hasCycle_ge4_of_list {n : ℕ} (hn7 : n ≤ 7) {G : SimpleGraph (Fin n)}
    (L : List (Fin n)) (hlen4 : 4 ≤ L.length)
    (hnodup : L.Nodup) (hch : AdjChain G L)
    (u w : Fin n) (hu : L.head? = some u) (hw : L.getLast? = some w)
    (hback : G.Adj w u) :
    HasCycle G 4 ∨ HasCycle G 5 ∨ HasCycle G 6 ∨ HasCycle G 7 := by
  have hle : L.length ≤ 7 := by
    have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    have h2 : L.toFinset.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have hcases : L.length = 4 ∨ L.length = 5 ∨ L.length = 6 ∨ L.length = 7 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback)
  · exact Or.inr (Or.inl (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback))
  · exact Or.inr (Or.inr (Or.inl (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback)))
  · exact Or.inr (Or.inr (Or.inr (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback)))

lemma exists_cycle_ge4_of_twinFree_minDeg2 {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v) :
    HasCycle G 4 ∨ HasCycle G 5 ∨ HasCycle G 6 ∨ HasCycle G 7 := by
  let IsSP (L : List (Fin n)) : Prop := L ≠ [] ∧ L.Nodup ∧ AdjChain G L
  let Slen : Finset ℕ := (Finset.range (n + 1)).filter fun k => ∃ L, L.length = k ∧ IsSP L
  have h3_mem : 3 ∈ Slen := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    let v0 : Fin n := ⟨0, by omega⟩
    have hv0_pos : 0 < (nbhd G v0).card := by have := hdeg v0; change 2 ≤ (nbhd G v0).card at this; omega
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp hv0_pos
    rw [mem_nbhd] at hv1
    have h01 : v0 ≠ v1 := G.ne_of_adj hv1
    have hsub : (nbhd G v1 \ {v0}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_singleton] at hle; change deg G v1 ≤ 1 at hle; have := hdeg v1; omega
    obtain ⟨v2, hv2⟩ := hsub
    simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hv2
    have h12 : v1 ≠ v2 := G.ne_of_adj hv2.1
    have h02 : v0 ≠ v2 := Ne.symm hv2.2
    refine ⟨[v0, v1, v2], rfl, by simp, ?_, hv1, hv2.1, trivial⟩
    simp [h01, h02, h12]
  have hS_ne : Slen.Nonempty := ⟨3, h3_mem⟩
  let m := Slen.max' hS_ne
  have hm_mem : m ∈ Slen := Finset.max'_mem Slen hS_ne
  have hm_ge3 : 3 ≤ m := Finset.le_max' Slen 3 h3_mem
  have hm_max : ∀ L : List (Fin n), IsSP L → L.length ≤ m := by
    intro L hL
    have hlen_le : L.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hL.2.1]
      exact (Finset.card_le_univ _).trans (by simp)
    exact Finset.le_max' Slen L.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L, rfl, hL⟩)
  rw [Finset.mem_filter] at hm_mem
  obtain ⟨L, hLlen, hLne, hLnd, hLch⟩ := hm_mem.2
  match hL : L with
  | [] => exact absurd rfl hLne
  | [_] => simp at hLlen; omega
  | [_, _] => simp at hLlen; omega
  | v0 :: v1 :: v2 :: rest =>
    subst hL
    have hv0_inL : ∀ z, G.Adj v0 z → z ∈ v0 :: v1 :: v2 :: rest := by
      intro z hz
      by_contra hnot
      have hsp : IsSP (z :: v0 :: v1 :: v2 :: rest) :=
        ⟨by simp, List.nodup_cons.mpr ⟨hnot, hLnd⟩, ⟨hz.symm, hLch⟩⟩
      have := hm_max _ hsp
      simp [hLlen] at this
    by_cases hrest : ∃ z ∈ rest, G.Adj v0 z
    · obtain ⟨z, hz_mem, hz_adj⟩ := hrest
      obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hz_mem
      let P := (v0 :: v1 :: v2 :: rest).take (j + 4)
      have hPlen : P.length = j + 4 := by simp [P]; omega
      have hPnd : P.Nodup := hLnd.sublist (List.take_sublist _ _)
      have hPch : AdjChain G P := adjChain_take _ _ hLch
      have hPhead : P.head? = some v0 := by simp [P]
      have hPlast : P.getLast? = some z := by
        have hPne : P ≠ [] := by intro h; simp [h] at hPlen
        rw [List.getLast?_eq_some_getLast hPne]
        congr 1
        rw [List.getLast_eq_getElem]
        simp only [P, List.getElem_take, hPlen]
        simpa using hzj
      exact hasCycle_ge4_of_list hn7 P (by omega) hPnd hPch v0 z hPhead hPlast hz_adj.symm
    · push Not at hrest
      have hnd1 : v0 ∉ v1 :: v2 :: rest ∧ (v1 :: v2 :: rest).Nodup := List.nodup_cons.mp hLnd
      have hnd2 : v1 ∉ v2 :: rest ∧ (v2 :: rest).Nodup := List.nodup_cons.mp hnd1.2
      have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h])
      have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
      have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
      have hnb0_sub : nbhd G v0 ⊆ {v1, v2} := by
        intro z hz
        rw [mem_nbhd] at hz
        have hm := hv0_inL z hz
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | rfl | hm
        · exact absurd hz G.irrefl
        · simp
        · simp
        · exact absurd hz (hrest z hm)
      have hnb0 : nbhd G v0 = {v1, v2} := by
        refine Finset.eq_of_subset_of_card_le hnb0_sub ?_
        rw [Finset.card_pair h12]; exact hdeg v0
      have e01 : G.Adj v0 v1 := hLch.1
      have e02 : G.Adj v0 v2 := mem_nbhd.mp (by rw [hnb0]; simp)
      have hex_u : ∃ u : Fin n, G.Adj v2 u ∧ u ≠ v0 ∧ u ≠ v1 := by
        by_contra hnone
        push Not at hnone
        have hnb2_sub : nbhd G v2 ⊆ {v0, v1} := by
          intro z hz; rw [mem_nbhd] at hz
          by_cases hz0 : z = v0
          · simp [hz0]
          · by_cases hz1 : z = v1
            · simp [hz1]
            · exact absurd (hnone z hz hz0) hz1
        have hnb2 : nbhd G v2 = {v0, v1} := by
          refine Finset.eq_of_subset_of_card_le hnb2_sub ?_
          rw [Finset.card_pair h01]; exact hdeg v2
        refine htw ⟨v0, v2, Or.inl ⟨h02, e02, fun w hw0 hw2 => ?_⟩⟩
        rw [← mem_nbhd, ← mem_nbhd, hnb0, hnb2]
        simp [hw0, hw2]
      obtain ⟨u, e2u, hu0, hu1⟩ := hex_u
      have hu2 : u ≠ v2 := (G.ne_of_adj e2u).symm
      have hv1_in : v1 ∈ Finset.univ.erase v2 := Finset.mem_erase.mpr ⟨h12, Finset.mem_univ v1⟩
      have hu_in : u ∈ Finset.univ.erase v2 := Finset.mem_erase.mpr ⟨hu2, Finset.mem_univ u⟩
      obtain ⟨P, hPnd, hPhead, hPlast, hPsub, hPch⟩ :=
        exists_simple_path_in G (Finset.univ.erase v2) v1 u hv1_in hu_in
          (fun A B hdisj hunion hv1A huB hno =>
            no_sep1_of_twinFree_minDeg2 hn7 G htw hdeg v2 A B ⟨v1, hv1A⟩ ⟨u, huB⟩ hdisj hunion hno)
      have hv2_notP : v2 ∉ P := fun h => by
        have := hPsub v2 h; simp at this
      have hv0_notP : v0 ∉ P := fun hv0P => by
        have hnh : P.head? ≠ some v0 := fun h => h01 (by rw [hPhead] at h; simpa using h.symm)
        have hnl : P.getLast? ≠ some v0 := fun h => hu0 (by rw [hPlast] at h; simpa using h)
        obtain ⟨a, b, hab, haP, hbP, h0a, h0b⟩ :=
          internal_deg_ge2_of_path P v0 hPnd hPch hv0P hnh hnl
        have ha_nb : a ∈ ({v1, v2} : Finset (Fin n)) := by rw [← hnb0]; exact mem_nbhd.mpr h0a
        have hb_nb : b ∈ ({v1, v2} : Finset (Fin n)) := by rw [← hnb0]; exact mem_nbhd.mpr h0b
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_nb hb_nb
        rcases ha_nb with rfl | rfl
        · rcases hb_nb with rfl | rfl
          · exact hab rfl
          · exact hv2_notP hbP
        · exact hv2_notP haP
      have hPlen2 : 2 ≤ P.length := by
        cases P with
        | nil => simp at hPhead
        | cons a t =>
          cases t with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hPhead
            simp only [List.getLast?_singleton, Option.some.injEq] at hPlast
            exact absurd (hPlast.symm.trans hPhead) hu1
          | cons _ _ => simp
      let C := v0 :: (P ++ [v2])
      have hPne : P ≠ [] := fun h => by simp [h] at hPhead
      have hCnd : C.Nodup := by
        rw [List.nodup_cons]
        refine ⟨by simp [hv0_notP, h02], ?_⟩
        rw [List.nodup_append]
        refine ⟨hPnd, by simp, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hv2_notP hx
      have hCch : AdjChain G C := by
        have hPv2 : AdjChain G (P ++ [v2]) := adjChain_concat P u v2 hPch hPlast e2u.symm
        change AdjChain G (v0 :: (P ++ [v2]))
        cases hPeq : P with
        | nil => exact absurd hPeq hPne
        | cons a t =>
          rw [hPeq] at hPhead hPv2
          simp only [List.head?_cons, Option.some.injEq] at hPhead
          rw [← hPhead] at e01
          exact ⟨e01, hPv2⟩
      have hChead : C.head? = some v0 := rfl
      have hClast : C.getLast? = some v2 := by
        have hCeq : C = (v0 :: P) ++ [v2] := rfl
        rw [hCeq, List.getLast?_concat]
      have hClen4 : 4 ≤ C.length := by simp [C]; omega
      exact hasCycle_ge4_of_list hn7 C hClen4 hCnd hCch v0 v2 hChead hClast e02.symm

-- ---- C5 and C4 elimination for twin-free minDeg >= 2 at n = 6, 7 ----

lemma c5_nonconsec_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (x : Fin n) (hsub : nbhd G x ⊆ Finset.univ.image f) (hdeg : 2 ≤ deg G x)
    (hnc : ∀ i : Fin 5, ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1)))) :
    ∃ s : Fin 5, G.Adj x (f s) ∧ G.Adj x (f (s + 2)) := by
  have hgt : 1 < (nbhd G x).card := by change 1 < deg G x; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub ha)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub hb)
  have hxa : G.Adj x (f i) := hi ▸ mem_nbhd.mp ha
  have hxb : G.Adj x (f j) := hj ▸ mem_nbhd.mp hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans (by rw [h]; exact hj))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 0)
  · exact ⟨0, hxa, hxb⟩
  · exact ⟨3, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 4)
  · exact absurd ⟨hxb, hxa⟩ (hnc 0)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 1)
  · exact ⟨1, hxa, hxb⟩
  · exact ⟨4, hxb, hxa⟩
  · exact ⟨0, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 1)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 2)
  · exact ⟨2, hxa, hxb⟩
  · exact ⟨3, hxa, hxb⟩
  · exact ⟨1, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 2)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 3)
  · exact absurd ⟨hxa, hxb⟩ (hnc 4)
  · exact ⟨4, hxa, hxb⟩
  · exact ⟨2, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 3)
  · exact absurd rfl hij

lemma c4_nonconsec_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (x : Fin n) (hsub : nbhd G x ⊆ Finset.univ.image f) (hdeg : 2 ≤ deg G x)
    (hnc : ∀ i : Fin 4, ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1)))) :
    nbhd G x = {f 0, f 2} ∨ nbhd G x = {f 1, f 3} := by
  have hgt : 1 < (nbhd G x).card := by change 1 < deg G x; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub ha)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub hb)
  have hxa : G.Adj x (f i) := hi ▸ mem_nbhd.mp ha
  have hxb : G.Adj x (f j) := hj ▸ mem_nbhd.mp hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans (by rw [h]; exact hj))
  have h02 : G.Adj x (f 0) → G.Adj x (f 2) → nbhd G x = {f 0, f 2} := fun h0 h2 => by
    ext w; simp only [mem_nbhd, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub (mem_nbhd.mpr hw))
      rw [← hk] at hw ⊢
      fin_cases k
      · exact Or.inl rfl
      · exact absurd ⟨h0, hw⟩ (hnc 0)
      · exact Or.inr rfl
      · exact absurd ⟨hw, h0⟩ (hnc 3)
    · rintro (rfl | rfl) <;> assumption
  have h13 : G.Adj x (f 1) → G.Adj x (f 3) → nbhd G x = {f 1, f 3} := fun h1 h3 => by
    ext w; simp only [mem_nbhd, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub (mem_nbhd.mpr hw))
      rw [← hk] at hw ⊢
      fin_cases k
      · exact absurd ⟨hw, h1⟩ (hnc 0)
      · exact Or.inl rfl
      · exact absurd ⟨h1, hw⟩ (hnc 1)
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> assumption
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 0)
  · exact Or.inl (h02 hxa hxb)
  · exact absurd ⟨hxb, hxa⟩ (hnc 3)
  · exact absurd ⟨hxb, hxa⟩ (hnc 0)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 1)
  · exact Or.inr (h13 hxa hxb)
  · exact Or.inl (h02 hxb hxa)
  · exact absurd ⟨hxb, hxa⟩ (hnc 1)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 2)
  · exact absurd ⟨hxa, hxb⟩ (hnc 3)
  · exact Or.inr (h13 hxb hxa)
  · exact absurd ⟨hxb, hxa⟩ (hnc 2)
  · exact absurd rfl hij

lemma c5_insert_C6 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 5, x ≠ f i) (i : Fin 5) (h1 : G.Adj x (f i)) (h2 : G.Adj x (f (i + 1))) :
    HasCycle G 6 := by
  have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have hi3 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
  have hi4 : (i + 3) + 1 = i + 4 := by fin_cases i <;> decide
  have hi5 : (i + 4) + 1 = i := by fin_cases i <;> decide
  refine mkCycle6 (f i) x (f (i + 1)) (f (i + 2)) (f (i + 3)) (f (i + 4)) ?_
    h1.symm h2 (by simpa [hi2] using hf (i + 1)) (by simpa [hi3] using hf (i + 2))
    (by simpa [hi4] using hf (i + 3)) (by simpa [hi5] using hf (i + 4))
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first
    | exact absurd hab.symm (hx _)
    | exact absurd hab (hx _)

lemma c5_chord_C6_13 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 5, x ≠ f i) (h0 : G.Adj x (f 0)) (h2 : G.Adj x (f 2)) (h13 : G.Adj (f 1) (f 3)) :
    HasCycle G 6 := by
  refine mkCycle6 (f 0) x (f 2) (f 1) (f 3) (f 4) ?_
    h0.symm h2 (hf 1).symm h13 (hf 3) (hf 4)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first | exact absurd hab.symm (hx _) | exact absurd hab (hx _)

lemma c5_chord_C6_14 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 5, x ≠ f i) (h0 : G.Adj x (f 0)) (h2 : G.Adj x (f 2)) (h14 : G.Adj (f 1) (f 4)) :
    HasCycle G 6 := by
  refine mkCycle6 (f 0) x (f 2) (f 3) (f 4) (f 1) ?_
    h0.symm h2 (hf 2) (hf 3) h14.symm (hf 0).symm
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first | exact absurd hab.symm (hx _) | exact absurd hab (hx _)

lemma no_C5_of_twinFree_minDeg2_6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (hc5 : HasCycle G 5) (hnc6 : ¬ HasCycle G 6) : False := by
  obtain ⟨f0, hf0⟩ := hc5
  have hcomp_card : (Finset.univ \ Finset.univ.image f0).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ f0.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hx_notC : ∀ i : Fin 5, x ≠ f0 i := fun i h => by
    have hm : x ∈ Finset.univ \ Finset.univ.image f0 := by rw [hx_eq]; simp
    rw [Finset.mem_sdiff] at hm
    exact hm.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have hx_sub : nbhd G x ⊆ Finset.univ.image f0 := fun w hw => by
    rw [mem_nbhd] at hw
    by_contra hnot
    have hm : w ∈ ({x} : Finset (Fin 6)) := by
      rw [← hx_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
    rw [Finset.mem_singleton] at hm
    exact absurd (hm ▸ hw) G.irrefl
  have hnc : ∀ i : Fin 5, ¬ (G.Adj x (f0 i) ∧ G.Adj x (f0 (i + 1))) := fun i ⟨h1, h2⟩ =>
    hnc6 (c5_insert_C6 f0 hf0 x hx_notC i h1 h2)
  obtain ⟨s, hs0, hs2⟩ := c5_nonconsec_neighbors f0 x hx_sub (hdeg x) hnc
  let f : Fin 5 ↪ Fin 6 :=
    ⟨fun i => f0 (i + s), fun a b h => by have := f0.injective h; exact add_right_cancel this⟩
  have hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => by
    change G.Adj (f0 (i + s)) (f0 (i + 1 + s))
    rw [add_right_comm]; exact hf0 (i + s)
  have hx_notC' : ∀ i : Fin 5, x ≠ f i := fun i => hx_notC (i + s)
  have h0 : G.Adj x (f 0) := by change G.Adj x (f0 (0 + s)); rw [zero_add]; exact hs0
  have h2 : G.Adj x (f 2) := by change G.Adj x (f0 (2 + s)); rw [add_comm]; exact hs2
  have hn1 : ¬ G.Adj x (f 1) := fun h1 => hnc6 (c5_insert_C6 f hf x hx_notC' 0 h0 h1)
  have hn3 : ¬ G.Adj x (f 3) := fun h3 => hnc6 (c5_insert_C6 f hf x hx_notC' 2 h2 h3)
  have hn4 : ¬ G.Adj x (f 4) := fun h4 => hnc6 (c5_insert_C6 f hf x hx_notC' 4 h4 h0)
  have hn13 : ¬ G.Adj (f 1) (f 3) := fun h => hnc6 (c5_chord_C6_13 f hf x hx_notC' h0 h2 h)
  have hn14 : ¬ G.Adj (f 1) (f 4) := fun h => hnc6 (c5_chord_C6_14 f hf x hx_notC' h0 h2 h)
  have hall : ∀ w : Fin 6, w = x ∨ ∃ i : Fin 5, w = f i := fun w => by
    by_cases hw : w ∈ Finset.univ.image f0
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
      exact Or.inr ⟨j - s, by change w = f0 (j - s + s); rw [sub_add_cancel, hj]⟩
    · have hm : w ∈ ({x} : Finset (Fin 6)) := by
        rw [← hx_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      exact Or.inl (Finset.mem_singleton.mp hm)
  refine htw ⟨x, f 1, Or.inr ⟨hx_notC' 1, hn1, fun w hwx hwf1 => ?_⟩⟩
  rcases hall w with rfl | ⟨k, rfl⟩
  · exact absurd rfl hwx
  · fin_cases k
    · exact ⟨fun _ => (hf 0).symm, fun _ => h0⟩
    · exact absurd rfl hwf1
    · exact ⟨fun _ => hf 1, fun _ => h2⟩
    · exact ⟨fun h => absurd h hn3, fun h => absurd h hn13⟩
    · exact ⟨fun h => absurd h hn4, fun h => absurd h hn14⟩

lemma no_C5_of_twinFree_minDeg2_7 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (hc5 : HasCycle G 5)
    (hnc6 : ¬ HasCycle G 6) (hnc7 : ¬ HasCycle G 7) : False := by
  obtain ⟨f0, hf0⟩ := hc5
  have hcomp_card : (Finset.univ \ Finset.univ.image f0).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ f0.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hcomp_card
  have hmemU : ∀ w ∈ ({x, y} : Finset (Fin 7)), ∀ i : Fin 5, w ≠ f0 i := fun w hw i h => by
    rw [← hUeq, Finset.mem_sdiff] at hw
    exact hw.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have hx_notC : ∀ i : Fin 5, x ≠ f0 i := hmemU x (by simp)
  have hy_notC : ∀ i : Fin 5, y ≠ f0 i := hmemU y (by simp)
  have hall0 : ∀ w : Fin 7, w = x ∨ w = y ∨ ∃ i : Fin 5, w = f0 i := fun w => by
    by_cases hw : w ∈ Finset.univ.image f0
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw; exact Or.inr (Or.inr ⟨j, hj.symm⟩)
    · have hm : w ∈ ({x, y} : Finset (Fin 7)) := by
        rw [← hUeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  have hnxy : ¬ G.Adj x y := by
    intro exy
    have hex_xC : ∃ s : Fin 5, G.Adj x (f0 s) := by
      have hsub : (nbhd G x \ {y}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp only [Finset.card_singleton] at hle; change deg G x ≤ 1 at hle; have := hdeg x; omega
      obtain ⟨w, hw⟩ := hsub
      simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hw
      rcases hall0 w with rfl | rfl | ⟨s, rfl⟩
      · exact absurd hw.1 G.irrefl
      · exact absurd rfl hw.2
      · exact ⟨s, hw.1⟩
    obtain ⟨s, hs⟩ := hex_xC
    let f : Fin 5 ↪ Fin 7 :=
      ⟨fun i => f0 (i + s), fun a b h => add_right_cancel (f0.injective h)⟩
    have hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => by
      change G.Adj (f0 (i + s)) (f0 (i + 1 + s))
      rw [add_right_comm]; exact hf0 (i + s)
    have hxC : ∀ i : Fin 5, x ≠ f i := fun i => hx_notC (i + s)
    have hyC : ∀ i : Fin 5, y ≠ f i := fun i => hy_notC (i + s)
    have ex0 : G.Adj x (f 0) := by change G.Adj x (f0 (0 + s)); rw [zero_add]; exact hs
    have hny1 : ¬ G.Adj y (f 1) := fun ey1 => hnc7 (mkCycle7 (f 0) x y (f 1) (f 2) (f 3) (f 4)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      ex0.symm exy ey1 (hf 1) (hf 2) (hf 3) (hf 4))
    have hny4 : ¬ G.Adj y (f 4) := fun ey4 => hnc7 (mkCycle7 (f 0) (f 1) (f 2) (f 3) (f 4) y x
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      (hf 0) (hf 1) (hf 2) (hf 3) ey4.symm exy.symm ex0)
    have hny2 : ¬ G.Adj y (f 2) := fun ey2 => hnc6 (mkCycle6 (f 0) x y (f 2) (f 3) (f 4)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      ex0.symm exy ey2 (hf 2) (hf 3) (hf 4))
    have hny3 : ¬ G.Adj y (f 3) := fun ey3 => hnc6 (mkCycle6 (f 0) (f 1) (f 2) (f 3) y x
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      (hf 0) (hf 1) (hf 2) ey3.symm exy.symm ex0)
    have ey0 : G.Adj y (f 0) := by
      have hsub : (nbhd G y \ {x}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp only [Finset.card_singleton] at hle; change deg G y ≤ 1 at hle; have := hdeg y; omega
      obtain ⟨w, hw⟩ := hsub
      simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hw
      rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
      · exact absurd rfl hw.2
      · exact absurd hw.1 G.irrefl
      · have hjs : f0 j = f (j - s) := by change f0 j = f0 (j - s + s); rw [sub_add_cancel]
        rw [hjs] at hw
        generalize j - s = k at hw
        fin_cases k
        · exact hw.1
        · exact absurd hw.1 hny1
        · exact absurd hw.1 hny2
        · exact absurd hw.1 hny3
        · exact absurd hw.1 hny4
    have hnx1 : ¬ G.Adj x (f 1) := fun ex1 => hnc6 (c5_insert_C6 f hf x hxC 0 ex0 ex1)
    have hnx4 : ¬ G.Adj x (f 4) := fun ex4 => hnc6 (c5_insert_C6 f hf x hxC 4 ex4 ex0)
    have hnx2 : ¬ G.Adj x (f 2) := fun ex2 => hnc6 (mkCycle6 (f 0) y x (f 2) (f 3) (f 4)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      ey0.symm exy.symm ex2 (hf 2) (hf 3) (hf 4))
    have hnx3 : ¬ G.Adj x (f 3) := fun ex3 => hnc6 (mkCycle6 (f 0) (f 1) (f 2) (f 3) x y
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      (hf 0) (hf 1) (hf 2) ex3.symm exy ey0)
    let A : Finset (Fin 7) := {x, y}
    let B : Finset (Fin 7) := {f 1, f 2, f 3, f 4}
    refine no_sep1_of_twinFree_minDeg2 (by omega) G htw hdeg (f 0) A B ⟨x, by simp [A]⟩
      ⟨f 1, by simp [B]⟩ ?_ ?_ ?_
    · rw [Finset.disjoint_left]; intro w hwA hwB
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hwA hwB
      rcases hwA with rfl | rfl <;> rcases hwB with h | h | h | h <;>
        first | exact hxC _ h | exact hyC _ h
    · ext w
      simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl | rfl | rfl))
        · exact hxC 0
        · exact hyC 0
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
      · intro hne
        rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · have hjs : f0 j = f (j - s) := by change f0 j = f0 (j - s + s); rw [sub_add_cancel]
          rw [hjs] at hne ⊢
          generalize j - s = k at hne ⊢
          fin_cases k
          · exact absurd rfl hne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · intro a ha b hb
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have hx_sub : nbhd G x ⊆ Finset.univ.image f0 := fun w hw => by
    rw [mem_nbhd] at hw
    rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
    · exact absurd hw G.irrefl
    · exact absurd hw hnxy
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hnc_x : ∀ i : Fin 5, ¬ (G.Adj x (f0 i) ∧ G.Adj x (f0 (i + 1))) := fun i ⟨h1, h2⟩ =>
    hnc6 (c5_insert_C6 f0 hf0 x hx_notC i h1 h2)
  obtain ⟨s, hs0, hs2⟩ := c5_nonconsec_neighbors f0 x hx_sub (hdeg x) hnc_x
  let f : Fin 5 ↪ Fin 7 :=
    ⟨fun i => f0 (i + s), fun a b h => add_right_cancel (f0.injective h)⟩
  have hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => by
    change G.Adj (f0 (i + s)) (f0 (i + 1 + s))
    rw [add_right_comm]; exact hf0 (i + s)
  have hxC : ∀ i : Fin 5, x ≠ f i := fun i => hx_notC (i + s)
  have hyC : ∀ i : Fin 5, y ≠ f i := fun i => hy_notC (i + s)
  have h0 : G.Adj x (f 0) := by change G.Adj x (f0 (0 + s)); rw [zero_add]; exact hs0
  have h2 : G.Adj x (f 2) := by change G.Adj x (f0 (2 + s)); rw [add_comm]; exact hs2
  have hn1 : ¬ G.Adj x (f 1) := fun h1 => hnc6 (c5_insert_C6 f hf x hxC 0 h0 h1)
  have hn3 : ¬ G.Adj x (f 3) := fun h3 => hnc6 (c5_insert_C6 f hf x hxC 2 h2 h3)
  have hn4 : ¬ G.Adj x (f 4) := fun h4 => hnc6 (c5_insert_C6 f hf x hxC 4 h4 h0)
  have hn13 : ¬ G.Adj (f 1) (f 3) := fun h => hnc6 (c5_chord_C6_13 f hf x hxC h0 h2 h)
  have hn14 : ¬ G.Adj (f 1) (f 4) := fun h => hnc6 (c5_chord_C6_14 f hf x hxC h0 h2 h)
  have hy_sub : nbhd G y ⊆ Finset.univ.image f := fun w hw => by
    rw [mem_nbhd] at hw
    rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
    · exact absurd hw.symm hnxy
    · exact absurd hw G.irrefl
    · exact Finset.mem_image.mpr ⟨j - s, Finset.mem_univ _, by change f0 (j - s + s) = f0 j; rw [sub_add_cancel]⟩
  have hnc_y : ∀ i : Fin 5, ¬ (G.Adj y (f i) ∧ G.Adj y (f (i + 1))) := fun i ⟨h1, h2⟩ =>
    hnc6 (c5_insert_C6 f hf y hyC i h1 h2)
  by_cases hy1 : G.Adj y (f 1)
  · have hny0 : ¬ G.Adj y (f 0) := fun h => hnc_y 0 ⟨h, hy1⟩
    have hny2 : ¬ G.Adj y (f 2) := fun h => hnc_y 1 ⟨hy1, h⟩
    have hy34 : G.Adj y (f 3) ∨ G.Adj y (f 4) := by
      have hsub : (nbhd G y \ {f 1}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp only [Finset.card_singleton] at hle; change deg G y ≤ 1 at hle; have := hdeg y; omega
      obtain ⟨w, hw⟩ := hsub
      simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hy_sub (mem_nbhd.mpr hw.1))
      fin_cases k
      · exact absurd hw.1 hny0
      · exact absurd rfl hw.2
      · exact absurd hw.1 hny2
      · exact Or.inl hw.1
      · exact Or.inr hw.1
    rcases hy34 with hy3 | hy4
    · exact hnc7 (mkCycle7 (f 0) x (f 2) (f 1) y (f 3) (f 4)
        (fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
            first | exact absurd hab hxy | exact absurd hab.symm hxy
                  | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                  | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
        h0.symm h2 (hf 1).symm hy1.symm hy3 (hf 3) (hf 4))
    · exact hnc7 (mkCycle7 (f 0) (f 1) y (f 4) (f 3) (f 2) x
        (fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
            first | exact absurd hab hxy | exact absurd hab.symm hxy
                  | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                  | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
        (hf 0) hy1.symm hy4 (hf 3).symm (hf 2).symm h2.symm h0)
  · refine htw ⟨x, f 1, Or.inr ⟨hxC 1, hn1, fun w hwx hwf1 => ?_⟩⟩
    rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
    · exact absurd rfl hwx
    · exact ⟨fun h => absurd h hnxy, fun h => absurd h.symm hy1⟩
    · have hjs : f0 j = f (j - s) := by change f0 j = f0 (j - s + s); rw [sub_add_cancel]
      rw [hjs] at hwf1 ⊢
      generalize j - s = k at hwf1 ⊢
      fin_cases k
      · exact ⟨fun _ => (hf 0).symm, fun _ => h0⟩
      · exact absurd rfl hwf1
      · exact ⟨fun _ => hf 1, fun _ => h2⟩
      · exact ⟨fun h => absurd h hn3, fun h => absurd h hn13⟩
      · exact ⟨fun h => absurd h hn4, fun h => absurd h hn14⟩

lemma c4_insert_C5 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 4, x ≠ f i) (i : Fin 4) (h1 : G.Adj x (f i)) (h2 : G.Adj x (f (i + 1))) :
    HasCycle G 5 := by
  have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have hi3 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
  have hi4 : (i + 3) + 1 = i := by fin_cases i <;> decide
  refine mkCycle5 (f i) x (f (i + 1)) (f (i + 2)) (f (i + 3)) ?_
    h1.symm h2 (by simpa [hi2] using hf (i + 1)) (by simpa [hi3] using hf (i + 2))
    (by simpa [hi4] using hf (i + 3))
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first
    | exact absurd hab.symm (hx _)
    | exact absurd hab (hx _)

lemma c4_edge_C56 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (p q : Fin n) (hpq : p ≠ q) (epq : G.Adj p q)
    (hpC : ∀ i : Fin 4, p ≠ f i) (hqC : ∀ i : Fin 4, q ≠ f i)
    (i j : Fin 4) (hij : i ≠ j) (hpi : G.Adj p (f i)) (hqj : G.Adj q (f j)) :
    HasCycle G 5 ∨ HasCycle G 6 := by
  have h1 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 1)) → HasCycle G 6 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle6 (f s) p q (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epq hqs (by simpa [hs2] using hf (s + 1)) (by simpa [hs3] using hf (s + 2))
      (by simpa [hs4] using hf (s + 3))
  have h2 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 2)) → HasCycle G 5 := fun s hps hqs => by
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle5 (f s) p q (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epq hqs (by simpa [hs3] using hf (s + 2)) (by simpa [hs4] using hf (s + 3))
  have h3 : ∀ s : Fin 4, G.Adj p (f (s + 1)) → G.Adj q (f s) → HasCycle G 6 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle6 (f s) q p (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hqs.symm epq.symm hps (by simpa [hs2] using hf (s + 1)) (by simpa [hs3] using hf (s + 2))
      (by simpa [hs4] using hf (s + 3))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inr (h1 0 hpi hqj)
  · exact Or.inl (h2 0 hpi hqj)
  · exact Or.inr (h3 3 hpi hqj)
  · exact Or.inr (h3 0 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 1 hpi hqj)
  · exact Or.inl (h2 1 hpi hqj)
  · exact Or.inl (h2 2 hpi hqj)
  · exact Or.inr (h3 1 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 2 hpi hqj)
  · exact Or.inr (h1 3 hpi hqj)
  · exact Or.inl (h2 3 hpi hqj)
  · exact Or.inr (h3 2 hpi hqj)
  · exact absurd rfl hij

lemma c4_path2_C67 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (p r q : Fin n) (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) (epr : G.Adj p r) (erq : G.Adj r q)
    (hpC : ∀ i : Fin 4, p ≠ f i) (hrC : ∀ i : Fin 4, r ≠ f i) (hqC : ∀ i : Fin 4, q ≠ f i)
    (i j : Fin 4) (hij : i ≠ j) (hpi : G.Adj p (f i)) (hqj : G.Adj q (f j)) :
    HasCycle G 6 ∨ HasCycle G 7 := by
  have h1 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 1)) → HasCycle G 7 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle7 (f s) p r q (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpr | exact absurd hab.symm hpr
                | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab hrq | exact absurd hab.symm hrq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hrC _) | exact absurd hab.symm (hrC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epr erq hqs (by simpa [hs2] using hf (s + 1)) (by simpa [hs3] using hf (s + 2))
      (by simpa [hs4] using hf (s + 3))
  have h2 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 2)) → HasCycle G 6 := fun s hps hqs => by
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle6 (f s) p r q (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpr | exact absurd hab.symm hpr
                | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab hrq | exact absurd hab.symm hrq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hrC _) | exact absurd hab.symm (hrC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epr erq hqs (by simpa [hs3] using hf (s + 2)) (by simpa [hs4] using hf (s + 3))
  have h3 : ∀ s : Fin 4, G.Adj p (f (s + 1)) → G.Adj q (f s) → HasCycle G 7 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle7 (f s) q r p (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpr | exact absurd hab.symm hpr
                | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab hrq | exact absurd hab.symm hrq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hrC _) | exact absurd hab.symm (hrC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hqs.symm erq.symm epr.symm hps (by simpa [hs2] using hf (s + 1))
      (by simpa [hs3] using hf (s + 2)) (by simpa [hs4] using hf (s + 3))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inr (h1 0 hpi hqj)
  · exact Or.inl (h2 0 hpi hqj)
  · exact Or.inr (h3 3 hpi hqj)
  · exact Or.inr (h3 0 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 1 hpi hqj)
  · exact Or.inl (h2 1 hpi hqj)
  · exact Or.inl (h2 2 hpi hqj)
  · exact Or.inr (h3 1 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 2 hpi hqj)
  · exact Or.inr (h1 3 hpi hqj)
  · exact Or.inl (h2 3 hpi hqj)
  · exact Or.inr (h3 2 hpi hqj)
  · exact absurd rfl hij

lemma c4_pair_outside_false {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (hnc5 : ¬ HasCycle G 5) (hnc6 : ¬ HasCycle G 6)
    (a b : Fin n) (hab : a ≠ b) (eab : G.Adj a b)
    (haC : ∀ i : Fin 4, a ≠ f i) (hbC : ∀ i : Fin 4, b ≠ f i)
    (hno_out : ∀ z, z ≠ a → z ≠ b → (∀ i : Fin 4, z ≠ f i) → ¬ G.Adj a z ∧ ¬ G.Adj b z) : False := by
  have hex_a : ∃ i : Fin 4, G.Adj a (f i) := by
    have hsub : (nbhd G a \ {b}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_singleton] at hle; change deg G a ≤ 1 at hle; have := hdeg a; omega
    obtain ⟨w, hw⟩ := hsub
    simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hw
    by_contra hnone; push Not at hnone
    exact (hno_out w (G.ne_of_adj hw.1).symm hw.2 (fun i h => hnone i (h ▸ hw.1))).1 hw.1
  have hex_b : ∃ j : Fin 4, G.Adj b (f j) := by
    have hsub : (nbhd G b \ {a}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_singleton] at hle; change deg G b ≤ 1 at hle; have := hdeg b; omega
    obtain ⟨w, hw⟩ := hsub
    simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hw
    by_contra hnone; push Not at hnone
    exact (hno_out w hw.2 (G.ne_of_adj hw.1).symm (fun i h => hnone i (h ▸ hw.1))).2 hw.1
  obtain ⟨i0, hi0⟩ := hex_a
  obtain ⟨j0, hj0⟩ := hex_b
  have heq : i0 = j0 := by
    by_contra hne
    rcases c4_edge_C56 f hf a b hab eab haC hbC i0 j0 hne hi0 hj0 with hc5 | hc6
    · exact hnc5 hc5
    · exact hnc6 hc6
  subst heq
  have ha_only : ∀ j : Fin 4, j ≠ i0 → ¬ G.Adj a (f j) := fun j hj hadj => by
    rcases c4_edge_C56 f hf a b hab eab haC hbC j i0 hj hadj hj0 with hc5 | hc6
    · exact hnc5 hc5
    · exact hnc6 hc6
  have hb_only : ∀ j : Fin 4, j ≠ i0 → ¬ G.Adj b (f j) := fun j hj hadj => by
    rcases c4_edge_C56 f hf a b hab eab haC hbC i0 j hj.symm hi0 hadj with hc5 | hc6
    · exact hnc5 hc5
    · exact hnc6 hc6
  refine htw ⟨a, b, Or.inl ⟨hab, eab, fun w hwa hwb => ?_⟩⟩
  by_cases hwC : ∃ j : Fin 4, w = f j
  · obtain ⟨j, rfl⟩ := hwC
    by_cases hj : j = i0
    · rw [hj]; exact ⟨fun _ => hj0, fun _ => hi0⟩
    · exact ⟨fun h => absurd h (ha_only j hj), fun h => absurd h (hb_only j hj)⟩
  · push Not at hwC
    have := hno_out w hwa hwb hwC
    exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩

lemma c4_triple_outside_false {n : ℕ} (hn7 : n ≤ 7) (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (hnc5 : ¬ HasCycle G 5) (hnc6 : ¬ HasCycle G 6) (hnc7 : ¬ HasCycle G 7)
    (p r q : Fin n) (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) (epr : G.Adj p r) (erq : G.Adj r q)
    (hUeq : Finset.univ \ Finset.univ.image f = {p, r, q}) : False := by
  let C : Finset (Fin n) := Finset.univ.image f
  let U : Finset (Fin n) := Finset.univ \ C
  have hUeq' : U = {p, r, q} := hUeq
  have hU3 : U.card = 3 := by
    rw [hUeq', Finset.card_insert_of_notMem (by simp [hpr, hpq]), Finset.card_pair hrq]
  have hpU : p ∈ U := by rw [hUeq']; simp
  have hrU : r ∈ U := by rw [hUeq']; simp
  have hqU : q ∈ U := by rw [hUeq']; simp
  have hnotC : ∀ u ∈ U, ∀ i : Fin 4, u ≠ f i := fun u hu i h => by
    rw [Finset.mem_sdiff] at hu
    exact hu.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have hno_two_att : ∀ x y : Fin n, x ∈ U → y ∈ U → x ≠ y →
      ∀ i j : Fin 4, i ≠ j → G.Adj x (f i) → G.Adj y (f j) → False := by
    intro x y hxU hyU hxy i j hij hxi hyj
    by_cases exy : G.Adj x y
    · rcases c4_edge_C56 f hf x y hxy exy (hnotC x hxU) (hnotC y hyU) i j hij hxi hyj with h | h
      · exact hnc5 h
      · exact hnc6 h
    · have hx3 : x = p ∨ x = r ∨ x = q := by
        rw [hUeq'] at hxU; simpa only [Finset.mem_insert, Finset.mem_singleton] using hxU
      have hy3 : y = p ∨ y = r ∨ y = q := by
        rw [hUeq'] at hyU; simpa only [Finset.mem_insert, Finset.mem_singleton] using hyU
      rcases hx3 with hx | hx | hx <;> rcases hy3 with hy | hy | hy
      · exact hxy (hx.trans hy.symm)
      · exact exy (by rw [hx, hy]; exact epr)
      · rcases c4_path2_C67 f hf p r q hpr hpq hrq epr erq (hnotC p hpU) (hnotC r hrU)
          (hnotC q hqU) i j hij (hx ▸ hxi) (hy ▸ hyj) with h | h
        · exact hnc6 h
        · exact hnc7 h
      · exact exy (by rw [hx, hy]; exact epr.symm)
      · exact hxy (hx.trans hy.symm)
      · exact exy (by rw [hx, hy]; exact erq)
      · rcases c4_path2_C67 f hf q r p hrq.symm hpq.symm hpr.symm erq.symm epr.symm
          (hnotC q hqU) (hnotC r hrU) (hnotC p hpU) i j hij (hx ▸ hxi) (hy ▸ hyj) with h | h
        · exact hnc6 h
        · exact hnc7 h
      · exact exy (by rw [hx, hy]; exact erq.symm)
      · exact hxy (hx.trans hy.symm)
  by_cases hexC : ∃ x ∈ U, ∃ i : Fin 4, G.Adj x (f i)
  · obtain ⟨x0, hx0U, i0, hx0i⟩ := hexC
    by_cases hother_C : ∃ y ∈ U, ∃ j : Fin 4, j ≠ i0 ∧ G.Adj y (f j)
    · obtain ⟨y0, hy0U, j0, hj0, hy0j⟩ := hother_C
      by_cases hxy0 : x0 = y0
      · rw [← hxy0] at hy0j
        by_cases hrest_C : ∃ z ∈ U, z ≠ x0 ∧ ∃ k : Fin 4, G.Adj z (f k)
        · obtain ⟨z0, hz0U, hzx, k0, hz0k⟩ := hrest_C
          by_cases hk : k0 = i0
          · rw [hk] at hz0k; exact hno_two_att x0 z0 hx0U hz0U hzx.symm j0 i0 hj0 hy0j hz0k
          · exact hno_two_att x0 z0 hx0U hz0U hzx.symm i0 k0 (Ne.symm hk) hx0i hz0k
        · push Not at hrest_C
          have hcard2 : (U.erase x0).card = 2 := by rw [Finset.card_erase_of_mem hx0U, hU3]
          obtain ⟨u1, u2, hu12, hU2eq⟩ := Finset.card_eq_two.mp hcard2
          have hu1m : u1 ∈ U.erase x0 := by rw [hU2eq]; simp
          have hu2m : u2 ∈ U.erase x0 := by rw [hU2eq]; simp
          rw [Finset.mem_erase] at hu1m hu2m
          have hUe : U = {x0, u1, u2} := by rw [← Finset.insert_erase hx0U, hU2eq]
          have hnb_sub : ∀ u ∈ ({u1, u2} : Finset (Fin n)), nbhd G u ⊆ U.erase u := fun u hu w hw => by
            rw [mem_nbhd] at hw
            rw [Finset.mem_erase]
            refine ⟨(G.ne_of_adj hw).symm, ?_⟩
            by_contra hwC
            have hm : w ∈ C := by
              have : w ∉ Finset.univ \ C := hwC
              simp at this; exact this
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu1 | hu2
            · rw [hu1] at hw; exact hrest_C u1 hu1m.2 hu1m.1 k hw
            · rw [hu2] at hw; exact hrest_C u2 hu2m.2 hu2m.1 k hw
          have hnb1 : nbhd G u1 = {x0, u2} := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro w hw
              have hm := hnb_sub u1 (by simp) hw
              rw [hUe] at hm
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with ⟨hne, h | h | h⟩
              · exact Or.inl h
              · exact absurd h hne
              · exact Or.inr h
            · rw [Finset.card_pair hu2m.1.symm]; exact hdeg u1
          have hnb2 : nbhd G u2 = {x0, u1} := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro w hw
              have hm := hnb_sub u2 (by simp) hw
              rw [hUe] at hm
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with ⟨hne, h | h | h⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h hne
            · rw [Finset.card_pair hu1m.1.symm]; exact hdeg u2
          have eu12 : G.Adj u1 u2 := mem_nbhd.mp (by rw [hnb1]; simp)
          refine htw ⟨u1, u2, Or.inl ⟨hu12, eu12, fun w hw1 hw2 => ?_⟩⟩
          rw [← mem_nbhd, ← mem_nbhd, hnb1, hnb2]
          simp [hw1, hw2]
      · exact hno_two_att x0 y0 hx0U hy0U hxy0 i0 j0 (Ne.symm hj0) hx0i hy0j
    · push Not at hother_C
      refine no_sep1_of_twinFree_minDeg2 hn7 G htw hdeg (f i0) U (C.erase (f i0))
        ⟨p, hpU⟩ ⟨f (i0 + 1), Finset.mem_erase.mpr ⟨f.injective.ne (by fin_cases i0 <;> decide),
          Finset.mem_image.mpr ⟨i0 + 1, Finset.mem_univ _, rfl⟩⟩⟩ ?_ ?_ ?_
      · rw [Finset.disjoint_left]; intro w hwU hwC
        exact (Finset.mem_sdiff.mp hwU).2 (Finset.mem_of_mem_erase hwC)
      · ext w
        simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro (hnotC | ⟨hne, _⟩)
          · exact fun heq => hnotC (heq ▸ Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
          · exact hne
        · intro hne
          by_cases hwC : w ∈ C
          · exact Or.inr ⟨hne, hwC⟩
          · exact Or.inl hwC
      · intro u hu w hw
        rw [Finset.mem_erase] at hw
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw.2
        have hji : j ≠ i0 := fun h => hw.1 (by rw [h])
        exact hother_C u hu j hji
  · push Not at hexC
    refine no_sep0_of_twinFree_minDeg2 hn7 G htw hdeg U C ⟨p, hpU⟩
      ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      Finset.sdiff_disjoint (Finset.sdiff_union_of_subset (Finset.subset_univ C)) ?_
    intro u hu w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact hexC u hu i

lemma no_C4_of_twinFree_minDeg2 {n : ℕ} (hn6 : 6 ≤ n) (hn7 : n ≤ 7)
    (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v)
    (hc4 : HasCycle G 4) (hnc5 : ¬ HasCycle G 5) (hnc6 : ¬ HasCycle G 6)
    (hnc7 : ¬ HasCycle G 7) : False := by
  obtain ⟨f, hf⟩ := hc4
  let C : Finset (Fin n) := Finset.univ.image f
  let U : Finset (Fin n) := Finset.univ \ C
  have hCcard : C.card = 4 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hUcard : U.card = n - 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCcard]
  have hnotC : ∀ u ∈ U, ∀ i : Fin 4, u ≠ f i := fun u hu i h => by
    rw [Finset.mem_sdiff] at hu
    exact hu.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have hU_indep : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b := by
    intro a haU b hbU eab
    have hab : a ≠ b := G.ne_of_adj eab
    have hU23 : U.card = 2 ∨ U.card = 3 := by omega
    rcases hU23 with hU2 | hU3
    · have hUab : U = {a, b} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab]; omega)
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      refine c4_pair_outside_false G htw hdeg f hf hnc5 hnc6 a b hab eab
        (hnotC a haU) (hnotC b hbU) (fun z hza hzb hzC => ?_)
      exfalso
      have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hzC i hi.symm⟩
      rw [hUab] at hzU; simp [hza, hzb] at hzU
    · have hU_rem : (U \ ({a, b} : Finset (Fin n))).card = 1 := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hU3, Finset.card_pair hab]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hU_rem
      have hd_mem : d ∈ U \ ({a, b} : Finset (Fin n)) := by rw [hd_eq]; simp
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_mem
      obtain ⟨hdU, hda', hdb'⟩ := hd_mem
      have hda : d ≠ a := hda'
      have hdb : d ≠ b := hdb'
      have hUabd : U = {a, b, d} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hab, hda.symm]), Finset.card_pair hdb.symm]; omega
      by_cases ead : G.Adj a d
      · exact c4_triple_outside_false hn7 G htw hdeg f hf hnc5 hnc6 hnc7 d a b hda hdb hab
          ead.symm eab (by change U = {d, a, b}; rw [hUabd]; ext w; simp; tauto)
      · by_cases ebd : G.Adj b d
        · exact c4_triple_outside_false hn7 G htw hdeg f hf hnc5 hnc6 hnc7 a b d hab hda.symm
            hdb.symm eab ebd hUabd
        · exact c4_pair_outside_false G htw hdeg f hf hnc5 hnc6 a b hab eab
            (hnotC a haU) (hnotC b hbU) (fun z hza hzb hzC => by
              have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hzC i hi.symm⟩
              rw [hUabd] at hzU
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
              rcases hzU with rfl | rfl | rfl
              · exact absurd rfl hza
              · exact absurd rfl hzb
              · exact ⟨ead, ebd⟩)
  have hU_gt1 : 1 < U.card := by omega
  obtain ⟨x, hxU, y, hyU, hxy⟩ := Finset.one_lt_card.mp hU_gt1
  have hsub_C : ∀ u ∈ U, nbhd G u ⊆ C := fun u hu w hw => by
    rw [mem_nbhd] at hw
    by_contra hnot
    have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
    exact hU_indep u hu w hwU hw
  have hnc_u : ∀ u ∈ U, ∀ i : Fin 4, ¬ (G.Adj u (f i) ∧ G.Adj u (f (i + 1))) :=
    fun u hu i ⟨h1, h2⟩ => hnc5 (c4_insert_C5 f hf u (hnotC u hu) i h1 h2)
  have hnbx := c4_nonconsec_neighbors f x (hsub_C x hxU) (hdeg x) (hnc_u x hxU)
  have hnby := c4_nonconsec_neighbors f y (hsub_C y hyU) (hdeg y) (hnc_u y hyU)
  have hcross_C6 : ∀ p q : Fin n, p ∈ U → q ∈ U → p ≠ q →
      nbhd G p = {f 0, f 2} → nbhd G q = {f 1, f 3} → False := fun p q hpU hqU hpq hnp hnq => by
    have ep0 : G.Adj p (f 0) := mem_nbhd.mp (by rw [hnp]; simp)
    have ep2 : G.Adj p (f 2) := mem_nbhd.mp (by rw [hnp]; simp)
    have eq1 : G.Adj q (f 1) := mem_nbhd.mp (by rw [hnq]; simp)
    have eq3 : G.Adj q (f 3) := mem_nbhd.mp (by rw [hnq]; simp)
    exact hnc6 (mkCycle6 (f 0) p (f 2) (f 1) q (f 3)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hnotC p hpU _) | exact absurd hab.symm (hnotC p hpU _)
                | exact absurd hab (hnotC q hqU _) | exact absurd hab.symm (hnotC q hqU _))
      ep0.symm ep2 (hf 1).symm eq1.symm eq3 (hf 3))
  rcases hnbx with hx02 | hx13 <;> rcases hnby with hy02 | hy13
  · refine htw ⟨x, y, Or.inr ⟨hxy, hU_indep x hxU y hyU, fun w _ _ => ?_⟩⟩
    rw [← mem_nbhd, ← mem_nbhd, hx02, hy02]
  · exact hcross_C6 x y hxU hyU hxy hx02 hy13
  · exact hcross_C6 y x hyU hxU hxy.symm hy02 hx13
  · refine htw ⟨x, y, Or.inr ⟨hxy, hU_indep x hxU y hyU, fun w _ _ => ?_⟩⟩
    rw [← mem_nbhd, ← mem_nbhd, hx13, hy13]

lemma twinFree_minDeg2_C6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) : HasCycle G 6 := by
  by_contra hnc6
  have hnc7 : ¬ HasCycle G 7 := fun ⟨f, _⟩ => by
    have := Fintype.card_le_of_injective f f.injective
    simp at this
  rcases exists_cycle_ge4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg with
    hc4 | hc5 | hc6 | hc7
  · by_cases hc5' : HasCycle G 5
    · exact no_C5_of_twinFree_minDeg2_6 G htw hdeg hc5' hnc6
    · exact no_C4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg hc4 hc5' hnc6 hnc7
  · exact no_C5_of_twinFree_minDeg2_6 G htw hdeg hc5 hnc6
  · exact hnc6 hc6
  · exact hnc7 hc7

lemma twinFree_minDeg2_C67 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) : HasCycle G 6 ∨ HasCycle G 7 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hnc6, hnc7⟩ := hnone
  rcases exists_cycle_ge4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg with
    hc4 | hc5 | hc6 | hc7
  · by_cases hc5' : HasCycle G 5
    · exact no_C5_of_twinFree_minDeg2_7 G htw hdeg hc5' hnc6 hnc7
    · exact no_C4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg hc4 hc5' hnc6 hnc7
  · exact no_C5_of_twinFree_minDeg2_7 G htw hdeg hc5 hnc6 hnc7
  · exact hnc6 hc6
  · exact hnc7 hc7

-- ---- Dense-Cycle Corollaries for n = 6 and n = 7 ----

def HasTwoTwins {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b c d : Fin n, IsTwin G a b ∧ IsTwin G c d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

lemma hasTwoTwins_compl {n : ℕ} {G : SimpleGraph (Fin n)} :
    HasTwoTwins Gᶜ ↔ HasTwoTwins G := by
  simp only [HasTwoTwins, isTwin_compl]

def hasTwoTwinsB {n : ℕ} (a : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun u => (List.finRange n).any fun v =>
    Nat.ble (u.val + 1) v.val && isTwinB a u v &&
    (List.finRange n).any fun c => (List.finRange n).any fun d =>
      Nat.ble (c.val + 1) d.val && (Nat.ble (u.val + 1) c.val || (u == c && Nat.ble (v.val + 1) d.val)) && isTwinB a c d

lemma hasTwoTwins_of_bool_equiv {n : ℕ} {H : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (φ : Fin n ≃ Fin n) (hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true)
    (h : hasTwoTwinsB a = true) : HasTwoTwins H := by
  have htw : ∀ {u v : Fin n}, isTwinB a u v = true → IsTwin H (φ u) (φ v) := fun {u v} ht => by
    simp only [isTwinB, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
      Bool.or_eq_true, beq_iff_eq, forall_const] at ht
    have hcomm : ∀ w, w ≠ φ u → w ≠ φ v → (H.Adj (φ u) w ↔ H.Adj (φ v) w) := fun w hwu hwv => by
      have hw1 : φ.symm w ≠ u := fun h => hwu (by rw [← h, φ.apply_symm_apply])
      have hw2 : φ.symm w ≠ v := fun h => hwv (by rw [← h, φ.apply_symm_apply])
      rcases ht.2 (φ.symm w) with (h | h) | h
      · exact absurd h hw1
      · exact absurd h hw2
      · rw [← φ.apply_symm_apply w, hH, hH, h]
    by_cases huv : H.Adj (φ u) (φ v)
    · exact Or.inl ⟨φ.injective.ne ht.1, huv, hcomm⟩
    · exact Or.inr ⟨φ.injective.ne ht.1, huv, hcomm⟩
  simp only [hasTwoTwinsB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨u, v, ⟨huv_lt, huv_tw⟩, c, d, ⟨hcd_lt, hord⟩, hcd_tw⟩ := h
  refine ⟨φ u, φ v, φ c, φ d, htw huv_tw, htw hcd_tw, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have huc := φ.injective h1; have hvd := φ.injective h2
    rcases hord with hlt | ⟨_, hlt⟩ <;> omega
  · have hud := φ.injective h1; have hvc := φ.injective h2
    omega

lemma deg_eq_sum_bool {n : ℕ} {H : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (φ : Fin n ≃ Fin n) (hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true) (i : Fin n) :
    deg H (φ i) = ∑ j : Fin n, (a i j).toNat := by
  have h1 : deg H (φ i) = (Finset.univ.filter fun j : Fin n => a i j = true).card := by
    change (Finset.univ.filter fun w : Fin n => H.Adj (φ i) w).card = _
    refine Finset.card_bij (fun w _ => φ.symm w) (fun w hw => ?_) (fun _ _ _ _ h => φ.symm.injective h) (fun j hj => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact (hH i (φ.symm w)).mp (by rwa [φ.apply_symm_apply])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨φ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH i j).mpr hj⟩, φ.symm_apply_apply j⟩
  rw [h1, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases a i j <;> rfl

lemma adj5_le2_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (!(Nat.ble (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat +
      b5.toNat + b6.toNat + b7.toNat + b8.toNat + b9.toNat) 2) ||
      hasTwoTwinsB (adj5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) = true := by decide

lemma n5_edges_le_2_two_twins (K : SimpleGraph (Fin 5)) (he : edgeCount K ≤ 2) :
    HasTwoTwins K := by
  let a := adj5 (decide (K.Adj 0 1)) (decide (K.Adj 0 2)) (decide (K.Adj 0 3)) (decide (K.Adj 0 4))
    (decide (K.Adj 1 2)) (decide (K.Adj 1 3)) (decide (K.Adj 1 4))
    (decide (K.Adj 2 3)) (decide (K.Adj 2 4)) (decide (K.Adj 3 4))
  have hK : ∀ i j, K.Adj i j ↔ a i j = true := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [a, adj5] <;> exact K.adj_comm _ _
  have hsum : edgeCount K = (decide (K.Adj 0 1)).toNat + (decide (K.Adj 0 2)).toNat +
      (decide (K.Adj 0 3)).toNat + (decide (K.Adj 0 4)).toNat +
      (decide (K.Adj 1 2)).toNat + (decide (K.Adj 1 3)).toNat +
      (decide (K.Adj 1 4)).toNat + (decide (K.Adj 2 3)).toNat +
      (decide (K.Adj 2 4)).toNat + (decide (K.Adj 3 4)).toNat := by
    have hto : ∀ P : Prop, [Decidable P] → (if P then 1 else 0) = (decide P).toNat := fun P _ => by
      by_cases h : P <;> simp [h]
    have hF : (decide False).toNat = 0 := by simp
    change (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ K.Adj p.1 p.2).card = _
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_five, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      Nat.reduceLT, true_and, false_and, hto, hF]
    ring
  have hok := adj5_le2_ok (decide (K.Adj 0 1)) (decide (K.Adj 0 2)) (decide (K.Adj 0 3)) (decide (K.Adj 0 4))
    (decide (K.Adj 1 2)) (decide (K.Adj 1 3)) (decide (K.Adj 1 4))
    (decide (K.Adj 2 3)) (decide (K.Adj 2 4)) (decide (K.Adj 3 4))
  have hble : Nat.ble ((decide (K.Adj 0 1)).toNat + (decide (K.Adj 0 2)).toNat +
      (decide (K.Adj 0 3)).toNat + (decide (K.Adj 0 4)).toNat +
      (decide (K.Adj 1 2)).toNat + (decide (K.Adj 1 3)).toNat +
      (decide (K.Adj 1 4)).toNat + (decide (K.Adj 2 3)).toNat +
      (decide (K.Adj 2 4)).toNat + (decide (K.Adj 3 4)).toNat) 2 = true :=
    Nat.ble_eq.mpr (hsum ▸ he)
  rw [hble] at hok
  simp only [Bool.not_true, Bool.false_or] at hok
  exact hasTwoTwins_of_bool_equiv (Equiv.refl (Fin 5)) hK hok

lemma n6_dense_C6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G) (he : 9 ≤ edgeCount G) :
    HasCycle G 6 := by
  by_cases hdeg2 : ∀ v : Fin 6, 2 ≤ deg G v
  · exact twinFree_minDeg2_C6 G htw hdeg2
  · exfalso
    push Not at hdeg2
    obtain ⟨v, hv⟩ := hdeg2
    have hdel_e := edgeCount_delVert G v
    have h5_e : 8 ≤ edgeCount (delVert G v) := by omega
    have h5_ec : edgeCount (delVert G v)ᶜ ≤ 2 := by
      have hsum := edgeCount_add_compl (delVert G v)
      have h10 : 5 * (5 - 1) / 2 = 10 := rfl
      rw [h10] at hsum; omega
    obtain ⟨a, b, c, d, hab, hcd, hdiff⟩ := hasTwoTwins_compl.mp (n5_edges_le_2_two_twins _ h5_ec)
    have hdeg1 : ∀ x y, G.Adj v x → G.Adj v y → x = y := fun x y hx hy => by
      by_contra hxy
      have hsub : ({x, y} : Finset (Fin 6)) ⊆ nbhd G v := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_nbhd]; rcases hz with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at hc
      change 2 ≤ deg G v at hc; omega
    exact htw (twin_killing G v hdeg1 a b c d hab hcd hdiff)

lemma ore_C6_aux : ∀ k : ℕ, ∀ H : SimpleGraph (Fin 6), edgeCount Hᶜ = k →
    (∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → 6 ≤ deg H x + deg H y) → HasCycle H 6 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H hk hore
    by_cases hk0 : k = 0
    · have hall : ∀ x y : Fin 6, x ≠ y → H.Adj x y := fun x y hxy => by
        by_contra hn
        have hemp : edgeSet Hᶜ = ∅ := Finset.card_eq_zero.mp (hk.trans hk0)
        rcases lt_trichotomy x y with hlt | heq | hgt
        · have hm : (x, y) ∈ edgeSet Hᶜ := mem_edgeSet.mpr ⟨hlt, hxy, hn⟩
          rw [hemp] at hm; simp at hm
        · exact hxy heq
        · have hm : (y, x) ∈ edgeSet Hᶜ := mem_edgeSet.mpr ⟨hgt, hxy.symm, not_adj_symm hn⟩
          rw [hemp] at hm; simp at hm
      exact mkCycle6 0 1 2 3 4 5 (by decide)
        (hall 0 1 (by decide)) (hall 1 2 (by decide)) (hall 2 3 (by decide))
        (hall 3 4 (by decide)) (hall 4 5 (by decide)) (hall 5 0 (by decide))
    · have hne : (edgeSet Hᶜ).Nonempty := Finset.card_pos.mp (by change 0 < edgeCount Hᶜ; omega)
      obtain ⟨⟨x, y⟩, hxy_mem⟩ := hne
      rw [mem_edgeSet] at hxy_mem
      obtain ⟨hxylt, hxy_ne, hnxy⟩ := hxy_mem
      let H' : SimpleGraph (Fin 6) :=
        { Adj := fun a b => H.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
          symm := ⟨fun a b h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun a h => by
            rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact H.irrefl h
            · exact hxy_ne h
            · exact hxy_ne h.symm⟩ }
      have hdeg_le : ∀ v : Fin 6, deg H v ≤ deg H' v := fun v =>
        Finset.card_le_card fun w hw => mem_nbhd.mpr (Or.inl (mem_nbhd.mp hw))
      have heset' : edgeSet H'ᶜ = (edgeSet Hᶜ).erase (x, y) := by
        ext ⟨a, b⟩
        simp only [mem_edgeSet, Finset.mem_erase, SimpleGraph.compl_adj, H', not_or, not_and]
        constructor
        · rintro ⟨hlt, hne', hnH, h1, _⟩
          refine ⟨fun heq => ?_, hlt, hne', hnH⟩
          have ha : a = x := congrArg Prod.fst heq
          have hb : b = y := congrArg Prod.snd heq
          exact h1 ha hb
        · rintro ⟨hne_pair, hlt, hne', hnH⟩
          refine ⟨hlt, hne', hnH, fun ha hb => hne_pair (Prod.ext ha hb), fun ha hb => ?_⟩
          exact lt_asymm hxylt (ha ▸ hb ▸ hlt)
      have hk' : edgeCount H'ᶜ = k - 1 := by
        change (edgeSet H'ᶜ).card = k - 1
        have hmem_xy : (x, y) ∈ edgeSet Hᶜ := (mem_edgeSet (G := Hᶜ)).mpr ⟨hxylt, hxy_ne, hnxy⟩
        rw [heset', Finset.card_erase_of_mem hmem_xy]
        change edgeCount Hᶜ - 1 = k - 1; omega
      have hore' : ∀ a b : Fin 6, a ≠ b → ¬ H'.Adj a b → 6 ≤ deg H' a + deg H' b := fun a b hab hn => by
        have hnH : ¬ H.Adj a b := fun h => hn (Or.inl h)
        have := hore a b hab hnH; have := hdeg_le a; have := hdeg_le b; omega
      obtain ⟨f, hf⟩ := ih (k - 1) (by omega) H' hk' hore'
      by_cases hallH : ∀ i : Fin 6, H.Adj (f i) (f (i + 1))
      · exact ⟨f, hallH⟩
      · push Not at hallH
        obtain ⟨i0, hi0⟩ := hallH
        have hxy_at_i0 : (f i0 = x ∧ f (i0 + 1) = y) ∨ (f i0 = y ∧ f (i0 + 1) = x) := by
          rcases hf i0 with h | h | h
          · exact absurd h hi0
          · exact Or.inl h
          · exact Or.inr h
        let v : Fin 6 ↪ Fin 6 :=
          ⟨fun j => f (i0 + 1 + j), fun a b h => add_left_cancel (f.injective h)⟩
        have hv_ne05 : v 0 ≠ v 5 := v.injective.ne (by decide)
        have hv_nadj05 : ¬ H.Adj (v 0) (v 5) := by
          have h0 : v 0 = f (i0 + 1) := by change f (i0 + 1 + 0) = f (i0 + 1); simp
          have h5 : v 5 = f i0 := by
            change f (i0 + 1 + 5) = f i0
            have : i0 + 1 + 5 = i0 := by fin_cases i0 <;> decide
            rw [this]
          rw [h0, h5]; exact not_adj_symm hi0
        have hv_path : ∀ j : Fin 6, j ≠ 5 → H.Adj (v j) (v (j + 1)) := fun j hj5 => by
          have hstep : i0 + 1 + (j + 1) = (i0 + 1 + j) + 1 := by abel
          have hH' : H'.Adj (f (i0 + 1 + j)) (f ((i0 + 1 + j) + 1)) := hf (i0 + 1 + j)
          change H.Adj (f (i0 + 1 + j)) (f (i0 + 1 + (j + 1)))
          rw [hstep]
          rcases hH' with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hH
          · exfalso
            rcases hxy_at_i0 with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
            · have heq := f.injective (h1.trans hx0.symm)
              have : j = 5 := by fin_cases i0 <;> fin_cases j <;> simp at heq ⊢
              exact hj5 this
            · have heq := f.injective (h1.trans hx1.symm)
              have heq2 := f.injective (h2.trans hy0.symm)
              fin_cases i0 <;> fin_cases j <;> simp at heq heq2
          · exfalso
            rcases hxy_at_i0 with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
            · have heq := f.injective (h1.trans hy1.symm)
              have heq2 := f.injective (h2.trans hx0.symm)
              fin_cases i0 <;> fin_cases j <;> simp at heq heq2
            · have heq := f.injective (h1.trans hy0.symm)
              have : j = 5 := by fin_cases i0 <;> fin_cases j <;> simp at heq ⊢
              exact hj5 this
        have hv_surj : Function.Surjective v := Finite.injective_iff_surjective.mp v.injective
        let S3 : Finset (Fin 6) := {1, 2, 3}
        let A : Finset (Fin 6) := S3.filter fun j => H.Adj (v 0) (v (j + 1))
        let B : Finset (Fin 6) := S3.filter fun j => H.Adj (v 5) (v j)
        have hAcard : deg H (v 0) ≤ A.card + 1 := by
          have hsub : nbhd H (v 0) ⊆ insert (v 1) (A.image fun j => v (j + 1)) := by
            intro w hw; rw [mem_nbhd] at hw
            obtain ⟨m, rfl⟩ := hv_surj w
            fin_cases m
            · exact absurd hw H.irrefl
            · simp
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨by simp [S3], hw⟩, rfl⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_filter.mpr ⟨by simp [S3], hw⟩, rfl⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨3, Finset.mem_filter.mpr ⟨by simp [S3], hw⟩, rfl⟩)
            · exact absurd hw hv_nadj05
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le (v 1) (A.image fun j => v (j + 1))
          have h3 := Finset.card_image_le (s := A) (f := fun j => v (j + 1))
          change deg H (v 0) ≤ _ at h1; omega
        have hBcard : deg H (v 5) ≤ B.card + 1 := by
          have hsub : nbhd H (v 5) ⊆ insert (v 4) (B.image v) := by
            intro w hw; rw [mem_nbhd] at hw
            obtain ⟨m, rfl⟩ := hv_surj w
            fin_cases m
            · exact absurd hw.symm hv_nadj05
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨by simp [S3], hw⟩, rfl⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_filter.mpr ⟨by simp [S3], hw⟩, rfl⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨3, Finset.mem_filter.mpr ⟨by simp [S3], hw⟩, rfl⟩)
            · simp
            · exact absurd hw H.irrefl
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le (v 4) (B.image v)
          have h3 := Finset.card_image_le (s := B) (f := v)
          change deg H (v 5) ≤ _ at h1; omega
        have hsum6 := hore (v 0) (v 5) hv_ne05 hv_nadj05
        have hUle : (A ∪ B).card ≤ 3 := by
          have hsub : A ∪ B ⊆ S3 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          exact (Finset.card_le_card hsub).trans (by decide)
        have hIpos : 0 < (A ∩ B).card := by
          have := Finset.card_union_add_card_inter A B; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hIpos
        simp only [A, B, S3, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hj
        obtain ⟨⟨hjS, e0j⟩, ⟨_, e5j⟩⟩ := hj
        have e01 := hv_path 0 (by decide)
        have e12 := hv_path 1 (by decide)
        have e23 := hv_path 2 (by decide)
        have e34 := hv_path 3 (by decide)
        have e45 := hv_path 4 (by decide)
        rcases hjS with rfl | rfl | rfl
        · exact mkCycle6 (v 0) (v 1) (v 5) (v 4) (v 3) (v 2)
            (fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
            e01 e5j.symm e45.symm e34.symm e23.symm e0j.symm
        · exact mkCycle6 (v 0) (v 1) (v 2) (v 5) (v 4) (v 3)
            (fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
            e01 e12 e5j.symm e45.symm e34.symm e0j.symm
        · exact mkCycle6 (v 0) (v 1) (v 2) (v 3) (v 5) (v 4)
            (fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
            e01 e12 e23 e5j.symm e45.symm e0j.symm

lemma ore_C6 (H : SimpleGraph (Fin 6))
    (hore : ∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → 6 ≤ deg H x + deg H y) : HasCycle H 6 :=
  ore_C6_aux (edgeCount Hᶜ) H rfl hore

lemma card_lt_pairs_le_six (R : Finset (Fin 6)) (hR : R.card = 4) :
    (Finset.univ.filter fun u : Fin 6 × Fin 6 => u.1 < u.2 ∧ u.1 ∈ R ∧ u.2 ∈ R).card ≤ 6 := by
  let allR := Finset.univ.filter fun u : Fin 6 × Fin 6 => u.1 < u.2 ∧ u.1 ∈ R ∧ u.2 ∈ R
  let allR2 := allR.image fun u => (u.2, u.1)
  have hd2 : Disjoint allR allR2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [allR, allR2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at h1 h2
    obtain ⟨w, hw, hwu⟩ := h2; rw [← hwu] at h1; exact lt_asymm h1.1 hw.1
  have hc2 : allR2.card = allR.card := Finset.card_image_of_injective _ fun u1 u2 h => by
    rcases u1 with ⟨a1, b1⟩; rcases u2 with ⟨a2, b2⟩; simp at h; exact Prod.ext h.2 h.1
  have hsub_off : allR ∪ allR2 ⊆ (R ×ˢ R).filter fun u => u.1 ≠ u.2 := by
    intro ⟨u1, u2⟩ hu
    simp only [allR, allR2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_product] at hu ⊢
    rcases hu with ⟨hlt, h1, h2⟩ | ⟨⟨w1, w2⟩, ⟨hlt, h1, h2⟩, heq⟩
    · exact ⟨⟨h1, h2⟩, ne_of_lt hlt⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨⟨h2, h1⟩, (ne_of_lt hlt).symm⟩
  have hoff_le : ((R ×ˢ R).filter fun u => u.1 ≠ u.2).card ≤ 12 := by
    let dR := R.image fun u => (u, u)
    have hdR : Disjoint dR ((R ×ˢ R).filter fun u => u.1 ≠ u.2) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [dR, Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨w, _, rfl⟩ := h1; exact h2.2 rfl
    have hsub_prod : dR ∪ ((R ×ˢ R).filter fun u => u.1 ≠ u.2) ⊆ R ×ˢ R := by
      intro u hu; simp only [dR, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu
      rcases hu with ⟨w, hw, rfl⟩ | ⟨hu, _⟩
      · exact Finset.mem_product.mpr ⟨hw, hw⟩
      · exact hu
    have hcd : dR.card = 4 := by
      rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, hR]
    have hcp : (R ×ˢ R).card = 16 := by rw [Finset.card_product, hR]
    have hcu := Finset.card_union_of_disjoint hdR
    have hle := Finset.card_le_card hsub_prod; omega
  have hu := Finset.card_union_of_disjoint hd2
  have hle := Finset.card_le_card hsub_off
  change allR.card ≤ 6; omega

lemma card_edgeSet_incident {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) :
    ((edgeSet H).filter fun p => p.1 = v ∨ p.2 = v).card = deg H v := by
  refine Finset.card_bij (fun p _ => if p.1 = v then p.2 else p.1)
    (fun p hp => by
      simp only [Finset.mem_filter, mem_edgeSet] at hp; rw [mem_nbhd]
      split_ifs with h1
      · rw [← h1]; exact hp.1.2
      · rcases hp.2 with h | h
        · exact absurd h h1
        · rw [← h]; exact hp.1.2.symm)
    (fun p1 hp1 p2 hp2 h => by
      simp only [Finset.mem_filter, mem_edgeSet] at hp1 hp2
      by_cases h1 : p1.1 = v <;> by_cases h2 : p2.1 = v <;> simp only [h1, h2, ↓reduceIte] at h
      · exact Prod.ext (h1.trans h2.symm) h
      · rcases hp2.2 with h2' | h2'
        · exact absurd h2' h2
        · exact absurd (h ▸ h2' ▸ hp2.1.1) (lt_asymm (h1 ▸ hp1.1.1))
      · rcases hp1.2 with h1' | h1'
        · exact absurd h1' h1
        · exact absurd (h.symm ▸ h2 ▸ hp2.1.1) (lt_asymm (h1' ▸ hp1.1.1))
      · rcases hp1.2 with h1' | h1'
        · exact absurd h1' h1
        · rcases hp2.2 with h2' | h2'
          · exact absurd h2' h2
          · exact Prod.ext h (h1'.trans h2'.symm))
    (fun w hw => by
      rw [mem_nbhd] at hw
      rcases lt_trichotomy v w with hlt | heq | hgt
      · exact ⟨(v, w), by simp [mem_edgeSet, hlt, hw], by simp⟩
      · exact absurd heq (H.ne_of_adj hw)
      · exact ⟨(w, v), by simp [mem_edgeSet, hgt, hw.symm], by simp [ne_of_lt hgt]⟩)

def hasC6B (a : Fin 6 → Fin 6 → Bool) : Bool :=
  (List.finRange 6).any fun v1 => a 0 v1 && (v1 != 0) &&
  (List.finRange 6).any fun v2 => a v1 v2 && (v2 != 0) && (v2 != v1) &&
  (List.finRange 6).any fun v3 => a v2 v3 && (v3 != 0) && (v3 != v1) && (v3 != v2) &&
  (List.finRange 6).any fun v4 => a v3 v4 && (v4 != 0) && (v4 != v1) && (v4 != v2) && (v4 != v3) &&
  (List.finRange 6).any fun v5 => a v4 v5 && a v5 0 && (v5 != 0) && (v5 != v1) && (v5 != v2) && (v5 != v3) && (v5 != v4)

lemma hasCycle6_of_bool_equiv {H : SimpleGraph (Fin 6)} {a : Fin 6 → Fin 6 → Bool}
    (φ : Fin 6 ≃ Fin 6) (hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true)
    (h : hasC6B a = true) : HasCycle H 6 := by
  simp only [hasC6B, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨v1, ⟨e01, h10⟩, v2, ⟨⟨e12, h20⟩, h21⟩, v3, ⟨⟨⟨e23, h30⟩, h31⟩, h32⟩,
    v4, ⟨⟨⟨⟨e34, h40⟩, h41⟩, h42⟩, h43⟩, v5, ⟨⟨⟨⟨⟨⟨e45, e50⟩, h50⟩, h51⟩, h52⟩, h53⟩, h54⟩⟩ := h
  exact mkCycle6 (φ 0) (φ v1) (φ v2) (φ v3) (φ v4) (φ v5)
    (inj_vec6 (φ.injective.ne h10.symm) (φ.injective.ne h20.symm) (φ.injective.ne h30.symm)
      (φ.injective.ne h40.symm) (φ.injective.ne h50.symm)
      (φ.injective.ne h21.symm) (φ.injective.ne h31.symm) (φ.injective.ne h41.symm)
      (φ.injective.ne h51.symm) (φ.injective.ne h32.symm) (φ.injective.ne h42.symm)
      (φ.injective.ne h52.symm) (φ.injective.ne h43.symm) (φ.injective.ne h53.symm)
      (φ.injective.ne h54.symm))
    ((hH _ _).mpr e01) ((hH _ _).mpr e12) ((hH _ _).mpr e23)
    ((hH _ _).mpr e34) ((hH _ _).mpr e45) ((hH _ _).mpr e50)

def adj6_c1 (bpq b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 2 | 2, 0 => b0 | 0, 3 | 3, 0 => b1 | 0, 4 | 4, 0 => b2 | 0, 5 | 5, 0 => b3
  | 1, 2 | 2, 1 => b4 | 1, 3 | 3, 1 => b5 | 1, 4 | 4, 1 => b6 | 1, 5 | 5, 1 => b7
  | 2, 3 | 3, 2 => bpq
  | 2, 4 | 4, 2 | 2, 5 | 5, 2 | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

lemma n6_ge10_c1_ok : ∀ bpq b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    let sx := b0.toNat + b1.toNat + b2.toNat + b3.toNat
    let sy := b4.toNat + b5.toNat + b6.toNat + b7.toNat
    let a := adj6_c1 bpq b0 b1 b2 b3 b4 b5 b6 b7
    (!(sx == 2 && (sy == 2 || sy == 3) && (bpq || sy == 3)) || hasTwoTwinsB a || hasC6B a) = true := by
  intro bpq b0 b1; cases bpq <;> cases b0 <;> cases b1 <;> decide

def adj6_c2 (bpq b0 b1 b2 b3 b4 : Bool) (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => b0 | 0, 2 | 2, 0 => b1 | 0, 3 | 3, 0 => b2 | 0, 4 | 4, 0 => b3 | 0, 5 | 5, 0 => b4
  | 1, 2 | 2, 1 => bpq
  | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 1, 5 | 5, 1 | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 2, 5 | 5, 2
  | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

lemma n6_ge10_c2_ok : ∀ bpq b0 b1 b2 b3 b4 : Bool,
    (!(Nat.ble (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat) 1) ||
      hasTwoTwinsB (adj6_c2 bpq b0 b1 b2 b3 b4)) = true := by decide

lemma n6_edges_ge_10_no_C6_two_twins (H : SimpleGraph (Fin 6))
    (he : 10 ≤ edgeCount H) (hnc6 : ¬ HasCycle H 6) : HasTwoTwins H := by
  by_cases hdeg2 : ∀ v : Fin 6, 2 ≤ deg H v
  · have hnotOre : ¬ (∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → 6 ≤ deg H x + deg H y) :=
      fun h => hnc6 (ore_C6 H h)
    push Not at hnotOre
    obtain ⟨x0, y0, hxy0, hnxy0, hsum5_0⟩ := hnotOre
    have hxy_ord : ∃ x y : Fin 6, x ≠ y ∧ ¬ H.Adj x y ∧ deg H x = 2 ∧
        (deg H y = 2 ∨ deg H y = 3) ∧ deg H x + deg H y ≤ 5 := by
      have hx2 := hdeg2 x0; have hy2 := hdeg2 y0
      by_cases hdx : deg H x0 = 2
      · exact ⟨x0, y0, hxy0, hnxy0, hdx, by omega, by omega⟩
      · exact ⟨y0, x0, hxy0.symm, not_adj_symm hnxy0, by omega, by omega, by omega⟩
    obtain ⟨x, y, hxy, hnxy, hdx2, hdy23, hsum5⟩ := hxy_ord
    let R : Finset (Fin 6) := Finset.univ \ {x, y}
    have hRcard : R.card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hxy]
    let eR : Finset (Fin 6 × Fin 6) := (edgeSet H).filter fun p => p.1 ∈ R ∧ p.2 ∈ R
    have he_decomp : edgeCount H = deg H x + deg H y + eR.card := by
      let ex := (edgeSet H).filter fun p => p.1 = x ∨ p.2 = x
      let ey := (edgeSet H).filter fun p => p.1 = y ∨ p.2 = y
      have hdisj_xy : Disjoint ex ey := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [ex, ey, Finset.mem_filter, mem_edgeSet] at hp1 hp2
        rcases hp1.2 with h1 | h1 <;> rcases hp2.2 with h2 | h2
        · exact hxy (h1.symm.trans h2)
        · exact hnxy (h1 ▸ h2 ▸ hp1.1.2)
        · exact hnxy (h1 ▸ h2 ▸ hp1.1.2.symm)
        · exact hxy (h1.symm.trans h2)
      have hdisj_R : Disjoint (ex ∪ ey) eR := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [ex, ey, eR, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        tauto
      have hunion : ex ∪ ey ∪ eR = edgeSet H := by
        ext p
        simp only [ex, ey, eR, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hu1 := Finset.card_union_of_disjoint hdisj_R
      have hu2 := Finset.card_union_of_disjoint hdisj_xy
      rw [hunion, hu2, card_edgeSet_incident H x, card_edgeSet_incident H y] at hu1
      exact hu1
    have heR_ge5 : 5 ≤ eR.card := by omega
    let nonE := (edgeSet Hᶜ).filter fun p => p.1 ∈ R ∧ p.2 ∈ R
    let allR := Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ p.1 ∈ R ∧ p.2 ∈ R
    have hdisj : Disjoint eR nonE := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [eR, nonE, Finset.mem_filter, mem_edgeSet, SimpleGraph.compl_adj] at h1 h2
      exact h2.1.2.2 h1.1.2
    have hunion : eR ∪ nonE = allR := by
      ext p; simp only [eR, nonE, allR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_edgeSet, SimpleGraph.compl_adj]
      constructor
      · rintro (⟨⟨hlt, _⟩, h1, h2⟩ | ⟨⟨hlt, _, _⟩, h1, h2⟩) <;> exact ⟨hlt, h1, h2⟩
      · rintro ⟨hlt, h1, h2⟩
        by_cases hH : H.Adj p.1 p.2
        · exact Or.inl ⟨⟨hlt, hH⟩, h1, h2⟩
        · exact Or.inr ⟨⟨hlt, ne_of_lt hlt, hH⟩, h1, h2⟩
    have hsumR : eR.card + nonE.card ≤ 6 := by
      have := Finset.card_union_of_disjoint hdisj; rw [hunion] at this
      exact this ▸ card_lt_pairs_le_six R hRcard
    have hpq_ex : ∃ p q : Fin 6, p ∈ R ∧ q ∈ R ∧ p ≠ q ∧
        (∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) → H.Adj u v) ∧
        (H.Adj p q ∨ deg H y = 3) := by
      by_cases h0 : nonE.card = 0
      · have hall : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → H.Adj u v := fun u hu v hv huv => by
          by_contra hn
          have hemp : nonE = ∅ := Finset.card_eq_zero.mp h0
          rcases lt_trichotomy u v with hlt | heq | hgt
          · have hm : (u, v) ∈ nonE := Finset.mem_filter.mpr ⟨mem_edgeSet.mpr ⟨hlt, huv, hn⟩, hu, hv⟩
            rw [hemp] at hm; simp at hm
          · exact huv heq
          · have hm : (v, u) ∈ nonE := Finset.mem_filter.mpr ⟨mem_edgeSet.mpr ⟨hgt, huv.symm, not_adj_symm hn⟩, hv, hu⟩
            rw [hemp] at hm; simp at hm
        obtain ⟨p, hpR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨q, hqR'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hpR]; omega : 0 < (R.erase p).card)
        have hqR : q ∈ R := Finset.mem_of_mem_erase hqR'
        have hpq : p ≠ q := (Finset.ne_of_mem_erase hqR').symm
        exact ⟨p, q, hpR, hqR, hpq, fun u hu v hv huv _ => hall u hu v hv huv, Or.inl (hall p hpR q hqR hpq)⟩
      · obtain ⟨⟨p, q⟩, hne_eq⟩ := Finset.card_eq_one.mp (by omega : nonE.card = 1)
        have hpq_mem : (p, q) ∈ nonE := hne_eq ▸ by simp
        simp only [nonE, Finset.mem_filter, mem_edgeSet, SimpleGraph.compl_adj] at hpq_mem
        obtain ⟨⟨_, hpq, _⟩, hpR, hqR⟩ := hpq_mem
        refine ⟨p, q, hpR, hqR, hpq, fun u hu v hv huv hnot => ?_, Or.inr (by omega)⟩
        by_contra hn
        rcases lt_trichotomy u v with hlt | heq | hgt
        · have hm : (u, v) ∈ nonE := Finset.mem_filter.mpr ⟨mem_edgeSet.mpr ⟨hlt, huv, hn⟩, hu, hv⟩
          rw [hne_eq, Finset.mem_singleton, Prod.mk.injEq] at hm; exact hnot (Or.inl hm)
        · exact huv heq
        · have hm : (v, u) ∈ nonE := Finset.mem_filter.mpr ⟨mem_edgeSet.mpr ⟨hgt, huv.symm, not_adj_symm hn⟩, hv, hu⟩
          rw [hne_eq, Finset.mem_singleton, Prod.mk.injEq] at hm; exact hnot (Or.inr ⟨hm.2, hm.1⟩)
    obtain ⟨p, q, hpR, hqR, hpq, hadj_other, hbpq_or_dy3⟩ := hpq_ex
    have hrem2 : (R \ ({p, q} : Finset (Fin 6))).card = 2 := by
      have hsub : ({p, q} : Finset (Fin 6)) ⊆ R := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hRcard, Finset.card_pair hpq]
    obtain ⟨r, s, hrs, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hr_mem : r ∈ R \ ({p, q} : Finset (Fin 6)) := hrem_eq ▸ by simp
    have hs_mem : s ∈ R \ ({p, q} : Finset (Fin 6)) := hrem_eq ▸ by simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr_mem hs_mem
    have hpr : p ≠ r := Ne.symm hr_mem.2.1; have hps : p ≠ s := Ne.symm hs_mem.2.1
    have hqr : q ≠ r := Ne.symm hr_mem.2.2; have hqs : q ≠ s := Ne.symm hs_mem.2.2
    have hne_xy : ∀ u ∈ R, u ≠ x ∧ u ≠ y := fun u hu => by
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hu; exact hu
    have epr : H.Adj p r := hadj_other p hpR r hr_mem.1 hpr (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hqr h.symm; exact hpq h)
    have eps : H.Adj p s := hadj_other p hpR s hs_mem.1 hps (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hqs h.symm; exact hpq h)
    have eqr : H.Adj q r := hadj_other q hqR r hr_mem.1 hqr (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpq h.symm; exact hpr h.symm)
    have eqs : H.Adj q s := hadj_other q hqR s hs_mem.1 hqs (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpq h.symm; exact hps h.symm)
    have ers : H.Adj r s := hadj_other r hr_mem.1 s hs_mem.1 hrs (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hpr h.symm; exact hqr h.symm)
    let φ : Fin 6 ≃ Fin 6 := equivOfInj ![x, y, p, q, r, s]
      (inj_vec6 hxy (hne_xy p hpR).1.symm (hne_xy q hqR).1.symm (hne_xy r hr_mem.1).1.symm (hne_xy s hs_mem.1).1.symm
        (hne_xy p hpR).2.symm (hne_xy q hqR).2.symm (hne_xy r hr_mem.1).2.symm (hne_xy s hs_mem.1).2.symm
        hpq hpr hps hqr hqs hrs)
    let a := adj6_c1 (decide (H.Adj p q)) (decide (H.Adj x p)) (decide (H.Adj x q))
      (decide (H.Adj x r)) (decide (H.Adj x s)) (decide (H.Adj y p)) (decide (H.Adj y q))
      (decide (H.Adj y r)) (decide (H.Adj y s))
    have hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true := fun i j => by
      change H.Adj (![x, y, p, q, r, s] i) (![x, y, p, q, r, s] j) ↔ a i j = true
      fin_cases i <;> fin_cases j <;>
        simp [a, adj6_c1, hnxy, not_adj_symm hnxy, epr, eps, eqr, eqs, ers,
          epr.symm, eps.symm, eqr.symm, eqs.symm, ers.symm] <;> exact H.adj_comm _ _
    have hsx := deg_eq_sum_bool φ hH 0
    rw [Fin.sum_univ_six] at hsx
    change deg H x = 0 + 0 + (decide (H.Adj x p)).toNat + (decide (H.Adj x q)).toNat +
      (decide (H.Adj x r)).toNat + (decide (H.Adj x s)).toNat at hsx
    have hsy := deg_eq_sum_bool φ hH 1
    rw [Fin.sum_univ_six] at hsy
    change deg H y = 0 + 0 + (decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat +
      (decide (H.Adj y r)).toNat + (decide (H.Adj y s)).toNat at hsy
    have hok := n6_ge10_c1_ok (decide (H.Adj p q)) (decide (H.Adj x p)) (decide (H.Adj x q))
      (decide (H.Adj x r)) (decide (H.Adj x s)) (decide (H.Adj y p)) (decide (H.Adj y q))
      (decide (H.Adj y r)) (decide (H.Adj y s))
    have hcond : (((decide (H.Adj x p)).toNat + (decide (H.Adj x q)).toNat + (decide (H.Adj x r)).toNat +
        (decide (H.Adj x s)).toNat == 2) &&
        (((decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat + (decide (H.Adj y r)).toNat +
          (decide (H.Adj y s)).toNat == 2) ||
         ((decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat + (decide (H.Adj y r)).toNat +
          (decide (H.Adj y s)).toNat == 3)) &&
        (decide (H.Adj p q) ||
         ((decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat + (decide (H.Adj y r)).toNat +
          (decide (H.Adj y s)).toNat == 3))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hbpq_or_dy3 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    dsimp only at hok
    rw [hcond] at hok
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hok
    rcases hok with htw | hc6
    · exact hasTwoTwins_of_bool_equiv φ hH htw
    · exact absurd (hasCycle6_of_bool_equiv φ hH hc6) hnc6
  · push Not at hdeg2
    obtain ⟨v, hv⟩ := hdeg2
    have hdel_e := edgeCount_delVert H v
    have h5_ec : edgeCount (delVert H v)ᶜ ≤ 1 := by
      have hsum := edgeCount_add_compl (delVert H v)
      have h10 : 5 * (5 - 1) / 2 = 10 := rfl
      rw [h10] at hsum; omega
    have hpq_ex : ∃ p q : Fin 5, p ≠ q ∧
        ∀ a b : Fin 5, a ≠ b → ¬ ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) →
          H.Adj (v.succAbove a) (v.succAbove b) := by
      by_cases h0 : edgeCount (delVert H v)ᶜ = 0
      · refine ⟨0, 1, by decide, fun a b hab _ => ?_⟩
        by_contra hn
        have hemp : edgeSet (delVert H v)ᶜ = ∅ := Finset.card_eq_zero.mp h0
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have hm : (a, b) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hlt, hab, hn⟩
          rw [hemp] at hm; simp at hm
        · exact hab heq
        · have hm : (b, a) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hgt, hab.symm, not_adj_symm hn⟩
          rw [hemp] at hm; simp at hm
      · obtain ⟨⟨p, q⟩, heq1⟩ := Finset.card_eq_one.mp (by change edgeCount (delVert H v)ᶜ = 1; omega)
        have hpqm : (p, q) ∈ edgeSet (delVert H v)ᶜ := heq1 ▸ by simp
        rw [mem_edgeSet] at hpqm
        refine ⟨p, q, hpqm.2.1, fun a b hab hnot => ?_⟩
        by_contra hn
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have hm : (a, b) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hlt, hab, hn⟩
          rw [heq1, Finset.mem_singleton, Prod.mk.injEq] at hm; exact hnot (Or.inl hm)
        · exact hab heq
        · have hm : (b, a) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hgt, hab.symm, not_adj_symm hn⟩
          rw [heq1, Finset.mem_singleton, Prod.mk.injEq] at hm; exact hnot (Or.inr ⟨hm.2, hm.1⟩)
    obtain ⟨p, q, hpq, hall_other⟩ := hpq_ex
    have hrem3 : (Finset.univ \ ({p, q} : Finset (Fin 5))).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hpq]
    obtain ⟨r, s, t, hrs, hrt, hst, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
    have hmem_rem : ∀ u ∈ ({r, s, t} : Finset (Fin 5)), u ≠ p ∧ u ≠ q := fun u hu => by
      rw [← hrem_eq] at hu
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact hu
    have hrpq := hmem_rem r (by simp); have hspq := hmem_rem s (by simp); have htpq := hmem_rem t (by simp)
    have hmk : ∀ a b : Fin 5, a ≠ b → (a ≠ p ∧ a ≠ q) ∨ (b ≠ p ∧ b ≠ q) →
        H.Adj (v.succAbove a) (v.succAbove b) := fun a b hab hok =>
      hall_other a b hab (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hok with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact h1 rfl | exact h2 rfl)
    have epr := hmk p r hrpq.1.symm (Or.inr hrpq)
    have eps := hmk p s hspq.1.symm (Or.inr hspq)
    have ept := hmk p t htpq.1.symm (Or.inr htpq)
    have eqr := hmk q r hrpq.2.symm (Or.inr hrpq)
    have eqs := hmk q s hspq.2.symm (Or.inr hspq)
    have eqt := hmk q t htpq.2.symm (Or.inr htpq)
    have ers := hmk r s hrs (Or.inl hrpq)
    have ert := hmk r t hrt (Or.inl hrpq)
    have est := hmk s t hst (Or.inl hspq)
    let φ : Fin 6 ≃ Fin 6 := equivOfInj ![v, v.succAbove p, v.succAbove q, v.succAbove r, v.succAbove s, v.succAbove t]
      (inj_vec6 (Fin.succAbove_ne v p).symm (Fin.succAbove_ne v q).symm (Fin.succAbove_ne v r).symm
        (Fin.succAbove_ne v s).symm (Fin.succAbove_ne v t).symm
        (Fin.succAbove_right_injective.ne hpq) (Fin.succAbove_right_injective.ne hrpq.1.symm)
        (Fin.succAbove_right_injective.ne hspq.1.symm) (Fin.succAbove_right_injective.ne htpq.1.symm)
        (Fin.succAbove_right_injective.ne hrpq.2.symm) (Fin.succAbove_right_injective.ne hspq.2.symm)
        (Fin.succAbove_right_injective.ne htpq.2.symm) (Fin.succAbove_right_injective.ne hrs)
        (Fin.succAbove_right_injective.ne hrt) (Fin.succAbove_right_injective.ne hst))
    let a := adj6_c2 (decide (H.Adj (v.succAbove p) (v.succAbove q)))
      (decide (H.Adj v (v.succAbove p))) (decide (H.Adj v (v.succAbove q)))
      (decide (H.Adj v (v.succAbove r))) (decide (H.Adj v (v.succAbove s))) (decide (H.Adj v (v.succAbove t)))
    have hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true := fun i j => by
      change H.Adj (![v, v.succAbove p, v.succAbove q, v.succAbove r, v.succAbove s, v.succAbove t] i)
        (![v, v.succAbove p, v.succAbove q, v.succAbove r, v.succAbove s, v.succAbove t] j) ↔ a i j = true
      fin_cases i <;> fin_cases j <;>
        simp [a, adj6_c2, epr, eps, ept, eqr, eqs, eqt, ers, ert, est,
          epr.symm, eps.symm, ept.symm, eqr.symm, eqs.symm, eqt.symm, ers.symm, ert.symm, est.symm] <;>
        exact H.adj_comm _ _
    have hdv := deg_eq_sum_bool φ hH 0
    rw [Fin.sum_univ_six] at hdv
    change deg H v = 0 + (decide (H.Adj v (v.succAbove p))).toNat + (decide (H.Adj v (v.succAbove q))).toNat +
      (decide (H.Adj v (v.succAbove r))).toNat + (decide (H.Adj v (v.succAbove s))).toNat +
      (decide (H.Adj v (v.succAbove t))).toNat at hdv
    have hok := n6_ge10_c2_ok (decide (H.Adj (v.succAbove p) (v.succAbove q)))
      (decide (H.Adj v (v.succAbove p))) (decide (H.Adj v (v.succAbove q)))
      (decide (H.Adj v (v.succAbove r))) (decide (H.Adj v (v.succAbove s))) (decide (H.Adj v (v.succAbove t)))
    have hble : Nat.ble ((decide (H.Adj v (v.succAbove p))).toNat + (decide (H.Adj v (v.succAbove q))).toNat +
        (decide (H.Adj v (v.succAbove r))).toNat + (decide (H.Adj v (v.succAbove s))).toNat +
        (decide (H.Adj v (v.succAbove t))).toNat) 1 = true := Nat.ble_eq.mpr (by omega)
    rw [hble] at hok
    simp only [Bool.not_true, Bool.false_or] at hok
    exact hasTwoTwins_of_bool_equiv φ hH hok

lemma n7_dense_C67 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (he : 11 ≤ edgeCount G) :
    HasCycle G 6 ∨ HasCycle G 7 := by
  by_cases hdeg2 : ∀ v : Fin 7, 2 ≤ deg G v
  · exact twinFree_minDeg2_C67 G htw hdeg2
  · push Not at hdeg2
    obtain ⟨v, hv⟩ := hdeg2
    have hdel_e := edgeCount_delVert G v
    have h6_e : 10 ≤ edgeCount (delVert G v) := by omega
    by_cases hc6 : HasCycle (delVert G v) 6
    · left
      obtain ⟨f, hf⟩ := hc6
      exact ⟨f.trans ⟨v.succAbove, Fin.succAbove_right_injective⟩, fun i => hf i⟩
    · exfalso
      obtain ⟨a, b, c, d, hab, hcd, hdiff⟩ := n6_edges_ge_10_no_C6_two_twins (delVert G v) h6_e hc6
      have hdeg1 : ∀ x y, G.Adj v x → G.Adj v y → x = y := fun x y hx hy => by
        by_contra hxy
        have hsub : ({x, y} : Finset (Fin 7)) ⊆ nbhd G v := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_nbhd]; rcases hz with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at hc
        change 2 ≤ deg G v at hc; omega
      exact htw (twin_killing G v hdeg1 a b c d hab hcd hdiff)

/- ============================================================================
   SECTION 5D: Sparse Classifications and Cases n = 6 and n = 7
   ============================================================================ -/

def Acyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : List (Fin n), 3 ≤ L.length → L.Nodup → AdjChain G L →
    ∀ u w, L.head? = some u → L.getLast? = some w → ¬ G.Adj w u

lemma adjChain_drop {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (m : ℕ), AdjChain G L → AdjChain G (L.drop m)
  | [], _, _ => by simp [AdjChain]
  | [a], m, _ => by cases m <;> simp [AdjChain]
  | a :: b :: t, 0, h => h
  | a :: b :: t, m + 1, ⟨_, hch⟩ => adjChain_drop (b :: t) m hch

lemma acyclic_no_chord {n : ℕ} {G : SimpleGraph (Fin n)} (hac : Acyclic G)
    (L : List (Fin n)) (hnd : L.Nodup) (hch : AdjChain G L)
    (i j : ℕ) (hij : i + 1 < j) (hj : j < L.length) : ¬ G.Adj L[i] L[j] := by
  intro hadj
  let P := (L.drop i).take (j - i + 1)
  have hPlen : P.length = j - i + 1 := by simp [P]; omega
  have hPnd : P.Nodup := (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hPch : AdjChain G P := adjChain_take _ _ (adjChain_drop _ _ hch)
  have hPne : P ≠ [] := by intro h; simp [h] at hPlen
  have hPhead : P.head? = some L[i] := by
    rw [List.head?_eq_some_head hPne]; congr 1
    rw [List.head_eq_getElem]; simp [P]
  have hPlast : P.getLast? = some L[j] := by
    rw [List.getLast?_eq_some_getLast hPne]; congr 1
    rw [List.getLast_eq_getElem]
    simp only [P, List.getElem_take, List.getElem_drop, hPlen]
    congr 1; omega
  exact hac P (by omega) hPnd hPch L[i] L[j] hPhead hPlast hadj.symm

lemma acyclic_of_no_cycles6 {n : ℕ} (hn6 : n ≤ 6) {G : SimpleGraph (Fin n)}
    (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) :
    Acyclic G := by
  intro L hlen hnd hch u w hu hw hback
  have hle : L.length ≤ 6 := by
    have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have h2 : L.toFinset.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have hc : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 ∨ L.length = 6 := by omega
  rcases hc with h | h | h | h
  · exact h3 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h4 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h5 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h6 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)

lemma acyclic_of_no_cycles7 {G : SimpleGraph (Fin 7)}
    (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (h6 : ¬ HasCycle G 6) (h7 : ¬ HasCycle G 7) : Acyclic G := by
  intro L hlen hnd hch u w hu hw hback
  have hle : L.length ≤ 7 := by
    have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have h2 : L.toFinset.card ≤ 7 := (Finset.card_le_univ _).trans (by simp)
    omega
  have hc : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 ∨ L.length = 6 ∨ L.length = 7 := by omega
  rcases hc with h | h | h | h | h
  · exact h3 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h4 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h5 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h6 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h7 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)

lemma acyclic_ext_atmost1 {n : ℕ} {G : SimpleGraph (Fin n)} (hac : Acyclic G)
    (L : List (Fin n)) (hLnd : L.Nodup) (hLch : AdjChain G L) (u : Fin n) (huL : u ∉ L)
    (i j : ℕ) (hij : i < j) (hj : j < L.length)
    (ei : G.Adj u (L[i]'(by omega))) (ej : G.Adj u (L[j]'hj)) : False := by
  let P := (L.drop i).take (j - i + 1)
  have hPlen : P.length = j - i + 1 := by simp [P]; omega
  have hPnd : P.Nodup := (hLnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hPch : AdjChain G P := adjChain_take _ _ (adjChain_drop _ _ hLch)
  have hu_notP : u ∉ P := fun h => huL ((List.drop_sublist _ _).subset ((List.take_sublist _ _).subset h))
  have hPne : P ≠ [] := by intro h; simp [h] at hPlen
  have hPhead : P.head? = some (L[i]'(by omega)) := by
    rw [List.head?_eq_some_head hPne]; congr 1; rw [List.head_eq_getElem]; simp [P]
  have hPlast : P.getLast? = some (L[j]'hj) := by
    rw [List.getLast?_eq_some_getLast hPne]; congr 1; rw [List.getLast_eq_getElem]
    simp only [P, List.getElem_take, List.getElem_drop, hPlen]; congr 1; omega
  have hch' : AdjChain G (u :: P) := by
    cases hPeq : P with
    | nil => exact absurd hPeq hPne
    | cons a t =>
      rw [hPeq] at hPhead hPch; simp only [List.head?_cons, Option.some.injEq] at hPhead
      rw [← hPhead] at ei; exact ⟨ei, hPch⟩
  have hlast' : (u :: P).getLast? = some (L[j]'hj) := by
    cases hPeq : P with
    | nil => exact absurd hPeq hPne
    | cons a t => rw [hPeq] at hPlast; simpa using hPlast
  exact hac (u :: P) (by simp [hPlen]; omega) (List.nodup_cons.mpr ⟨hu_notP, hPnd⟩) hch' u _ rfl hlast' ej.symm

lemma exists_longest_simple_path {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ AdjChain G L ∧
      ∀ P : List (Fin n), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ L.length := by
  let IsSP (L : List (Fin n)) : Prop := L ≠ [] ∧ L.Nodup ∧ AdjChain G L
  let Slen : Finset ℕ := (Finset.range (n + 1)).filter fun k => ∃ L, L.length = k ∧ IsSP L
  have h1 : 1 ∈ Slen := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), [⟨0, by omega⟩], rfl, by simp, by simp, trivial⟩
  let m := Slen.max' ⟨1, h1⟩
  have hm := Finset.max'_mem Slen ⟨1, h1⟩
  rw [Finset.mem_filter] at hm
  obtain ⟨L, hLlen, hLne, hLnd, hLch⟩ := hm.2
  refine ⟨L, hLne, hLnd, hLch, fun P hPne hPnd hPch => ?_⟩
  have hle : P.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hPnd]; exact (Finset.card_le_univ _).trans (by simp)
  rw [hLlen]
  exact Finset.le_max' Slen P.length
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), P, rfl, hPne, hPnd, hPch⟩)

lemma acyclic_exists_deg_le_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hac : Acyclic G) :
    ∃ v : Fin n, deg G v ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_simple_path hn G
  have hLlen3 : 3 ≤ L.length := by
    let v0 : Fin n := ⟨0, by omega⟩
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by have := h v0; change 2 ≤ (nbhd G v0).card at this; omega : 0 < (nbhd G v0).card)
    rw [mem_nbhd] at hv1
    have hsub : (nbhd G v1 \ {v0}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_singleton] at hle; change deg G v1 ≤ 1 at hle; have := h v1; omega
    obtain ⟨v2, hv2⟩ := hsub
    simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hv2
    have hnd3 : ([v0, v1, v2] : List (Fin n)).Nodup := by
      simp [G.ne_of_adj hv1, Ne.symm hv2.2, G.ne_of_adj hv2.1]
    exact hLmax [v0, v1, v2] (by simp) hnd3 ⟨hv1, hv2.1, trivial⟩
  match L with
  | [] => exact absurd rfl hLne
  | [_] => simp at hLlen3
  | [_, _] => simp at hLlen3
  | v0 :: v1 :: v2 :: rest =>
    have hsub : (nbhd G v0 \ {v1}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_singleton] at hle; change deg G v0 ≤ 1 at hle; have := h v0; omega
    obtain ⟨z, hz⟩ := hsub
    simp only [Finset.mem_sdiff, mem_nbhd, Finset.mem_singleton] at hz
    have hzL : z ∈ v0 :: v1 :: v2 :: rest := by
      by_contra hnot
      have := hLmax (z :: v0 :: v1 :: v2 :: rest) (by simp) (List.nodup_cons.mpr ⟨hnot, hLnd⟩) ⟨hz.1.symm, hLch⟩
      simp at this
    obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hzL
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp at hzj; exact G.irrefl (hzj ▸ hz.1)
      · simp at hzj; exact hz.2 hzj.symm
    exact acyclic_no_chord hac (v0 :: v1 :: v2 :: rest) hLnd hLch 0 j (by omega) hj (by simpa [hzj] using hz.1)

lemma acyclic_delVert {m : ℕ} {G : SimpleGraph (Fin (m + 1))} (v : Fin (m + 1)) (hac : Acyclic G) :
    Acyclic (delVert G v) := by
  intro L hlen hnd hch u w hu hw hback
  let L' := L.map v.succAbove
  have hch' : ∀ P : List (Fin m), AdjChain (delVert G v) P → AdjChain G (P.map v.succAbove) := by
    intro P; induction P with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b t' => rintro ⟨hab, ht⟩; exact ⟨hab, ih ht⟩
  have hu' : L'.head? = some (v.succAbove u) := by simp [L', List.head?_map, hu]
  have hw' : L'.getLast? = some (v.succAbove w) := by simp [L', List.getLast?_map, hw]
  exact hac L' (by simp [L', hlen]) (hnd.map Fin.succAbove_right_injective) (hch' L hch)
    (v.succAbove u) (v.succAbove w) hu' hw' hback

lemma acyclic_edgeCount_le : ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n), Acyclic G →
    edgeCount G ≤ n - 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ G hac
    cases m with
    | zero =>
      have hemp : edgeSet G = ∅ := by
        ext ⟨a, b⟩; simp only [mem_edgeSet, Finset.notMem_empty, iff_false]
        rintro ⟨hlt, _⟩; omega
      change (edgeSet G).card ≤ 0; rw [hemp]; simp
    | succ k =>
      obtain ⟨v, hv⟩ := acyclic_exists_deg_le_one (by omega) G hac
      have hdel := edgeCount_delVert G v
      have hih := ih (by omega) (delVert G v) (acyclic_delVert v hac)
      omega

lemma n6_twinFree_noC456_atmost_one_tri (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (exy : G.Adj x y) (eyz : G.Adj y z) (exz : G.Adj x z)
    (hdiff : ({a, b, c} : Finset (Fin 6)) ≠ {x, y, z}) : False := by
  let T1 : Finset (Fin 6) := {a, b, c}
  let T2 : Finset (Fin 6) := {x, y, z}
  have hT1c : T1.card = 3 := card_three_of_ne hab hac hbc
  have hT2c : T2.card = 3 := card_three_of_ne hxy hxz hyz
  have hmem1 : ∀ w ∈ T1, ∀ t ∈ T1, w ≠ t → G.Adj w t := fun w hw t ht hwt => by
    simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hw ht
    rcases hw with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hwt | exact eab | exact eab.symm | exact ebc | exact ebc.symm | exact eac | exact eac.symm
  have hmem2 : ∀ w ∈ T2, ∀ t ∈ T2, w ≠ t → G.Adj w t := fun w hw t ht hwt => by
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hw ht
    rcases hw with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hwt | exact exy | exact exy.symm | exact eyz | exact eyz.symm | exact exz | exact exz.symm
  have hinter_le1 : (T1 ∩ T2).card ≤ 1 := by
    by_contra hgt
    have hc2 : (T1 ∩ T2).card = 2 := by
      have hle : (T1 ∩ T2).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans hT1c.le
      have hne3 : (T1 ∩ T2).card ≠ 3 := fun h3 => by
        have he1 : T1 ∩ T2 = T1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have he2 : T1 ∩ T2 = T2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hdiff (he1.symm.trans he2)
      omega
    obtain ⟨p, q, hpq, hIeq⟩ := Finset.card_eq_two.mp hc2
    have h1_rem : (T1 \ (T1 ∩ T2)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, hT1c, hc2]
    have h2_rem : (T2 \ (T1 ∩ T2)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hT2c, hc2]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1_rem
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h2_rem
    have hpI : p ∈ T1 ∩ T2 := hIeq ▸ by simp
    have hqI : q ∈ T1 ∩ T2 := hIeq ▸ by simp
    have hu1 : u ∈ T1 \ (T1 ∩ T2) := hu ▸ by simp
    have hv2 : v ∈ T2 \ (T1 ∩ T2) := hv ▸ by simp
    rw [Finset.mem_inter] at hpI hqI; rw [Finset.mem_sdiff] at hu1 hv2
    have hup : u ≠ p := fun h => hu1.2 (h ▸ (hIeq ▸ by simp))
    have huq : u ≠ q := fun h => hu1.2 (h ▸ (hIeq ▸ by simp))
    have hvp : v ≠ p := fun h => hv2.2 (h ▸ (hIeq ▸ by simp))
    have hvq : v ≠ q := fun h => hv2.2 (h ▸ (hIeq ▸ by simp))
    have huv : u ≠ v := fun h => hu1.2 (Finset.mem_inter.mpr ⟨hu1.1, h ▸ hv2.1⟩)
    exact h4 (mkCycle4 p u q v (inj_vec4 hup.symm hpq hvp.symm huq huv hvq.symm)
      (hmem1 p hpI.1 u hu1.1 hup.symm) (hmem1 u hu1.1 q hqI.1 huq)
      (hmem2 q hqI.2 v hv2.1 hvq.symm) (hmem2 v hv2.1 p hpI.2 hvp))
  by_cases h0 : (T1 ∩ T2).card = 0
  · have hdisj : Disjoint T1 T2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hunion : T1 ∪ T2 = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_union_of_disjoint hdisj, hT1c, hT2c, Fintype.card_fin])
    have hno2 : ∀ u1 ∈ T1, ∀ u2 ∈ T1, u1 ≠ u2 → ∀ v1 ∈ T2, ∀ v2 ∈ T2,
        G.Adj u1 v1 → G.Adj u2 v2 → False := fun u1 hu1 u2 hu2 hu12 v1 hv1 v2 hv2 e1 e2 => by
      have hne_12 : ∀ p ∈ T1, ∀ q ∈ T2, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hdisj hp (h ▸ hq)
      by_cases hv12 : v1 = v2
      · subst hv12
        have hrem : (T1 \ ({u1, u2} : Finset (Fin 6))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          rw [Finset.card_pair hu12] at hle; omega
        obtain ⟨u3, hu3⟩ := hrem
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu3
        exact h4 (mkCycle4 u1 v1 u2 u3
          (inj_vec4 (hne_12 _ hu1 _ hv1) hu12 (Ne.symm hu3.2.1) (hne_12 _ hu2 _ hv1).symm (hne_12 _ hu3.1 _ hv1).symm (Ne.symm hu3.2.2))
          e1 e2.symm (hmem1 u2 hu2 u3 hu3.1 (Ne.symm hu3.2.2)) (hmem1 u3 hu3.1 u1 hu1 hu3.2.1))
      · exact h4 (mkCycle4 u1 v1 v2 u2
          (inj_vec4 (hne_12 _ hu1 _ hv1) (hne_12 _ hu1 _ hv2) hu12 hv12 (hne_12 _ hu2 _ hv1).symm (hne_12 _ hu2 _ hv2).symm)
          e1 (hmem2 v1 hv1 v2 hv2 hv12) e2.symm (hmem1 u2 hu2 u1 hu1 hu12.symm))
    have htw_pair : ∀ u1 ∈ T1, ∀ u2 ∈ T1, u1 ≠ u2 →
        (∀ v ∈ T2, ¬ G.Adj u1 v) → (∀ v ∈ T2, ¬ G.Adj u2 v) → False := fun u1 hu1 u2 hu2 hu12 h1 h2 => by
      refine htw ⟨u1, u2, Or.inl ⟨hu12, hmem1 u1 hu1 u2 hu2 hu12, fun w hw1 hw2 => ?_⟩⟩
      have hw : w ∈ T1 ∪ T2 := hunion.symm ▸ Finset.mem_univ w
      rcases Finset.mem_union.mp hw with hwT1 | hwT2
      · exact ⟨fun _ => hmem1 u2 hu2 w hwT1 hw2.symm, fun _ => hmem1 u1 hu1 w hwT1 hw1.symm⟩
      · exact ⟨fun h => absurd h (h1 w hwT2), fun h => absurd h (h2 w hwT2)⟩
    have haT1 : a ∈ T1 := by simp [T1]
    have hbT1 : b ∈ T1 := by simp [T1]
    have hcT1 : c ∈ T1 := by simp [T1]
    by_cases ha2 : ∃ v ∈ T2, G.Adj a v
    · obtain ⟨va, hva, eava⟩ := ha2
      exact htw_pair b hbT1 c hcT1 hbc (fun v hv h => hno2 a haT1 b hbT1 hab va hva v hv eava h)
        (fun v hv h => hno2 a haT1 c hcT1 hac va hva v hv eava h)
    · push Not at ha2
      by_cases hb2 : ∃ v ∈ T2, G.Adj b v
      · obtain ⟨vb, hvb, ebvb⟩ := hb2
        exact htw_pair a haT1 c hcT1 hac ha2 (fun v hv h => hno2 b hbT1 c hcT1 hbc vb hvb v hv ebvb h)
      · push Not at hb2; exact htw_pair a haT1 b hbT1 hab ha2 hb2
  · have hc1 : (T1 ∩ T2).card = 1 := by omega
    obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hc1
    have hm12 : m ∈ T1 ∩ T2 := hm_eq ▸ by simp
    rw [Finset.mem_inter] at hm12
    have hT1e : (T1.erase m).card = 2 := by rw [Finset.card_erase_of_mem hm12.1, hT1c]
    have hT2e : (T2.erase m).card = 2 := by rw [Finset.card_erase_of_mem hm12.2, hT2c]
    obtain ⟨p1, p2, hp12, hPeq⟩ := Finset.card_eq_two.mp hT1e
    obtain ⟨q1, q2, hq12, hQeq⟩ := Finset.card_eq_two.mp hT2e
    have hp1m : p1 ∈ T1.erase m := hPeq ▸ by simp
    have hp2m : p2 ∈ T1.erase m := hPeq ▸ by simp
    have hq1m : q1 ∈ T2.erase m := hQeq ▸ by simp
    have hq2m : q2 ∈ T2.erase m := hQeq ▸ by simp
    rw [Finset.mem_erase] at hp1m hp2m hq1m hq2m
    have hdisj_PQ : Disjoint (T1.erase m) (T2.erase m) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rw [Finset.mem_erase] at h1 h2
      have hm' : w ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
      rw [hm_eq, Finset.mem_singleton] at hm'; exact h1.1 hm'
    have hUcard : (T1 ∪ T2).card = 5 := by have := Finset.card_union_add_card_inter T1 T2; omega
    have hw_card : (Finset.univ \ (T1 ∪ T2)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUcard]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hw_card
    have hw_mem : w ∈ Finset.univ \ (T1 ∪ T2) := by rw [hw_eq]; simp
    have hw_notU : w ∉ T1 ∪ T2 := (Finset.mem_sdiff.mp hw_mem).2
    have hnoPQ : ∀ p ∈ T1.erase m, ∀ q ∈ T2.erase m, ¬ G.Adj p q := fun p hp q hq epq => by
      rw [Finset.mem_erase] at hp hq
      have hne_pq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj_PQ (Finset.mem_erase.mpr hp) (h ▸ Finset.mem_erase.mpr hq)
      have hremP : (T1.erase m \ {p}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); simp at hle; omega
      obtain ⟨p', hp'⟩ := hremP
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton] at hp'
      have hp'q : p' ≠ q := fun h => Finset.disjoint_left.mp hdisj_PQ (Finset.mem_erase.mpr hp'.1) (h ▸ Finset.mem_erase.mpr hq)
      exact h4 (mkCycle4 m p' p q (inj_vec4 hp'.1.1.symm hp.1.symm hq.1.symm hp'.2 hp'q hne_pq)
        (hmem1 m hm12.1 p' hp'.1.2 hp'.1.1.symm) (hmem1 p' hp'.1.2 p hp.2 hp'.2)
        epq (hmem2 q hq.2 m hm12.2 hq.1))
    have hall6 : ∀ z : Fin 6, z = m ∨ z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2 ∨ z = w := fun z => by
      by_cases hzU : z ∈ T1 ∪ T2
      · rcases Finset.mem_union.mp hzU with hz1 | hz2
        · by_cases hzm : z = m
          · exact Or.inl hzm
          · have : z ∈ ({p1, p2} : Finset (Fin 6)) := hPeq ▸ Finset.mem_erase.mpr ⟨hzm, hz1⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h <;> simp [h]
        · by_cases hzm : z = m
          · exact Or.inl hzm
          · have : z ∈ ({q1, q2} : Finset (Fin 6)) := hQeq ▸ Finset.mem_erase.mpr ⟨hzm, hz2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h <;> simp [h]
      · have : z ∈ ({w} : Finset (Fin 6)) := hw_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzU⟩
        simp only [Finset.mem_singleton] at this; simp [this]
    have hwp : G.Adj w p1 ∨ G.Adj w p2 := by
      by_contra hnone; push Not at hnone
      refine htw ⟨p1, p2, Or.inl ⟨hp12, hmem1 p1 hp1m.2 p2 hp2m.2 hp12, fun z hz1 hz2 => ?_⟩⟩
      rcases hall6 z with hz | hz | hz | hz | hz | hz
      · rw [hz]; exact ⟨fun _ => hmem1 p2 hp2m.2 m hm12.1 hp2m.1, fun _ => hmem1 p1 hp1m.2 m hm12.1 hp1m.1⟩
      · exact absurd hz hz1
      · exact absurd hz hz2
      · rw [hz]; exact ⟨fun h => absurd h (hnoPQ p1 (Finset.mem_erase.mpr hp1m) q1 (Finset.mem_erase.mpr hq1m)),
               fun h => absurd h (hnoPQ p2 (Finset.mem_erase.mpr hp2m) q1 (Finset.mem_erase.mpr hq1m))⟩
      · rw [hz]; exact ⟨fun h => absurd h (hnoPQ p1 (Finset.mem_erase.mpr hp1m) q2 (Finset.mem_erase.mpr hq2m)),
               fun h => absurd h (hnoPQ p2 (Finset.mem_erase.mpr hp2m) q2 (Finset.mem_erase.mpr hq2m))⟩
      · rw [hz]; exact ⟨fun h => absurd h.symm hnone.1, fun h => absurd h.symm hnone.2⟩
    have hwq : G.Adj w q1 ∨ G.Adj w q2 := by
      by_contra hnone; push Not at hnone
      refine htw ⟨q1, q2, Or.inl ⟨hq12, hmem2 q1 hq1m.2 q2 hq2m.2 hq12, fun z hz1 hz2 => ?_⟩⟩
      rcases hall6 z with hz | hz | hz | hz | hz | hz
      · rw [hz]; exact ⟨fun _ => hmem2 q2 hq2m.2 m hm12.2 hq2m.1, fun _ => hmem2 q1 hq1m.2 m hm12.2 hq1m.1⟩
      · rw [hz]; exact ⟨fun h => absurd h.symm (hnoPQ p1 (Finset.mem_erase.mpr hp1m) q1 (Finset.mem_erase.mpr hq1m)),
               fun h => absurd h.symm (hnoPQ p1 (Finset.mem_erase.mpr hp1m) q2 (Finset.mem_erase.mpr hq2m))⟩
      · rw [hz]; exact ⟨fun h => absurd h.symm (hnoPQ p2 (Finset.mem_erase.mpr hp2m) q1 (Finset.mem_erase.mpr hq1m)),
               fun h => absurd h.symm (hnoPQ p2 (Finset.mem_erase.mpr hp2m) q2 (Finset.mem_erase.mpr hq2m))⟩
      · exact absurd hz hz1
      · exact absurd hz hz2
      · rw [hz]; exact ⟨fun h => absurd h.symm hnone.1, fun h => absurd h.symm hnone.2⟩
    have h4_of_wq : ∀ p ∈ T1.erase m, ∀ q ∈ T2.erase m, G.Adj w p → G.Adj w q → False := by
      intro p hp q hq ewp ewq
      rw [Finset.mem_erase] at hp hq
      have hne_pq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj_PQ (Finset.mem_erase.mpr hp) (h ▸ Finset.mem_erase.mpr hq)
      have hwm : w ≠ m := fun h => hw_notU (h ▸ Finset.mem_union_left T2 hm12.1)
      exact h4 (mkCycle4 m p w q (inj_vec4 hp.1.symm hwm.symm hq.1.symm (G.ne_of_adj ewp).symm hne_pq (G.ne_of_adj ewq))
        (hmem1 m hm12.1 p hp.2 hp.1.symm) ewp.symm ewq (hmem2 q hq.2 m hm12.2 hq.1))
    rcases hwp with e1 | e1 <;> rcases hwq with e2 | e2
    · exact h4_of_wq p1 (Finset.mem_erase.mpr hp1m) q1 (Finset.mem_erase.mpr hq1m) e1 e2
    · exact h4_of_wq p1 (Finset.mem_erase.mpr hp1m) q2 (Finset.mem_erase.mpr hq2m) e1 e2
    · exact h4_of_wq p2 (Finset.mem_erase.mpr hp2m) q1 (Finset.mem_erase.mpr hq1m) e1 e2
    · exact h4_of_wq p2 (Finset.mem_erase.mpr hp2m) q2 (Finset.mem_erase.mpr hq2m) e1 e2

lemma n6_twinFree_noC456_edges_le_6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) : edgeCount G ≤ 6 := by
  by_cases h3 : HasCycle G 3
  · obtain ⟨f, hf⟩ := h3
    let a := f 0; let b := f 1; let c := f 2
    have hab : a ≠ b := f.injective.ne (by decide)
    have hac : a ≠ c := f.injective.ne (by decide)
    have hbc : b ≠ c := f.injective.ne (by decide)
    have eab : G.Adj a b := hf 0; have ebc : G.Adj b c := hf 1; have eac : G.Adj a c := (hf 2).symm
    let G' : SimpleGraph (Fin 6) :=
      { Adj := fun u v => G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
        symm := ⟨fun u v ⟨h, hn⟩ => ⟨h.symm, by tauto⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => G.irrefl h⟩ }
    have hsubG : ∀ u v, G'.Adj u v → G.Adj u v := fun _ _ h => h.1
    have h4' : ¬ HasCycle G' 4 := fun ⟨g, hg⟩ => h4 ⟨g, fun i => hsubG _ _ (hg i)⟩
    have h5' : ¬ HasCycle G' 5 := fun ⟨g, hg⟩ => h5 ⟨g, fun i => hsubG _ _ (hg i)⟩
    have h6' : ¬ HasCycle G' 6 := fun ⟨g, hg⟩ => h6 ⟨g, fun i => hsubG _ _ (hg i)⟩
    have h3' : ¬ HasCycle G' 3 := fun ⟨g, hg⟩ => by
      let x := g 0; let y := g 1; let z := g 2
      have hxy : x ≠ y := g.injective.ne (by decide)
      have hxz : x ≠ z := g.injective.ne (by decide)
      have hyz : y ≠ z := g.injective.ne (by decide)
      have exy : G.Adj x y := (hg 0).1; have eyz : G.Adj y z := (hg 1).1; have exz : G.Adj x z := (hg 2).1.symm
      have hdiff : ({a, b, c} : Finset (Fin 6)) ≠ {x, y, z} := fun heq => by
        have ha : a ∈ ({x, y, z} : Finset (Fin 6)) := heq ▸ by simp
        have hb : b ∈ ({x, y, z} : Finset (Fin 6)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
        · exact hab (h1.trans h2.symm)
        · exact (hg 0).2 (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact (hg 2).2 (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact (hg 0).2 (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact hab (h1.trans h2.symm)
        · exact (hg 1).2 (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact (hg 2).2 (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact (hg 1).2 (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact hab (h1.trans h2.symm)
      exact n6_twinFree_noC456_atmost_one_tri G htw h4 a b c hab hac hbc eab ebc eac
        x y z hxy hxz hyz exy eyz exz hdiff
    have hac' : Acyclic G' := acyclic_of_no_cycles6 (by omega) h3' h4' h5' h6'
    have he' : edgeCount G' ≤ 5 := acyclic_edgeCount_le 6 (by omega) G' hac'
    have he_sub : edgeSet G ⊆ insert (if a < b then (a, b) else (b, a)) (edgeSet G') := by
      intro ⟨u, v⟩ huv
      rw [mem_edgeSet] at huv
      rw [Finset.mem_insert, mem_edgeSet]
      by_cases hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · left
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [huv.1]
        · have hnot : ¬ a < b := lt_asymm huv.1; simp [hnot]
      · right; exact ⟨huv.1, huv.2, hpair⟩
    have hle := (Finset.card_le_card he_sub).trans (Finset.card_insert_le _ _)
    change edgeCount G ≤ edgeCount G' + 1 at hle; omega
  · exact (acyclic_edgeCount_le 6 (by omega) G (acyclic_of_no_cycles6 (by omega) h3 h4 h5 h6)).trans (by omega)

lemma acyclic_twinFree_path_ge4 {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hac : Acyclic G) (L : List (Fin n)) (hLnd : L.Nodup) (hLch : AdjChain G L)
    (hLmax : ∀ P : List (Fin n), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ L.length)
    (hge2 : 2 ≤ L.length) : 4 ≤ L.length := by
  by_contra hlt
  have hc : L.length = 2 ∨ L.length = 3 := by omega
  rcases hc with h2 | h3
  · match L with
    | [v0, v1] =>
      have h01 : v0 ≠ v1 := G.ne_of_adj hLch.1
      have hno0 : ∀ z, z ≠ v1 → ¬ G.Adj v0 z := fun z hz hadj => by
        have := hLmax (z :: [v0, v1]) (by simp) (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hadj).symm, hz], hLnd⟩) ⟨hadj.symm, hLch⟩
        simp at this
      have hno1 : ∀ z, z ≠ v0 → ¬ G.Adj v1 z := fun z hz hadj => by
        have := hLmax [v0, v1, z] (by simp) (by simp [h01, hz.symm, G.ne_of_adj hadj]) ⟨hLch.1, hadj, trivial⟩
        simp at this
      exact htw ⟨v0, v1, Or.inl ⟨h01, hLch.1, fun z hz0 hz1 => ⟨fun h => absurd h (hno0 z hz1), fun h => absurd h (hno1 z hz0)⟩⟩⟩
  · match L with
    | [v0, v1, v2] =>
      have hnd1 := List.nodup_cons.mp hLnd; have hnd2 := List.nodup_cons.mp hnd1.2
      have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h])
      have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
      have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
      have hn02 : ¬ G.Adj v0 v2 := acyclic_no_chord hac [v0, v1, v2] hLnd hLch 0 2 (by omega) (by change 2 < 3; omega)
      have hno0 : ∀ z, z ≠ v1 → ¬ G.Adj v0 z := fun z hz hadj => by
        by_cases hz2 : z = v2
        · exact hn02 (hz2 ▸ hadj)
        · have := hLmax (z :: [v0, v1, v2]) (by simp) (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hadj).symm, hz, hz2], hLnd⟩) ⟨hadj.symm, hLch⟩
          simp at this
      have hno2 : ∀ z, z ≠ v1 → ¬ G.Adj v2 z := fun z hz hadj => by
        by_cases hz0 : z = v0
        · exact hn02 (hz0 ▸ hadj).symm
        · have := hLmax [v0, v1, v2, z] (by simp) (by simp [h01, h02, h12, Ne.symm hz0, Ne.symm hz, G.ne_of_adj hadj]) ⟨hLch.1, hLch.2.1, hadj, trivial⟩
          simp at this
      exact htw ⟨v0, v2, Or.inr ⟨h02, hn02, fun z hz0 hz2 => by
        by_cases hz1 : z = v1
        · rw [hz1]; exact ⟨fun _ => hLch.2.1.symm, fun _ => hLch.1⟩
        · exact ⟨fun h => absurd h (hno0 z hz1), fun h => absurd h (hno2 z hz1)⟩⟩⟩

lemma acyclic_twinFree_len4_false {n : ℕ} (hn : n = 6 ∨ n = 7) (G : SimpleGraph (Fin n))
    (htw : ¬ HasTwin G) (hac : Acyclic G) (v0 v1 v2 v3 : Fin n)
    (hLnd : ([v0, v1, v2, v3] : List (Fin n)).Nodup) (hLch : AdjChain G [v0, v1, v2, v3])
    (hLmax : ∀ P : List (Fin n), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 4) : False := by
  have hno_half : ∀ a0 a1 a2 a3 : Fin n, ([a0, a1, a2, a3] : List (Fin n)).Nodup →
      AdjChain G [a0, a1, a2, a3] →
      ∀ u : Fin n, u ∉ [a0, a1, a2, a3] → ¬ G.Adj u a0 ∧ ¬ G.Adj u a1 := by
    intro a0 a1 a2 a3 hnd hch u huL
    have hnd1 := List.nodup_cons.mp hnd; have hnd2 := List.nodup_cons.mp hnd1.2
    have h12 : a1 ≠ a2 := fun h => hnd2.1 (by simp [h])
    have hn02 : ¬ G.Adj a0 a2 := acyclic_no_chord hac [a0, a1, a2, a3] hnd hch 0 2 (by omega) (by change 2 < 4; omega)
    have hn03 : ¬ G.Adj a0 a3 := acyclic_no_chord hac [a0, a1, a2, a3] hnd hch 0 3 (by omega) (by change 3 < 4; omega)
    have hno0 : ∀ w : Fin n, w ∉ [a0, a1, a2, a3] → ¬ G.Adj w a0 := fun w hw h => by
      have := hLmax (w :: [a0, a1, a2, a3]) (by simp) (List.nodup_cons.mpr ⟨hw, hnd⟩) ⟨h, hch⟩; simp at this
    have hno3 : ∀ w : Fin n, w ∉ [a0, a1, a2, a3] → ¬ G.Adj w a3 := fun w hw h => by
      have hnd' : ([a0, a1, a2, a3, w] : List (Fin n)).Nodup := by simpa using nodup_append_singleton hnd hw
      have := hLmax [a0, a1, a2, a3, w] (by simp) hnd' ⟨hch.1, hch.2.1, hch.2.2.1, h.symm, trivial⟩; simp at this
    refine ⟨hno0 u huL, fun hu1 => ?_⟩
    have hnuU : ∀ w : Fin n, w ∉ [a0, a1, a2, a3] → ¬ G.Adj u w := fun w hw euw => by
      have hnd5 : ([w, u, a1, a2, a3] : List (Fin n)).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1 | h1
          · exact (G.ne_of_adj euw) h1.symm
          · exact hw (List.mem_cons_of_mem a0 h1),
          List.nodup_cons.mpr ⟨fun h => huL (List.mem_cons_of_mem a0 h), hnd1.2⟩⟩
      have := hLmax [w, u, a1, a2, a3] (by simp) hnd5 ⟨euw.symm, hu1, hch.2.1, hch.2.2.1, trivial⟩; simp at this
    have hu1' : u ≠ a1 := fun h => huL (by simp [h])
    have hu2' : u ≠ a2 := fun h => huL (by simp [h])
    have hnu2 : ¬ G.Adj u a2 := fun hu2 =>
      hac [u, a1, a2] (by simp) (by simp [hu1', hu2', h12]) ⟨hu1, hch.2.1, trivial⟩ u a2 rfl rfl hu2.symm
    refine htw ⟨u, a0, Or.inr ⟨fun h => huL (by simp [h]), hno0 u huL, fun w hwu hwa0 => ?_⟩⟩
    by_cases hwL : w ∈ [a0, a1, a2, a3]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with rfl | rfl | rfl | rfl
      · exact absurd rfl hwa0
      · exact ⟨fun _ => hch.1, fun _ => hu1⟩
      · exact ⟨fun h => absurd h hnu2, fun h => absurd h hn02⟩
      · exact ⟨fun h => absurd h (hno3 u huL), fun h => absurd h hn03⟩
    · exact ⟨fun h => absurd h (hnuU w hwL), fun h => absurd h.symm (hno0 w hwL)⟩
  have hnd1 := List.nodup_cons.mp hLnd; have hnd2 := List.nodup_cons.mp hnd1.2; have hnd3 := List.nodup_cons.mp hnd2.2
  have hLrev_nd : ([v3, v2, v1, v0] : List (Fin n)).Nodup := by
    have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h]); have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
    have h03 : v0 ≠ v3 := fun h => hnd1.1 (by simp [h]); have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
    have h13 : v1 ≠ v3 := fun h => hnd2.1 (by simp [h]); have h23 : v2 ≠ v3 := fun h => hnd3.1 (by simp [h])
    simp [h23.symm, h13.symm, h03.symm, h12.symm, h02.symm, h01.symm]
  have hLrev_ch : AdjChain G [v3, v2, v1, v0] := ⟨hLch.2.2.1.symm, hLch.2.1.symm, hLch.1.symm, trivial⟩
  have hnoL : ∀ u : Fin n, u ∉ [v0, v1, v2, v3] → ∀ w ∈ [v0, v1, v2, v3], ¬ G.Adj u w := fun u huL w hw => by
    have huR : u ∉ [v3, v2, v1, v0] := fun h => huL (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h | h <;> simp [h])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw
    · rw [hw]; exact (hno_half v0 v1 v2 v3 hLnd hLch u huL).1
    · rw [hw]; exact (hno_half v0 v1 v2 v3 hLnd hLch u huL).2
    · rw [hw]; exact (hno_half v3 v2 v1 v0 hLrev_nd hLrev_ch u huR).2
    · rw [hw]; exact (hno_half v3 v2 v1 v0 hLrev_nd hLrev_ch u huR).1
  let Ls := ([v0, v1, v2, v3] : List (Fin n)).toFinset
  have hLcard : Ls.card = 4 := by rw [List.toFinset_card_of_nodup hLnd]; rfl
  have hrem : (Finset.univ \ Ls).card = n - 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hLcard]
  rcases hn with rfl | rfl
  · obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hrem
    have hnotL : ∀ u ∈ ({x, y} : Finset (Fin 6)), u ∉ [v0, v1, v2, v3] := fun u hu hm =>
      (Finset.mem_sdiff.mp (hUeq ▸ hu)).2 (List.mem_toFinset.mpr hm)
    have hcomm : ∀ w : Fin 6, w ≠ x → w ≠ y → (G.Adj x w ↔ G.Adj y w) := fun w hwx hwy => by
      have hwL : w ∈ [v0, v1, v2, v3] := by
        by_contra hnL
        have hm : w ∈ ({x, y} : Finset (Fin 6)) := hUeq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simpa [Ls] using hnL⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hwx rfl
        · exact hwy rfl
      exact ⟨fun h => absurd h (hnoL x (hnotL x (by simp)) w hwL), fun h => absurd h (hnoL y (hnotL y (by simp)) w hwL)⟩
    by_cases exy : G.Adj x y
    · exact htw ⟨x, y, Or.inl ⟨hxy, exy, hcomm⟩⟩
    · exact htw ⟨x, y, Or.inr ⟨hxy, exy, hcomm⟩⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, hUeq⟩ := Finset.card_eq_three.mp hrem
    have hnotL : ∀ u ∈ ({x, y, z} : Finset (Fin 7)), u ∉ [v0, v1, v2, v3] := fun u hu hm =>
      (Finset.mem_sdiff.mp (hUeq ▸ hu)).2 (List.mem_toFinset.mpr hm)
    let f3 : Fin 3 → Fin 7 := ![x, y, z]
    have hf3 : Function.Injective f3 := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [f3] at hij ⊢ <;>
        first | exact absurd hij hxy | exact absurd hij.symm hxy | exact absurd hij hxz
              | exact absurd hij.symm hxz | exact absurd hij hyz | exact absurd hij.symm hyz
    obtain ⟨a, b, htab⟩ := n3_hasTwin (G.comap f3)
    have hmem3 : ∀ i : Fin 3, f3 i ∈ ({x, y, z} : Finset (Fin 7)) := fun i => by fin_cases i <;> simp [f3]
    have hcomm : ∀ (hc : ∀ k : Fin 3, k ≠ a → k ≠ b → (G.Adj (f3 a) (f3 k) ↔ G.Adj (f3 b) (f3 k))) (w : Fin 7),
        w ≠ f3 a → w ≠ f3 b → (G.Adj (f3 a) w ↔ G.Adj (f3 b) w) := fun hc w hwa hwb => by
      by_cases hwL : w ∈ [v0, v1, v2, v3]
      · exact ⟨fun h => absurd h (hnoL _ (hnotL _ (hmem3 a)) w hwL), fun h => absurd h (hnoL _ (hnotL _ (hmem3 b)) w hwL)⟩
      · have hwU : w ∈ ({x, y, z} : Finset (Fin 7)) := hUeq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simpa [Ls] using hwL⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
        have hexk : ∃ k : Fin 3, w = f3 k := by
          rcases hwU with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨k, rfl⟩ := hexk
        exact hc k (fun h => hwa (by rw [h])) (fun h => hwb (by rw [h]))
    rcases htab with ⟨hab, eab, hc⟩ | ⟨hab, hnab, hc⟩
    · exact htw ⟨f3 a, f3 b, Or.inl ⟨hf3.ne hab, eab, hcomm hc⟩⟩
    · exact htw ⟨f3 a, f3 b, Or.inr ⟨hf3.ne hab, hnab, hcomm hc⟩⟩

lemma n6_tree_len5_W21 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hdeg1 : ∀ v : Fin 6, 1 ≤ deg G v) (v0 v1 v2 v3 v4 : Fin 6)
    (hLnd : ([v0, v1, v2, v3, v4] : List (Fin 6)).Nodup)
    (hLch : AdjChain G [v0, v1, v2, v3, v4])
    (hLmax : ∀ P : List (Fin 6), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 5) :
    Nonempty (G ≃g graphW21) := by
  have hLcard : ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup hLnd]; rfl
  have hrem1 : (Finset.univ \ ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hLcard]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem1
  have hx_mem : x ∈ Finset.univ \ ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset := by rw [hx_eq]; simp
  have hxL : x ∉ [v0, v1, v2, v3, v4] := by
    rw [Finset.mem_sdiff, List.mem_toFinset] at hx_mem; exact hx_mem.2
  have hall6 : ∀ w : Fin 6, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = x := fun w => by
    by_cases hw : w ∈ ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset
    · rw [List.mem_toFinset] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h <;> simp [h]
    · have : w ∈ ({x} : Finset (Fin 6)) := hx_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      simp only [Finset.mem_singleton] at this; simp [this]
  have hlen5 : ([v0, v1, v2, v3, v4] : List (Fin 6)).length = 5 := rfl
  have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 5) →
      ¬ G.Adj ([v0, v1, v2, v3, v4][i]'(by omega)) ([v0, v1, v2, v3, v4][j]'(by omega)) :=
    fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4] hLnd hLch i j hij (by omega)
  have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
  have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
  have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
  have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
  have hnx0 : ¬ G.Adj x v0 := fun h => by
    have := hLmax (x :: [v0, v1, v2, v3, v4]) (by simp) (List.nodup_cons.mpr ⟨hxL, hLnd⟩) ⟨h, hLch⟩
    simp at this
  have hnx4 : ¬ G.Adj x v4 := fun h => by
    have hnd' : ([v0, v1, v2, v3, v4, x] : List (Fin 6)).Nodup := by
      simpa using nodup_append_singleton hLnd hxL
    have := hLmax [v0, v1, v2, v3, v4, x] (by simp) hnd' ⟨hLch.1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, h.symm, trivial⟩
    simp at this
  have hx_atmost1 : ∀ i j : ℕ, (hij : i < j) → (hj : j < 5) →
      G.Adj x ([v0, v1, v2, v3, v4][i]'(by omega)) → G.Adj x ([v0, v1, v2, v3, v4][j]'(by omega)) → False :=
    fun i j hij hj ei ej => acyclic_ext_atmost1 hac [v0, v1, v2, v3, v4] hLnd hLch x hxL i j hij (by omega) ei ej
  have hnx1 : ¬ G.Adj x v1 := fun hx1 => by
    have hnx2 : ¬ G.Adj x v2 := fun hx2 => hx_atmost1 1 2 (by omega) (by omega) hx1 hx2
    have hnx3 : ¬ G.Adj x v3 := fun hx3 => hx_atmost1 1 3 (by omega) (by omega) hx1 hx3
    refine htw ⟨x, v0, Or.inr ⟨fun h => hxL (by simp [h]), hnx0, fun z hzx hz0 => ?_⟩⟩
    rcases hall6 z with hz | hz | hz | hz | hz | hz
    · exact absurd hz hz0
    · rw [hz]; exact ⟨fun _ => hLch.1, fun _ => hx1⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx2, fun h => absurd h hn02⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx3, fun h => absurd h hn03⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx4, fun h => absurd h hn04⟩
    · exact absurd hz hzx
  have hnx3 : ¬ G.Adj x v3 := fun hx3 => by
    have hnx2 : ¬ G.Adj x v2 := fun hx2 => hx_atmost1 2 3 (by omega) (by omega) hx2 hx3
    refine htw ⟨x, v4, Or.inr ⟨fun h => hxL (by simp [h]), hnx4, fun z hzx hz4 => ?_⟩⟩
    rcases hall6 z with hz | hz | hz | hz | hz | hz
    · rw [hz]; exact ⟨fun h => absurd h hnx0, fun h => absurd h.symm hn04⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx1, fun h => absurd h.symm hn14⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx2, fun h => absurd h.symm hn24⟩
    · rw [hz]; exact ⟨fun _ => hLch.2.2.2.1.symm, fun _ => hx3⟩
    · exact absurd hz hz4
    · exact absurd hz hzx
  have ex2 : G.Adj x v2 := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdeg1 x; change 1 ≤ (nbhd G x).card at this; omega : 0 < (nbhd G x).card)
    rw [mem_nbhd] at hw
    rcases hall6 w with hw' | hw' | hw' | hw' | hw' | hw'
    · exact absurd (hw' ▸ hw) hnx0
    · exact absurd (hw' ▸ hw) hnx1
    · exact hw' ▸ hw
    · exact absurd (hw' ▸ hw) hnx3
    · exact absurd (hw' ▸ hw) hnx4
    · exact absurd (hw' ▸ hw) G.irrefl
  let f : Fin 6 → Fin 6 := ![v4, v0, x, v1, v3, v2]
  have hsurj : Function.Surjective f := fun w => by
    rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let e := equivOfInj f (Finite.injective_iff_surjective.mpr hsurj)
  have e01 := hLch.1; have e12 := hLch.2.1; have e23 := hLch.2.2.1; have e34 := hLch.2.2.2.1
  let iso : graphW21 ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j; change G.Adj (f i) (f j) ↔ graphW21.Adj i j
        fin_cases i <;> fin_cases j <;>
          simp [f, graphW21, graphOfMat, matW21,
            e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, ex2, ex2.symm,
            hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04,
            hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn24, not_adj_symm hn24,
            hnx0, not_adj_symm hnx0, hnx1, not_adj_symm hnx1, hnx3, not_adj_symm hnx3,
            hnx4, not_adj_symm hnx4] }
  exact ⟨iso.symm⟩

lemma n6_twinFree_tree_classify (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (hac : Acyclic G) (hdeg1 : ∀ v : Fin 6, 1 ≤ deg G v) :
    Nonempty (G ≃g pathGraph 6) ∨ Nonempty (G ≃g graphW21) := by
  obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_simple_path (by omega) G
  have hLle6 : L.length ≤ 6 := by
    rw [← List.toFinset_card_of_nodup hLnd]; exact (Finset.card_le_univ _).trans (by simp)
  have hLge2 : 2 ≤ L.length := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdeg1 0; change 1 ≤ (nbhd G 0).card at this; omega : 0 < (nbhd G 0).card)
    rw [mem_nbhd] at hw
    exact hLmax [0, w] (by simp) (by simp [G.ne_of_adj hw]) ⟨hw, trivial⟩
  have hLge4 := acyclic_twinFree_path_ge4 G htw hac L hLnd hLch hLmax hLge2
  have hLcases : L.length = 4 ∨ L.length = 5 ∨ L.length = 6 := by omega
  rcases hLcases with h4 | h5 | h6
  · match L with
    | [v0, v1, v2, v3] =>
      exact False.elim (acyclic_twinFree_len4_false (Or.inl rfl) G htw hac v0 v1 v2 v3 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3))
  · match L with
    | [v0, v1, v2, v3, v4] =>
      exact Or.inr (n6_tree_len5_W21 G htw hac hdeg1 v0 v1 v2 v3 v4 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3))
  · match L with
    | [v0, v1, v2, v3, v4, v5] =>
      left
      let f : Fin 6 → Fin 6 := ![v0, v1, v2, v3, v4, v5]
      have hlen6 : ([v0, v1, v2, v3, v4, v5] : List (Fin 6)).length = 6 := rfl
      have hf : Function.Injective f := by
        intro a b hab
        have h1 : ([v0, v1, v2, v3, v4, v5] : List (Fin 6))[a.val]'(by omega) =
            ([v0, v1, v2, v3, v4, v5] : List (Fin 6))[b.val]'(by omega) := by
          fin_cases a <;> fin_cases b <;> first | rfl | simpa [f] using hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp h1)
      let e := equivOfInj f hf
      have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 6) →
          ¬ G.Adj ([v0, v1, v2, v3, v4, v5][i]'(by omega)) ([v0, v1, v2, v3, v4, v5][j]'(by omega)) :=
        fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4, v5] hLnd hLch i j hij (by omega)
      have e01 := hLch.1; have e12 := hLch.2.1; have e23 := hLch.2.2.1
      have e34 := hLch.2.2.2.1; have e45 := hLch.2.2.2.2.1
      have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
      have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
      have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
      have hn05 : ¬ G.Adj v0 v5 := hnochord 0 5 (by omega) (by omega)
      have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
      have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
      have hn15 : ¬ G.Adj v1 v5 := hnochord 1 5 (by omega) (by omega)
      have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
      have hn25 : ¬ G.Adj v2 v5 := hnochord 2 5 (by omega) (by omega)
      have hn35 : ¬ G.Adj v3 v5 := hnochord 3 5 (by omega) (by omega)
      let iso : pathGraph 6 ≃g G :=
        { toEquiv := e
          map_rel_iff' := by
            intro i j; change G.Adj (f i) (f j) ↔ (pathGraph 6).Adj i j
            fin_cases i <;> fin_cases j <;>
              simp [f, pathGraph_adj,
                e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, e45, e45.symm,
                hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04,
                hn05, not_adj_symm hn05, hn13, not_adj_symm hn13, hn14, not_adj_symm hn14,
                hn15, not_adj_symm hn15, hn24, not_adj_symm hn24, hn25, not_adj_symm hn25,
                hn35, not_adj_symm hn35] }
      exact ⟨iso.symm⟩

lemma H1_at_6_twinFree_noC456 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) :
    q G + q Gᶜ ≤ 6 + 2 := by
  have he6 := n6_twinFree_noC456_edges_le_6 G htw h4 h5 h6
  have hec9 : 9 ≤ edgeCount Gᶜ := by
    have hsum := edgeCount_add_compl G
    have h15 : 6 * (6 - 1) / 2 = 15 := rfl
    rw [h15] at hsum; omega
  have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
  have hc6c : HasCycle Gᶜ 6 := n6_dense_C6 Gᶜ htwc hec9
  have hqc3 : q Gᶜ ≤ 3 := by have := q_le_of_cycle6 hc6c; omega
  by_cases h3 : HasCycle G 3
  · have := q_le_of_cycle3 h3; omega
  · by_cases hiso : ∃ v : Fin 6, deg G v = 0
    · obtain ⟨v, hv⟩ := hiso
      have hv0 : ∀ w, ¬ G.Adj v w := fun w hw => by
        have := Finset.card_pos.mpr ⟨w, mem_nbhd.mpr hw⟩; change 0 < deg G v at this; omega
      have hq5 : q G ≤ 5 := (q_le_of_isolated (by omega) G v hv0).trans (q_le_card _)
      omega
    · push Not at hiso
      have hdeg1 : ∀ v : Fin 6, 1 ≤ deg G v := fun v => Nat.pos_of_ne_zero (hiso v)
      rcases n6_twinFree_tree_classify G htw (acyclic_of_no_cycles6 (by omega) h3 h4 h5 h6) hdeg1 with
        hP6 | hW21
      · obtain ⟨eP6⟩ := hP6
        have hqc2 : q Gᶜ ≤ 2 := by
          obtain ⟨ec⟩ := iso_compl eP6
          rw [q_iso ec]; exact q_P6c_le_two
        have := q_le_card G; omega
      · obtain ⟨eW21⟩ := hW21
        have hq5 : q G ≤ 5 := by rw [q_iso eW21]; exact q_graphW21_le_five
        omega

lemma H1_at_6 (G : SimpleGraph (Fin 6)) : q G + q Gᶜ ≤ 6 + 2 := by
  by_cases htw : HasTwin G
  · obtain ⟨u, v, ht⟩ := htw
    by_cases hP5 : Nonempty (delVert G v ≃g pathGraph 5)
    · obtain ⟨eP5⟩ := hP5; exact twinExt_P5 G u v ht eP5
    · by_cases hP5c : Nonempty (delVert G v ≃g (pathGraph 5)ᶜ)
      · obtain ⟨eP5c⟩ := hP5c
        obtain ⟨ec⟩ := iso_compl eP5c
        rw [compl_compl, delVert_compl] at ec
        have := twinExt_P5 Gᶜ u v (isTwin_compl.mpr ht) ec
        rw [compl_compl] at this; omega
      · by_cases hT : Nonempty (delVert G v ≃g T22)
        · obtain ⟨eT⟩ := hT; exact twinExt_T22 G u v ht eT
        · exact twin_induction G u v ht (H1_at_5 (delVert G v) hP5 hP5c hT)
  · by_cases hG : HasCycle G 4 ∨ HasCycle G 5 ∨ HasCycle G 6
    · have hqG4 : q G ≤ 4 := by
        rcases hG with h4 | h5 | h6
        · have := q_le_of_cycle4 h4; omega
        · have := q_le_of_cycle5 h5; omega
        · have := q_le_of_cycle6 h6; omega
      by_cases hGc : HasCycle Gᶜ 4 ∨ HasCycle Gᶜ 5 ∨ HasCycle Gᶜ 6
      · have hqGc4 : q Gᶜ ≤ 4 := by
          rcases hGc with h4 | h5 | h6
          · have := q_le_of_cycle4 h4; omega
          · have := q_le_of_cycle5 h5; omega
          · have := q_le_of_cycle6 h6; omega
        omega
      · push Not at hGc
        have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
        have := H1_at_6_twinFree_noC456 Gᶜ htwc hGc.1 hGc.2.1 hGc.2.2
        rw [compl_compl] at this; omega
    · push Not at hG
      exact H1_at_6_twinFree_noC456 G htw hG.1 hG.2.1 hG.2.2

-- ---- Case n = 7 ----

lemma q_compl_le_two_of_map_H7 {G : SimpleGraph (Fin 7)} (f : Fin 7 → Fin 7)
    (hsurj : Function.Surjective f) (eH : Fin 7 ≃ Fin 7)
    (hsub : ∀ i j : Fin 7, G.Adj (f i) (f j) → graphH7.Adj (eH i) (eH j)) : q Gᶜ ≤ 2 := by
  let ef := equivOfInj f (Finite.injective_iff_surjective.mpr hsurj)
  refine q_compl_le_two_of_sub_H7 (ef.symm.trans eH) fun u v huv => ?_
  have hu : f (ef.symm u) = u := ef.apply_symm_apply u
  have hv : f (ef.symm v) = v := ef.apply_symm_apply v
  exact hsub (ef.symm u) (ef.symm v) (by rwa [hu, hv])

lemma q_eq_of_map_iso {G H : SimpleGraph (Fin 7)} (f : Fin 7 → Fin 7)
    (hsurj : Function.Surjective f) (hiff : ∀ i j : Fin 7, G.Adj (f i) (f j) ↔ H.Adj i j) :
    q G = q H := by
  let ef := equivOfInj f (Finite.injective_iff_surjective.mpr hsurj)
  exact (q_iso ({ toEquiv := ef, map_rel_iff' := fun {i j} => hiff i j } : H ≃g G)).symm

def eH7_P7 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 3, 4, 2, 5, 1, 6], invFun := ![0, 5, 3, 1, 2, 4, 6],
    left_inv := by decide, right_inv := by decide }

def eH7_S421 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 6, 1, 3, 5, 4, 2], invFun := ![0, 2, 6, 3, 5, 4, 1],
    left_inv := by decide, right_inv := by decide }

def eH7_T33 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 1, 6, 3, 4, 5, 2], invFun := ![0, 1, 6, 3, 4, 5, 2],
    left_inv := by decide, right_inv := by decide }

def eH7_T42 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 1, 6, 3, 4, 2, 5], invFun := ![0, 1, 5, 3, 4, 6, 2],
    left_inv := by decide, right_inv := by decide }

lemma n7_tree_len5_W30 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hdeg1 : ∀ v : Fin 7, 1 ≤ deg G v) (v0 v1 v2 v3 v4 : Fin 7)
    (hLnd : ([v0, v1, v2, v3, v4] : List (Fin 7)).Nodup)
    (hLch : AdjChain G [v0, v1, v2, v3, v4])
    (hLmax : ∀ P : List (Fin 7), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 5) :
    q G ≤ 5 := by
  let Ls := ([v0, v1, v2, v3, v4] : List (Fin 7)).toFinset
  have hLcard : Ls.card = 5 := by rw [List.toFinset_card_of_nodup hLnd]; rfl
  have hrem2 : (Finset.univ \ Ls).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hLcard]
  obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hrem2
  have hnotL : ∀ u ∈ ({x, y} : Finset (Fin 7)), u ∉ [v0, v1, v2, v3, v4] := fun u hu hmem => by
    have hm : u ∈ Finset.univ \ Ls := hUeq ▸ hu
    rw [Finset.mem_sdiff, List.mem_toFinset] at hm; exact hm.2 hmem
  have hall7 : ∀ w : Fin 7, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = x ∨ w = y := fun w => by
    by_cases hw : w ∈ Ls
    · rw [List.mem_toFinset] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h <;> simp [h]
    · have : w ∈ ({x, y} : Finset (Fin 7)) := hUeq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h <;> simp [h]
  have hlen5 : ([v0, v1, v2, v3, v4] : List (Fin 7)).length = 5 := rfl
  have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 5) →
      ¬ G.Adj ([v0, v1, v2, v3, v4][i]'(by omega)) ([v0, v1, v2, v3, v4][j]'(by omega)) :=
    fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4] hLnd hLch i j hij (by omega)
  have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
  have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
  have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
  have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
  have hno04 : ∀ u ∈ ({x, y} : Finset (Fin 7)), ¬ G.Adj u v0 ∧ ¬ G.Adj u v4 := fun u hu => by
    have huL := hnotL u hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hLmax (u :: [v0, v1, v2, v3, v4]) (by simp) (List.nodup_cons.mpr ⟨huL, hLnd⟩) ⟨h, hLch⟩; simp at this
    · have hnd' : ([v0, v1, v2, v3, v4, u] : List (Fin 7)).Nodup := by simpa using nodup_append_singleton hLnd huL
      have := hLmax [v0, v1, v2, v3, v4, u] (by simp) hnd' ⟨hLch.1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, h.symm, trivial⟩; simp at this
  have hu_atmost1 : ∀ u ∈ ({x, y} : Finset (Fin 7)), ∀ i j : ℕ, (hij : i < j) → (hj : j < 5) →
      G.Adj u ([v0, v1, v2, v3, v4][i]'(by omega)) → G.Adj u ([v0, v1, v2, v3, v4][j]'(by omega)) → False :=
    fun u hu i j hij hj ei ej => acyclic_ext_atmost1 hac [v0, v1, v2, v3, v4] hLnd hLch u (hnotL u hu) i j hij (by change j < 5; omega) ei ej
  by_cases exy : G.Adj x y
  · have hnd1 := List.nodup_cons.mp hLnd; have hnd2 := List.nodup_cons.mp hnd1.2; have hnd3 := List.nodup_cons.mp hnd2.2
    have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h])
    have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
    have h03 : v0 ≠ v3 := fun h => hnd1.1 (by simp [h])
    have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
    have h13 : v1 ≠ v3 := fun h => hnd2.1 (by simp [h])
    have h23 : v2 ≠ v3 := fun h => hnd3.1 (by simp [h])
    have hno13 : ∀ u v : Fin 7, u ∈ ({x, y} : Finset (Fin 7)) → v ∈ ({x, y} : Finset (Fin 7)) →
        G.Adj u v → ¬ G.Adj u v1 ∧ ¬ G.Adj u v3 := fun u v hu hv euv => by
      have huL := hnotL u hu; have hvL := hnotL v hv; have huv := G.ne_of_adj euv
      refine ⟨fun hu1 => ?_, fun hu3 => ?_⟩
      · have hnd6 : ([v, u, v1, v2, v3, v4] : List (Fin 7)).Nodup :=
          List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with h1 | h1
            · exact huv h1.symm
            · exact hvL (List.mem_cons_of_mem v0 h1),
            List.nodup_cons.mpr ⟨fun h => huL (List.mem_cons_of_mem v0 h), hnd1.2⟩⟩
        have := hLmax [v, u, v1, v2, v3, v4] (by simp) hnd6 ⟨euv.symm, hu1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, trivial⟩; simp at this
      · have hnd4r : ([v3, v2, v1, v0] : List (Fin 7)).Nodup := by
          simp [h23.symm, h13.symm, h03.symm, h12.symm, h02.symm, h01.symm]
        have hsub : ∀ t ∈ ([v3, v2, v1, v0] : List (Fin 7)), t ∈ [v0, v1, v2, v3, v4] := fun t ht => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢; rcases ht with h | h | h | h <;> simp [h]
        have hnd6 : ([v, u, v3, v2, v1, v0] : List (Fin 7)).Nodup :=
          List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with h1 | h1
            · exact huv h1.symm
            · exact hvL (hsub _ h1),
            List.nodup_cons.mpr ⟨fun h => huL (hsub _ h), hnd4r⟩⟩
        have := hLmax [v, u, v3, v2, v1, v0] (by simp) hnd6 ⟨euv.symm, hu3, hLch.2.2.1.symm, hLch.2.1.symm, hLch.1.symm, trivial⟩; simp at this
    have hx04 := hno04 x (by simp); have hy04 := hno04 y (by simp)
    have hx13 := hno13 x y (by simp) (by simp) exy; have hy13 := hno13 y x (by simp) (by simp) exy.symm
    have hxv2 : x ≠ v2 := fun h => hnotL x (by simp) (by simp [h])
    have hyv2 : y ≠ v2 := fun h => hnotL y (by simp) (by simp [h])
    have hnot_both : ¬ (G.Adj x v2 ∧ G.Adj y v2) := fun ⟨hx2, hy2⟩ =>
      hac [x, y, v2] (by simp) (by simp [hxy, hxv2, hyv2]) ⟨exy, hy2, trivial⟩ x v2 rfl rfl hx2.symm
    have hnot_neither : G.Adj x v2 ∨ G.Adj y v2 := by
      by_contra hn; push Not at hn
      refine htw ⟨x, y, Or.inl ⟨hxy, exy, fun w hwx hwy => ?_⟩⟩
      rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
      · rw [hw]; exact ⟨fun h => absurd h hx04.1, fun h => absurd h hy04.1⟩
      · rw [hw]; exact ⟨fun h => absurd h hx13.1, fun h => absurd h hy13.1⟩
      · rw [hw]; exact ⟨fun h => absurd h hn.1, fun h => absurd h hn.2⟩
      · rw [hw]; exact ⟨fun h => absurd h hx13.2, fun h => absurd h hy13.2⟩
      · rw [hw]; exact ⟨fun h => absurd h hx04.2, fun h => absurd h hy04.2⟩
      · exact absurd hw hwx
      · exact absurd hw hwy
    have hfinish : ∀ p1 p2 : Fin 7, (∀ w : Fin 7, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = p1 ∨ w = p2) →
        G.Adj p1 p2 → G.Adj p1 v2 → ¬ G.Adj p1 v0 → ¬ G.Adj p1 v1 → ¬ G.Adj p1 v3 → ¬ G.Adj p1 v4 →
        ¬ G.Adj p2 v0 → ¬ G.Adj p2 v1 → ¬ G.Adj p2 v2 → ¬ G.Adj p2 v3 → ¬ G.Adj p2 v4 → q G ≤ 5 := by
      intro p1 p2 hall' epq ep2 hp0 hp1 hp3 hp4 hq0 hq1 hq2 hq3 hq4
      let f : Fin 7 → Fin 7 := ![p2, v0, v4, v3, v1, p1, v2]
      have hsurj : Function.Surjective f := fun w => by
        rcases hall' w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
      have e01 := hLch.1; have e12 := hLch.2.1; have e23 := hLch.2.2.1; have e34 := hLch.2.2.2.1
      rw [q_eq_of_map_iso f hsurj (H := graphW30) (fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [f, graphW30, graphOfMat, matW30,
            e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, epq, epq.symm, ep2, ep2.symm,
            hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04,
            hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn24, not_adj_symm hn24,
            hp0, not_adj_symm hp0, hp1, not_adj_symm hp1, hp3, not_adj_symm hp3, hp4, not_adj_symm hp4,
            hq0, not_adj_symm hq0, hq1, not_adj_symm hq1, hq2, not_adj_symm hq2, hq3, not_adj_symm hq3, hq4, not_adj_symm hq4])]
      exact q_graphW30_le_five
    rcases hnot_neither with hx2 | hy2
    · exact hfinish x y hall7 exy hx2 hx04.1 hx13.1 hx13.2 hx04.2 hy04.1 hy13.1 (fun h => hnot_both ⟨hx2, h⟩) hy13.2 hy04.2
    · exact hfinish y x (fun w => by rcases hall7 w with h | h | h | h | h | h | h <;> simp [h])
        exy.symm hy2 hy04.1 hy13.1 hy13.2 hy04.2 hx04.1 hx13.1 (fun h => hnot_both ⟨h, hy2⟩) hx13.2 hx04.2
  · exfalso
    have hmust2 : ∀ u ∈ ({x, y} : Finset (Fin 7)), G.Adj u v2 ∧ ¬ G.Adj u v1 ∧ ¬ G.Adj u v3 := fun u hu => by
      have hu04 := hno04 u hu; have huL := hnotL u hu
      have hnuU : ∀ w ∈ ({x, y} : Finset (Fin 7)), ¬ G.Adj u w := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact G.irrefl | exact exy | exact not_adj_symm exy
      have hnu1 : ¬ G.Adj u v1 := fun hu1 => by
        have hnu2 : ¬ G.Adj u v2 := fun hu2 => hu_atmost1 u hu 1 2 (by omega) (by omega) hu1 hu2
        have hnu3 : ¬ G.Adj u v3 := fun hu3 => hu_atmost1 u hu 1 3 (by omega) (by omega) hu1 hu3
        refine htw ⟨u, v0, Or.inr ⟨fun h => huL (by simp [h]), hu04.1, fun w hwu hw0 => ?_⟩⟩
        rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
        · exact absurd hw hw0
        · rw [hw]; exact ⟨fun _ => hLch.1, fun _ => hu1⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu2, fun h => absurd h hn02⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu3, fun h => absurd h hn03⟩
        · rw [hw]; exact ⟨fun h => absurd h hu04.2, fun h => absurd h hn04⟩
        · rw [hw]; exact ⟨fun h => absurd h (hnuU x (by simp)), fun h => absurd h.symm (hno04 x (by simp)).1⟩
        · rw [hw]; exact ⟨fun h => absurd h (hnuU y (by simp)), fun h => absurd h.symm (hno04 y (by simp)).1⟩
      have hnu3 : ¬ G.Adj u v3 := fun hu3 => by
        have hnu2 : ¬ G.Adj u v2 := fun hu2 => hu_atmost1 u hu 2 3 (by omega) (by omega) hu2 hu3
        refine htw ⟨u, v4, Or.inr ⟨fun h => huL (by simp [h]), hu04.2, fun w hwu hw4 => ?_⟩⟩
        rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
        · rw [hw]; exact ⟨fun h => absurd h hu04.1, fun h => absurd h.symm hn04⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu1, fun h => absurd h.symm hn14⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu2, fun h => absurd h.symm hn24⟩
        · rw [hw]; exact ⟨fun _ => hLch.2.2.2.1.symm, fun _ => hu3⟩
        · exact absurd hw hw4
        · rw [hw]; exact ⟨fun h => absurd h (hnuU x (by simp)), fun h => absurd h.symm (hno04 x (by simp)).2⟩
        · rw [hw]; exact ⟨fun h => absurd h (hnuU y (by simp)), fun h => absurd h.symm (hno04 y (by simp)).2⟩
      have hu2 : G.Adj u v2 := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdeg1 u; change 1 ≤ (nbhd G u).card at this; omega : 0 < (nbhd G u).card)
        rw [mem_nbhd] at hw
        rcases hall7 w with hw' | hw' | hw' | hw' | hw' | hw' | hw'
        · exact absurd (hw' ▸ hw) hu04.1
        · exact absurd (hw' ▸ hw) hnu1
        · exact hw' ▸ hw
        · exact absurd (hw' ▸ hw) hnu3
        · exact absurd (hw' ▸ hw) hu04.2
        · exact absurd (hw' ▸ hw) (hnuU x (by simp))
        · exact absurd (hw' ▸ hw) (hnuU y (by simp))
      exact ⟨hu2, hnu1, hnu3⟩
    have hx := hmust2 x (by simp); have hy := hmust2 y (by simp)
    have hx04 := hno04 x (by simp); have hy04 := hno04 y (by simp)
    refine htw ⟨x, y, Or.inr ⟨hxy, exy, fun w hwx hwy => ?_⟩⟩
    rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
    · rw [hw]; exact ⟨fun h => absurd h hx04.1, fun h => absurd h hy04.1⟩
    · rw [hw]; exact ⟨fun h => absurd h hx.2.1, fun h => absurd h hy.2.1⟩
    · rw [hw]; exact ⟨fun _ => hy.1, fun _ => hx.1⟩
    · rw [hw]; exact ⟨fun h => absurd h hx.2.2, fun h => absurd h hy.2.2⟩
    · rw [hw]; exact ⟨fun h => absurd h hx04.2, fun h => absurd h hy04.2⟩
    · exact absurd hw hwx
    · exact absurd hw hwy

lemma n7_tree_len6_H7 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hdeg1 : ∀ v : Fin 7, 1 ≤ deg G v) (v0 v1 v2 v3 v4 v5 : Fin 7)
    (hLnd : ([v0, v1, v2, v3, v4, v5] : List (Fin 7)).Nodup)
    (hLch : AdjChain G [v0, v1, v2, v3, v4, v5])
    (hLmax : ∀ P : List (Fin 7), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 6) :
    q Gᶜ ≤ 2 := by
  let Ls := ([v0, v1, v2, v3, v4, v5] : List (Fin 7)).toFinset
  have hLcard : Ls.card = 6 := by rw [List.toFinset_card_of_nodup hLnd]; rfl
  have hrem1 : (Finset.univ \ Ls).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hLcard]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem1
  have hx_mem : x ∈ Finset.univ \ Ls := by rw [hx_eq]; simp
  have hxL : x ∉ [v0, v1, v2, v3, v4, v5] := by rw [Finset.mem_sdiff, List.mem_toFinset] at hx_mem; exact hx_mem.2
  have hall7 : ∀ w : Fin 7, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = v5 ∨ w = x := fun w => by
    by_cases hw : w ∈ Ls
    · rw [List.mem_toFinset] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h <;> simp [h]
    · have : w ∈ ({x} : Finset (Fin 7)) := hx_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      simp only [Finset.mem_singleton] at this; simp [this]
  have hlen6 : ([v0, v1, v2, v3, v4, v5] : List (Fin 7)).length = 6 := rfl
  have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 6) →
      ¬ G.Adj ([v0, v1, v2, v3, v4, v5][i]'(by omega)) ([v0, v1, v2, v3, v4, v5][j]'(by omega)) :=
    fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4, v5] hLnd hLch i j hij (by omega)
  have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
  have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
  have hn05 : ¬ G.Adj v0 v5 := hnochord 0 5 (by omega) (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
  have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
  have hn15 : ¬ G.Adj v1 v5 := hnochord 1 5 (by omega) (by omega)
  have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
  have hn25 : ¬ G.Adj v2 v5 := hnochord 2 5 (by omega) (by omega)
  have hn35 : ¬ G.Adj v3 v5 := hnochord 3 5 (by omega) (by omega)
  have hnx0 : ¬ G.Adj x v0 := fun h => by
    have := hLmax (x :: [v0, v1, v2, v3, v4, v5]) (by simp) (List.nodup_cons.mpr ⟨hxL, hLnd⟩) ⟨h, hLch⟩; simp at this
  have hnx5 : ¬ G.Adj x v5 := fun h => by
    have hnd' : ([v0, v1, v2, v3, v4, v5, x] : List (Fin 7)).Nodup := by simpa using nodup_append_singleton hLnd hxL
    have := hLmax [v0, v1, v2, v3, v4, v5, x] (by simp) hnd' ⟨hLch.1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, hLch.2.2.2.2.1, h.symm, trivial⟩; simp at this
  have hx_atmost1 : ∀ i j : ℕ, (hij : i < j) → (hj : j < 6) →
      G.Adj x ([v0, v1, v2, v3, v4, v5][i]'(by omega)) → G.Adj x ([v0, v1, v2, v3, v4, v5][j]'(by omega)) → False :=
    fun i j hij hj ei ej => acyclic_ext_atmost1 hac [v0, v1, v2, v3, v4, v5] hLnd hLch x hxL i j hij (by change j < 6; omega) ei ej
  have hnx1 : ¬ G.Adj x v1 := fun hx1 => by
    have hnx2 : ¬ G.Adj x v2 := fun h => hx_atmost1 1 2 (by omega) (by omega) hx1 h
    have hnx3 : ¬ G.Adj x v3 := fun h => hx_atmost1 1 3 (by omega) (by omega) hx1 h
    have hnx4 : ¬ G.Adj x v4 := fun h => hx_atmost1 1 4 (by omega) (by omega) hx1 h
    refine htw ⟨x, v0, Or.inr ⟨fun h => hxL (by simp [h]), hnx0, fun w hwx hw0 => ?_⟩⟩
    rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
    · exact absurd hw hw0
    · rw [hw]; exact ⟨fun _ => hLch.1, fun _ => hx1⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx2, fun h => absurd h hn02⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx3, fun h => absurd h hn03⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx4, fun h => absurd h hn04⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx5, fun h => absurd h hn05⟩
    · exact absurd hw hwx
  have hnx4 : ¬ G.Adj x v4 := fun hx4 => by
    have hnx2 : ¬ G.Adj x v2 := fun h => hx_atmost1 2 4 (by omega) (by omega) h hx4
    have hnx3 : ¬ G.Adj x v3 := fun h => hx_atmost1 3 4 (by omega) (by omega) h hx4
    refine htw ⟨x, v5, Or.inr ⟨fun h => hxL (by simp [h]), hnx5, fun w hwx hw5 => ?_⟩⟩
    rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
    · rw [hw]; exact ⟨fun h => absurd h hnx0, fun h => absurd h.symm hn05⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx1, fun h => absurd h.symm hn15⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx2, fun h => absurd h.symm hn25⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx3, fun h => absurd h.symm hn35⟩
    · rw [hw]; exact ⟨fun _ => hLch.2.2.2.2.1.symm, fun _ => hx4⟩
    · exact absurd hw hw5
    · exact absurd hw hwx
  have hx23 : G.Adj x v2 ∨ G.Adj x v3 := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdeg1 x; change 1 ≤ (nbhd G x).card at this; omega : 0 < (nbhd G x).card)
    rw [mem_nbhd] at hw
    rcases hall7 w with hw' | hw' | hw' | hw' | hw' | hw' | hw'
    · exact absurd (hw' ▸ hw) hnx0
    · exact absurd (hw' ▸ hw) hnx1
    · exact Or.inl (hw' ▸ hw)
    · exact Or.inr (hw' ▸ hw)
    · exact absurd (hw' ▸ hw) hnx4
    · exact absurd (hw' ▸ hw) hnx5
    · exact absurd (hw' ▸ hw) G.irrefl
  rcases hx23 with hx2 | hx3
  · have hnx3 : ¬ G.Adj x v3 := fun h => hx_atmost1 2 3 (by omega) (by omega) hx2 h
    let f : Fin 7 → Fin 7 := ![v2, x, v1, v3, v0, v4, v5]
    have hsurj : Function.Surjective f := fun w => by
      rcases hall7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    exact q_compl_le_two_of_map_H7 f hsurj eH7_S421 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp [f, eH7_S421, graphH7,
          hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04, hn05, not_adj_symm hn05,
          hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn15, not_adj_symm hn15,
          hn24, not_adj_symm hn24, hn25, not_adj_symm hn25, hn35, not_adj_symm hn35,
          hnx0, not_adj_symm hnx0, hnx1, not_adj_symm hnx1, hnx3, not_adj_symm hnx3,
          hnx4, not_adj_symm hnx4, hnx5, not_adj_symm hnx5] at hij ⊢
  · have hnx2 : ¬ G.Adj x v2 := fun h => hx_atmost1 2 3 (by omega) (by omega) h hx3
    let f : Fin 7 → Fin 7 := ![v3, x, v4, v2, v5, v1, v0]
    have hsurj : Function.Surjective f := fun w => by
      rcases hall7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    exact q_compl_le_two_of_map_H7 f hsurj eH7_S421 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp [f, eH7_S421, graphH7,
          hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04, hn05, not_adj_symm hn05,
          hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn15, not_adj_symm hn15,
          hn24, not_adj_symm hn24, hn25, not_adj_symm hn25, hn35, not_adj_symm hn35,
          hnx0, not_adj_symm hnx0, hnx1, not_adj_symm hnx1, hnx2, not_adj_symm hnx2,
          hnx4, not_adj_symm hnx4, hnx5, not_adj_symm hnx5] at hij ⊢

lemma n7_acyclic_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hqc4 : q Gᶜ ≤ 4) : q G + q Gᶜ ≤ 7 + 2 := by
  by_cases hiso : ∃ v : Fin 7, deg G v = 0
  · obtain ⟨v, hv⟩ := hiso
    have hv0 : ∀ w, ¬ G.Adj v w := fun w hw => by
      have := Finset.card_pos.mpr ⟨w, mem_nbhd.mpr hw⟩; change 0 < deg G v at this; omega
    have hHtw : ¬ HasTwin (delVert G v) := fun ⟨a, b, hab⟩ =>
      htw ⟨v.succAbove a, v.succAbove b, lift_twin_avoiding hab
        ⟨fun h => absurd h.symm (hv0 _), fun h => absurd h.symm (hv0 _)⟩⟩
    have hHdeg1 : ∀ u : Fin 6, 1 ≤ deg (delVert G v) u := fun u => by
      by_contra h0
      have hu0 : ∀ w, ¬ G.Adj (v.succAbove u) w := fun w hw => by
        by_cases hwv : w = v
        · exact hv0 _ (hwv ▸ hw.symm)
        · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
          have := Finset.card_pos.mpr ⟨w', (mem_nbhd (G := delVert G v)).mpr hw⟩
          change 0 < deg (delVert G v) u at this; omega
      exact htw ⟨v, v.succAbove u, Or.inr ⟨(Fin.succAbove_ne v u).symm, hv0 _,
        fun w _ _ => ⟨fun h => absurd h (hv0 w), fun h => absurd h (hu0 w)⟩⟩⟩
    rcases n6_twinFree_tree_classify (delVert G v) hHtw (acyclic_delVert v hac) hHdeg1 with hP6 | hW21
    · obtain ⟨eP6⟩ := hP6
      let p : Fin 6 → Fin 7 := fun k => v.succAbove (eP6.symm k)
      let f : Fin 7 → Fin 7 := ![v, p 0, p 1, p 2, p 3, p 4, p 5]
      have hsurj : Function.Surjective f := fun w => by
        by_cases hwv : w = v
        · exact ⟨0, hwv.symm⟩
        · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
          have h : eP6.symm (eP6 w') = w' := eP6.symm_apply_apply w'
          generalize eP6 w' = k at h
          fin_cases k
          · exact ⟨1, congrArg v.succAbove h⟩
          · exact ⟨2, congrArg v.succAbove h⟩
          · exact ⟨3, congrArg v.succAbove h⟩
          · exact ⟨4, congrArg v.succAbove h⟩
          · exact ⟨5, congrArg v.succAbove h⟩
          · exact ⟨6, congrArg v.succAbove h⟩
      have hpadj : ∀ i j : Fin 6, G.Adj (p i) (p j) ↔ (pathGraph 6).Adj i j := fun i j =>
        eP6.symm.map_adj_iff (v := i) (w := j)
      have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f hsurj eH7_P7 fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp [f, eH7_P7, graphH7, hpadj, pathGraph_adj, hv0, not_adj_symm (hv0 _)] at hij ⊢
      have := q_le_card G; omega
    · obtain ⟨eW21⟩ := hW21
      let p : Fin 6 → Fin 7 := fun k => v.succAbove (eW21.symm k)
      let f : Fin 7 → Fin 7 := ![p 5, p 2, p 3, p 4, p 1, p 0, v]
      have hsurj : Function.Surjective f := fun w => by
        by_cases hwv : w = v
        · exact ⟨6, hwv.symm⟩
        · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
          have h : eW21.symm (eW21 w') = w' := eW21.symm_apply_apply w'
          generalize eW21 w' = k at h
          fin_cases k
          · exact ⟨5, congrArg v.succAbove h⟩
          · exact ⟨4, congrArg v.succAbove h⟩
          · exact ⟨1, congrArg v.succAbove h⟩
          · exact ⟨2, congrArg v.succAbove h⟩
          · exact ⟨3, congrArg v.succAbove h⟩
          · exact ⟨0, congrArg v.succAbove h⟩
      have hpadj : ∀ i j : Fin 6, G.Adj (p i) (p j) ↔ graphW21.Adj i j := fun i j =>
        eW21.symm.map_adj_iff (v := i) (w := j)
      have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f hsurj eH7_S421 fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp [f, eH7_S421, graphH7, hpadj, graphW21, graphOfMat, matW21, hv0, not_adj_symm (hv0 _)] at hij ⊢
      have := q_le_card G; omega
  · push Not at hiso
    have hdeg1 : ∀ v : Fin 7, 1 ≤ deg G v := fun v => Nat.pos_of_ne_zero (hiso v)
    obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_simple_path (by omega) G
    have hLle7 : L.length ≤ 7 := by
      rw [← List.toFinset_card_of_nodup hLnd]; exact (Finset.card_le_univ _).trans (by simp)
    have hLge2 : 2 ≤ L.length := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdeg1 0; change 1 ≤ (nbhd G 0).card at this; omega : 0 < (nbhd G 0).card)
      rw [mem_nbhd] at hw
      exact hLmax [0, w] (by simp) (by simp [G.ne_of_adj hw]) ⟨hw, trivial⟩
    have hLge4 := acyclic_twinFree_path_ge4 G htw hac L hLnd hLch hLmax hLge2
    have hLcases : L.length = 4 ∨ L.length = 5 ∨ L.length = 6 ∨ L.length = 7 := by omega
    rcases hLcases with h4 | h5 | h6 | h7
    · match L with
      | [v0, v1, v2, v3] =>
        exact False.elim (acyclic_twinFree_len4_false (Or.inr rfl) G htw hac v0 v1 v2 v3 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3))
    · match L with
      | [v0, v1, v2, v3, v4] =>
        have hq5 := n7_tree_len5_W30 G htw hac hdeg1 v0 v1 v2 v3 v4 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3)
        omega
    · match L with
      | [v0, v1, v2, v3, v4, v5] =>
        have hqc2 := n7_tree_len6_H7 G htw hac hdeg1 v0 v1 v2 v3 v4 v5 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3)
        have := q_le_card G; omega
    · match L with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        let f : Fin 7 → Fin 7 := ![v0, v1, v2, v3, v4, v5, v6]
        have hf : Function.Injective f := fun a b hab => by
          have h1 : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[a.val]'(by omega) =
              ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[b.val]'(by omega) := by
            fin_cases a <;> fin_cases b <;> first | rfl | simpa [f] using hab
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp h1)
        have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 7) →
            ¬ G.Adj ([v0, v1, v2, v3, v4, v5, v6][i]'(by omega)) ([v0, v1, v2, v3, v4, v5, v6][j]'(by omega)) :=
          fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4, v5, v6] hLnd hLch i j hij (by change j < 7; omega)
        have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f (Finite.injective_iff_surjective.mp hf) eH7_P7 fun i j hij => by
          have hne : i ≠ j := fun h => G.irrefl (h ▸ hij)
          have hconsec : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
            by_contra hnc
            rcases lt_trichotomy i.val j.val with hlt | heq | hgt
            · have hi1j : i.val + 1 < j.val := by omega
              have h := hnochord i.val j.val hi1j j.isLt
              have hfi : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[i.val]'(by omega) = f i := by fin_cases i <;> rfl
              have hfj : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[j.val]'(by omega) = f j := by fin_cases j <;> rfl
              exact h (by rw [hfi, hfj]; exact hij)
            · exact hne (Fin.ext heq)
            · have hj1i : j.val + 1 < i.val := by omega
              have h := hnochord j.val i.val hj1i i.isLt
              have hfi : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[i.val]'(by omega) = f i := by fin_cases i <;> rfl
              have hfj : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[j.val]'(by omega) = f j := by fin_cases j <;> rfl
              exact h (by rw [hfi, hfj]; exact hij.symm)
          fin_cases i <;> fin_cases j <;> simp [eH7_P7, graphH7] at hconsec ⊢
        have := q_le_card G; omega

-- ---- Triangle case at n = 7 ----

lemma n7_tri_disj_false (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (a b c u v w z : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u ∨ t = v ∨ t = w ∨ t = z)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (euv : G.Adj u v) (evw : G.Adj v w) (euw : G.Adj u w) : False := by
  let f : Fin 7 → Fin 7 := ![a, b, c, u, v, w, z]
  have hfinj : Function.Injective f := Finite.injective_iff_surjective.mpr (surj_vec7 _ _ _ _ _ _ _ hall)
  have hne : ∀ i j : Fin 7, i ≠ j → f i ≠ f j := fun i j h => hfinj.ne h
  let T1 : Finset (Fin 7) := {a, b, c}
  let T2 : Finset (Fin 7) := {u, v, w}
  have hmem1 : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact eab | exact eab.symm | exact ebc | exact ebc.symm | exact eac | exact eac.symm
  have hmem2 : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact euv | exact euv.symm | exact evw | exact evw.symm | exact euw | exact euw.symm
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [T1, T2, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      first | exact hne 0 3 (by decide) h | exact hne 0 4 (by decide) h | exact hne 0 5 (by decide) h
            | exact hne 1 3 (by decide) h | exact hne 1 4 (by decide) h | exact hne 1 5 (by decide) h
            | exact hne 2 3 (by decide) h | exact hne 2 4 (by decide) h | exact hne 2 5 (by decide) h
  have hz1 : z ∉ T1 := by
    simp only [T1, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide)⟩
  have hz2 : z ∉ T2 := by
    simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 6 3 (by decide), hne 6 4 (by decide), hne 6 5 (by decide)⟩
  have hT1c : T1.card = 3 := card_three_of_ne (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  have hT2c : T2.card = 3 := card_three_of_ne (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide))
  have hno_2to1 : ∀ (T : Finset (Fin 7)), T.card = 3 → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) →
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ t : Fin 7, t ∉ T → G.Adj p t → G.Adj q t → False := by
    intro T hTc hmemT p hp q hq hpq t ht ep eq
    have hrem : (T \ ({p, q} : Finset (Fin 7))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_pair hpq] at hle; omega
    obtain ⟨r, hr⟩ := hrem
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact h4 (mkCycle4 p t q r
      (inj_vec4 (fun h => ht (h ▸ hp)) hpq (Ne.symm hr.2.1) (fun h => ht (h.symm ▸ hq))
        (fun h => ht (h.symm ▸ hr.1)) (Ne.symm hr.2.2))
      ep eq.symm (hmemT q hq r hr.1 (Ne.symm hr.2.2)) (hmemT r hr.1 p hp hr.2.1))
  have hne12 : ∀ s ∈ T1, ∀ t ∈ T2, s ≠ t := fun s hs t ht h => Finset.disjoint_left.mp hdisj hs (h ▸ ht)
  have hno_cross : ∀ p1 ∈ T1, ∀ p2 ∈ T1, p1 ≠ p2 → ∀ q1 ∈ T2, ∀ q2 ∈ T2,
      G.Adj p1 q1 → G.Adj p2 q2 → False := fun p1 hp1 p2 hp2 hp12 q1 hq1 q2 hq2 e1 e2 => by
    by_cases hq12 : q1 = q2
    · exact hno_2to1 T1 hT1c hmem1 p1 hp1 p2 hp2 hp12 q1 (fun h => Finset.disjoint_left.mp hdisj h hq1) e1 (hq12 ▸ e2)
    · exact h4 (mkCycle4 p1 q1 q2 p2
        (inj_vec4 (hne12 _ hp1 _ hq1) (hne12 _ hp1 _ hq2) hp12 hq12 (hne12 _ hp2 _ hq1).symm (hne12 _ hp2 _ hq2).symm)
        e1 (hmem2 q1 hq1 q2 hq2 hq12) e2.symm (hmem1 p2 hp2 p1 hp1 hp12.symm))
  have hall_part : ∀ t : Fin 7, t ∈ T1 ∨ t ∈ T2 ∨ t = z := fun t => by
    rcases hall t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [T1, T2]
  by_cases hcross : ∃ p ∈ T1, ∃ q ∈ T2, G.Adj p q
  · obtain ⟨p0, hp0, q0, hq0, ep0q0⟩ := hcross
    have hp_rem : (T1.erase p0).card = 2 := by rw [Finset.card_erase_of_mem hp0, hT1c]
    have hq_rem : (T2.erase q0).card = 2 := by rw [Finset.card_erase_of_mem hq0, hT2c]
    obtain ⟨p1, p2, hp12, hPeq⟩ := Finset.card_eq_two.mp hp_rem
    obtain ⟨q1, q2, hq12, hQeq⟩ := Finset.card_eq_two.mp hq_rem
    have hp1m : p1 ∈ T1.erase p0 := hPeq ▸ by simp
    have hp2m : p2 ∈ T1.erase p0 := hPeq ▸ by simp
    have hq1m : q1 ∈ T2.erase q0 := hQeq ▸ by simp
    have hq2m : q2 ∈ T2.erase q0 := hQeq ▸ by simp
    rw [Finset.mem_erase] at hp1m hp2m hq1m hq2m
    have hzp : G.Adj z p1 ∨ G.Adj z p2 := by
      by_contra hn; push Not at hn
      refine htw ⟨p1, p2, Or.inl ⟨hp12, hmem1 p1 hp1m.2 p2 hp2m.2 hp12, fun t ht1 ht2 => ?_⟩⟩
      rcases hall_part t with htT1 | htT2 | rfl
      · exact ⟨fun _ => hmem1 p2 hp2m.2 t htT1 ht2.symm, fun _ => hmem1 p1 hp1m.2 t htT1 ht1.symm⟩
      · exact ⟨fun h => absurd h (fun h' => hno_cross p0 hp0 p1 hp1m.2 hp1m.1.symm q0 hq0 t htT2 ep0q0 h'),
               fun h => absurd h (fun h' => hno_cross p0 hp0 p2 hp2m.2 hp2m.1.symm q0 hq0 t htT2 ep0q0 h')⟩
      · exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2⟩
    have hzq : G.Adj z q1 ∨ G.Adj z q2 := by
      by_contra hn; push Not at hn
      refine htw ⟨q1, q2, Or.inl ⟨hq12, hmem2 q1 hq1m.2 q2 hq2m.2 hq12, fun t ht1 ht2 => ?_⟩⟩
      rcases hall_part t with htT1 | htT2 | rfl
      · exact ⟨fun h => absurd h.symm (fun h' => by
          by_cases htp : t = p0
          · exact hno_2to1 T2 hT2c hmem2 q0 hq0 q1 hq1m.2 hq1m.1.symm p0 (fun hm => Finset.disjoint_left.mp hdisj hp0 hm) ep0q0.symm (htp ▸ h').symm
          · exact hno_cross p0 hp0 t htT1 (Ne.symm htp) q0 hq0 q1 hq1m.2 ep0q0 h'),
               fun h => absurd h.symm (fun h' => by
          by_cases htp : t = p0
          · exact hno_2to1 T2 hT2c hmem2 q0 hq0 q2 hq2m.2 hq2m.1.symm p0 (fun hm => Finset.disjoint_left.mp hdisj hp0 hm) ep0q0.symm (htp ▸ h').symm
          · exact hno_cross p0 hp0 t htT1 (Ne.symm htp) q0 hq0 q2 hq2m.2 ep0q0 h')⟩
      · exact ⟨fun _ => hmem2 q2 hq2m.2 t htT2 ht2.symm, fun _ => hmem2 q1 hq1m.2 t htT2 ht1.symm⟩
      · exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2⟩
    have hc5 : ∀ p ∈ T1.erase p0, ∀ q ∈ T2.erase q0, G.Adj z p → G.Adj z q → False := by
      intro p hp q hq ezp ezq
      rw [Finset.mem_erase] at hp hq
      exact h5 (mkCycle5 p0 q0 q z p
        (inj_vec5 (hne12 _ hp0 _ hq0) (hne12 _ hp0 _ hq.2) (fun h => hz1 (h.symm ▸ hp0)) hp.1.symm
          hq.1.symm (fun h => hz2 (h.symm ▸ hq0)) (hne12 _ hp.2 _ hq0).symm
          (fun h => hz2 (h.symm ▸ hq.2)) (hne12 _ hp.2 _ hq.2).symm (fun h => hz1 (h ▸ hp.2)))
        ep0q0 (hmem2 q0 hq0 q hq.2 hq.1.symm) ezq.symm ezp (hmem1 p hp.2 p0 hp0 hp.1))
    rcases hzp with e1 | e1 <;> rcases hzq with e2 | e2
    · exact hc5 p1 (Finset.mem_erase.mpr hp1m) q1 (Finset.mem_erase.mpr hq1m) e1 e2
    · exact hc5 p1 (Finset.mem_erase.mpr hp1m) q2 (Finset.mem_erase.mpr hq2m) e1 e2
    · exact hc5 p2 (Finset.mem_erase.mpr hp2m) q1 (Finset.mem_erase.mpr hq1m) e1 e2
    · exact hc5 p2 (Finset.mem_erase.mpr hp2m) q2 (Finset.mem_erase.mpr hq2m) e1 e2
  · push Not at hcross
    have htw1 : ∀ p1 ∈ T1, ∀ p2 ∈ T1, p1 ≠ p2 → ¬ G.Adj p1 z → ¬ G.Adj p2 z → False :=
      fun p1 hp1 p2 hp2 hp12 hn1 hn2 => by
        refine htw ⟨p1, p2, Or.inl ⟨hp12, hmem1 p1 hp1 p2 hp2 hp12, fun t ht1 ht2 => ?_⟩⟩
        rcases hall_part t with htT1 | htT2 | rfl
        · exact ⟨fun _ => hmem1 p2 hp2 t htT1 ht2.symm, fun _ => hmem1 p1 hp1 t htT1 ht1.symm⟩
        · exact ⟨fun h => absurd h (hcross p1 hp1 t htT2), fun h => absurd h (hcross p2 hp2 t htT2)⟩
        · exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
    have haT1 : a ∈ T1 := by simp [T1]
    have hbT1 : b ∈ T1 := by simp [T1]
    have hcT1 : c ∈ T1 := by simp [T1]
    by_cases haz : G.Adj a z
    · exact htw1 b hbT1 c hcT1 (hne 1 2 (by decide))
        (fun h => hno_2to1 T1 hT1c hmem1 a haT1 b hbT1 (hne 0 1 (by decide)) z hz1 haz h)
        (fun h => hno_2to1 T1 hT1c hmem1 a haT1 c hcT1 (hne 0 2 (by decide)) z hz1 haz h)
    · by_cases hbz : G.Adj b z
      · exact htw1 a haT1 c hcT1 (hne 0 2 (by decide)) haz
          (fun h => hno_2to1 T1 hT1c hmem1 b hbT1 c hcT1 (hne 1 2 (by decide)) z hz1 hbz h)
      · exact htw1 a haT1 b hbT1 (hne 0 1 (by decide)) haz hbz

lemma n7_tri_bowtie_G1761552 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (a b c u v x y : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u ∨ t = v ∨ t = x ∨ t = y)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (eau : G.Adj a u) (eav : G.Adj a v) (euv : G.Adj u v) : q G ≤ 5 := by
  let f0 : Fin 7 → Fin 7 := ![a, b, c, u, v, x, y]
  have hf0 : Function.Injective f0 := Finite.injective_iff_surjective.mpr (surj_vec7 _ _ _ _ _ _ _ hall)
  have hnbu : ¬ G.Adj b u := fun h => h4 (mkCycle4_comp f0 hf0 0 2 1 3 (by decide) eac ebc.symm h eau.symm)
  have hnbv : ¬ G.Adj b v := fun h => h4 (mkCycle4_comp f0 hf0 0 2 1 4 (by decide) eac ebc.symm h eav.symm)
  have hncu : ¬ G.Adj c u := fun h => h4 (mkCycle4_comp f0 hf0 0 1 2 3 (by decide) eab ebc h eau.symm)
  have hncv : ¬ G.Adj c v := fun h => h4 (mkCycle4_comp f0 hf0 0 1 2 4 (by decide) eab ebc h eav.symm)
  have hno_k : ∀ k : Fin 7, k = 5 ∨ k = 6 →
      (G.Adj (f0 k) b → ¬ G.Adj (f0 k) c ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) u ∧ ¬ G.Adj (f0 k) v) ∧
      (G.Adj (f0 k) c → ¬ G.Adj (f0 k) b ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) u ∧ ¬ G.Adj (f0 k) v) ∧
      (G.Adj (f0 k) u → ¬ G.Adj (f0 k) v ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) b ∧ ¬ G.Adj (f0 k) c) ∧
      (G.Adj (f0 k) v → ¬ G.Adj (f0 k) u ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) b ∧ ¬ G.Adj (f0 k) c) := by
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    have hk1 : k ≠ 1 := by rcases hk with rfl | rfl <;> decide
    have hk2 : k ≠ 2 := by rcases hk with rfl | rfl <;> decide
    have hk3 : k ≠ 3 := by rcases hk with rfl | rfl <;> decide
    have hk4 : k ≠ 4 := by rcases hk with rfl | rfl <;> decide
    have c4 := fun i j r s (hij : i ≠ j) (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) (hrs : r ≠ s)
        e1 e2 e3 e4 => h4 (mkCycle4_comp f0 hf0 i j r s (inj_vec4 hij hir his hjr hjs hrs) e1 e2 e3 e4)
    exact ⟨fun h => ⟨fun h' => c4 0 1 k 2 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk2 eab h.symm h' eac.symm,
                     fun h' => c4 0 k 1 2 hk0.symm (by decide) (by decide) hk1 hk2 (by decide) h'.symm h ebc eac.symm,
                     fun h' => c4 0 1 k 3 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk3 eab h.symm h' eau.symm,
                     fun h' => c4 0 1 k 4 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk4 eab h.symm h' eav.symm⟩,
           fun h => ⟨fun h' => c4 0 1 k 2 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk2 eab h'.symm h eac.symm,
                     fun h' => c4 0 k 2 1 hk0.symm (by decide) (by decide) hk2 hk1 (by decide) h'.symm h ebc.symm eab.symm,
                     fun h' => c4 0 2 k 3 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk3 eac h.symm h' eau.symm,
                     fun h' => c4 0 2 k 4 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk4 eac h.symm h' eav.symm⟩,
           fun h => ⟨fun h' => c4 0 3 k 4 (by decide) hk0.symm (by decide) hk3.symm (by decide) hk4 eau h.symm h' eav.symm,
                     fun h' => c4 0 k 3 4 hk0.symm (by decide) (by decide) hk3 hk4 (by decide) h'.symm h euv eav.symm,
                     fun h' => c4 0 1 k 3 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk3 eab h'.symm h eau.symm,
                     fun h' => c4 0 2 k 3 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk3 eac h'.symm h eau.symm⟩,
           fun h => ⟨fun h' => c4 0 3 k 4 (by decide) hk0.symm (by decide) hk3.symm (by decide) hk4 eau h'.symm h eav.symm,
                     fun h' => c4 0 k 4 3 hk0.symm (by decide) (by decide) hk4 hk3 (by decide) h'.symm h euv.symm eau.symm,
                     fun h' => c4 0 1 k 4 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk4 eab h'.symm h eav.symm,
                     fun h' => c4 0 2 k 4 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk4 eac h'.symm h eav.symm⟩⟩
  have hhit_bc : G.Adj x b ∨ G.Adj x c ∨ G.Adj y b ∨ G.Adj y c := by
    by_contra hn; push Not at hn
    refine htw ⟨b, c, Or.inl ⟨G.ne_of_adj ebc, ebc, fun t htb htc => ?_⟩⟩
    rcases hall t with ht | ht | ht | ht | ht | ht | ht
    · rw [ht]; exact ⟨fun _ => eac.symm, fun _ => eab.symm⟩
    · exact absurd ht htb
    · exact absurd ht htc
    · rw [ht]; exact ⟨fun h => absurd h hnbu, fun h => absurd h hncu⟩
    · rw [ht]; exact ⟨fun h => absurd h hnbv, fun h => absurd h hncv⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.2.2.1, fun h => absurd h.symm hn.2.2.2⟩
  have hhit_uv : G.Adj x u ∨ G.Adj x v ∨ G.Adj y u ∨ G.Adj y v := by
    by_contra hn; push Not at hn
    refine htw ⟨u, v, Or.inl ⟨G.ne_of_adj euv, euv, fun t htu htv => ?_⟩⟩
    rcases hall t with ht | ht | ht | ht | ht | ht | ht
    · rw [ht]; exact ⟨fun _ => eav.symm, fun _ => eau.symm⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hnbu, fun h => absurd h.symm hnbv⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hncu, fun h => absurd h.symm hncv⟩
    · exact absurd ht htu
    · exact absurd ht htv
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.2.2.1, fun h => absurd h.symm hn.2.2.2⟩
  have hfinish : ∀ b1 c1 u1 v1 x1 y1 : Fin 7,
      (∀ t : Fin 7, t = a ∨ t = b1 ∨ t = c1 ∨ t = u1 ∨ t = v1 ∨ t = x1 ∨ t = y1) →
      G.Adj a b1 → G.Adj b1 c1 → G.Adj a c1 → G.Adj a u1 → G.Adj a v1 → G.Adj u1 v1 →
      G.Adj x1 b1 → G.Adj y1 u1 →
      ¬ G.Adj b1 u1 → ¬ G.Adj b1 v1 → ¬ G.Adj c1 u1 → ¬ G.Adj c1 v1 →
      ¬ G.Adj x1 c1 → ¬ G.Adj x1 a → ¬ G.Adj x1 u1 → ¬ G.Adj x1 v1 →
      ¬ G.Adj y1 v1 → ¬ G.Adj y1 a → ¬ G.Adj y1 b1 → ¬ G.Adj y1 c1 → q G ≤ 5 := by
    intro b1 c1 u1 v1 x1 y1 hall' e1 e2 e3 e4 e5 e6 exb eyu
      hbu hbv hcu hcv hxc hxa hxu hxv hyv hya hyb hyc
    let f : Fin 7 → Fin 7 := ![x1, y1, c1, v1, u1, b1, a]
    have hsurj : Function.Surjective f := fun t => by
      rcases hall' t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    have hfi : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
    have hnxy : ¬ G.Adj x1 y1 := fun exy =>
      h5 (mkCycle5_comp f hfi 6 5 0 1 4 (by decide) e1 exb.symm exy eyu e4.symm)
    rw [q_eq_of_map_iso f hsurj (H := graphG1761552) (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [f, graphG1761552, graphOfMat, matG1761552,
          e1, e1.symm, e2, e2.symm, e3, e3.symm, e4, e4.symm, e5, e5.symm, e6, e6.symm,
          exb, exb.symm, eyu, eyu.symm,
          hbu, not_adj_symm hbu, hbv, not_adj_symm hbv, hcu, not_adj_symm hcu, hcv, not_adj_symm hcv,
          hxc, not_adj_symm hxc, hxa, not_adj_symm hxa, hxu, not_adj_symm hxu, hxv, not_adj_symm hxv,
          hyv, not_adj_symm hyv, hya, not_adj_symm hya, hyb, not_adj_symm hyb, hyc, not_adj_symm hyc,
          hnxy, not_adj_symm hnxy])]
    exact q_graphG1761552_le_five
  have hxy_step : ∀ x1 y1 : Fin 7, (∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u ∨ t = v ∨ t = x1 ∨ t = y1) →
      (G.Adj x1 b → ¬ G.Adj x1 c ∧ ¬ G.Adj x1 a ∧ ¬ G.Adj x1 u ∧ ¬ G.Adj x1 v) →
      (G.Adj x1 c → ¬ G.Adj x1 b ∧ ¬ G.Adj x1 a ∧ ¬ G.Adj x1 u ∧ ¬ G.Adj x1 v) →
      (G.Adj y1 u → ¬ G.Adj y1 v ∧ ¬ G.Adj y1 a ∧ ¬ G.Adj y1 b ∧ ¬ G.Adj y1 c) →
      (G.Adj y1 v → ¬ G.Adj y1 u ∧ ¬ G.Adj y1 a ∧ ¬ G.Adj y1 b ∧ ¬ G.Adj y1 c) →
      (G.Adj x1 b ∨ G.Adj x1 c) → (G.Adj y1 u ∨ G.Adj y1 v) → q G ≤ 5 := by
    intro x1 y1 hall' hxb_n hxc_n hyu_n hyv_n hbc' huv'
    rcases hbc' with h1 | h1 <;> rcases huv' with h2 | h2
    · exact hfinish b c u v x1 y1 hall' eab ebc eac eau eav euv h1 h2 hnbu hnbv hncu hncv
        (hxb_n h1).1 (hxb_n h1).2.1 (hxb_n h1).2.2.1 (hxb_n h1).2.2.2
        (hyu_n h2).1 (hyu_n h2).2.1 (hyu_n h2).2.2.1 (hyu_n h2).2.2.2
    · exact hfinish b c v u x1 y1 (fun t => by rcases hall' t with h | h | h | h | h | h | h <;> simp [h])
        eab ebc eac eav eau euv.symm h1 h2 hnbv hnbu hncv hncu
        (hxb_n h1).1 (hxb_n h1).2.1 (hxb_n h1).2.2.2 (hxb_n h1).2.2.1
        (hyv_n h2).1 (hyv_n h2).2.1 (hyv_n h2).2.2.1 (hyv_n h2).2.2.2
    · exact hfinish c b u v x1 y1 (fun t => by rcases hall' t with h | h | h | h | h | h | h <;> simp [h])
        eac ebc.symm eab eau eav euv h1 h2 hncu hncv hnbu hnbv
        (hxc_n h1).1 (hxc_n h1).2.1 (hxc_n h1).2.2.1 (hxc_n h1).2.2.2
        (hyu_n h2).1 (hyu_n h2).2.1 (hyu_n h2).2.2.2 (hyu_n h2).2.2.1
    · exact hfinish c b v u x1 y1 (fun t => by rcases hall' t with h | h | h | h | h | h | h <;> simp [h])
        eac ebc.symm eab eav eau euv.symm h1 h2 hncv hncu hnbv hnbu
        (hxc_n h1).1 (hxc_n h1).2.1 (hxc_n h1).2.2.2 (hxc_n h1).2.2.1
        (hyv_n h2).1 (hyv_n h2).2.1 (hyv_n h2).2.2.2 (hyv_n h2).2.2.1
  have hx := hno_k 5 (Or.inl rfl); have hy := hno_k 6 (Or.inr rfl)
  rcases hhit_bc with hxb | hxc | hyb | hyc
  · exact hxy_step x y hall hx.1 hx.2.1 hy.2.2.1 hy.2.2.2 (Or.inl hxb) (by
      rcases hhit_uv with h | h | h | h
      · exact False.elim ((hx.1 hxb).2.2.1 h)
      · exact False.elim ((hx.1 hxb).2.2.2 h)
      · exact Or.inl h
      · exact Or.inr h)
  · exact hxy_step x y hall hx.1 hx.2.1 hy.2.2.1 hy.2.2.2 (Or.inr hxc) (by
      rcases hhit_uv with h | h | h | h
      · exact False.elim ((hx.2.1 hxc).2.2.1 h)
      · exact False.elim ((hx.2.1 hxc).2.2.2 h)
      · exact Or.inl h
      · exact Or.inr h)
  · exact hxy_step y x (fun t => by rcases hall t with h | h | h | h | h | h | h <;> simp [h])
      hy.1 hy.2.1 hx.2.2.1 hx.2.2.2 (Or.inl hyb) (by
      rcases hhit_uv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim ((hy.1 hyb).2.2.1 h)
      · exact False.elim ((hy.1 hyb).2.2.2 h))
  · exact hxy_step y x (fun t => by rcases hall t with h | h | h | h | h | h | h <;> simp [h])
      hy.1 hy.2.1 hx.2.2.1 hx.2.2.2 (Or.inr hyc) (by
      rcases hhit_uv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim ((hy.2.1 hyc).2.2.1 h)
      · exact False.elim ((hy.2.1 hyc).2.2.2 h))

lemma n7_tri_indep_K1Net (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (a b c u0 u1 u2 u3 : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u0 ∨ t = u1 ∨ t = u2 ∨ t = u3)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (hUind : ∀ u ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ∀ v ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ¬ G.Adj u v)
    (hatmost1 : ∀ u ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ∀ t1 ∈ ({a, b, c} : Finset (Fin 7)),
      ∀ t2 ∈ ({a, b, c} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2) : q G ≤ 5 := by
  let f0 : Fin 7 → Fin 7 := ![a, b, c, u0, u1, u2, u3]
  have hf0 : Function.Injective f0 := Finite.injective_iff_surjective.mpr (surj_vec7 _ _ _ _ _ _ _ hall)
  have hne : ∀ i j : Fin 7, i ≠ j → f0 i ≠ f0 j := fun i j h => hf0.ne h
  let U : Finset (Fin 7) := {u0, u1, u2, u3}
  have hUcard : U.card = 4 := card_four_of_ne (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 3 6 (by decide))
    (hne 4 5 (by decide)) (hne 4 6 (by decide)) (hne 5 6 (by decide))
  let tag (u : Fin 7) : Fin 4 :=
    if G.Adj u a then 1 else if G.Adj u b then 2 else if G.Adj u c then 3 else 0
  have htag_inj : ∀ u ∈ U, ∀ v ∈ U, tag u = tag v → u = v := fun u hu v hv heq => by
    by_contra huv
    have hnb_eq : ∀ w : Fin 7, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := fun w _ _ => by
      rcases hall w with hw | hw | hw | hw | hw | hw | hw
      · rw [hw]; simp only [tag] at heq
        by_cases ha1 : G.Adj u a <;> by_cases ha2 : G.Adj v a
        · exact ⟨fun _ => ha2, fun _ => ha1⟩
        · simp only [ha1, ha2, ↓reduceIte] at heq
          by_cases hb2 : G.Adj v b <;> by_cases hc2 : G.Adj v c <;> simp [hb2, hc2] at heq
        · simp only [ha1, ha2, ↓reduceIte] at heq
          by_cases hb1 : G.Adj u b <;> by_cases hc1 : G.Adj u c <;> simp [hb1, hc1] at heq
        · exact ⟨fun h => absurd h ha1, fun h => absurd h ha2⟩
      · rw [hw]; simp only [tag] at heq
        by_cases hb1 : G.Adj u b <;> by_cases hb2 : G.Adj v b
        · exact ⟨fun _ => hb2, fun _ => hb1⟩
        · have hna1 : ¬ G.Adj u a := hatmost1 u hu b (by simp) a (by simp) (hne 1 0 (by decide)) hb1
          simp only [hna1, hb1, ↓reduceIte] at heq
          by_cases ha2 : G.Adj v a <;> by_cases hc2 : G.Adj v c <;> simp [ha2, hb2, hc2] at heq
        · have hna2 : ¬ G.Adj v a := hatmost1 v hv b (by simp) a (by simp) (hne 1 0 (by decide)) hb2
          simp only [hna2, hb2, ↓reduceIte] at heq
          by_cases ha1 : G.Adj u a <;> by_cases hc1 : G.Adj u c <;> simp [ha1, hb1, hc1] at heq
        · exact ⟨fun h => absurd h hb1, fun h => absurd h hb2⟩
      · rw [hw]; simp only [tag] at heq
        by_cases hc1 : G.Adj u c <;> by_cases hc2 : G.Adj v c
        · exact ⟨fun _ => hc2, fun _ => hc1⟩
        · have hna1 : ¬ G.Adj u a := hatmost1 u hu c (by simp) a (by simp) (hne 2 0 (by decide)) hc1
          have hnb1 : ¬ G.Adj u b := hatmost1 u hu c (by simp) b (by simp) (hne 2 1 (by decide)) hc1
          simp only [hna1, hnb1, hc1, ↓reduceIte] at heq
          by_cases ha2 : G.Adj v a <;> by_cases hb2 : G.Adj v b <;> simp [ha2, hb2, hc2] at heq
        · have hna2 : ¬ G.Adj v a := hatmost1 v hv c (by simp) a (by simp) (hne 2 0 (by decide)) hc2
          have hnb2 : ¬ G.Adj v b := hatmost1 v hv c (by simp) b (by simp) (hne 2 1 (by decide)) hc2
          simp only [hna2, hnb2, hc2, ↓reduceIte] at heq
          by_cases ha1 : G.Adj u a <;> by_cases hb1 : G.Adj u b <;> simp [ha1, hb1, hc1] at heq
        · exact ⟨fun h => absurd h hc1, fun h => absurd h hc2⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u0 (by simp)), fun h => absurd h (hUind v hv u0 (by simp))⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u1 (by simp)), fun h => absurd h (hUind v hv u1 (by simp))⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u2 (by simp)), fun h => absurd h (hUind v hv u2 (by simp))⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u3 (by simp)), fun h => absurd h (hUind v hv u3 (by simp))⟩
    exact htw ⟨u, v, Or.inr ⟨huv, hUind u hu v hv, hnb_eq⟩⟩
  have hImg : U.image tag = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn htag_inj, hUcard, Fintype.card_fin])
  have hex : ∀ k : Fin 4, ∃ u ∈ U, tag u = k := fun k => Finset.mem_image.mp (hImg.symm ▸ Finset.mem_univ k)
  obtain ⟨w0, hw0U, htw0⟩ := hex 0; obtain ⟨w1, hw1U, htw1⟩ := hex 1
  obtain ⟨w2, hw2U, htw2⟩ := hex 2; obtain ⟨w3, hw3U, htw3⟩ := hex 3
  have hw0_n : ¬ G.Adj w0 a ∧ ¬ G.Adj w0 b ∧ ¬ G.Adj w0 c := by
    simp only [tag] at htw0
    refine ⟨fun h => by simp [h] at htw0,
            fun h => by by_cases h1 : G.Adj w0 a <;> simp [h1, h] at htw0,
            fun h => by by_cases h1 : G.Adj w0 a <;> by_cases h2 : G.Adj w0 b <;> simp [h1, h2, h] at htw0⟩
  have hw1_a : G.Adj w1 a ∧ ¬ G.Adj w1 b ∧ ¬ G.Adj w1 c := by
    have ha : G.Adj w1 a := by
      by_contra hn; simp only [tag, hn, ↓reduceIte] at htw1
      by_cases hb : G.Adj w1 b <;> by_cases hc : G.Adj w1 c <;> simp [hb, hc] at htw1
    exact ⟨ha, hatmost1 w1 hw1U a (by simp) b (by simp) (hne 0 1 (by decide)) ha,
               hatmost1 w1 hw1U a (by simp) c (by simp) (hne 0 2 (by decide)) ha⟩
  have hw2_b : G.Adj w2 b ∧ ¬ G.Adj w2 a ∧ ¬ G.Adj w2 c := by
    have hb : G.Adj w2 b := by
      by_contra hn; simp only [tag] at htw2
      by_cases ha : G.Adj w2 a <;> by_cases hc : G.Adj w2 c <;> simp [ha, hn, hc] at htw2
    exact ⟨hb, hatmost1 w2 hw2U b (by simp) a (by simp) (hne 1 0 (by decide)) hb,
               hatmost1 w2 hw2U b (by simp) c (by simp) (hne 1 2 (by decide)) hb⟩
  have hw3_c : G.Adj w3 c ∧ ¬ G.Adj w3 a ∧ ¬ G.Adj w3 b := by
    have hc : G.Adj w3 c := by
      by_contra hn; simp only [tag] at htw3
      by_cases ha : G.Adj w3 a <;> by_cases hb : G.Adj w3 b <;> simp [ha, hb, hn] at htw3
    exact ⟨hc, hatmost1 w3 hw3U c (by simp) a (by simp) (hne 2 0 (by decide)) hc,
               hatmost1 w3 hw3U c (by simp) b (by simp) (hne 2 1 (by decide)) hc⟩
  let f : Fin 7 → Fin 7 := ![w0, w3, w2, w1, a, b, c]
  have hsurj : Function.Surjective f := fun t => by
    rcases hall t with rfl | rfl | rfl | ht | ht | ht | ht
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    all_goals
      have htU : t ∈ U := by simp [U, ht]
      generalize htk : tag t = k
      fin_cases k
      · exact ⟨0, htag_inj w0 hw0U t htU (htw0.trans htk.symm)⟩
      · exact ⟨3, htag_inj w1 hw1U t htU (htw1.trans htk.symm)⟩
      · exact ⟨2, htag_inj w2 hw2U t htU (htw2.trans htk.symm)⟩
      · exact ⟨1, htag_inj w3 hw3U t htU (htw3.trans htk.symm)⟩
  rw [q_eq_of_map_iso f hsurj (H := graphK1Net) (fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [f, graphK1Net, graphOfMat, matK1Net,
        eab, eab.symm, ebc, ebc.symm, eac, eac.symm,
        hw1_a.1, hw1_a.1.symm, hw2_b.1, hw2_b.1.symm, hw3_c.1, hw3_c.1.symm,
        hw0_n.1, not_adj_symm hw0_n.1, hw0_n.2.1, not_adj_symm hw0_n.2.1, hw0_n.2.2, not_adj_symm hw0_n.2.2,
        hw1_a.2.1, not_adj_symm hw1_a.2.1, hw1_a.2.2, not_adj_symm hw1_a.2.2,
        hw2_b.2.1, not_adj_symm hw2_b.2.1, hw2_b.2.2, not_adj_symm hw2_b.2.2,
        hw3_c.2.1, not_adj_symm hw3_c.2.1, hw3_c.2.2, not_adj_symm hw3_c.2.2,
        hUind _ hw0U _ hw1U, hUind _ hw1U _ hw0U, hUind _ hw0U _ hw2U, hUind _ hw2U _ hw0U,
        hUind _ hw0U _ hw3U, hUind _ hw3U _ hw0U, hUind _ hw1U _ hw2U, hUind _ hw2U _ hw1U,
        hUind _ hw1U _ hw3U, hUind _ hw3U _ hw1U, hUind _ hw2U _ hw3U, hUind _ hw3U _ hw2U])]
  exact q_graphK1Net_le_five

lemma n7_tri_one_edge_do_b (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hqc4 : q Gᶜ ≤ 4)
    (a1 b2 c2 p0 p1 w2 w3 : Fin 7)
    (hall : ∀ t : Fin 7, t = a1 ∨ t = b2 ∨ t = c2 ∨ t = p0 ∨ t = p1 ∨ t = w2 ∨ t = w3)
    (eb2 : G.Adj a1 b2) (ec2 : G.Adj b2 c2) (eac2 : G.Adj a1 c2) (ep01 : G.Adj p0 p1) (ep0a : G.Adj p0 a1)
    (np0b2 : ¬ G.Adj p0 b2) (np0c2 : ¬ G.Adj p0 c2) (np1a : ¬ G.Adj p1 a1) (np1b2 : ¬ G.Adj p1 b2) (np1c2 : ¬ G.Adj p1 c2)
    (nw20 : ¬ G.Adj w2 p0) (nw21 : ¬ G.Adj w2 p1) (nw30 : ¬ G.Adj w3 p0) (nw31 : ¬ G.Adj w3 p1) (nw23 : ¬ G.Adj w2 w3)
    (hat1 : ∀ u ∈ ({w2, w3} : Finset (Fin 7)), ∀ t1 ∈ ({a1, b2, c2} : Finset (Fin 7)),
      ∀ t2 ∈ ({a1, b2, c2} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (ew2b : G.Adj w2 b2) : q G + q Gᶜ ≤ 7 + 2 := by
  let f2 : Fin 7 → Fin 7 := ![a1, b2, c2, p0, p1, w2, w3]
  have hsurj2 : Function.Surjective f2 := surj_vec7 _ _ _ _ _ _ _ hall
  have hne2 : ∀ i j : Fin 7, i ≠ j → f2 i ≠ f2 j := fun i j h => (Finite.injective_iff_surjective.mpr hsurj2).ne h
  have nw2a : ¬ G.Adj w2 a1 := hat1 w2 (by simp) b2 (by simp) a1 (by simp) (G.ne_of_adj eb2).symm ew2b
  have nw2c : ¬ G.Adj w2 c2 := hat1 w2 (by simp) b2 (by simp) c2 (by simp) (G.ne_of_adj ec2) ew2b
  let fm : Fin 7 → Fin 7 := ![p1, w2, w3, p0, c2, b2, a1]
  have hsm : Function.Surjective fm := fun t => by
    rcases hall t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  by_cases hw3a : G.Adj w3 a1
  · have nw3b : ¬ G.Adj w3 b2 := hat1 w3 (by simp) a1 (by simp) b2 (by simp) (G.ne_of_adj eb2) hw3a
    have nw3c : ¬ G.Adj w3 c2 := hat1 w3 (by simp) a1 (by simp) c2 (by simp) (G.ne_of_adj eac2) hw3a
    have hq5 : q G ≤ 5 := by
      rw [q_eq_of_map_iso fm hsm (H := graphG1982980) (fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [fm, graphG1982980, graphOfMat, matG1982980,
            eb2, eb2.symm, ec2, ec2.symm, eac2, eac2.symm, ep01, ep01.symm, ep0a, ep0a.symm,
            ew2b, ew2b.symm, hw3a, hw3a.symm,
            np0b2, not_adj_symm np0b2, np0c2, not_adj_symm np0c2, np1a, not_adj_symm np1a,
            np1b2, not_adj_symm np1b2, np1c2, not_adj_symm np1c2, nw20, not_adj_symm nw20,
            nw21, not_adj_symm nw21, nw30, not_adj_symm nw30, nw31, not_adj_symm nw31,
            nw23, not_adj_symm nw23, nw2a, not_adj_symm nw2a, nw2c, not_adj_symm nw2c,
            nw3b, not_adj_symm nw3b, nw3c, not_adj_symm nw3c])]
      exact q_graphG1982980_le_five
    omega
  · by_cases hw3c : G.Adj w3 c2
    · have nw3b : ¬ G.Adj w3 b2 := hat1 w3 (by simp) c2 (by simp) b2 (by simp) (G.ne_of_adj ec2).symm hw3c
      have hq5 : q G ≤ 5 := by
        rw [q_eq_of_map_iso fm hsm (H := graphG1970692) (fun i j => by
          fin_cases i <;> fin_cases j <;>
            simp [fm, graphG1970692, graphOfMat, matG1970692,
              eb2, eb2.symm, ec2, ec2.symm, eac2, eac2.symm, ep01, ep01.symm, ep0a, ep0a.symm,
              ew2b, ew2b.symm, hw3c, hw3c.symm,
              np0b2, not_adj_symm np0b2, np0c2, not_adj_symm np0c2, np1a, not_adj_symm np1a,
              np1b2, not_adj_symm np1b2, np1c2, not_adj_symm np1c2, nw20, not_adj_symm nw20,
              nw21, not_adj_symm nw21, nw30, not_adj_symm nw30, nw31, not_adj_symm nw31,
              nw23, not_adj_symm nw23, nw2a, not_adj_symm nw2a, nw2c, not_adj_symm nw2c,
              hw3a, not_adj_symm hw3a, nw3b, not_adj_symm nw3b])]
        exact q_graphG1970692_le_five
      omega
    · have nw3b : ¬ G.Adj w3 b2 := fun hw3b => by
        refine htw ⟨w2, w3, Or.inr ⟨hne2 5 6 (by decide), nw23, fun t ht2 ht3 => ?_⟩⟩
        rcases hall t with ht | ht | ht | ht | ht | ht | ht
        · rw [ht]; exact ⟨fun h => absurd h nw2a, fun h => absurd h hw3a⟩
        · rw [ht]; exact ⟨fun _ => hw3b, fun _ => ew2b⟩
        · rw [ht]; exact ⟨fun h => absurd h nw2c, fun h => absurd h hw3c⟩
        · rw [ht]; exact ⟨fun h => absurd h nw20, fun h => absurd h nw30⟩
        · rw [ht]; exact ⟨fun h => absurd h nw21, fun h => absurd h nw31⟩
        · exact absurd ht ht2
        · exact absurd ht ht3
      have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f2 hsurj2 eH7_T33 fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp [f2, eH7_T33, graphH7,
            np0b2, not_adj_symm np0b2, np0c2, not_adj_symm np0c2, np1a, not_adj_symm np1a,
            np1b2, not_adj_symm np1b2, np1c2, not_adj_symm np1c2, nw20, not_adj_symm nw20,
            nw21, not_adj_symm nw21, nw30, not_adj_symm nw30, nw31, not_adj_symm nw31,
            nw23, not_adj_symm nw23, nw2a, not_adj_symm nw2a, nw2c, not_adj_symm nw2c,
            hw3a, not_adj_symm hw3a, nw3b, not_adj_symm nw3b, hw3c, not_adj_symm hw3c] at hij ⊢
      have := q_le_card G; omega

lemma n7_tri_one_edge_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hqc4 : q Gᶜ ≤ 4)
    (a b c u0 u1 u2 u3 : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u0 ∨ t = u1 ∨ t = u2 ∨ t = u3)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (eu01 : G.Adj u0 u1) (hno_u23 : ∀ u ∈ ({u2, u3} : Finset (Fin 7)), ∀ v ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ¬ G.Adj u v)
    (hatmost1 : ∀ u ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ∀ t1 ∈ ({a, b, c} : Finset (Fin 7)),
      ∀ t2 ∈ ({a, b, c} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (hno_edge_both : ∀ t1 ∈ ({a, b, c} : Finset (Fin 7)), ∀ t2 ∈ ({a, b, c} : Finset (Fin 7)),
      G.Adj u0 t1 → ¬ G.Adj u1 t2) : q G + q Gᶜ ≤ 7 + 2 := by
  let f0 : Fin 7 → Fin 7 := ![a, b, c, u0, u1, u2, u3]
  have hne : ∀ i j : Fin 7, i ≠ j → f0 i ≠ f0 j := fun i j h => (Finite.injective_iff_surjective.mpr (surj_vec7 _ _ _ _ _ _ _ hall)).ne h
  have hhit01 : (G.Adj u0 a ∨ G.Adj u0 b ∨ G.Adj u0 c) ∨ (G.Adj u1 a ∨ G.Adj u1 b ∨ G.Adj u1 c) := by
    by_contra hn; push Not at hn
    refine htw ⟨u0, u1, Or.inl ⟨hne 3 4 (by decide), eu01, fun t ht0 ht1 => ?_⟩⟩
    rcases hall t with ht | ht | ht | ht | ht | ht | ht
    · rw [ht]; exact ⟨fun h => absurd h hn.1.1, fun h => absurd h hn.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h hn.1.2.1, fun h => absurd h hn.2.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h hn.1.2.2, fun h => absurd h hn.2.2.2⟩
    · exact absurd ht ht0
    · exact absurd ht ht1
    · rw [ht]; exact ⟨fun h => absurd h.symm (hno_u23 u2 (by simp) u0 (by simp)),
                      fun h => absurd h.symm (hno_u23 u2 (by simp) u1 (by simp))⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm (hno_u23 u3 (by simp) u0 (by simp)),
                      fun h => absurd h.symm (hno_u23 u3 (by simp) u1 (by simp))⟩
  have hcore : ∀ a1 b1 c1 p0 p1 : Fin 7,
      (∀ t : Fin 7, t = a1 ∨ t = b1 ∨ t = c1 ∨ t = p0 ∨ t = p1 ∨ t = u2 ∨ t = u3) →
      ({a1, b1, c1} : Finset (Fin 7)) = {a, b, c} →
      G.Adj a1 b1 → G.Adj b1 c1 → G.Adj a1 c1 → G.Adj p0 p1 → G.Adj p0 a1 →
      ¬ G.Adj p0 b1 → ¬ G.Adj p0 c1 → ¬ G.Adj p1 a1 → ¬ G.Adj p1 b1 → ¬ G.Adj p1 c1 →
      ¬ G.Adj u2 p0 → ¬ G.Adj u2 p1 → ¬ G.Adj u3 p0 → ¬ G.Adj u3 p1 → ¬ G.Adj u2 u3 →
      q G + q Gᶜ ≤ 7 + 2 := by
    intro a1 b1 c1 p0 p1 hall' hTeq e1 e2 e3 ep01 ep0a np0b np0c np1a np1b np1c nu20 nu21 nu30 nu31 nu23
    have hat1 : ∀ u ∈ ({u2, u3} : Finset (Fin 7)), ∀ t1 ∈ ({a1, b1, c1} : Finset (Fin 7)),
        ∀ t2 ∈ ({a1, b1, c1} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2 := fun u hu t1 h1 t2 h2 =>
      hatmost1 u (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; rcases hu with h | h <;> simp [h])
        t1 (hTeq ▸ h1) t2 (hTeq ▸ h2)
    have hbc_hit : G.Adj u2 b1 ∨ G.Adj u2 c1 ∨ G.Adj u3 b1 ∨ G.Adj u3 c1 := by
      by_contra hn; push Not at hn
      refine htw ⟨b1, c1, Or.inl ⟨G.ne_of_adj e2, e2, fun t htb htc => ?_⟩⟩
      rcases hall' t with ht | ht | ht | ht | ht | ht | ht
      · rw [ht]; exact ⟨fun _ => e3.symm, fun _ => e1.symm⟩
      · exact absurd ht htb
      · exact absurd ht htc
      · rw [ht]; exact ⟨fun h => absurd h.symm np0b, fun h => absurd h.symm np0c⟩
      · rw [ht]; exact ⟨fun h => absurd h.symm np1b, fun h => absurd h.symm np1c⟩
      · rw [ht]; exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2.1⟩
      · rw [ht]; exact ⟨fun h => absurd h.symm hn.2.2.1, fun h => absurd h.symm hn.2.2.2⟩
    have hswapT : ({a1, c1, b1} : Finset (Fin 7)) = {a1, b1, c1} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
    have hswapW : ({u3, u2} : Finset (Fin 7)) = {u2, u3} := Finset.pair_comm u3 u2
    rcases hbc_hit with h | h | h | h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 b1 c1 p0 p1 u2 u3 hall'
        e1 e2 e3 ep01 ep0a np0b np0c np1a np1b np1c nu20 nu21 nu30 nu31 nu23 hat1 h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 c1 b1 p0 p1 u2 u3
        (fun t => by rcases hall' t with x | x | x | x | x | x | x <;> simp [x])
        e3 e2.symm e1 ep01 ep0a np0c np0b np1a np1c np1b nu20 nu21 nu30 nu31 nu23
        (fun u hu t1 h1 t2 h2 => hat1 u hu t1 (hswapT ▸ h1) t2 (hswapT ▸ h2)) h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 b1 c1 p0 p1 u3 u2
        (fun t => by rcases hall' t with x | x | x | x | x | x | x <;> simp [x])
        e1 e2 e3 ep01 ep0a np0b np0c np1a np1b np1c nu30 nu31 nu20 nu21 (not_adj_symm nu23)
        (fun u hu => hat1 u (hswapW ▸ hu)) h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 c1 b1 p0 p1 u3 u2
        (fun t => by rcases hall' t with x | x | x | x | x | x | x <;> simp [x])
        e3 e2.symm e1 ep01 ep0a np0c np0b np1a np1c np1b nu30 nu31 nu20 nu21 (not_adj_symm nu23)
        (fun u hu t1 h1 t2 h2 => hat1 u (hswapW ▸ hu) t1 (hswapT ▸ h1) t2 (hswapT ▸ h2)) h
  have nu20 := hno_u23 u2 (by simp) u0 (by simp); have nu21 := hno_u23 u2 (by simp) u1 (by simp)
  have nu30 := hno_u23 u3 (by simp) u0 (by simp); have nu31 := hno_u23 u3 (by simp) u1 (by simp)
  have nu23 := hno_u23 u2 (by simp) u3 (by simp)
  have hbac : ({b, a, c} : Finset (Fin 7)) = {a, b, c} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hcab : ({c, a, b} : Finset (Fin 7)) = {a, b, c} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  rcases hhit01 with (h0a | h0b | h0c) | (h1a | h1b | h1c)
  · exact hcore a b c u0 u1 hall rfl eab ebc eac eu01 h0a
      (hatmost1 u0 (by simp) a (by simp) b (by simp) (hne 0 1 (by decide)) h0a)
      (hatmost1 u0 (by simp) a (by simp) c (by simp) (hne 0 2 (by decide)) h0a)
      (hno_edge_both a (by simp) a (by simp) h0a) (hno_edge_both a (by simp) b (by simp) h0a)
      (hno_edge_both a (by simp) c (by simp) h0a) nu20 nu21 nu30 nu31 nu23
  · exact hcore b a c u0 u1 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hbac eab.symm eac ebc eu01 h0b
      (hatmost1 u0 (by simp) b (by simp) a (by simp) (hne 1 0 (by decide)) h0b)
      (hatmost1 u0 (by simp) b (by simp) c (by simp) (hne 1 2 (by decide)) h0b)
      (hno_edge_both b (by simp) b (by simp) h0b) (hno_edge_both b (by simp) a (by simp) h0b)
      (hno_edge_both b (by simp) c (by simp) h0b) nu20 nu21 nu30 nu31 nu23
  · exact hcore c a b u0 u1 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hcab eac.symm eab ebc.symm eu01 h0c
      (hatmost1 u0 (by simp) c (by simp) a (by simp) (hne 2 0 (by decide)) h0c)
      (hatmost1 u0 (by simp) c (by simp) b (by simp) (hne 2 1 (by decide)) h0c)
      (hno_edge_both c (by simp) c (by simp) h0c) (hno_edge_both c (by simp) a (by simp) h0c)
      (hno_edge_both c (by simp) b (by simp) h0c) nu20 nu21 nu30 nu31 nu23
  · exact hcore a b c u1 u0 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      rfl eab ebc eac eu01.symm h1a
      (hatmost1 u1 (by simp) a (by simp) b (by simp) (hne 0 1 (by decide)) h1a)
      (hatmost1 u1 (by simp) a (by simp) c (by simp) (hne 0 2 (by decide)) h1a)
      (fun h => hno_edge_both a (by simp) a (by simp) h h1a)
      (fun h => hno_edge_both b (by simp) a (by simp) h h1a)
      (fun h => hno_edge_both c (by simp) a (by simp) h h1a) nu21 nu20 nu31 nu30 nu23
  · exact hcore b a c u1 u0 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hbac eab.symm eac ebc eu01.symm h1b
      (hatmost1 u1 (by simp) b (by simp) a (by simp) (hne 1 0 (by decide)) h1b)
      (hatmost1 u1 (by simp) b (by simp) c (by simp) (hne 1 2 (by decide)) h1b)
      (fun h => hno_edge_both b (by simp) b (by simp) h h1b)
      (fun h => hno_edge_both a (by simp) b (by simp) h h1b)
      (fun h => hno_edge_both c (by simp) b (by simp) h h1b) nu21 nu20 nu31 nu30 nu23
  · exact hcore c a b u1 u0 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hcab eac.symm eab ebc.symm eu01.symm h1c
      (hatmost1 u1 (by simp) c (by simp) a (by simp) (hne 2 0 (by decide)) h1c)
      (hatmost1 u1 (by simp) c (by simp) b (by simp) (hne 2 1 (by decide)) h1c)
      (fun h => hno_edge_both c (by simp) c (by simp) h h1c)
      (fun h => hno_edge_both a (by simp) c (by simp) h h1c)
      (fun h => hno_edge_both b (by simp) c (by simp) h h1c) nu21 nu20 nu31 nu30 nu23

lemma n7_tri_P3_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (T U : Finset (Fin 7)) (hTc : T.card = 3) (hUdef : U = Finset.univ \ T)
    (hmemT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)
    (hatmost1 : ∀ u ∈ U, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (hno_dist1 : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2)
    (hno_dist2 : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, u ≠ w → G.Adj u v → G.Adj v w →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj w t2)
    (hno_dist3 : ∀ p1 ∈ U, ∀ p2 ∈ U, ∀ p3 ∈ U, ∀ p4 ∈ U,
      p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p4 → G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj p1 t1 → ¬ G.Adj p4 t2)
    (hno_triU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hneed2 : ¬ (∃ u0 ∈ U, ∀ u ∈ U, u ≠ u0 → ∀ t ∈ T, ¬ G.Adj u t))
    (q0 q1 q2 q3 : Fin 7) (hUq : U = {q0, q1, q2, q3})
    (h02 : q0 ≠ q2) (h03 : q0 ≠ q3) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (eq01 : G.Adj q0 q1) (eq12 : G.Adj q1 q2) :
    q G + q Gᶜ ≤ 7 + 2 := by
  have hq0U : q0 ∈ U := hUq ▸ by simp
  have hq1U : q1 ∈ U := hUq ▸ by simp
  have hq2U : q2 ∈ U := hUq ▸ by simp
  have hq3U : q3 ∈ U := hUq ▸ by simp
  have hnq02 : ¬ G.Adj q0 q2 := hno_triU q0 hq0U q1 hq1U q2 hq2U eq01 eq12
  have hconn_false : G.Adj q3 q0 ∨ G.Adj q3 q1 ∨ G.Adj q3 q2 → False := fun hhit => by
    have hP_q012 : ∀ s1 ∈ ({q0, q1, q2} : Finset (Fin 7)), ∀ s2 ∈ ({q0, q1, q2} : Finset (Fin 7)), s1 ≠ s2 →
        G.Adj s1 s2 ∨ (G.Adj s1 q1 ∧ G.Adj q1 s2) := fun s1 h1 s2 h2 h12 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact absurd rfl h12 | exact Or.inl eq01 | exact Or.inl eq01.symm
              | exact Or.inl eq12 | exact Or.inl eq12.symm
              | exact Or.inr ⟨eq01, eq12⟩ | exact Or.inr ⟨eq12.symm, eq01.symm⟩
    have hq3_ne : ∀ s ∈ ({q0, q1, q2} : Finset (Fin 7)), q3 ≠ s := fun s hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact h03.symm
      · exact h13.symm
      · exact h23.symm
    have hq3_to : ∀ s ∈ ({q0, q1, q2} : Finset (Fin 7)), ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj q3 t1 → ¬ G.Adj s t2 := by
      intro s hs t1 ht1 t2 ht2 e3 es
      have hsU : s ∈ U := by
        rw [hUq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl <;> simp
      have step : ∀ r ∈ ({q0, q1, q2} : Finset (Fin 7)), G.Adj q3 r → False := fun r hr e3r => by
        have hrU : r ∈ U := by
          rw [hUq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
          rcases hr with rfl | rfl | rfl <;> simp
        by_cases hsr : r = s
        · exact hno_dist1 q3 hq3U s hsU (hsr ▸ e3r) t1 ht1 t2 ht2 e3 es
        · rcases hP_q012 r hr s hs hsr with ers | ⟨er1, e1s⟩
          · exact hno_dist2 q3 hq3U r hrU s hsU (hq3_ne s hs) e3r ers t1 ht1 t2 ht2 e3 es
          · exact hno_dist3 q3 hq3U r hrU q1 hq1U s hsU h13.symm (hq3_ne s hs) hsr e3r er1 e1s t1 ht1 t2 ht2 e3 es
      rcases hhit with e | e | e
      · exact step q0 (by simp) e
      · exact step q1 (by simp) e
      · exact step q2 (by simp) e
    have hpair_T : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2 := by
      intro u hu v hv huv t1 ht1 t2 ht2 eu ev
      by_cases hu3 : u = q3
      · have hv012 : v ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
          rw [hUq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hu3 huv
        exact hq3_to v hv012 t1 ht1 t2 ht2 (hu3 ▸ eu) ev
      · by_cases hv3 : v = q3
        · have hu012 : u ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
            rw [hUq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd hv3.symm huv
          exact hq3_to u hu012 t2 ht2 t1 ht1 (hv3 ▸ ev) eu
        · have hu012 : u ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
            rw [hUq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd rfl hu3
          have hv012 : v ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
            rw [hUq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd rfl hv3
          rcases hP_q012 u hu012 v hv012 huv with euv | ⟨eu1, e1v⟩
          · exact hno_dist1 u hu v hv euv t1 ht1 t2 ht2 eu ev
          · exact hno_dist2 u hu q1 hq1U v hv huv eu1 e1v t1 ht1 t2 ht2 eu ev
    by_cases hexU : ∃ u ∈ U, ∃ t ∈ T, G.Adj u t
    · obtain ⟨u, hu, t, ht, eut⟩ := hexU
      exact hneed2 ⟨u, hu, fun v hv hvu t2 ht2 evt2 => hpair_T u hu v hv hvu.symm t ht t2 ht2 eut evt2⟩
    · push Not at hexU; exact hneed2 ⟨q0, hq0U, fun v hv _ t ht => hexU v hv t ht⟩
  by_cases h30 : G.Adj q3 q0
  · exact False.elim (hconn_false (Or.inl h30))
  · by_cases h31 : G.Adj q3 q1
    · exact False.elim (hconn_false (Or.inr (Or.inl h31)))
    · by_cases h32 : G.Adj q3 q2
      · exact False.elim (hconn_false (Or.inr (Or.inr h32)))
      · have hhit02 : (∃ t ∈ T, G.Adj q0 t) ∨ (∃ t ∈ T, G.Adj q2 t) := by
          by_contra hn; push Not at hn
          refine htw ⟨q0, q2, Or.inr ⟨h02, hnq02, fun w hw0 hw2 => ?_⟩⟩
          by_cases hwT : w ∈ T
          · exact ⟨fun h => absurd h (hn.1 w hwT), fun h => absurd h (hn.2 w hwT)⟩
          · have hwU : w ∈ ({q0, q1, q2, q3} : Finset (Fin 7)) := hUq ▸ hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with hw | hw | hw | hw
            · exact absurd hw hw0
            · rw [hw]; exact ⟨fun _ => eq12.symm, fun _ => eq01⟩
            · exact absurd hw hw2
            · rw [hw]; exact ⟨fun h => absurd h.symm h30, fun h => absurd h.symm h32⟩
        have hdo_T42 : ∀ r0 r2 : Fin 7, ({r0, r2} : Finset (Fin 7)) = {q0, q2} → r0 ≠ r2 →
            G.Adj r0 q1 → G.Adj q1 r2 → ¬ G.Adj r0 r2 → ¬ G.Adj q3 r0 → ¬ G.Adj q3 r2 →
            (∃ t ∈ T, G.Adj r0 t) → q G + q Gᶜ ≤ 7 + 2 := by
          intro r0 r2 hr02_eq hr02 er01 er12 hnr02 hn3r0 hn3r2 ⟨t0, ht0, er0t⟩
          have hr0U : r0 ∈ U := by
            have hm : r0 ∈ ({q0, q2} : Finset (Fin 7)) := hr02_eq ▸ by simp
            rw [hUq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with h | h <;> simp [h]
          have hr2U : r2 ∈ U := by
            have hm : r2 ∈ ({q0, q2} : Finset (Fin 7)) := hr02_eq ▸ by simp
            rw [hUq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with h | h <;> simp [h]
          have hnq1T : ∀ t ∈ T, ¬ G.Adj q1 t := fun t ht => hno_dist1 r0 hr0U q1 hq1U er01 t0 ht0 t ht er0t
          have hnr2T : ∀ t ∈ T, ¬ G.Adj r2 t := fun t ht => hno_dist2 r0 hr0U q1 hq1U r2 hr2U hr02 er01 er12 t0 ht0 t ht er0t
          have hq3_other : ∃ t1 ∈ T.erase t0, G.Adj q3 t1 := by
            by_contra hn; push Not at hn
            have hTe2 : (T.erase t0).card = 2 := by rw [Finset.card_erase_of_mem ht0, hTc]
            obtain ⟨s1, s2, hs12, hTeq⟩ := Finset.card_eq_two.mp hTe2
            have hs1m : s1 ∈ T.erase t0 := hTeq ▸ by simp
            have hs2m : s2 ∈ T.erase t0 := hTeq ▸ by simp
            rw [Finset.mem_erase] at hs1m hs2m
            refine htw ⟨s1, s2, Or.inl ⟨hs12, hmemT s1 hs1m.2 s2 hs2m.2 hs12, fun w hw1 hw2 => ?_⟩⟩
            by_cases hwT : w ∈ T
            · exact ⟨fun _ => hmemT s2 hs2m.2 w hwT hw2.symm, fun _ => hmemT s1 hs1m.2 w hwT hw1.symm⟩
            · have hwU : w ∈ U := hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
              have hw_cases : w = r0 ∨ w = q1 ∨ w = r2 ∨ w = q3 := by
                rw [hUq] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
                rcases hwU with h | h | h | h
                · have : w ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h' | h' <;> simp [h']
                · exact Or.inr (Or.inl h)
                · have : w ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h' | h' <;> simp [h']
                · exact Or.inr (Or.inr (Or.inr h))
              rcases hw_cases with hw' | hw' | hw' | hw'
              · rw [hw']; exact ⟨fun h => absurd h.symm (hatmost1 r0 hr0U t0 ht0 s1 hs1m.2 hs1m.1.symm er0t),
                                 fun h => absurd h.symm (hatmost1 r0 hr0U t0 ht0 s2 hs2m.2 hs2m.1.symm er0t)⟩
              · rw [hw']; exact ⟨fun h => absurd h.symm (hnq1T s1 hs1m.2), fun h => absurd h.symm (hnq1T s2 hs2m.2)⟩
              · rw [hw']; exact ⟨fun h => absurd h.symm (hnr2T s1 hs1m.2), fun h => absurd h.symm (hnr2T s2 hs2m.2)⟩
              · rw [hw']; exact ⟨fun h => absurd h.symm (hn s1 (Finset.mem_erase.mpr hs1m)),
                                 fun h => absurd h.symm (hn s2 (Finset.mem_erase.mpr hs2m))⟩
          obtain ⟨t1, ht1e, eq3t1⟩ := hq3_other
          have hTe1 : ((T.erase t0).erase t1).card = 1 := by rw [Finset.card_erase_of_mem ht1e, Finset.card_erase_of_mem ht0, hTc]
          obtain ⟨t2, ht2eq⟩ := Finset.card_eq_one.mp hTe1
          have ht2m : t2 ∈ (T.erase t0).erase t1 := ht2eq ▸ by simp
          rw [Finset.mem_erase, Finset.mem_erase] at ht2m
          rw [Finset.mem_erase] at ht1e
          let fm : Fin 7 → Fin 7 := ![t0, t1, t2, r0, q1, r2, q3]
          have hsm : Function.Surjective fm := fun s => by
            by_cases hsT : s ∈ T
            · by_cases h0 : s = t0
              · exact ⟨0, h0.symm⟩
              · by_cases h1 : s = t1
                · exact ⟨1, h1.symm⟩
                · have : s ∈ ({t2} : Finset (Fin 7)) := ht2eq ▸ Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hsT⟩⟩
                  exact ⟨2, (Finset.mem_singleton.mp this).symm⟩
            · have hsU : s ∈ U := hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
              rw [hUq] at hsU; simp only [Finset.mem_insert, Finset.mem_singleton] at hsU
              rcases hsU with h | h | h | h
              · have : s ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact ⟨3, rfl⟩
                · exact ⟨5, rfl⟩
              · exact ⟨4, h.symm⟩
              · have : s ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact ⟨3, rfl⟩
                · exact ⟨5, rfl⟩
              · exact ⟨6, h.symm⟩
          have nr0t1 : ¬ G.Adj r0 t1 := hatmost1 r0 hr0U t0 ht0 t1 ht1e.2 ht1e.1.symm er0t
          have nr0t2 : ¬ G.Adj r0 t2 := hatmost1 r0 hr0U t0 ht0 t2 ht2m.2.2 ht2m.2.1.symm er0t
          have nq3t0 : ¬ G.Adj q3 t0 := hatmost1 q3 hq3U t1 ht1e.2 t0 ht0 ht1e.1 eq3t1
          have nq3t2 : ¬ G.Adj q3 t2 := hatmost1 q3 hq3U t1 ht1e.2 t2 ht2m.2.2 ht2m.1.symm eq3t1
          have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 fm hsm eH7_T42 fun i j hij => by
            fin_cases i <;> fin_cases j <;>
              simp [fm, eH7_T42, graphH7,
                nr0t1, not_adj_symm nr0t1, nr0t2, not_adj_symm nr0t2,
                hnq1T t0 ht0, not_adj_symm (hnq1T t0 ht0), hnq1T t1 ht1e.2, not_adj_symm (hnq1T t1 ht1e.2),
                hnq1T t2 ht2m.2.2, not_adj_symm (hnq1T t2 ht2m.2.2),
                hnr2T t0 ht0, not_adj_symm (hnr2T t0 ht0), hnr2T t1 ht1e.2, not_adj_symm (hnr2T t1 ht1e.2),
                hnr2T t2 ht2m.2.2, not_adj_symm (hnr2T t2 ht2m.2.2),
                nq3t0, not_adj_symm nq3t0, nq3t2, not_adj_symm nq3t2,
                hnr02, not_adj_symm hnr02, hn3r0, not_adj_symm hn3r0, h31, not_adj_symm h31,
                hn3r2, not_adj_symm hn3r2] at hij ⊢
          have := q_le_card G; omega
        rcases hhit02 with h0 | h2
        · exact hdo_T42 q0 q2 rfl h02 eq01 eq12 hnq02 h30 h32 h0
        · exact hdo_T42 q2 q0 (by ext s; simp; tauto) h02.symm eq12.symm eq01.symm (not_adj_symm hnq02) h32 h30 h2

lemma n7_tri_matching_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (T U : Finset (Fin 7)) (hTc : T.card = 3) (hUdef : U = Finset.univ \ T)
    (hmemT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)
    (hatmost1 : ∀ u ∈ U, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (hno_dist1 : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2)
    (p0 p1 p2 p3 : Fin 7) (hU_pq : U = {p0, p1, p2, p3})
    (ep01 : G.Adj p0 p1) (ep23 : G.Adj p2 p3)
    (hcross01 : ∀ x ∈ ({p0, p1} : Finset (Fin 7)), ∀ y ∈ ({p2, p3} : Finset (Fin 7)), ¬ G.Adj x y) :
    q G + q Gᶜ ≤ 7 + 2 := by
  have hno02 : ¬ G.Adj p0 p2 := hcross01 p0 (by simp) p2 (by simp)
  have hno03 : ¬ G.Adj p0 p3 := hcross01 p0 (by simp) p3 (by simp)
  have hno12 : ¬ G.Adj p1 p2 := hcross01 p1 (by simp) p2 (by simp)
  have hno13 : ¬ G.Adj p1 p3 := hcross01 p1 (by simp) p3 (by simp)
  have hhit01 : (∃ t ∈ T, G.Adj p0 t) ∨ (∃ t ∈ T, G.Adj p1 t) := by
    by_contra hn; push Not at hn
    refine htw ⟨p0, p1, Or.inl ⟨G.ne_of_adj ep01, ep01, fun s hs0 hs1 => ?_⟩⟩
    by_cases hsT : s ∈ T
    · exact ⟨fun h => absurd h (hn.1 s hsT), fun h => absurd h (hn.2 s hsT)⟩
    · have hsU : s ∈ ({p0, p1, p2, p3} : Finset (Fin 7)) := hU_pq ▸ hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsU
      rcases hsU with hs | hs | hs | hs
      · exact absurd hs hs0
      · exact absurd hs hs1
      · rw [hs]; exact ⟨fun h => absurd h hno02, fun h => absurd h hno12⟩
      · rw [hs]; exact ⟨fun h => absurd h hno03, fun h => absurd h hno13⟩
  have hhit23 : (∃ t ∈ T, G.Adj p2 t) ∨ (∃ t ∈ T, G.Adj p3 t) := by
    by_contra hn; push Not at hn
    refine htw ⟨p2, p3, Or.inl ⟨G.ne_of_adj ep23, ep23, fun s hs2 hs3 => ?_⟩⟩
    by_cases hsT : s ∈ T
    · exact ⟨fun h => absurd h (hn.1 s hsT), fun h => absurd h (hn.2 s hsT)⟩
    · have hsU : s ∈ ({p0, p1, p2, p3} : Finset (Fin 7)) := hU_pq ▸ hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsU
      rcases hsU with hs | hs | hs | hs
      · rw [hs]; exact ⟨fun h => absurd h.symm hno02, fun h => absurd h.symm hno03⟩
      · rw [hs]; exact ⟨fun h => absurd h.symm hno12, fun h => absurd h.symm hno13⟩
      · exact absurd hs hs2
      · exact absurd hs hs3
  have hdo_T33 : ∀ q0 q1 q2 q3 : Fin 7, ({q0, q1} : Finset (Fin 7)) = {p0, p1} → ({q2, q3} : Finset (Fin 7)) = {p2, p3} →
      G.Adj q0 q1 → G.Adj q2 q3 → (∃ t ∈ T, G.Adj q0 t) → (∃ t ∈ T, G.Adj q2 t) → q G + q Gᶜ ≤ 7 + 2 := by
    intro q0 q1 q2 q3 h01e h23e eq01 eq23 ⟨t0, ht0, eq0t⟩ ⟨t1, ht1, eq2t⟩
    have hq0U : q0 ∈ U := by
      have hm : q0 ∈ ({p0, p1} : Finset (Fin 7)) := h01e ▸ by simp
      rw [hU_pq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq1U : q1 ∈ U := by
      have hm : q1 ∈ ({p0, p1} : Finset (Fin 7)) := h01e ▸ by simp
      rw [hU_pq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq2U : q2 ∈ U := by
      have hm : q2 ∈ ({p2, p3} : Finset (Fin 7)) := h23e ▸ by simp
      rw [hU_pq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq3U : q3 ∈ U := by
      have hm : q3 ∈ ({p2, p3} : Finset (Fin 7)) := h23e ▸ by simp
      rw [hU_pq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq1_noT : ∀ t ∈ T, ¬ G.Adj q1 t := fun t ht => hno_dist1 q0 hq0U q1 hq1U eq01 t0 ht0 t ht eq0t
    have hq3_noT : ∀ t ∈ T, ¬ G.Adj q3 t := fun t ht => hno_dist1 q2 hq2U q3 hq3U eq23 t1 ht1 t ht eq2t
    have hno_cross' : ∀ x ∈ ({q0, q1} : Finset (Fin 7)), ∀ y ∈ ({q2, q3} : Finset (Fin 7)), ¬ G.Adj x y :=
      fun x hx y hy => hcross01 x (h01e ▸ hx) y (h23e ▸ hy)
    have ht01 : t0 ≠ t1 := by
      intro heq; subst heq
      have hTe2 : (T.erase t0).card = 2 := by rw [Finset.card_erase_of_mem ht0, hTc]
      obtain ⟨s1, s2, hs12, hTeq⟩ := Finset.card_eq_two.mp hTe2
      have hs1m : s1 ∈ T.erase t0 := hTeq ▸ by simp
      have hs2m : s2 ∈ T.erase t0 := hTeq ▸ by simp
      rw [Finset.mem_erase] at hs1m hs2m
      refine htw ⟨s1, s2, Or.inl ⟨hs12, hmemT s1 hs1m.2 s2 hs2m.2 hs12, fun w hw1 hw2 => ?_⟩⟩
      by_cases hwT : w ∈ T
      · exact ⟨fun _ => hmemT s2 hs2m.2 w hwT hw2.symm, fun _ => hmemT s1 hs1m.2 w hwT hw1.symm⟩
      · have hwU : w ∈ U := hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
        have hw_or : w = q0 ∨ w = q1 ∨ w = q2 ∨ w = q3 := by
          rw [hU_pq] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
          rcases hwU with h | h | h | h
          · have : w ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h' | h' <;> simp [h']
          · have : w ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h' | h' <;> simp [h']
          · have : w ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h' | h' <;> simp [h']
          · have : w ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h' | h' <;> simp [h']
        rcases hw_or with hw' | hw' | hw' | hw'
        · rw [hw']; exact ⟨fun h => absurd h.symm (hatmost1 q0 hq0U t0 ht0 s1 hs1m.2 hs1m.1.symm eq0t),
                           fun h => absurd h.symm (hatmost1 q0 hq0U t0 ht0 s2 hs2m.2 hs2m.1.symm eq0t)⟩
        · rw [hw']; exact ⟨fun h => absurd h.symm (hq1_noT s1 hs1m.2), fun h => absurd h.symm (hq1_noT s2 hs2m.2)⟩
        · rw [hw']; exact ⟨fun h => absurd h.symm (hatmost1 q2 hq2U t0 ht0 s1 hs1m.2 hs1m.1.symm eq2t),
                           fun h => absurd h.symm (hatmost1 q2 hq2U t0 ht0 s2 hs2m.2 hs2m.1.symm eq2t)⟩
        · rw [hw']; exact ⟨fun h => absurd h.symm (hq3_noT s1 hs1m.2), fun h => absurd h.symm (hq3_noT s2 hs2m.2)⟩
    have hTe1 : ((T.erase t0).erase t1).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht01.symm, ht1⟩), Finset.card_erase_of_mem ht0, hTc]
    obtain ⟨t2, ht2eq⟩ := Finset.card_eq_one.mp hTe1
    have ht2m : t2 ∈ (T.erase t0).erase t1 := ht2eq ▸ by simp
    rw [Finset.mem_erase, Finset.mem_erase] at ht2m
    let fm : Fin 7 → Fin 7 := ![t0, t1, t2, q0, q1, q2, q3]
    have hsm : Function.Surjective fm := fun s => by
      by_cases hsT : s ∈ T
      · by_cases h0 : s = t0
        · exact ⟨0, h0.symm⟩
        · by_cases h1 : s = t1
          · exact ⟨1, h1.symm⟩
          · have : s ∈ ({t2} : Finset (Fin 7)) := ht2eq ▸ Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hsT⟩⟩
            exact ⟨2, (Finset.mem_singleton.mp this).symm⟩
      · have hsU : s ∈ U := hUdef ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
        rw [hU_pq] at hsU; simp only [Finset.mem_insert, Finset.mem_singleton] at hsU
        rcases hsU with h | h | h | h
        · have : s ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · have : s ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · have : s ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
        · have : s ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
    have nq0t1 : ¬ G.Adj q0 t1 := hatmost1 q0 hq0U t0 ht0 t1 ht1 ht01 eq0t
    have nq0t2 : ¬ G.Adj q0 t2 := hatmost1 q0 hq0U t0 ht0 t2 ht2m.2.2 ht2m.2.1.symm eq0t
    have nq2t0 : ¬ G.Adj q2 t0 := hatmost1 q2 hq2U t1 ht1 t0 ht0 ht01.symm eq2t
    have nq2t2 : ¬ G.Adj q2 t2 := hatmost1 q2 hq2U t1 ht1 t2 ht2m.2.2 ht2m.1.symm eq2t
    have nc02 := hno_cross' q0 (by simp) q2 (by simp); have nc03 := hno_cross' q0 (by simp) q3 (by simp)
    have nc12 := hno_cross' q1 (by simp) q2 (by simp); have nc13 := hno_cross' q1 (by simp) q3 (by simp)
    have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 fm hsm eH7_T33 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp [fm, eH7_T33, graphH7,
          nq0t1, not_adj_symm nq0t1, nq0t2, not_adj_symm nq0t2,
          hq1_noT t0 ht0, not_adj_symm (hq1_noT t0 ht0), hq1_noT t1 ht1, not_adj_symm (hq1_noT t1 ht1),
          hq1_noT t2 ht2m.2.2, not_adj_symm (hq1_noT t2 ht2m.2.2),
          nq2t0, not_adj_symm nq2t0, nq2t2, not_adj_symm nq2t2,
          hq3_noT t0 ht0, not_adj_symm (hq3_noT t0 ht0), hq3_noT t1 ht1, not_adj_symm (hq3_noT t1 ht1),
          hq3_noT t2 ht2m.2.2, not_adj_symm (hq3_noT t2 ht2m.2.2),
          nc02, not_adj_symm nc02, nc03, not_adj_symm nc03, nc12, not_adj_symm nc12, nc13, not_adj_symm nc13] at hij ⊢
    have := q_le_card G; omega
  rcases hhit01 with h0 | h1 <;> rcases hhit23 with h2 | h3
  · exact hdo_T33 p0 p1 p2 p3 rfl rfl ep01 ep23 h0 h2
  · exact hdo_T33 p0 p1 p3 p2 rfl (by ext s; simp; tauto) ep01 ep23.symm h0 h3
  · exact hdo_T33 p1 p0 p2 p3 (by ext s; simp; tauto) rfl ep01.symm ep23 h1 h2
  · exact hdo_T33 p1 p0 p3 p2 (by ext s; simp; tauto) (by ext s; simp; tauto) ep01.symm ep23.symm h1 h3

lemma n7_tri_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hqc4 : q Gᶜ ≤ 4)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) (hc3 : HasCycle G 3) :
    q G + q Gᶜ ≤ 7 + 2 := by
  obtain ⟨ft, hft⟩ := hc3
  let a := ft 0; let b := ft 1; let c := ft 2
  have eab : G.Adj a b := hft 0; have ebc : G.Adj b c := hft 1; have eac : G.Adj a c := (hft 2).symm
  let T : Finset (Fin 7) := {a, b, c}
  have hab : a ≠ b := ft.injective.ne (by decide)
  have hac : a ≠ c := ft.injective.ne (by decide)
  have hbc : b ≠ c := ft.injective.ne (by decide)
  have hTc : T.card = 3 := card_three_of_ne hab hac hbc
  let U : Finset (Fin 7) := Finset.univ \ T
  have hUc : U.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTc]
  obtain ⟨u0, hu0U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have hU3 : (U.erase u0).card = 3 := by rw [Finset.card_erase_of_mem hu0U, hUc]
  obtain ⟨u1, u2, u3, _, _, _, hUe⟩ := Finset.card_eq_three.mp hU3
  have hUeq : U = {u0, u1, u2, u3} := by rw [← Finset.insert_erase hu0U, hUe]
  have hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u0 ∨ t = u1 ∨ t = u2 ∨ t = u3 := fun t => by
    by_cases ht : t ∈ T
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with h | h | h <;> simp [h]
    · have : t ∈ ({u0, u1, u2, u3} : Finset (Fin 7)) := hUeq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h | h | h <;> simp [h]
  have hmemT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact eab | exact eab.symm | exact ebc | exact ebc.symm | exact eac | exact eac.symm
  have hneTU : ∀ t ∈ T, ∀ u ∈ U, t ≠ u := fun t ht u hu h => (Finset.mem_sdiff.mp hu).2 (h ▸ ht)
  have hatmost1 : ∀ u ∈ U, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2 := by
    intro u hu t1 h1 t2 h2 h12 e1 e2
    have hrem : (T \ ({t1, t2} : Finset (Fin 7))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_pair h12] at hle; omega
    obtain ⟨t3, ht3⟩ := hrem
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht3
    exact h4 (mkCycle4 t1 u t2 t3
      (inj_vec4 (hneTU _ h1 _ hu) h12 (Ne.symm ht3.2.1) (hneTU _ h2 _ hu).symm (hneTU _ ht3.1 _ hu).symm (Ne.symm ht3.2.2))
      e1.symm e2 (hmemT t2 h2 t3 ht3.1 (Ne.symm ht3.2.2)) (hmemT t3 ht3.1 t1 h1 ht3.2.1))
  have hno_dist1_diff : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj v t2 :=
    fun u hu v hv euv t1 h1 t2 h2 h12 e1 e2 =>
      h4 (mkCycle4 t1 u v t2
        (inj_vec4 (hneTU _ h1 _ hu) (hneTU _ h1 _ hv) h12 (G.ne_of_adj euv) (hneTU _ h2 _ hu).symm (hneTU _ h2 _ hv).symm)
        e1.symm euv e2 (hmemT t2 h2 t1 h1 h12.symm))
  have hno_dist2 : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, u ≠ w → G.Adj u v → G.Adj v w →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj w t2 := fun u hu v hv w hw huw euv evw t1 h1 t2 h2 e1 e2 => by
    have huv := G.ne_of_adj euv; have hvw := G.ne_of_adj evw
    by_cases h12 : t1 = t2
    · exact h4 (mkCycle4 t1 u v w
        (inj_vec4 (hneTU _ h1 _ hu) (hneTU _ h1 _ hv) (hneTU _ h1 _ hw) huv huw hvw)
        e1.symm euv evw (h12 ▸ e2))
    · exact h5 (mkCycle5 t1 u v w t2
        (inj_vec5 (hneTU _ h1 _ hu) (hneTU _ h1 _ hv) (hneTU _ h1 _ hw) h12 huv huw (hneTU _ h2 _ hu).symm
          hvw (hneTU _ h2 _ hv).symm (hneTU _ h2 _ hw).symm)
        e1.symm euv evw e2 (hmemT t2 h2 t1 h1 (Ne.symm h12)))
  have hno_dist3 : ∀ p1 ∈ U, ∀ p2 ∈ U, ∀ p3 ∈ U, ∀ p4 ∈ U,
      p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p4 → G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj p1 t1 → ¬ G.Adj p4 t2 :=
    fun p1 h1 p2 h2 p3 h3 p4 h4' h13 h14 h24 e12 e23 e34 t1 ht1 t2 ht2 et1 et2 => by
    have h12 := G.ne_of_adj e12; have h23 := G.ne_of_adj e23; have h34 := G.ne_of_adj e34
    by_cases ht12 : t1 = t2
    · exact h5 (mkCycle5 t1 p1 p2 p3 p4
        (inj_vec5 (hneTU _ ht1 _ h1) (hneTU _ ht1 _ h2) (hneTU _ ht1 _ h3) (hneTU _ ht1 _ h4') h12 h13 h14 h23 h24 h34)
        et1.symm e12 e23 e34 (ht12 ▸ et2))
    · exact h6 (mkCycle6 t1 p1 p2 p3 p4 t2
        (inj_vec6 (hneTU _ ht1 _ h1) (hneTU _ ht1 _ h2) (hneTU _ ht1 _ h3) (hneTU _ ht1 _ h4') ht12
          h12 h13 h14 (hneTU _ ht2 _ h1).symm h23 h24 (hneTU _ ht2 _ h2).symm
          h34 (hneTU _ ht2 _ h3).symm (hneTU _ ht2 _ h4').symm)
        et1.symm e12 e23 e34 et2 (hmemT t2 ht2 t1 ht1 (Ne.symm ht12)))
  by_cases hbow : ∃ t ∈ T, ∃ u ∈ U, ∃ v ∈ U, G.Adj u v ∧ G.Adj t u ∧ G.Adj t v
  · obtain ⟨t0, ht0, u, huU, v, hvU, euv, etu, etv⟩ := hbow
    have hTe2 : (T.erase t0).card = 2 := by rw [Finset.card_erase_of_mem ht0, hTc]
    obtain ⟨t1, t2, ht12, hTeq⟩ := Finset.card_eq_two.mp hTe2
    have hUrem : (U \ ({u, v} : Finset (Fin 7))).card = 2 := by
      have hsub : ({u, v} : Finset (Fin 7)) ⊆ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUc, Finset.card_pair (G.ne_of_adj euv)]
    obtain ⟨x, y, _, hXYeq⟩ := Finset.card_eq_two.mp hUrem
    have ht1m : t1 ∈ T.erase t0 := hTeq ▸ by simp
    have ht2m : t2 ∈ T.erase t0 := hTeq ▸ by simp
    rw [Finset.mem_erase] at ht1m ht2m
    have hall' : ∀ s : Fin 7, s = t0 ∨ s = t1 ∨ s = t2 ∨ s = u ∨ s = v ∨ s = x ∨ s = y := fun s => by
      by_cases hsT : s ∈ T
      · by_cases hst : s = t0
        · exact Or.inl hst
        · have : s ∈ ({t1, t2} : Finset (Fin 7)) := hTeq ▸ Finset.mem_erase.mpr ⟨hst, hsT⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h <;> simp [h]
      · have hsU : s ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
        by_cases hsu : s ∈ ({u, v} : Finset (Fin 7))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hsu; rcases hsu with h | h <;> simp [h]
        · have : s ∈ ({x, y} : Finset (Fin 7)) := hXYeq ▸ Finset.mem_sdiff.mpr ⟨hsU, hsu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h <;> simp [h]
    have hq5 := n7_tri_bowtie_G1761552 G htw h4 h5 t0 t1 t2 u v x y hall'
      (hmemT t0 ht0 t1 ht1m.2 ht1m.1.symm) (hmemT t1 ht1m.2 t2 ht2m.2 ht12)
      (hmemT t0 ht0 t2 ht2m.2 ht2m.1.symm) etu etv euv
    omega
  · push Not at hbow
    have hno_dist1 : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2 := by
      intro u hu v hv euv t1 h1 t2 h2 e1 e2
      by_cases h12 : t1 = t2
      · exact hbow t1 h1 u hu v hv euv e1.symm (h12 ▸ e2.symm)
      · exact hno_dist1_diff u hu v hv euv t1 h1 t2 h2 h12 e1 e2
    have hno_triU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj y z → ¬ G.Adj x z := fun x hx y hy z hz exy eyz exz => by
      have hUrem1 : (U \ ({x, y, z} : Finset (Fin 7))).card = 1 := by
        have hsub : ({x, y, z} : Finset (Fin 7)) ⊆ U := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUc,
          card_three_of_ne (G.ne_of_adj exy) (G.ne_of_adj exz) (G.ne_of_adj eyz)]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hUrem1
      have hall' : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = x ∨ t = y ∨ t = z ∨ t = w := fun t => by
        by_cases htT : t ∈ T
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT; rcases htT with h | h | h <;> simp [h]
        · have htU : t ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htT⟩
          by_cases hxyz : t ∈ ({x, y, z} : Finset (Fin 7))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxyz; rcases hxyz with h | h | h <;> simp [h]
          · have : t ∈ ({w} : Finset (Fin 7)) := hw_eq ▸ Finset.mem_sdiff.mpr ⟨htU, hxyz⟩
            simp only [Finset.mem_singleton] at this; simp [this]
      exact n7_tri_disj_false G htw h4 h5 a b c x y z w hall' eab ebc eac exy eyz exz
    have hneed2 : ¬ (∃ u0 ∈ U, ∀ u ∈ U, u ≠ u0 → ∀ t ∈ T, ¬ G.Adj u t) := by
      rintro ⟨u0, hu0, hrest⟩
      have htwT : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → ¬ G.Adj u0 t1 → ¬ G.Adj u0 t2 → False :=
        fun t1 h1 t2 h2 h12 hn1 hn2 => by
          refine htw ⟨t1, t2, Or.inl ⟨h12, hmemT t1 h1 t2 h2 h12, fun s hs1 hs2 => ?_⟩⟩
          by_cases hsT : s ∈ T
          · exact ⟨fun _ => hmemT t2 h2 s hsT hs2.symm, fun _ => hmemT t1 h1 s hsT hs1.symm⟩
          · have hsU : s ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
            by_cases hsu0 : s = u0
            · rw [hsu0]; exact ⟨fun h => absurd h.symm hn1, fun h => absurd h.symm hn2⟩
            · exact ⟨fun h => absurd h.symm (hrest s hsU hsu0 t1 h1), fun h => absurd h.symm (hrest s hsU hsu0 t2 h2)⟩
      have haT : a ∈ T := by simp [T]
      have hbT : b ∈ T := by simp [T]
      have hcT : c ∈ T := by simp [T]
      by_cases ha : G.Adj u0 a
      · exact htwT b hbT c hcT hbc (hatmost1 u0 hu0 a haT b hbT hab ha) (hatmost1 u0 hu0 a haT c hcT hac ha)
      · by_cases hb : G.Adj u0 b
        · exact htwT a haT c hcT hac ha (hatmost1 u0 hu0 b hbT c hcT hbc hb)
        · exact htwT a haT b hbT hab ha hb
    by_cases hUedge : ∃ x ∈ U, ∃ y ∈ U, G.Adj x y
    · obtain ⟨p0, hp0U, p1, hp1U, ep01⟩ := hUedge
      have hUrem2 : (U \ ({p0, p1} : Finset (Fin 7))).card = 2 := by
        have hsub : ({p0, p1} : Finset (Fin 7)) ⊆ U := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUc, Finset.card_pair (G.ne_of_adj ep01)]
      obtain ⟨p2, p3, hp23, hrem_eq⟩ := Finset.card_eq_two.mp hUrem2
      have hp2m : p2 ∈ U \ ({p0, p1} : Finset (Fin 7)) := hrem_eq ▸ by simp
      have hp3m : p3 ∈ U \ ({p0, p1} : Finset (Fin 7)) := hrem_eq ▸ by simp
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp2m hp3m
      have hU_pq : U = {p0, p1, p2, p3} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> first | exact hp0U | exact hp1U | exact hp2m.1 | exact hp3m.1
        · rw [card_four_of_ne (G.ne_of_adj ep01) (Ne.symm hp2m.2.1) (Ne.symm hp3m.2.1)
            (Ne.symm hp2m.2.2) (Ne.symm hp3m.2.2) hp23]; omega
      by_cases hcross01 : ∃ x ∈ ({p0, p1} : Finset (Fin 7)), ∃ y ∈ ({p2, p3} : Finset (Fin 7)), G.Adj x y
      · obtain ⟨x0, hx0, y0, hy0, ex0y0⟩ := hcross01
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
        rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p1 p0 p2 p3 (by rw [hU_pq]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
            (Ne.symm hp2m.2.2) (Ne.symm hp3m.2.2) (Ne.symm hp3m.2.1) hp23 ep01.symm ex0y0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p1 p0 p3 p2 (by rw [hU_pq]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
            (Ne.symm hp3m.2.2) (Ne.symm hp2m.2.2) (Ne.symm hp2m.2.1) hp23.symm ep01.symm ex0y0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p0 p1 p2 p3 hU_pq (Ne.symm hp2m.2.1) (Ne.symm hp3m.2.1) (Ne.symm hp3m.2.2) hp23 ep01 ex0y0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p0 p1 p3 p2 (by rw [hU_pq]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
            (Ne.symm hp3m.2.1) (Ne.symm hp2m.2.1) (Ne.symm hp2m.2.2) hp23.symm ep01 ex0y0
      · push Not at hcross01
        by_cases ep23 : G.Adj p2 p3
        · exact n7_tri_matching_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 p0 p1 p2 p3 hU_pq ep01 ep23 hcross01
        · have hall' : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = p0 ∨ t = p1 ∨ t = p2 ∨ t = p3 := fun t => by
            by_cases htT : t ∈ T
            · simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT; rcases htT with h | h | h <;> simp [h]
            · have : t ∈ ({p0, p1, p2, p3} : Finset (Fin 7)) := hU_pq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htT⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h | h | h <;> simp [h]
          exact n7_tri_one_edge_bound G htw hqc4 a b c p0 p1 p2 p3 hall' eab ebc eac ep01
            (fun u hu v hv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv] <;>
                first | exact G.irrefl | exact ep23 | exact not_adj_symm ep23
                      | exact not_adj_symm (hcross01 p0 (by simp) p2 (by simp))
                      | exact not_adj_symm (hcross01 p1 (by simp) p2 (by simp))
                      | exact not_adj_symm (hcross01 p0 (by simp) p3 (by simp))
                      | exact not_adj_symm (hcross01 p1 (by simp) p3 (by simp)))
            (fun u hu => hatmost1 u (hU_pq ▸ hu))
            (fun t1 h1 t2 h2 => hno_dist1 p0 hp0U p1 hp1U ep01 t1 h1 t2 h2)
    · push Not at hUedge
      have hq5 := n7_tri_indep_K1Net G htw a b c u0 u1 u2 u3 hall eab ebc eac
        (fun u hu v hv => hUedge u (hUeq ▸ hu) v (hUeq ▸ hv))
        (fun u hu => hatmost1 u (hUeq ▸ hu))
      omega

lemma H1_at_7_twinFree_dense_compl (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (hec11 : 11 ≤ edgeCount Gᶜ) : q G + q Gᶜ ≤ 7 + 2 := by
  have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
  have hqc4 : q Gᶜ ≤ 4 := by
    rcases n7_dense_C67 Gᶜ htwc hec11 with hc6 | hc7
    · have := q_le_of_cycle6 hc6; omega
    · have := q_le_of_cycle7 hc7; omega
  by_cases hc4 : HasCycle G 4
  · have := q_le_of_cycle4 hc4; omega
  · by_cases hc5 : HasCycle G 5
    · have := q_le_of_cycle5 hc5; omega
    · by_cases hc6 : HasCycle G 6
      · have := q_le_of_cycle6 hc6; omega
      · by_cases hc7 : HasCycle G 7
        · have := q_le_of_cycle7 hc7; omega
        · by_cases hc3 : HasCycle G 3
          · exact n7_tri_bound G htw hqc4 hc4 hc5 hc6 hc3
          · exact n7_acyclic_bound G htw (acyclic_of_no_cycles7 hc3 hc4 hc5 hc6 hc7) hqc4

lemma H1_at_7 (G : SimpleGraph (Fin 7)) : q G + q Gᶜ ≤ 7 + 2 := by
  by_cases htw : HasTwin G
  · obtain ⟨u, v, ht⟩ := htw
    exact twin_induction G u v ht (H1_at_6 (delVert G v))
  · have hsum := edgeCount_add_compl G
    have h21 : 7 * (7 - 1) / 2 = 21 := rfl
    rw [h21] at hsum
    by_cases h11 : 11 ≤ edgeCount Gᶜ
    · exact H1_at_7_twinFree_dense_compl G htw h11
    · have h11' : 11 ≤ edgeCount G := by omega
      have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
      have := H1_at_7_twinFree_dense_compl Gᶜ htwc (by rw [compl_compl]; exact h11')
      rw [compl_compl] at this; omega

end GraphTheory

end OMA.P_arxiv_1807_06436_R1_H1

/- ============================================================================
   SECTION 6: Final Target Theorem
   ============================================================================ -/

theorem OMA.solution : OMA.R_arxiv_1807_06436_R1.H1 := by
  intro n G hn hne
  interval_cases n
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_0 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_1 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_2 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_3 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_4 G (fun h => hne (Or.inl h))
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_5 G (fun h => hne (Or.inr (Or.inl h)))
      (fun h => hne (Or.inr (Or.inr (Or.inl h))))
      (fun h => hne (Or.inr (Or.inr (Or.inr h))))
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_6 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_7 G
