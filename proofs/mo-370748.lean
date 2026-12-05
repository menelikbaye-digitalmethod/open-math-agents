import OMAStatements.S_mo_370748

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_370748

open Polynomial Matrix SimpleGraph

lemma charpoly_zero_eq {α : Type*} [Fintype α] [DecidableEq α] :
    (0 : Matrix α α ℝ).charpoly = X ^ Fintype.card α := by
  rw [Matrix.charpoly, Matrix.charmatrix, map_zero, sub_zero, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]

private lemma charpoly_reindex_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) :
    (Matrix.reindex e e M).charpoly = M.charpoly := by
  have h : Matrix.charmatrix (Matrix.reindex e e M) = Matrix.reindex e e (Matrix.charmatrix M) := by
    ext i j
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal, e.symm.injective.eq_iff]
  rw [Matrix.charpoly, Matrix.charpoly, h, Matrix.det_reindex_self]

private lemma charpoly_fromBlocks_zero₂₁_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly := by
  have h : Matrix.charmatrix (Matrix.fromBlocks A B 0 D) =
      Matrix.fromBlocks (Matrix.charmatrix A) (-B.map C) 0 (Matrix.charmatrix D) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.fromBlocks, Matrix.diagonal]
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.charpoly, h, Matrix.det_fromBlocks_zero₂₁]

private lemma charpoly_smul_one_sub {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (M : Matrix α α ℝ) :
    (c • (1 : Matrix α α ℝ) - M).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card α * M.charpoly.comp (C c - X) := by
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom C (C c - X)
  have hφ : ∀ p : ℝ[X], φ p = p.comp (C c - X) := fun _ => rfl
  have hmat : Matrix.charmatrix (c • (1 : Matrix α α ℝ) - M) =
      (-1 : ℝ[X]) • φ.mapMatrix (Matrix.charmatrix M) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [φ, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal]
      ring
    · simp [φ, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, hij]
  rw [Matrix.charpoly, hmat, Matrix.det_smul, ← RingHom.map_det, hφ, ← Matrix.charpoly]

private instance instDecidableRelComap {α β : Type*} (f : β → α) (G : SimpleGraph α)
    [DecidableRel G.Adj] : DecidableRel (G.comap f).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj (f u) (f v)))

private lemma lapMatrix_comap_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (G : SimpleGraph α) [DecidableRel G.Adj]
    [DecidableRel (G.comap e.symm).Adj] :
    (G.comap e.symm).lapMatrix ℝ = Matrix.reindex e e (G.lapMatrix ℝ) := by
  have hdeg : ∀ u : β, (G.comap e.symm).degree u = G.degree (e.symm u) := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h
      exact e.symm.injective h
    · intro w hw
      refine ⟨e w, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      simpa using hw
  ext u v
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp [hdeg u]
  · have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
    simp [huv, hne]

private lemma lapMatrix_row_sum {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) :
    ∑ v, G.lapMatrix ℝ u v = 0 := by
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, Finset.sum_sub_distrib,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    SimpleGraph.adjMatrix_apply]
  have h : (∑ v : α, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.degree]
    congr 2
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [h, sub_self]

private lemma lapMatrix_add_compl {n : ℕ} (H : SimpleGraph (Fin (n + 1))) [DecidableRel H.Adj] :
    H.lapMatrix ℝ + Hᶜ.lapMatrix ℝ =
      ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
        Matrix.of (fun _ _ => (1 : ℝ)) := by
  have hdeg : ∀ u : Fin (n + 1), H.degree u + Hᶜ.degree u = n := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.degree]
    have hdisj : Disjoint (H.neighborFinset u) (Hᶜ.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [SimpleGraph.mem_neighborFinset] at hv1 hv2
      exact hv2.2 hv1
    have hunion : H.neighborFinset u ∪ Hᶜ.neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, SimpleGraph.compl_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact h.ne'
        · exact hne.symm
      · intro hne
        by_cases hadj : H.Adj u v
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hd : (H.degree u : ℝ) + (Hᶜ.degree u : ℝ) = (n : ℝ) := by exact_mod_cast hdeg u
    simp
    linarith
  · simp only [huv, ↓reduceIte, zero_sub, mul_zero, SimpleGraph.compl_adj, ne_eq, not_false_eq_true,
      true_and]
    by_cases hadj : H.Adj u v <;> simp [hadj]

private def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | Sum.inl () => 0
    | Sum.inr j => j.succ
  invFun i := Fin.cases (Sum.inl ()) Sum.inr i
  left_inv x := by cases x with | inl u => cases u; rfl | inr j => simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private lemma charpoly_compl {n : ℕ} (H : SimpleGraph (Fin (n + 1))) [DecidableRel H.Adj] :
    (X - C ((n + 1 : ℕ) : ℝ)) * (Hᶜ.lapMatrix ℝ).charpoly =
      (-1 : ℝ[X]) ^ (n + 1) * X *
        (H.lapMatrix ℝ).charpoly.comp (C ((n + 1 : ℕ) : ℝ) - X) := by
  let e := unitSumFinEquiv n
  let A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.reindex e.symm e.symm (H.lapMatrix ℝ)
  let A' : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.reindex e.symm e.symm (Hᶜ.lapMatrix ℝ)
  let J : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  let u₁ : Matrix (Fin n) Unit ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  let P : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 u₁ 1
  let Q : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 (-u₁) 1
  have hPQ : P * Q = 1 := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hQP : Q * P = 1 := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hsim : ∀ B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ, (Q * B * P).charpoly = B.charpoly := by
    intro B
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hcol0 : ∀ (B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      (∀ x, ∑ y, B x y = 0) → ∀ x, (Q * B * P) x (Sum.inl ()) = 0 := by
    intro B hrow x
    have hBP : ∀ z, (B * P) z (Sum.inl ()) = 0 := by
      intro z
      rw [Matrix.mul_apply]
      have hP1 : ∀ y, P y (Sum.inl ()) = 1 := by
        intro y
        cases y with
        | inl u => cases u; simp [P]
        | inr j => simp [P, u₁]
      simp_rw [hP1, mul_one]
      exact hrow z
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hBP, mul_zero, Finset.sum_const_zero]
  have hrowA : ∀ x, ∑ y, A x y = 0 := by
    intro x
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Equiv.sum_comp e (fun v => H.lapMatrix ℝ (e x) v)]
    exact lapMatrix_row_sum H (e x)
  have hrowA' : ∀ x, ∑ y, A' x y = 0 := by
    intro x
    simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Equiv.sum_comp e (fun v => Hᶜ.lapMatrix ℝ (e x) v)]
    exact lapMatrix_row_sum Hᶜ (e x)
  have hdecomp : ∀ (B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      (∀ x, B x (Sum.inl ()) = 0) →
      B.charpoly = X * B.toBlocks₂₂.charpoly := by
    intro B h0
    have hB : B = Matrix.fromBlocks 0 B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
      ext (x | x) (y | y)
      · cases y; simp [h0]
      · simp [Matrix.toBlocks₁₂]
      · cases y; simp [h0]
      · simp [Matrix.toBlocks₂₂]
    conv_lhs => rw [hB]
    rw [charpoly_fromBlocks_zero₂₁_eq, charpoly_zero_eq, Fintype.card_unit, pow_one]
  let M : Matrix (Fin n) (Fin n) ℝ := (Q * A * P).toBlocks₂₂
  have hA_char : A.charpoly = X * M.charpoly := by
    rw [← hsim A]
    exact hdecomp (Q * A * P) (hcol0 A hrowA)
  have hsum : A + A' = ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) - J := by
    have h1 := congr_arg (Matrix.reindex e.symm e.symm) (lapMatrix_add_compl H)
    ext x y
    have hxy := congr_fun (congr_fun h1 x) y
    simpa [A, A', J, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.injective.eq_iff] using hxy
  have hA'_eq : Q * A' * P =
      ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) - Q * A * P - Q * J * P := by
    have hA' : A' = ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) - A - J := by
      rw [sub_right_comm, ← hsum]; abel
    rw [hA']
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]
  have hQJP₂₂ : (Q * J * P).toBlocks₂₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.zero_apply]
    have hJP : ∀ x, (J * P) x (Sum.inr j) = 1 := by
      intro x
      rw [Matrix.mul_apply]
      have hPj : ∀ y, P y (Sum.inr j) = if y = Sum.inr j then 1 else 0 := by
        intro y
        cases y with
        | inl u => simp [P]
        | inr k => simp [P, Matrix.one_apply]
      simp [J, hPj]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hJP, mul_one]
    have hQrow : ∑ y : Unit ⊕ Fin n, Q (Sum.inr i) y = 0 := by
      rw [Fintype.sum_sum_type]
      simp [Q, u₁, Matrix.one_apply]
    exact hQrow
  have hM' : (Q * A' * P).toBlocks₂₂ = ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - M := by
    ext i j
    have h1 := congr_fun (congr_fun hA'_eq (Sum.inr i)) (Sum.inr j)
    have h2 := congr_fun (congr_fun hQJP₂₂ i) j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, Sum.inr.injEq, M] at h1 h2 ⊢
    linarith
  have hA'_char : A'.charpoly =
      X * ((-1 : ℝ[X]) ^ n * M.charpoly.comp (C ((n + 1 : ℕ) : ℝ) - X)) := by
    rw [← hsim A', hdecomp (Q * A' * P) (hcol0 A' hrowA'), hM', charpoly_smul_one_sub,
      Fintype.card_fin]
  have hHA : (H.lapMatrix ℝ).charpoly = A.charpoly := (charpoly_reindex_eq e.symm _).symm
  have hHA' : (Hᶜ.lapMatrix ℝ).charpoly = A'.charpoly := (charpoly_reindex_eq e.symm _).symm
  rw [hHA, hHA', hA_char, hA'_char, Polynomial.mul_comp, Polynomial.X_comp]
  have hsign : (X - C ((n + 1 : ℕ) : ℝ)) * (-1 : ℝ[X]) ^ n =
      (-1 : ℝ[X]) ^ (n + 1) * (C ((n + 1 : ℕ) : ℝ) - X) := by
    rw [pow_succ]
    ring
  calc
    (X - C ((n + 1 : ℕ) : ℝ)) * (X * ((-1 : ℝ[X]) ^ n * M.charpoly.comp (C ((n + 1 : ℕ) : ℝ) - X)))
        = X * ((X - C ((n + 1 : ℕ) : ℝ)) * (-1 : ℝ[X]) ^ n) *
            M.charpoly.comp (C ((n + 1 : ℕ) : ℝ) - X) := by ring
    _ = X * ((-1 : ℝ[X]) ^ (n + 1) * (C ((n + 1 : ℕ) : ℝ) - X)) *
            M.charpoly.comp (C ((n + 1 : ℕ) : ℝ) - X) := by rw [hsign]
    _ = (-1 : ℝ[X]) ^ (n + 1) * X *
          ((C ((n + 1 : ℕ) : ℝ) - X) * M.charpoly.comp (C ((n + 1 : ℕ) : ℝ) - X)) := by ring

private def addIsoSum {m r : ℕ} (H : SimpleGraph (Fin m)) : SimpleGraph (Fin m ⊕ Fin r) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => H.Adj i j
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u with
    | inl i => cases v with
      | inl j => exact H.symm.symm i j h
      | inr _ => exact False.elim h
    | inr _ => exact False.elim h⟩
  loopless := ⟨fun u => by
    cases u with
    | inl i => exact H.loopless.irrefl i
    | inr _ => exact id⟩

private instance instDecidableRelAddIsoSum {m r : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] : DecidableRel (addIsoSum (r := r) H).Adj := fun u v =>
  match u, v with
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (H.Adj i j))
  | Sum.inl _, Sum.inr _ => isFalse id
  | Sum.inr _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

private lemma lapMatrix_addIsoSum {m r : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    (addIsoSum (r := r) H).lapMatrix ℝ = Matrix.fromBlocks (H.lapMatrix ℝ) 0 0 0 := by
  have hdegL : ∀ i : Fin m, (addIsoSum (r := r) H).degree (Sum.inl i) = H.degree i := by
    intro i
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w hw => match w with | Sum.inl j => j | Sum.inr _ => i) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | inl j => rw [SimpleGraph.mem_neighborFinset]; exact hw
      | inr _ => exact False.elim hw
    · intro w₁ hw₁ w₂ hw₂ h
      rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      cases w₁ with
      | inl j₁ =>
        cases w₂ with
        | inl j₂ => exact congr_arg Sum.inl h
        | inr _ => exact False.elim hw₂
      | inr _ => exact False.elim hw₁
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact ⟨Sum.inl j, by rw [SimpleGraph.mem_neighborFinset]; exact hj, rfl⟩
  have hdegR : ∀ i : Fin r, (addIsoSum (r := r) H).degree (Sum.inr i) = 0 := by
    intro i
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    cases w <;> exact hw
  ext (i | i) (j | j)
  · simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₁₁,
      Sum.inl.injEq, hdegL]
    rfl
  · simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_eq_zero]
    simp [addIsoSum]
  · simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_eq_zero]
    simp [addIsoSum]
  · simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Sum.inr.injEq, hdegR, Nat.cast_zero, ite_self, zero_sub, neg_eq_zero]
    simp [addIsoSum]

private lemma exists_addIso {m r n : ℕ} (hmn : m + r = n)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly * X ^ r := by
  let e : Fin m ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr hmn)
  let G : SimpleGraph (Fin n) := (addIsoSum (r := r) H).comap e.symm
  refine ⟨G, inferInstance, ?_⟩
  rw [lapMatrix_comap_equiv e (addIsoSum (r := r) H), charpoly_reindex_eq,
    lapMatrix_addIsoSum, charpoly_fromBlocks_zero₂₁_eq, charpoly_zero_eq, Fintype.card_fin]

def IndHyp (k : ℕ) : Prop :=
  ∀ (a : Fin (k + 1) → ℕ), (∀ i, 0 < a i) →
    ∃ (G : SimpleGraph (Fin (∑ i, a i))) (_ : DecidableRel G.Adj) (ev : Fin (k + 1) → ℝ),
      StrictAnti ev ∧
      (G.lapMatrix ℝ).charpoly = ∏ i, (X - C (ev i)) ^ (a i) ∧
      ev (Fin.last k) = 0 ∧
      (∀ i, ev i ≤ ((∑ j, a j : ℕ) : ℝ)) ∧
      (2 ≤ a (Fin.last k) → ∀ i, ev i < ((∑ j, a j : ℕ) : ℝ))

private lemma indHyp_zero : IndHyp 0 := by
  intro a ha
  refine ⟨⊥, inferInstance, fun _ => 0, ?_, ?_, rfl, ?_, ?_⟩
  · intro i j hij
    exact absurd hij (by omega)
  · have hlap : ((⊥ : SimpleGraph (Fin (∑ i, a i))).lapMatrix ℝ) = 0 := by
      ext u v
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    rw [hlap, charpoly_zero_eq, Fintype.card_fin]
    simp
  · intro _
    exact Nat.cast_nonneg (∑ j, a j)
  · intro _ _
    have hpos : 0 < ∑ j, a j := by
      rw [Fin.sum_univ_one]
      exact ha 0
    exact Nat.cast_pos.mpr hpos

private lemma indHyp_step_last_one {k : ℕ} (ih : IndHyp k)
    (a : Fin (k + 2) → ℕ) (ha : ∀ i, 0 < a i) (hlast : a (Fin.last (k + 1)) = 1) :
    ∃ (G : SimpleGraph (Fin (∑ i, a i))) (_ : DecidableRel G.Adj) (ev : Fin (k + 2) → ℝ),
      StrictAnti ev ∧
      (G.lapMatrix ℝ).charpoly = ∏ i, (X - C (ev i)) ^ (a i) ∧
      ev (Fin.last (k + 1)) = 0 ∧
      (∀ i, ev i ≤ ((∑ j, a j : ℕ) : ℝ)) := by
  let b : Fin (k + 1) → ℕ :=
    Fin.lastCases (a 0 + 1) (fun j : Fin k => a j.rev.succ.castSucc)
  have hb_pos : ∀ i, 0 < b i := by
    refine Fin.lastCases ?_ ?_
    · simp only [b, Fin.lastCases_last]; omega
    · intro j; simp only [b, Fin.lastCases_castSucc]; exact ha _
  have hsum_eq : ∑ i : Fin (k + 1), b i = ∑ i : Fin (k + 2), a i := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [b, Fin.lastCases_last, Fin.lastCases_castSucc, hlast, Fin.castSucc_zero]
    have hrev : ∑ j : Fin k, a j.rev.succ.castSucc = ∑ j : Fin k, a j.succ.castSucc :=
      Equiv.sum_comp Fin.revPerm (fun j : Fin k => a j.succ.castSucc)
    rw [hrev]
    omega
  obtain ⟨H0, hdecH0, μ, hμ_anti, hH0_char, hμ_last, _, hμ_lt⟩ := ih b hb_pos
  have hb_last : 2 ≤ b (Fin.last k) := by
    simp only [b, Fin.lastCases_last]
    have := ha 0
    omega
  have hμ_strict_lt : ∀ i, μ i < ((∑ j, b j : ℕ) : ℝ) := hμ_lt hb_last
  let n := ∑ i, a i
  have hn_pos : 0 < n := by
    have h1 := hsum_eq
    have h2 : ∑ i : Fin (k + 1), b i ≥ b (Fin.last k) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e : Fin (∑ i, b i) ≃ Fin (m + 1) := finCongr (hsum_eq.trans hm)
  let H : SimpleGraph (Fin (m + 1)) := H0.comap e.symm
  have hH_char : (H.lapMatrix ℝ).charpoly = ∏ i, (X - C (μ i)) ^ (b i) := by
    rw [lapMatrix_comap_equiv e H0, charpoly_reindex_eq, hH0_char]
  let e' : Fin (m + 1) ≃ Fin n := finCongr hm.symm
  let G : SimpleGraph (Fin n) := Hᶜ.comap e'.symm
  have hG_char_eq : (G.lapMatrix ℝ).charpoly = (Hᶜ.lapMatrix ℝ).charpoly := by
    rw [lapMatrix_comap_equiv e' Hᶜ, charpoly_reindex_eq]
  let ev : Fin (k + 2) → ℝ :=
    Fin.lastCases 0 (Fin.cases (n : ℝ) (fun j : Fin k => (n : ℝ) - μ j.rev.castSucc))
  have hμ_pos : ∀ j : Fin k, 0 < μ j.castSucc := by
    intro j
    rw [← hμ_last]
    exact hμ_anti (Fin.castSucc_lt_last j)
  have hμ_lt_n : ∀ i, μ i < (n : ℝ) := by
    intro i
    have h1 := hμ_strict_lt i
    rwa [hsum_eq] at h1
  have hev_anti : StrictAnti ev := by
    intro i₁ i₂ hlt
    cases i₂ using Fin.lastCases with
    | last =>
      cases i₁ using Fin.lastCases with
      | last => exact absurd hlt (lt_irrefl _)
      | cast j₁ =>
        simp only [ev, Fin.lastCases_last, Fin.lastCases_castSucc]
        cases j₁ using Fin.cases with
        | zero => simp only [Fin.cases_zero]; exact Nat.cast_pos.mpr hn_pos
        | succ r =>
          simp only [Fin.cases_succ]
          linarith [hμ_lt_n r.rev.castSucc]
    | cast j₂ =>
      cases i₁ using Fin.lastCases with
      | last => exact absurd hlt (not_lt.mpr (Fin.le_last _))
      | cast j₁ =>
        simp only [ev, Fin.lastCases_castSucc]
        have hjlt : j₁ < j₂ := by exact_mod_cast hlt
        cases j₂ using Fin.cases with
        | zero => exact absurd hjlt (Fin.not_lt_zero _)
        | succ r₂ =>
          cases j₁ using Fin.cases with
          | zero =>
            simp only [Fin.cases_zero, Fin.cases_succ]
            linarith [hμ_pos r₂.rev]
          | succ r₁ =>
            simp only [Fin.cases_succ]
            have hrlt : r₁ < r₂ := Fin.succ_lt_succ_iff.mp hjlt
            have hrevlt : r₂.rev < r₁.rev := Fin.rev_lt_rev.mpr hrlt
            have hcast : r₂.rev.castSucc < r₁.rev.castSucc := by exact_mod_cast hrevlt
            linarith [hμ_anti hcast]
  have hev_char : (G.lapMatrix ℝ).charpoly = ∏ i, (X - C (ev i)) ^ (a i) := by
    rw [hG_char_eq]
    have hcompl := charpoly_compl H
    have hmn_real : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hm.symm
    rw [hmn_real, hH_char] at hcompl
    have hcomp_prod :
        (∏ i : Fin (k + 1), (X - C (μ i)) ^ (b i)).comp (C (n : ℝ) - X) =
          (-1 : ℝ[X]) ^ (m + 1) * ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i) := by
      rw [Polynomial.prod_comp]
      have hterm : ∀ i : Fin (k + 1),
          ((X - C (μ i)) ^ (b i)).comp (C (n : ℝ) - X) =
            (-1 : ℝ[X]) ^ (b i) * (X - C ((n : ℝ) - μ i)) ^ (b i) := by
        intro i
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
          map_sub, ← mul_pow]
        congr 1
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hsum_eq, ← hm]
    rw [hcomp_prod] at hcompl
    have hneg1 : (-1 : ℝ[X]) ^ (m + 1) * X * ((-1 : ℝ[X]) ^ (m + 1) *
        ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i)) =
        X * ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i) := by
      have hsq : (-1 : ℝ[X]) ^ (m + 1) * (-1 : ℝ[X]) ^ (m + 1) = 1 := by
        rw [← mul_pow]; simp
      calc
        (-1 : ℝ[X]) ^ (m + 1) * X * ((-1 : ℝ[X]) ^ (m + 1) *
            ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i))
            = ((-1 : ℝ[X]) ^ (m + 1) * (-1 : ℝ[X]) ^ (m + 1)) *
                (X * ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i)) := by ring
        _ = X * ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i) := by rw [hsq, one_mul]
    rw [hneg1] at hcompl
    have hprod_split :
        X * ∏ i : Fin (k + 1), (X - C ((n : ℝ) - μ i)) ^ (b i) =
          (X - C (n : ℝ)) * ∏ i : Fin (k + 2), (X - C (ev i)) ^ (a i) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      simp only [b, ev, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
        hμ_last, sub_zero, hlast, pow_one, map_zero]
      rw [Fin.castSucc_zero]
      have hrev_prod :
          ∏ j : Fin k, (X - C ((n : ℝ) - μ j.castSucc)) ^ (a j.rev.succ.castSucc) =
            ∏ j : Fin k, (X - C ((n : ℝ) - μ j.rev.castSucc)) ^ (a j.succ.castSucc) := by
        rw [← Equiv.prod_comp Fin.revPerm
          (fun j : Fin k => (X - C ((n : ℝ) - μ j.rev.castSucc)) ^ (a j.succ.castSucc))]
        simp
      rw [hrev_prod, pow_succ]
      ring
    rw [hprod_split] at hcompl
    have hne : (X - C (n : ℝ) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    exact mul_left_cancel₀ hne hcompl
  have hev_le : ∀ i, ev i ≤ (n : ℝ) := by
    refine Fin.lastCases ?_ ?_
    · simp only [ev, Fin.lastCases_last]; exact Nat.cast_nonneg _
    · refine Fin.cases ?_ ?_
      · simp only [ev, Fin.lastCases_castSucc, Fin.cases_zero]; exact le_rfl
      · intro j
        simp only [ev, Fin.lastCases_castSucc, Fin.cases_succ]
        linarith [hμ_pos j.rev]
  exact ⟨G, inferInstance, ev, hev_anti, hev_char, by simp [ev], hev_le⟩

private lemma indHyp_succ {k : ℕ} (ih : IndHyp k) : IndHyp (k + 1) := by
  intro a ha
  by_cases h1 : a (Fin.last (k + 1)) = 1
  · obtain ⟨G, hdec, ev, hanti, hchar, hlast, hle⟩ := indHyp_step_last_one ih a ha h1
    refine ⟨G, hdec, ev, hanti, hchar, hlast, hle, ?_⟩
    intro h2
    omega
  · have hge2 : 2 ≤ a (Fin.last (k + 1)) := by
      have := ha (Fin.last (k + 1))
      omega
    let r := a (Fin.last (k + 1)) - 1
    let a' : Fin (k + 2) → ℕ := Function.update a (Fin.last (k + 1)) 1
    have ha'_pos : ∀ i, 0 < a' i := by
      intro i
      by_cases hi : i = Fin.last (k + 1)
      · subst hi; simp [a']
      · simp [a', hi, ha i]
    have ha'_last : a' (Fin.last (k + 1)) = 1 := by simp [a']
    have hsum_eq : (∑ i, a' i) + r = ∑ i, a i := by
      rw [Fin.sum_univ_castSucc (f := a'), Fin.sum_univ_castSucc (f := a)]
      have hcast : ∀ i : Fin (k + 1), a' i.castSucc = a i.castSucc := by
        intro i
        simp [a', Fin.castSucc_ne_last]
      simp_rw [hcast, ha'_last]
      omega
    obtain ⟨H, hdecH, ev, hanti, hHchar, hlast, hle⟩ := indHyp_step_last_one ih a' ha'_pos ha'_last
    obtain ⟨G, hdecG, hGchar⟩ := exists_addIso hsum_eq H
    have hchar : (G.lapMatrix ℝ).charpoly = ∏ i, (X - C (ev i)) ^ (a i) := by
      rw [hGchar, hHchar,
        Fin.prod_univ_castSucc (f := fun i => (X - C (ev i)) ^ a' i),
        Fin.prod_univ_castSucc (f := fun i => (X - C (ev i)) ^ a i)]
      have hcast : ∀ i : Fin (k + 1), a' i.castSucc = a i.castSucc := by
        intro i
        simp [a', Fin.castSucc_ne_last]
      simp_rw [hcast, ha'_last, hlast, map_zero, sub_zero, pow_one]
      rw [mul_assoc, ← pow_succ']
      congr 2
      omega
    have hlt : ∀ i, ev i < ((∑ j, a j : ℕ) : ℝ) := by
      intro i
      have hle_i := hle i
      have hr_pos : 0 < r := by omega
      have hcast_lt : ((∑ j, a' j : ℕ) : ℝ) < ((∑ j, a j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ∑ j, a' j < ∑ j, a j)
      linarith
    exact ⟨G, hdecG, ev, hanti, hchar, hlast, fun i => le_of_lt (hlt i), fun _ => hlt⟩

lemma indHyp_all (k : ℕ) : IndHyp k := by
  induction k with
  | zero => exact indHyp_zero
  | succ k ih => exact indHyp_succ ih

end OMA_mo_370748

open Polynomial SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_370748.main := by
  intro k a ha
  cases k with
  | zero =>
    refine ⟨⊥, inferInstance, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · have hlap : ((⊥ : SimpleGraph (Fin (∑ i, a i))).lapMatrix ℝ) = 0 := by
        ext u v
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
      rw [hlap, OMA_mo_370748.charpoly_zero_eq, Fintype.card_fin]
      simp
  | succ k =>
    obtain ⟨G, hdec, ev, hanti, hchar, _, _, _⟩ := OMA_mo_370748.indHyp_all k a ha
    exact ⟨G, hdec, ev, hanti, hchar⟩
