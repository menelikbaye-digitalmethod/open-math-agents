import OMAStatements.S_mo_247416

namespace OMA.MO247416

open Matrix

section MarkedDet

private lemma updateRow_cancel_other {V R : Type} [DecidableEq V]
    (A : Matrix V V R) {u v : V} (huv : u ≠ v) (r : V → R) :
    (A.updateRow u r).updateRow v (A v) = A.updateRow u r := by
  ext i j
  by_cases hi : i = v
  · subst hi
    rw [Matrix.updateRow_self, Matrix.updateRow_ne huv.symm]
  · rw [Matrix.updateRow_ne hi]

private lemma marked_eq_updateRow {V R : Type} [DecidableEq V] [CommRing R]
    (A : Matrix V V R) {u v : V} (huv : u ≠ v) (x : R) :
    OMA.S_mo_247416.marked A u v x =
      (A.updateRow u (A u + x • Pi.single v 1)).updateRow v (A v + x • Pi.single u 1) := by
  ext i j
  simp only [OMA.S_mo_247416.marked, Matrix.of_apply]
  by_cases hiv : i = v
  · subst hiv
    rw [Matrix.updateRow_self]
    by_cases hju : j = u
    · subst hju
      simp [huv.symm]
    · simp [huv.symm, hju]
  · rw [Matrix.updateRow_ne hiv]
    by_cases hiu : i = u
    · subst hiu
      rw [Matrix.updateRow_self]
      by_cases hjv : j = v
      · subst hjv
        simp [huv]
      · simp [huv, hjv]
    · rw [Matrix.updateRow_ne hiu]
      simp [hiv, hiu]

private lemma d11_eq_neg_minor {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) {u v : V} (huv : u ≠ v) :
    ((A.updateRow v (Pi.single u (1 : R))).updateRow u (Pi.single v (1 : R))).det =
      - OMA.S_mo_247416.minor A u v := by
  let M11 : Matrix V V R :=
    (A.updateRow v (Pi.single u (1 : R))).updateRow u (Pi.single v (1 : R))
  let M' : Matrix V V R := M11.submatrix (Equiv.swap u v) id
  have hperm : M'.det = - M11.det := by
    have h := Matrix.det_permute (Equiv.swap u v) M11
    rw [Equiv.Perm.sign_swap huv] at h
    simpa [M', Units.smul_def] using h
  let p : V → Prop := fun i => i = u ∨ i = v
  let e : {i // p i} ⊕ {i // ¬ p i} ≃ V := Equiv.sumCompl p
  have hre : (M'.submatrix e e).det = M'.det := Matrix.det_submatrix_equiv_self e M'
  let Cblk : Matrix {i // ¬ p i} {i // p i} R :=
    Matrix.of fun i j => M' i.1 j.1
  have hblock : M'.submatrix e e =
      Matrix.fromBlocks (1 : Matrix {i // p i} {i // p i} R)
        (0 : Matrix {i // p i} {i // ¬ p i} R) Cblk
        (A.toSquareBlockProp (fun i => ¬ p i)) := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, Equiv.sumCompl_apply_inl]
      dsimp [M', M11]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rw [Equiv.swap_apply_left, Matrix.updateRow_ne huv.symm, Matrix.updateRow_self]
        simp
      · rw [Equiv.swap_apply_left, Matrix.updateRow_ne huv.symm, Matrix.updateRow_self]
        simp [huv]
      · rw [Equiv.swap_apply_right, Matrix.updateRow_self]
        simp [huv.symm]
      · rw [Equiv.swap_apply_right, Matrix.updateRow_self]
        simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      dsimp [M', M11]
      have hju : j ≠ u := fun h => hj (Or.inl h)
      have hjv : j ≠ v := fun h => hj (Or.inr h)
      rcases hi with rfl | rfl
      · rw [Equiv.swap_apply_left, Matrix.updateRow_ne huv.symm, Matrix.updateRow_self]
        simp [hju]
      · rw [Equiv.swap_apply_right, Matrix.updateRow_self]
        simp [hjv]
    · simp [Cblk, e]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        e, Equiv.sumCompl_apply_inr]
      dsimp [M', M11]
      have hiu : i ≠ u := fun h => hi (Or.inl h)
      have hiv : i ≠ v := fun h => hi (Or.inr h)
      rw [Equiv.swap_apply_of_ne_of_ne hiu hiv, Matrix.updateRow_ne hiu, Matrix.updateRow_ne hiv]
      rfl
  have hM' : M'.det = OMA.S_mo_247416.minor A u v := by
    rw [← hre, hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rfl
  change M11.det = - OMA.S_mo_247416.minor A u v
  rw [← hM', hperm]
  ring

private lemma marked_det_formula {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (x : R) (huv : u ≠ v) :
    (OMA.S_mo_247416.marked A u v x).det =
      A.det + x * ((OMA.S_mo_247416.marked A u v 1).det - A.det + OMA.S_mo_247416.minor A u v) -
        x ^ 2 * OMA.S_mo_247416.minor A u v := by
  let eu : V → R := Pi.single v 1
  let ev : V → R := Pi.single u 1
  let D10 : R := (A.updateRow u eu).det
  let D01 : R := (A.updateRow v ev).det
  let D11 : R := ((A.updateRow v ev).updateRow u eu).det
  have hexpand : ∀ y : R,
      (OMA.S_mo_247416.marked A u v y).det = A.det + y * (D10 + D01) + y ^ 2 * D11 := by
    intro y
    rw [marked_eq_updateRow A huv y]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    rw [updateRow_cancel_other A huv (A u + y • eu)]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rw [Matrix.updateRow_comm A huv (A u + y • eu) ev]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    rw [updateRow_cancel_other A huv.symm ev]
    dsimp [D10, D01, D11, eu, ev]
    ring
  have h1 := hexpand 1
  have hy := hexpand x
  have hd11 : D11 = - OMA.S_mo_247416.minor A u v := d11_eq_neg_minor A huv
  rw [hd11] at h1 hy
  have hd : D10 + D01 =
      (OMA.S_mo_247416.marked A u v 1).det - A.det + OMA.S_mo_247416.minor A u v := by
    rw [h1]
    ring
  rw [hy, hd]
  ring

end MarkedDet

section GraphWitness

private def adjFun (i j : Fin 6) : Bool :=
  (i == 0 && j == 3) || (i == 3 && j == 0) ||
  (i == 0 && j == 4) || (i == 4 && j == 0) ||
  (i == 0 && j == 5) || (i == 5 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 5) || (i == 5 && j == 2)

private def G : SimpleGraph (Fin 6) where
  Adj i j := adjFun i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

private instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjFun i j = true))

private lemma G_connected : G.Connected := by
  have h0 : ∀ v : Fin 6, G.Reachable 0 v := by
    intro v
    have h03 : G.Adj 0 3 := by decide
    have h04 : G.Adj 0 4 := by decide
    have h05 : G.Adj 0 5 := by decide
    have h52 : G.Adj 5 2 := by decide
    have h21 : G.Adj 2 1 := by decide
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact ((h05.reachable.trans h52.reachable).trans h21.reachable)
    · exact (h05.reachable.trans h52.reachable)
    · exact h03.reachable
    · exact h04.reachable
    · exact h05.reachable
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private lemma G_no_iso (σ : G ≃g G) : σ 2 ≠ 0 ∧ σ 2 ≠ 4 := by
  have hadj2 : ∀ x : Fin 6, G.Adj 2 x → x = 1 ∨ x = 5 := by decide
  have hadj4 : ∀ x : Fin 6, G.Adj 4 x → x = 0 := by decide
  constructor
  · intro h20
    have h3 : G.Adj 2 (σ.symm 3) := by
      have : G.Adj (σ 2) 3 := by rw [h20]; decide
      exact (σ.map_adj_iff).1 (by simpa using this)
    have h4 : G.Adj 2 (σ.symm 4) := by
      have : G.Adj (σ 2) 4 := by rw [h20]; decide
      exact (σ.map_adj_iff).1 (by simpa using this)
    have h5 : G.Adj 2 (σ.symm 5) := by
      have : G.Adj (σ 2) 5 := by rw [h20]; decide
      exact (σ.map_adj_iff).1 (by simpa using this)
    rcases hadj2 _ h3 with e3 | e3 <;>
      rcases hadj2 _ h4 with e4 | e4 <;>
      rcases hadj2 _ h5 with e5 | e5
    · exact absurd (σ.symm.injective (e3.trans e4.symm)) (by decide)
    · exact absurd (σ.symm.injective (e3.trans e4.symm)) (by decide)
    · exact absurd (σ.symm.injective (e3.trans e5.symm)) (by decide)
    · exact absurd (σ.symm.injective (e4.trans e5.symm)) (by decide)
    · exact absurd (σ.symm.injective (e4.trans e5.symm)) (by decide)
    · exact absurd (σ.symm.injective (e3.trans e5.symm)) (by decide)
    · exact absurd (σ.symm.injective (e3.trans e4.symm)) (by decide)
    · exact absurd (σ.symm.injective (e3.trans e4.symm)) (by decide)
  · intro h24
    have h1 : G.Adj 4 (σ 1) := h24 ▸ (σ.map_adj_iff).2 (by decide)
    have h5 : G.Adj 4 (σ 5) := h24 ▸ (σ.map_adj_iff).2 (by decide)
    exact absurd (σ.injective ((hadj4 _ h1).trans (hadj4 _ h5).symm)) (by decide)

private def C {R : Type} [CommRing R] (t : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => if i = j then t else if adjFun i j then -1 else 0

private lemma charMatrix_G_eq {R : Type} [CommRing R] (t : R) :
    OMA.S_mo_247416.charMatrix G t = C t := by
  ext i j
  simp only [OMA.S_mo_247416.charMatrix, C, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, G]
    split_ifs <;> simp_all

private lemma det_fin4_entries {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
        M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 - M 1 3 * M 2 2 * M 3 1) -
      M 1 0 * (M 0 1 * M 2 2 * M 3 3 + M 0 2 * M 2 3 * M 3 1 + M 0 3 * M 2 1 * M 3 2 -
        M 0 1 * M 2 3 * M 3 2 - M 0 2 * M 2 1 * M 3 3 - M 0 3 * M 2 2 * M 3 1) +
      M 2 0 * (M 0 1 * M 1 2 * M 3 3 + M 0 2 * M 1 3 * M 3 1 + M 0 3 * M 1 1 * M 3 2 -
        M 0 1 * M 1 3 * M 3 2 - M 0 2 * M 1 1 * M 3 3 - M 0 3 * M 1 2 * M 3 1) -
      M 3 0 * (M 0 1 * M 1 2 * M 2 3 + M 0 2 * M 1 3 * M 2 1 + M 0 3 * M 1 1 * M 2 2 -
        M 0 1 * M 1 3 * M 2 2 - M 0 2 * M 1 1 * M 2 3 - M 0 3 * M 1 2 * M 2 1) := by
  have hs0 : (Fin.succAbove (0 : Fin 4) : Fin 3 → Fin 4) = ![1, 2, 3] := by
    ext x
    fin_cases x <;> decide
  have hs1 : (Fin.succAbove (1 : Fin 4) : Fin 3 → Fin 4) = ![0, 2, 3] := by
    ext x
    fin_cases x <;> decide
  have hs2 : (Fin.succAbove (2 : Fin 4) : Fin 3 → Fin 4) = ![0, 1, 3] := by
    ext x
    fin_cases x <;> decide
  have hs3 : (Fin.succAbove (3 : Fin 4) : Fin 3 → Fin 4) = ![0, 1, 2] := by
    ext x
    fin_cases x <;> decide
  have hsucc : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by
    ext x
    fin_cases x <;> decide
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hsucc,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  simp
  ring

private lemma det_fin5_col0_two {R : Type} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R)
    (h2 : M 2 0 = 0) (h3 : M 3 0 = 0) (h4 : M 4 0 = 0) :
    M.det =
      M 0 0 * (M.submatrix (Fin.succAbove 0) Fin.succ).det -
      M 1 0 * (M.submatrix (Fin.succAbove 1) Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, h2, h3, h4]
  ring

private def idx25Minor : Fin 4 → {i : Fin 6 // ¬ (i = 2 ∨ i = 5)}
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩

private def inv25Minor : {i : Fin 6 // ¬ (i = 2 ∨ i = 5)} → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨2, h⟩ => absurd (Or.inl rfl) h
  | ⟨5, h⟩ => absurd (Or.inr rfl) h

private def equiv25Minor : Fin 4 ≃ {i : Fin 6 // ¬ (i = 2 ∨ i = 5)} where
  toFun := idx25Minor
  invFun := inv25Minor
  left_inv := by
    intro x
    fin_cases x <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    fin_cases x <;>
      first
      | exact absurd (Or.inl rfl) hx
      | exact absurd (Or.inr rfl) hx
      | rfl

private def idx04Minor : Fin 4 → {i : Fin 6 // ¬ (i = 0 ∨ i = 4)}
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩

private def inv04Minor : {i : Fin 6 // ¬ (i = 0 ∨ i = 4)} → Fin 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨5, _⟩ => 3
  | ⟨0, h⟩ => absurd (Or.inl rfl) h
  | ⟨4, h⟩ => absurd (Or.inr rfl) h

private def equiv04Minor : Fin 4 ≃ {i : Fin 6 // ¬ (i = 0 ∨ i = 4)} where
  toFun := idx04Minor
  invFun := inv04Minor
  left_inv := by
    intro x
    fin_cases x <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    fin_cases x <;>
      first
      | exact absurd (Or.inl rfl) hx
      | exact absurd (Or.inr rfl) hx
      | rfl

private lemma minor_25_eq {R : Type} [CommRing R] (t : R) :
    OMA.S_mo_247416.minor (C t) 2 5 = t ^ 4 - 2 * t ^ 2 := by
  unfold OMA.S_mo_247416.minor
  let B : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j => C t (idx25Minor i).1 (idx25Minor j).1
  have hsub : ((C t).toSquareBlockProp (fun i => ¬ (i = 2 ∨ i = 5))).submatrix
      equiv25Minor equiv25Minor = B := by
    ext i j
    rfl
  rw [← Matrix.det_submatrix_equiv_self equiv25Minor, hsub, det_fin4_entries]
  simp only [B, Matrix.of_apply, idx25Minor]
  simp [C, adjFun]
  ring

private lemma minor_04_eq {R : Type} [CommRing R] (t : R) :
    OMA.S_mo_247416.minor (C t) 0 4 = t ^ 4 - 2 * t ^ 2 := by
  unfold OMA.S_mo_247416.minor
  let B : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j => C t (idx04Minor i).1 (idx04Minor j).1
  have hsub : ((C t).toSquareBlockProp (fun i => ¬ (i = 0 ∨ i = 4))).submatrix
      equiv04Minor equiv04Minor = B := by
    ext i j
    rfl
  rw [← Matrix.det_submatrix_equiv_self equiv04Minor, hsub, det_fin4_entries]
  simp only [B, Matrix.of_apply, idx04Minor]
  simp [C, adjFun]
  ring

private def f25A : Fin 2 → Fin 6
  | 0 => 1
  | 1 => 2

private def f25B : Fin 4 → Fin 6
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 5

private def inv25Marked : Fin 6 → Fin 2 ⊕ Fin 4
  | 0 => Sum.inr 0
  | 1 => Sum.inl 0
  | 2 => Sum.inl 1
  | 3 => Sum.inr 1
  | 4 => Sum.inr 2
  | 5 => Sum.inr 3

private def equiv25Marked : Fin 2 ⊕ Fin 4 ≃ Fin 6 where
  toFun := Sum.elim f25A f25B
  invFun := inv25Marked
  left_inv := by
    rintro (x | x) <;> fin_cases x <;> rfl
  right_inv := by
    intro x
    fin_cases x <;> rfl

private lemma marked_25_det_eq {R : Type} [CommRing R] (t : R) :
    (OMA.S_mo_247416.marked (C t) 2 5 1).det = t ^ 6 - 4 * t ^ 4 + 3 * t ^ 2 := by
  let M := OMA.S_mo_247416.marked (C t) 2 5 1
  let B2 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => M (f25A i) (f25A j)
  let B4 : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j => M (f25B i) (f25B j)
  let Cblk : Matrix (Fin 4) (Fin 2) R := Matrix.of fun i j => M (f25B i) (f25A j)
  have hblk : M.submatrix equiv25Marked equiv25Marked = Matrix.fromBlocks B2 0 Cblk B4 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        equiv25Marked, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      fin_cases i <;> fin_cases j <;> simp [M, OMA.S_mo_247416.marked, C, adjFun, f25A, f25B]
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self equiv25Marked M, hblk, Matrix.det_fromBlocks_zero₁₂]
  have hB2 : B2.det = t ^ 2 - 1 := by
    rw [Matrix.det_fin_two]
    simp only [B2, M, Matrix.of_apply, f25A]
    simp [OMA.S_mo_247416.marked, C, adjFun]
    ring
  have hB4 : B4.det = t ^ 4 - 3 * t ^ 2 := by
    rw [det_fin4_entries]
    simp only [B4, M, Matrix.of_apply, f25B]
    simp [OMA.S_mo_247416.marked, C, adjFun]
    ring
  rw [hB2, hB4]
  ring

private def f04B : Fin 5 → Fin 6
  | 0 => 3
  | 1 => 0
  | 2 => 5
  | 3 => 2
  | 4 => 1

private def inv04Marked : Fin 6 → Fin 1 ⊕ Fin 5
  | 4 => Sum.inl 0
  | 3 => Sum.inr 0
  | 0 => Sum.inr 1
  | 5 => Sum.inr 2
  | 2 => Sum.inr 3
  | 1 => Sum.inr 4

private def equiv04Marked : Fin 1 ⊕ Fin 5 ≃ Fin 6 where
  toFun := Sum.elim (fun _ => 4) f04B
  invFun := inv04Marked
  left_inv := by
    rintro (x | x) <;> fin_cases x <;> rfl
  right_inv := by
    intro x
    fin_cases x <;> rfl

private lemma marked_04_det_eq {R : Type} [CommRing R] (t : R) :
    (OMA.S_mo_247416.marked (C t) 0 4 1).det = t ^ 6 - 4 * t ^ 4 + 3 * t ^ 2 := by
  let M := OMA.S_mo_247416.marked (C t) 0 4 1
  let B1 : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => t
  let B5 : Matrix (Fin 5) (Fin 5) R := Matrix.of fun i j => M (f04B i) (f04B j)
  let Cblk : Matrix (Fin 5) (Fin 1) R := Matrix.of fun i _ => M (f04B i) 4
  have hblk : M.submatrix equiv04Marked equiv04Marked = Matrix.fromBlocks B1 0 Cblk B5 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i
      fin_cases j
      simp [M, OMA.S_mo_247416.marked, C, adjFun, equiv04Marked, B1]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        equiv04Marked, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      fin_cases i
      fin_cases j <;> simp [M, OMA.S_mo_247416.marked, C, adjFun, f04B]
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self equiv04Marked M, hblk, Matrix.det_fromBlocks_zero₁₂]
  have hB1 : B1.det = t := by
    simp [B1]
  have hB5 : B5.det = t ^ 5 - 4 * t ^ 3 + 3 * t := by
    have h2 : B5 2 0 = 0 := by simp [B5, M, OMA.S_mo_247416.marked, C, adjFun, f04B]
    have h3 : B5 3 0 = 0 := by simp [B5, M, OMA.S_mo_247416.marked, C, adjFun, f04B]
    have h4 : B5 4 0 = 0 := by simp [B5, M, OMA.S_mo_247416.marked, C, adjFun, f04B]
    rw [det_fin5_col0_two B5 h2 h3 h4]
    have h00 : B5 0 0 = t := by simp [B5, M, OMA.S_mo_247416.marked, C, adjFun, f04B]
    have h10 : B5 1 0 = -1 := by simp [B5, M, OMA.S_mo_247416.marked, C, adjFun, f04B]
    have hsub0 : (B5.submatrix (Fin.succAbove 0) Fin.succ).det = t ^ 4 - 3 * t ^ 2 + 1 := by
      have hsa0 : (Fin.succAbove (0 : Fin 5) : Fin 4 → Fin 5) = ![1, 2, 3, 4] := by
        ext x
        fin_cases x <;> decide
      have hsucc : (Fin.succ : Fin 4 → Fin 5) = ![1, 2, 3, 4] := by
        ext x
        fin_cases x <;> decide
      rw [hsa0, hsucc, det_fin4_entries]
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, B5, M,
        Matrix.of_apply, f04B]
      simp [OMA.S_mo_247416.marked, C, adjFun]
      ring
    have hsub1 : (B5.submatrix (Fin.succAbove 1) Fin.succ).det = -(t ^ 3 - 2 * t) := by
      have hsa1 : (Fin.succAbove (1 : Fin 5) : Fin 4 → Fin 5) = ![0, 2, 3, 4] := by
        ext x
        fin_cases x <;> decide
      have hsucc : (Fin.succ : Fin 4 → Fin 5) = ![1, 2, 3, 4] := by
        ext x
        fin_cases x <;> decide
      rw [hsa1, hsucc, det_fin4_entries]
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, B5, M,
        Matrix.of_apply, f04B]
      simp [OMA.S_mo_247416.marked, C, adjFun]
      ring
    rw [h00, h10, hsub0, hsub1]
    ring
  rw [hB1, hB5]
  ring

end GraphWitness

end OMA.MO247416

theorem OMA.solution : type_of% @OMA.S_mo_247416.main := by
  constructor
  · intro V R _ _ _ A u v x huv
    exact OMA.MO247416.marked_det_formula A u v x huv
  · refine ⟨OMA.MO247416.G, OMA.MO247416.G_connected, by decide, by decide, ?_,
      OMA.MO247416.G_no_iso⟩
    intro R _ t x
    rw [OMA.MO247416.charMatrix_G_eq t]
    rw [OMA.MO247416.marked_det_formula (OMA.MO247416.C t) 2 5 x (by decide)]
    rw [OMA.MO247416.marked_det_formula (OMA.MO247416.C t) 0 4 x (by decide)]
    rw [OMA.MO247416.marked_25_det_eq t, OMA.MO247416.marked_04_det_eq t]
    rw [OMA.MO247416.minor_25_eq t, OMA.MO247416.minor_04_eq t]
