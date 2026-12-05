import OMAStatements.S_arxiv_2303_02037
import Mathlib

namespace OMA.S_arxiv_2303_02037

private def IsAff {k : Type} [CommRing k] {n : ℕ} (p : MvPolynomial (Fin n) k) : Prop :=
  ∃ (a : k) (b : Fin n → k),
    p = MvPolynomial.C a + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l

private lemma isAff_zero {k : Type} [CommRing k] {n : ℕ} : IsAff (0 : MvPolynomial (Fin n) k) :=
  ⟨0, fun _ => 0, by simp⟩

private lemma isAff_one {k : Type} [CommRing k] {n : ℕ} : IsAff (1 : MvPolynomial (Fin n) k) :=
  ⟨1, fun _ => 0, by simp⟩

private lemma isAff_C {k : Type} [CommRing k] {n : ℕ} (a : k) :
    IsAff (MvPolynomial.C a : MvPolynomial (Fin n) k) :=
  ⟨a, fun _ => 0, by simp⟩

private lemma isAff_neg_X {k : Type} [CommRing k] {n : ℕ} (i : Fin n) :
    IsAff (-MvPolynomial.X i : MvPolynomial (Fin n) k) := by
  classical
  refine ⟨0, fun l => if l = i then -1 else 0, ?_⟩
  simp [apply_ite MvPolynomial.C, ite_mul]

private lemma isAff_add {k : Type} [CommRing k] {n : ℕ} {p q : MvPolynomial (Fin n) k}
    (hp : IsAff p) (hq : IsAff q) : IsAff (p + q) := by
  obtain ⟨a1, b1, rfl⟩ := hp
  obtain ⟨a2, b2, rfl⟩ := hq
  refine ⟨a1 + a2, fun l => b1 l + b2 l, ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  ring

private def mat1 {R : Type*} (a : R) : Matrix Unit Unit R := Matrix.of fun _ _ => a

private structure DetRep (k : Type) [CommRing k] (n : ℕ) (P : MvPolynomial (Fin n) k) where
  m : ℕ
  a : MvPolynomial (Fin n) k
  r : Matrix Unit (Fin m) (MvPolynomial (Fin n) k)
  c : Matrix (Fin m) Unit (MvPolynomial (Fin n) k)
  D : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)
  ha : IsAff a
  hr : ∀ i j, IsAff (r i j)
  hc : ∀ i j, IsAff (c i j)
  hD : ∀ i j, IsAff (D i j)
  hdetD : D.det = 1
  hdet : (Matrix.fromBlocks (mat1 a) r c D).det = P

private noncomputable def detRep_C {k : Type} [CommRing k] {n : ℕ} (x : k) :
    DetRep k n (MvPolynomial.C x) where
  m := 0
  a := MvPolynomial.C x
  r := 0
  c := 0
  D := 1
  ha := isAff_C x
  hr := fun _ j => Fin.elim0 j
  hc := fun i _ => Fin.elim0 i
  hD := fun i _ => Fin.elim0 i
  hdetD := by simp
  hdet := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.det_one, mul_one]
    rfl

private lemma det_mul_X_block {R : Type*} [CommRing R] {m : ℕ}
    (L a : R) (r : Matrix Unit (Fin m) R) (c : Matrix (Fin m) Unit R)
    (D : Matrix (Fin m) (Fin m) R) :
    (Matrix.fromBlocks
      (0 : Matrix Unit Unit R)
      (Matrix.of fun (_ : Unit) (j : Unit ⊕ Fin m) =>
        match j with | Sum.inl () => -L | Sum.inr _ => 0)
      (Matrix.of fun (i : Unit ⊕ Fin m) (_ : Unit) =>
        match i with | Sum.inl () => a | Sum.inr k => c k ())
      (Matrix.fromBlocks (1 : Matrix Unit Unit R) r (0 : Matrix (Fin m) Unit R) D)).det =
      L * (Matrix.fromBlocks (mat1 a) r c D).det := by
  let σ : Equiv.Perm (Unit ⊕ (Unit ⊕ Fin m)) := Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl ()))
  set M := Matrix.fromBlocks
    (0 : Matrix Unit Unit R)
    (Matrix.of fun (_ : Unit) (j : Unit ⊕ Fin m) =>
      match j with | Sum.inl () => -L | Sum.inr _ => 0)
    (Matrix.of fun (i : Unit ⊕ Fin m) (_ : Unit) =>
      match i with | Sum.inl () => a | Sum.inr k => c k ())
    (Matrix.fromBlocks (1 : Matrix Unit Unit R) r (0 : Matrix (Fin m) Unit R) D)
  have hperm : (M.submatrix id σ).det = (Equiv.Perm.sign σ : R) * M.det := by
    rw [← Matrix.det_transpose (M.submatrix id σ)]
    have htr : (M.submatrix id σ).transpose = M.transpose.submatrix σ id := rfl
    rw [htr, Matrix.det_permute, Matrix.det_transpose]
  have hsign : (Equiv.Perm.sign σ : R) = -1 := by
    have hne : (Sum.inl () : Unit ⊕ (Unit ⊕ Fin m)) ≠ Sum.inr (Sum.inl ()) := Sum.inl_ne_inr
    simp [σ, Equiv.Perm.sign_swap hne]
  have hM' : M.submatrix id σ = Matrix.fromBlocks
      (mat1 (-L))
      (0 : Matrix Unit (Unit ⊕ Fin m) R)
      (Matrix.of fun (i : Unit ⊕ Fin m) (_ : Unit) =>
        match i with | Sum.inl () => 1 | Sum.inr _ => 0)
      (Matrix.fromBlocks (mat1 a) r c D) := by
    ext i j
    rcases i with ⟨⟩ | (⟨⟩ | i) <;> rcases j with ⟨⟩ | (⟨⟩ | j) <;>
      simp [M, σ, mat1, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne]
  rw [hM', hsign, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique] at hperm
  change -L * (Matrix.fromBlocks (mat1 a) r c D).det = -1 * M.det at hperm
  linear_combination hperm

private def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv := fun () => rfl
  right_inv _ := Subsingleton.elim _ _

private noncomputable def detRep_mul_X {k : Type} [CommRing k] {n : ℕ}
    {P : MvPolynomial (Fin n) k} (rep : DetRep k n P) (l : Fin n) :
    DetRep k n (P * MvPolynomial.X l) := by
  let e : Unit ⊕ Fin rep.m ≃ Fin (rep.m + 1) :=
    (Equiv.sumCongr unitEquivFinOne (Equiv.refl (Fin rep.m))).trans
      (finSumFinEquiv.trans (finCongr (by omega : 1 + rep.m = rep.m + 1)))
  let r' : Matrix Unit (Fin (rep.m + 1)) (MvPolynomial (Fin n) k) :=
    Matrix.reindex (Equiv.refl Unit) e
      (Matrix.of fun (_ : Unit) (j : Unit ⊕ Fin rep.m) =>
        match j with | Sum.inl () => -MvPolynomial.X l | Sum.inr _ => 0)
  let c' : Matrix (Fin (rep.m + 1)) Unit (MvPolynomial (Fin n) k) :=
    Matrix.reindex e (Equiv.refl Unit)
      (Matrix.of fun (i : Unit ⊕ Fin rep.m) (_ : Unit) =>
        match i with | Sum.inl () => rep.a | Sum.inr idx => rep.c idx ())
  let D' : Matrix (Fin (rep.m + 1)) (Fin (rep.m + 1)) (MvPolynomial (Fin n) k) :=
    Matrix.reindex e e
      (Matrix.fromBlocks (1 : Matrix Unit Unit _) rep.r (0 : Matrix (Fin rep.m) Unit _) rep.D)
  refine ⟨rep.m + 1, 0, r', c', D', isAff_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [r', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    cases e.symm j with
    | inl u => exact isAff_neg_X l
    | inr idx => exact isAff_zero
  · intro i j
    simp only [c', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    cases e.symm i with
    | inl u => exact rep.ha
    | inr idx => exact rep.hc idx ()
  · intro i j
    simp only [D', Matrix.reindex_apply, Matrix.submatrix_apply]
    cases e.symm i with
    | inl u =>
      cases e.symm j with
      | inl v => simp [isAff_one]
      | inr idx => exact rep.hr u idx
    | inr idx1 =>
      cases e.symm j with
      | inl v => simp [isAff_zero]
      | inr idx2 => exact rep.hD idx1 idx2
  · simp only [D']
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, rep.hdetD]
  · let E : Unit ⊕ (Unit ⊕ Fin rep.m) ≃ Unit ⊕ Fin (rep.m + 1) :=
      Equiv.sumCongr (Equiv.refl Unit) e
    have hre : Matrix.fromBlocks (mat1 (0 : MvPolynomial (Fin n) k)) r' c' D' =
        Matrix.reindex E E
          (Matrix.fromBlocks
            (0 : Matrix Unit Unit _)
            (Matrix.of fun (_ : Unit) (j : Unit ⊕ Fin rep.m) =>
              match j with | Sum.inl () => -MvPolynomial.X l | Sum.inr _ => 0)
            (Matrix.of fun (i : Unit ⊕ Fin rep.m) (_ : Unit) =>
              match i with | Sum.inl () => rep.a | Sum.inr idx => rep.c idx ())
            (Matrix.fromBlocks (1 : Matrix Unit Unit _) rep.r 0 rep.D)) := by
      ext i j
      rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp [E, mat1, r', c', D']
    rw [hre, Matrix.det_reindex_self]
    have hdet := det_mul_X_block (MvPolynomial.X l) rep.a rep.r rep.c rep.D
    rw [rep.hdet] at hdet
    convert hdet.trans (mul_comm _ _) using 2
    ext i j
    rcases i with ⟨⟩ | (⟨⟩ | i) <;> rcases j with ⟨⟩ | (⟨⟩ | j) <;> rfl

private lemma det_add_block {R : Type*} [CommRing R] {m1 m2 : ℕ}
    (a1 a2 : R)
    (r1 : Matrix Unit (Fin m1) R) (r2 : Matrix Unit (Fin m2) R)
    (c1 : Matrix (Fin m1) Unit R) (c2 : Matrix (Fin m2) Unit R)
    (D1 : Matrix (Fin m1) (Fin m1) R) (D2 : Matrix (Fin m2) (Fin m2) R) :
    (Matrix.fromBlocks
      (mat1 (a1 + a2))
      (Matrix.of fun (u : Unit) (j : Fin m1 ⊕ Fin m2) =>
        match j with | Sum.inl j1 => r1 u j1 | Sum.inr j2 => r2 u j2)
      (Matrix.of fun (i : Fin m1 ⊕ Fin m2) (u : Unit) =>
        match i with | Sum.inl i1 => c1 i1 u | Sum.inr i2 => c2 i2 u)
      (Matrix.fromBlocks D1 0 0 D2)).det =
      (Matrix.fromBlocks (mat1 a1) r1 c1 D1).det * D2.det +
        (Matrix.fromBlocks (mat1 a2) r2 c2 D2).det * D1.det := by
  set M := Matrix.fromBlocks
    (mat1 (a1 + a2))
    (Matrix.of fun (u : Unit) (j : Fin m1 ⊕ Fin m2) =>
      match j with | Sum.inl j1 => r1 u j1 | Sum.inr j2 => r2 u j2)
    (Matrix.of fun (i : Fin m1 ⊕ Fin m2) (u : Unit) =>
      match i with | Sum.inl i1 => c1 i1 u | Sum.inr i2 => c2 i2 u)
    (Matrix.fromBlocks D1 0 0 D2)
  let v1 : Unit ⊕ (Fin m1 ⊕ Fin m2) → R := fun i =>
    match i with | Sum.inl () => a1 | Sum.inr (Sum.inl i1) => c1 i1 () | Sum.inr (Sum.inr _) => 0
  let v2 : Unit ⊕ (Fin m1 ⊕ Fin m2) → R := fun i =>
    match i with | Sum.inl () => a2 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr i2) => c2 i2 ()
  have hcol : M = M.updateCol (Sum.inl ()) (v1 + v2) := by
    ext i j
    rcases i with ⟨⟩ | (i1 | i2) <;> rcases j with ⟨⟩ | (j1 | j2) <;>
      simp [M, mat1, v1, v2]
  have hsplit : M.det = (M.updateCol (Sum.inl ()) v1).det + (M.updateCol (Sum.inl ()) v2).det := by
    conv_lhs => rw [hcol]
    exact Matrix.det_updateCol_add M (Sum.inl ()) v1 v2
  rw [hsplit]
  congr 1
  · let e1 : Unit ⊕ (Fin m1 ⊕ Fin m2) ≃ (Unit ⊕ Fin m1) ⊕ Fin m2 :=
      (Equiv.sumAssoc Unit (Fin m1) (Fin m2)).symm
    have h1 : Matrix.reindex e1 e1 (M.updateCol (Sum.inl ()) v1) =
        Matrix.fromBlocks
          (Matrix.fromBlocks (mat1 a1) r1 c1 D1)
          (Matrix.of fun (i : Unit ⊕ Fin m1) (j2 : Fin m2) =>
            match i with | Sum.inl u => r2 u j2 | Sum.inr _ => 0)
          (0 : Matrix (Fin m2) (Unit ⊕ Fin m1) R)
          D2 := by
      ext i j
      rcases i with (⟨⟩ | i1) | i2 <;> rcases j with (⟨⟩ | j1) | j2 <;>
        simp [M, mat1, v1, e1]
    rw [← Matrix.det_reindex_self e1 (M.updateCol (Sum.inl ()) v1), h1,
      Matrix.det_fromBlocks_zero₂₁]
  · let e2 : Unit ⊕ (Fin m1 ⊕ Fin m2) ≃ (Unit ⊕ Fin m2) ⊕ Fin m1 :=
      (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm (Fin m1) (Fin m2))).trans
        (Equiv.sumAssoc Unit (Fin m2) (Fin m1)).symm
    have h2 : Matrix.reindex e2 e2 (M.updateCol (Sum.inl ()) v2) =
        Matrix.fromBlocks
          (Matrix.fromBlocks (mat1 a2) r2 c2 D2)
          (Matrix.of fun (i : Unit ⊕ Fin m2) (j1 : Fin m1) =>
            match i with | Sum.inl u => r1 u j1 | Sum.inr _ => 0)
          (0 : Matrix (Fin m1) (Unit ⊕ Fin m2) R)
          D1 := by
      ext i j
      rcases i with (⟨⟩ | i2) | i1 <;> rcases j with (⟨⟩ | j2) | j1 <;>
        simp [M, mat1, v2, e2]
    rw [← Matrix.det_reindex_self e2 (M.updateCol (Sum.inl ()) v2), h2,
      Matrix.det_fromBlocks_zero₂₁]

private noncomputable def detRep_add {k : Type} [CommRing k] {n : ℕ}
    {P Q : MvPolynomial (Fin n) k} (rP : DetRep k n P) (rQ : DetRep k n Q) :
    DetRep k n (P + Q) := by
  let e : Fin rP.m ⊕ Fin rQ.m ≃ Fin (rP.m + rQ.m) := finSumFinEquiv
  let r' : Matrix Unit (Fin (rP.m + rQ.m)) (MvPolynomial (Fin n) k) :=
    Matrix.reindex (Equiv.refl Unit) e
      (Matrix.of fun (u : Unit) (j : Fin rP.m ⊕ Fin rQ.m) =>
        match j with | Sum.inl j1 => rP.r u j1 | Sum.inr j2 => rQ.r u j2)
  let c' : Matrix (Fin (rP.m + rQ.m)) Unit (MvPolynomial (Fin n) k) :=
    Matrix.reindex e (Equiv.refl Unit)
      (Matrix.of fun (i : Fin rP.m ⊕ Fin rQ.m) (u : Unit) =>
        match i with | Sum.inl i1 => rP.c i1 u | Sum.inr i2 => rQ.c i2 u)
  let D' : Matrix (Fin (rP.m + rQ.m)) (Fin (rP.m + rQ.m)) (MvPolynomial (Fin n) k) :=
    Matrix.reindex e e (Matrix.fromBlocks rP.D 0 0 rQ.D)
  refine ⟨rP.m + rQ.m, rP.a + rQ.a, r', c', D', isAff_add rP.ha rQ.ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro u j
    simp only [r', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    cases e.symm j with
    | inl j1 => exact rP.hr u j1
    | inr j2 => exact rQ.hr u j2
  · intro i u
    simp only [c', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    cases e.symm i with
    | inl i1 => exact rP.hc i1 u
    | inr i2 => exact rQ.hc i2 u
  · intro i j
    simp only [D', Matrix.reindex_apply, Matrix.submatrix_apply]
    cases e.symm i with
    | inl i1 =>
      cases e.symm j with
      | inl j1 => exact rP.hD i1 j1
      | inr j2 => exact isAff_zero
    | inr i2 =>
      cases e.symm j with
      | inl j1 => exact isAff_zero
      | inr j2 => exact rQ.hD i2 j2
  · simp only [D']
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, rP.hdetD, rQ.hdetD, mul_one]
  · let E : Unit ⊕ (Fin rP.m ⊕ Fin rQ.m) ≃ Unit ⊕ Fin (rP.m + rQ.m) :=
      Equiv.sumCongr (Equiv.refl Unit) e
    have hre : Matrix.fromBlocks (mat1 (rP.a + rQ.a)) r' c' D' =
        Matrix.reindex E E
          (Matrix.fromBlocks
            (mat1 (rP.a + rQ.a))
            (Matrix.of fun (u : Unit) (j : Fin rP.m ⊕ Fin rQ.m) =>
              match j with | Sum.inl j1 => rP.r u j1 | Sum.inr j2 => rQ.r u j2)
            (Matrix.of fun (i : Fin rP.m ⊕ Fin rQ.m) (u : Unit) =>
              match i with | Sum.inl i1 => rP.c i1 u | Sum.inr i2 => rQ.c i2 u)
            (Matrix.fromBlocks rP.D 0 0 rQ.D)) := by
      ext i j
      rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp [E, mat1, r', c', D']
    rw [hre, Matrix.det_reindex_self]
    have hdet := det_add_block rP.a rQ.a rP.r rQ.r rP.c rQ.c rP.D rQ.D
    rw [rP.hdet, rQ.hdet, rP.hdetD, rQ.hdetD, mul_one, mul_one] at hdet
    convert hdet using 2
    ext i j
    rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;> rfl

lemma solution_aux : ∀ (k : Type) [CommRing k] (n : ℕ) (P : MvPolynomial (Fin n) k),
    ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, ∃ (a : k) (b : Fin n → k),
        N i j = MvPolynomial.C a + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l) ∧
      N.det = P := by
  intro k _ n P
  have hex : Nonempty (DetRep k n P) := by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨detRep_C a⟩
    | add p q ihp ihq =>
      obtain ⟨rp⟩ := ihp
      obtain ⟨rq⟩ := ihq
      exact ⟨detRep_add rp rq⟩
    | mul_X p l ihp =>
      obtain ⟨rp⟩ := ihp
      exact ⟨detRep_mul_X rp l⟩
  obtain ⟨rep⟩ := hex
  let e : Unit ⊕ Fin rep.m ≃ Fin (rep.m + 1) :=
    (Equiv.sumCongr unitEquivFinOne (Equiv.refl (Fin rep.m))).trans
      (finSumFinEquiv.trans (finCongr (by omega : 1 + rep.m = rep.m + 1)))
  let N : Matrix (Fin (rep.m + 1)) (Fin (rep.m + 1)) (MvPolynomial (Fin n) k) :=
    Matrix.reindex e e (Matrix.fromBlocks (mat1 rep.a) rep.r rep.c rep.D)
  refine ⟨rep.m + 1, N, ?_, ?_⟩
  · intro i j
    simp only [N, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases e.symm i with
    | inl u =>
      cases e.symm j with
      | inl v => exact rep.ha
      | inr j' => exact rep.hr u j'
    | inr i' =>
      cases e.symm j with
      | inl v => exact rep.hc i' v
      | inr j' => exact rep.hD i' j'
  · simp only [N]
    rw [Matrix.det_reindex_self, rep.hdet]

end OMA.S_arxiv_2303_02037

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037.main := OMA.S_arxiv_2303_02037.solution_aux
