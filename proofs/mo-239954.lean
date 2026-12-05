import OMAStatements.S_mo_239954

open Matrix
open OMA.S_mo_239954

namespace OMA.S_mo_239954

private abbrev Index := Fin 3 × Fin 8
private abbrev UpperCoord := {ij : Fin 3 × Fin 3 // ij.1 < ij.2} × Fin 8

/-- The upper-triangular entries are i, -k and j, in row order. -/
private def offDiagonal {R : Type*} [CommRing R] (c : UpperCoord) : R :=
  let entry := (c.1.val, c.2)
  if entry = ((0, 1), 1) then 1
  else if entry = ((0, 2), 3) then -1
  else if entry = ((1, 2), 2) then 1
  else 0

private def pencil {R : Type*} [CommRing R] (t : R) : HermitianCoord 3 → R :=
  Sum.elim (fun _ => t) offDiagonal

private theorem map_pencil {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) :
    f ∘ pencil t = pencil (f t) := by
  funext c
  cases c with
  | inl i => rfl
  | inr c =>
    simp only [Function.comp_apply, pencil, Sum.elim_inr, offDiagonal]
    split_ifs <;> simp

private theorem map_realization {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (a : HermitianCoord n → R) :
    (realization a).map f = realization (f ∘ a) := by
  have hentry (i j : Fin n) : f ∘ hermitianEntry a i j = hermitianEntry (f ∘ a) i j := by
    funext k
    simp only [Function.comp_apply, hermitianEntry]
    split_ifs <;> by_cases hk : k = 0 <;> simp [octConj, hk]
  have hmul (x y : Fin 8 → R) (k : Fin 8) :
      f (octMul x y k) = octMul (f ∘ x) (f ∘ y) k := by
    fin_cases k <;> simp [octMul, ofQuaternionPair, toQuaternionPair, Function.comp_apply]
  have hb (l : Fin 8) : (f ∘ fun b : Fin 8 => if b = l then (1 : R) else 0) =
      (fun b => if b = l then (1 : S) else 0) := by
    funext b
    by_cases h : b = l <;> simp [h]
  ext ⟨i, k⟩ ⟨j, l⟩
  change f (octMul (hermitianEntry a i j) (fun b => if b = l then 1 else 0) k) =
    octMul (hermitianEntry (f ∘ a) i j) (fun b => if b = l then 1 else 0) k
  rw [hmul, hentry, hb]

private theorem left_real_scalar {R : Type*} [CommRing R] (t : R) (k l : Fin 8) :
    octMul (fun b => if b = 0 then t else 0) (fun b => if b = l then 1 else 0) k =
      if k = l then t else 0 := by
  fin_cases k <;>
    simp [octMul, ofQuaternionPair, toQuaternionPair, mul_ite, ite_mul]

private theorem realization_pencil {R : Type*} [CommRing R] (t : R) :
    realization (pencil t) = Matrix.scalar Index t + realization (pencil (0 : R)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j
  · subst j
    have hzero : octMul (fun _ => (0 : R)) (fun b => if b = l then 1 else 0) k = 0 := by
      simpa only [ite_self] using left_real_scalar (0 : R) k l
    simp [realization, hermitianEntry, pencil, Matrix.scalar_apply, Matrix.diagonal,
      left_real_scalar, hzero]
  · rcases lt_or_gt_of_ne hij with h | h <;>
      simp [realization, hermitianEntry, pencil, Matrix.scalar_apply, Matrix.diagonal,
        hij, h, not_lt_of_gt h]

private def rootParameter : Fin 4 → ℤ := ![-2, -1, 1, 2]

private def basisVector (j : Index) (i : Index) : ℤ := if i = j then 1 else 0

private def kernelVector : Fin 4 → Index → ℤ :=
  ![basisVector (0, 4) - basisVector (1, 5) + basisVector (2, 7),
    basisVector (0, 0) - basisVector (1, 1),
    basisVector (0, 4) + basisVector (1, 5),
    basisVector (0, 0) + basisVector (1, 1) - basisVector (2, 3)]

private def pivot : Fin 4 → Index := ![(0, 4), (0, 0), (0, 4), (0, 0)]

private theorem kernel_pivot : ∀ r : Fin 4, kernelVector r (pivot r) = 1 := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem integer_kernel (r : Fin 4) :
    ∀ i : Index, (realization (pencil (rootParameter r)) *ᵥ kernelVector r) i = 0 := by
  fin_cases r <;> decide

private theorem singular_pencil (r : Fin 4) :
    (realization (pencil (rootParameter r : ℝ))).det = 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨f ∘ kernelVector r, ?_, ?_⟩
  · intro h
    have h' := congrFun h (pivot r)
    change f (kernelVector r (pivot r)) = 0 at h'
    rw [kernel_pivot, map_one] at h'
    exact one_ne_zero h'
  · funext i
    have hz :=
      (f.map_mulVec (realization (pencil (rootParameter r))) (kernelVector r) i).symm.trans
        (congrArg f (integer_kernel r i))
    rw [map_realization f, map_pencil f, map_zero] at hz
    exact hz

private noncomputable def pencilPolynomial : HermitianCoord 3 → Polynomial ℝ :=
  Sum.elim (fun _ => Polynomial.X) (Polynomial.C ∘ offDiagonal)

private theorem eval_restricted (P : MvPolynomial (HermitianCoord 3) ℝ) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C pencilPolynomial P).eval t =
      MvPolynomial.eval (pencil t) P := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C pencilPolynomial P) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext x
    simp
  have hvars : (fun i => Polynomial.evalRingHom t (pencilPolynomial i)) = pencil t := by
    funext i
    cases i <;> simp [pencilPolynomial, pencil, Function.comp_def]
  rw [hC, hvars]
  rfl

end OMA.S_mo_239954

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239954.main) := by
  classical
  intro h
  obtain ⟨P, hP⟩ := h 3
  let p := MvPolynomial.eval₂Hom Polynomial.C pencilPolynomial P
  let B : Matrix Index Index ℝ := realization (pencil 0)
  have hpEval (t : ℝ) : (p.eval t) ^ 8 = (realization (pencil t)).det := by
    rw [eval_restricted]
    exact (hP (pencil t)).symm
  have hpPow : p ^ 8 = (-B).charpoly := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_pow, hpEval, Matrix.eval_charpoly, sub_neg_eq_add,
      realization_pencil]
  have hpNe : p ≠ 0 := by
    intro hp
    have hmonic := Matrix.charpoly_monic (-B)
    rw [← hpPow, hp] at hmonic
    simp at hmonic
  have hpDegree : p.natDegree = 3 := by
    have hd := congrArg Polynomial.natDegree hpPow
    rw [Polynomial.natDegree_pow, Matrix.charpoly_natDegree_eq_dim] at hd
    norm_num [Index, Fintype.card_prod] at hd
    omega
  have hroot (r : Fin 4) : (rootParameter r : ℝ) ∈ p.roots := by
    apply (Polynomial.mem_roots hpNe).2
    apply eq_zero_of_pow_eq_zero (n := 8)
    rw [hpEval, singular_pencil]
  let roots := Finset.univ.image (fun r : Fin 4 => (rootParameter r : ℝ))
  have hInjective : Function.Injective rootParameter := by
    have hinj : ∀ a b : Fin 4, rootParameter a = rootParameter b → a = b := by decide
    exact fun _ _ => hinj _ _
  have hcard : roots.card = 4 := by
    have hcast : Function.Injective (fun r : Fin 4 => (rootParameter r : ℝ)) :=
      fun _ _ h => hInjective (Int.cast_injective h)
    dsimp only [roots]
    rw [Finset.card_image_of_injective _ hcast]
    simp
  have hsubset : roots.val ⊆ p.roots := by
    intro t ht
    change t ∈ roots at ht
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ht
    exact hroot r
  have hbound := Polynomial.card_le_degree_of_subset_roots hsubset
  omega
