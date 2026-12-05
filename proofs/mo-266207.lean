import OMAStatements.S_mo_266207

-- Problem: Are extremal tournament matrices always circulant or almost circulant?
-- Credit: @UlteriorAI
-- The example is the second tournament in Brendan McKay's order-19 list,
-- https://users.cecs.anu.edu.au/~bdm/data/drtourn19.txt . Edward Spence
-- classified the doubly regular tournaments of this order.

namespace Tournament19

open Matrix Polynomial OMA.S_mo_266207

private abbrev V := Fin 19
private abbrev Mat (R : Type) := Matrix V V R

-- The j-th bit of row i records the edge i → j.
private def rowMask : V → ℕ :=
  ![1022, 31804, 477528, 381616, 407392, 191364, 429226, 369942, 113226,
    218310, 233773, 206489, 338149, 312909, 40401, 399895, 188531, 291211, 85795]

private def edge (i j : V) : Bool := (rowMask i).testBit j.val

private theorem orientation :
    (∀ i, edge i i = false) ∧
    (∀ i j, i ≠ j → edge j i = !(edge i j)) := by decide

private def A : Mat ℤ := Matrix.of fun i j => if edge i j then 1 else 0

-- The two Gram matrices count common out- and in-neighbors. The middle
-- term counts directed paths of length two in either direction.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem counts : ∀ i j : V,
    (A * Aᵀ) i j = (if i = j then 9 else 4) ∧
    (A * A + Aᵀ * Aᵀ) i j = (if i = j then 0 else 9) ∧
    (Aᵀ * A) i j = (if i = j then 9 else 4) := by
  intro i
  simp only [Matrix.add_apply]
  fin_cases i <;> decide +kernel

private noncomputable def P : Mat ℤ[X] := (C : ℤ →+* ℤ[X]).mapMatrix A
private noncomputable def M : Mat ℤ[X] := (X : ℤ[X]) • P + Pᵀ

private theorem entries (i j : V) :
    M i j = if i = j then 0 else if edge i j then X else 1 := by
  by_cases hij : i = j
  · subst j
    simp [M, P, A, orientation.1]
  · cases he : edge i j <;>
      simp [M, P, A, hij, orientation.2 i j hij, he]

private theorem admissible : IsA 19 M := by
  intro i j
  constructor
  · rintro rfl
    simp [entries]
  · intro hij
    cases he : edge i j <;> simp [entries, hij, Ne.symm hij, orientation.2 i j hij, he]

-- The characteristic polynomial of a rank-one matrix gives the determinant
-- of a scalar matrix plus a constant matrix over any commutative ring.
private def flat {R : Type} [CommRing R] (u v : R) : Mat R :=
  Matrix.scalar V u - Matrix.vecMulVec (fun _ => -v) (fun _ => 1)

private theorem flat_entry {R : Type} [CommRing R] (u v : R) (i j : V) :
    flat u v i j = if i = j then u + v else v := by
  by_cases h : i = j <;> simp [flat, Matrix.scalar_apply,
    Matrix.vecMulVec_apply, h]

private theorem flat_det {R : Type} [CommRing R] (u v : R) :
    (flat u v).det = u ^ 18 * (u + 19 * v) := by
  rw [flat, ← Matrix.eval_charpoly, Matrix.charpoly_vecMulVec]
  simp [dotProduct, Polynomial.smul_eq_C_mul]
  ring

private theorem expand_gram {R : Type} [CommRing R] (x : R) (B : Mat R) :
    (x • B + Bᵀ) * (x • B + Bᵀ)ᵀ =
      (x * x) • (B * Bᵀ) + x • (B * B + Bᵀ * Bᵀ) + Bᵀ * B := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  abel

private theorem gram : M * Mᵀ =
    flat (5 * X ^ 2 - 9 * X + 5) (4 * X ^ 2 + 9 * X + 4) := by
  let f : Mat ℤ →+* Mat ℤ[X] := (C : ℤ →+* ℤ[X]).mapMatrix
  have hout : P * Pᵀ = f (A * Aᵀ) := (f.map_mul A Aᵀ).symm
  have hmix : P * P + Pᵀ * Pᵀ = f (A * A + Aᵀ * Aᵀ) := by
    rw [map_add, map_mul, map_mul]
    rfl
  have hin : Pᵀ * P = f (Aᵀ * A) := (f.map_mul Aᵀ A).symm
  unfold M
  rw [expand_gram, hout, hmix, hin]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, f, RingHom.mapMatrix_apply,
    Matrix.map_apply, (counts i j).1, (counts i j).2.1, (counts i j).2.2, flat_entry]
  by_cases h : i = j <;> simp [h] <;> ring

private theorem det_at_one : M.det.eval 1 = 18 := by
  have h : (evalRingHom (1 : ℤ)).mapMatrix M = flat (-1 : ℤ) 1 := by
    ext i j : 2
    by_cases hij : i = j <;> cases he : edge i j <;>
      simp [entries, flat_entry, hij, he]
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, h, flat_det]
  norm_num

private theorem square_product (a b : ℤ[X]) :
    b ^ 18 * a ^ 2 = (a * b ^ 9) ^ 2 := by
  rw [mul_pow a (b ^ 9) 2, ← pow_mul]
  exact mul_comm _ _

private theorem det_gram_square {R : Type} [CommRing R] (B : Mat R) :
    B.det ^ 2 = (B * Bᵀ).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, pow_two]

private theorem gram_det_value :
    (flat (5 * X ^ 2 - 9 * X + 5 : ℤ[X]) (4 * X ^ 2 + 9 * X + 4)).det = (D 5) ^ 2 := by
  have hq : (5 * X ^ 2 - 9 * X + 5 : ℤ[X]) + 19 * (4 * X ^ 2 + 9 * X + 4) =
      (9 * (X + 1)) ^ 2 := by ring
  have hd : D 5 = 9 * (X + 1) * (5 * X ^ 2 - 9 * X + 5) ^ 9 := by norm_num [D]
  rw [flat_det, hq, hd]
  exact square_product _ _

private theorem det_square : M.det ^ 2 = (D 5) ^ 2 :=
  (det_gram_square M).trans ((congrArg Matrix.det gram).trans gram_det_value)

private theorem sign_from_one (p q : ℤ[X]) (hs : p ^ 2 = q ^ 2)
    (hp : p.eval 1 = 18) (hq : q.eval 1 = 18) : p = q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  · have e := congrArg (Polynomial.eval (1 : ℤ)) h
    rw [hp, Polynomial.eval_neg, hq] at e
    norm_num at e

private theorem determinant : M.det = D 5 :=
  sign_from_one _ _ det_square det_at_one (by norm_num [D])

-- At a vertex v, ask whether every two out-neighbors of v share an
-- out-neighbor with v. Translation makes this independent of v in a circulant.
private def commonProperty (v : V) : Prop :=
  ∀ b c, edge v b → edge v c → ∃ d, edge v d ∧ edge b d ∧ edge c d

private theorem at_zero : commonProperty 0 := by
  unfold commonProperty
  decide

private theorem fails_at_one : ¬ commonProperty 1 := by
  intro h
  have h' := h 2 4 (by decide) (by decide)
  exact (by decide : ¬ ∃ d, edge 1 d ∧ edge 2 d ∧ edge 4 d) h'

private theorem zero_iff (i j : V) : M i j = 0 ↔ i = j := by
  by_cases hij : i = j <;> cases h : edge i j <;> simp [entries, hij, h]

private theorem edge_iff (i j : V) : M i j = X ↔ edge i j := by
  by_cases hij : i = j
  · subst j
    simp [entries, orientation.1, Ne.symm (Polynomial.X_ne_zero (R := ℤ))]
  · have hn : (1 : ℤ[X]) ≠ X := by simpa using (Polynomial.X_ne_C (1 : ℤ)).symm
    cases h : edge i j <;> simp [entries, hij, h, hn]

private theorem no_circulant (c : V → ℤ[X]) (hc : IsA 19 (circ 19 c))
    (σ τ : Equiv.Perm V) (h : M.submatrix σ τ = circ 19 c) : False := by
  have hc0 : c 0 = 0 := by simpa [circ] using (hc 0 0).1 rfl
  have hentry (i j : V) : M (σ i) (τ j) = c (j - i) :=
    congrArg (fun N : Mat ℤ[X] => N i j) h
  have heq : σ = τ := by
    apply Equiv.ext
    intro i
    apply (zero_iff _ _).1
    simpa [hc0] using hentry i i
  subst τ
  let δ := σ.symm 1 - σ.symm 0
  let f : Equiv.Perm V := (σ.symm.trans (Equiv.addRight δ)).trans σ
  have hf0 : f 0 = 1 := by simp [f, δ, add_comm (σ.symm 0)]
  have hf (i j : V) : edge (f i) (f j) ↔ edge i j := by
    rw [← edge_iff, ← edge_iff]
    change M (σ (σ.symm i + δ)) (σ (σ.symm j + δ)) = X ↔ M i j = X
    rw [hentry, add_sub_add_right_eq_sub]
    have e := hentry (σ.symm i) (σ.symm j)
    simpa only [Equiv.apply_symm_apply] using (congrArg (fun z : ℤ[X] => z = X) e.symm).to_iff
  apply fails_at_one
  rw [← hf0]
  intro b c hb hc'
  obtain ⟨b, rfl⟩ := f.surjective b
  obtain ⟨c, rfl⟩ := f.surjective c
  obtain ⟨d, hd, hbd, hcd⟩ := at_zero b c ((hf _ _).mp hb) ((hf _ _).mp hc')
  exact ⟨f d, (hf _ _).mpr hd, (hf _ _).mpr hbd, (hf _ _).mpr hcd⟩

end Tournament19

open OMA.S_mo_266207 Tournament19 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266207.main) := by
  intro h
  obtain ⟨c, hc, _, hform⟩ := (h 5 (by decide) (by decide)).2
  obtain ⟨σ, τ, hστ⟩ := (hform M admissible determinant c hc).mpr (Or.inl rfl)
  exact no_circulant c hc σ τ hστ
