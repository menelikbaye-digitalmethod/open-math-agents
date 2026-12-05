import OMAStatements.S_mo_147416

open Polynomial Matrix OMA.S_mo_147416

namespace Spec147416

theorem charpoly_neg_eq {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    (-M).charpoly = (-1 : ℤ[X]) ^ Fintype.card n * (M.charpoly.comp (-X)) := by
  have hmap : (charmatrix M).map (Polynomial.compRingHom (-X)) = -charmatrix (-M) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [charmatrix_apply_eq]; ring
    · simp [charmatrix_apply_ne _ _ _ h]
  have h1 : M.charpoly.comp (-X) = (-1 : ℤ[X]) ^ Fintype.card n * (-M).charpoly := by
    have := RingHom.map_det (Polynomial.compRingHom (-X)) (charmatrix M)
    rw [RingHom.mapMatrix_apply, hmap, Matrix.det_neg] at this
    simpa [Matrix.charpoly] using this
  rw [h1, ← mul_assoc, ← mul_pow]
  simp

theorem charpoly_mul_neg {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    M.charpoly * (-M).charpoly = Polynomial.expand ℤ 2 (M * M).charpoly := by
  have h : charmatrix M * charmatrix (-M) =
      (charmatrix (M * M)).map (Polynomial.expand ℤ 2) := by
    have e1 : charmatrix (-M) = Matrix.scalar n (X : ℤ[X]) + (C : ℤ →+* ℤ[X]).mapMatrix M := by
      simp [charmatrix, map_neg, sub_neg_eq_add]
    have hc : Commute (Matrix.scalar n (X : ℤ[X])) ((C : ℤ →+* ℤ[X]).mapMatrix M) :=
      Matrix.scalar_commute _ (fun r => Commute.all _ _) _
    have e2 : charmatrix M * charmatrix (-M) =
        Matrix.scalar n (X * X : ℤ[X]) - (C : ℤ →+* ℤ[X]).mapMatrix (M * M) := by
      rw [e1, charmatrix, sub_mul, mul_add, mul_add, hc.eq, map_mul, map_mul]
      abel
    rw [e2]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, Matrix.scalar_apply, pow_two]
      rw [← Matrix.map_mul]; simp
    · simp [charmatrix_apply_ne _ _ _ hij, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
      rw [← Matrix.map_mul]; simp
  unfold Matrix.charpoly
  rw [← Matrix.det_mul, h]
  have := RingHom.map_det (Polynomial.expand ℤ 2).toRingHom (charmatrix (M * M))
  simpa [RingHom.mapMatrix_apply] using this.symm

theorem trace_sq_eq {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Matrix n n ℤ}
    (h : A.charpoly = B.charpoly) : (A * A).trace = (B * B).trace := by
  have hA := charpoly_mul_neg A
  have hB := charpoly_mul_neg B
  rw [charpoly_neg_eq A] at hA
  rw [charpoly_neg_eq B] at hB
  rw [h] at hA
  have h2 := Polynomial.expand_injective (by norm_num : 0 < 2) (hA.symm.trans hB)
  rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h2]

def Pm : Matrix V V ℚ :=
  !![-3, 0, -2, -2, -2, -1; -3, -3, -1, -1, -1, -1; -3, -1, -1, -3, -3, -1;
    -3, -3, -3, -1, -1, -1; -1, 0, 0, 0, -2, -1; -1, -1, -1, -1, 1, -1]

def Qm : Matrix V V ℚ :=
  !![-3/4, -3/4, 1/2, 1/2, 1/4, 1/4; 1/2, 0, -1/4, -1/4, 0, 0; 0, 1/2, 0, -1/2, 0, 0;
    1/4, 1/4, -1/2, 0, 1/4, -1/4; 1/4, 1/4, -1/4, -1/4, -1/4, 1/4;
    1/4, 1/4, 0, 0, -3/4, -3/4]

theorem PQ : Pm * Qm = 1 := by decide +kernel
theorem QP : Qm * Pm = 1 := by decide +kernel
theorem conj : Pm * (original first).map (Int.castRingHom ℚ) * Qm =
    (original second).map (Int.castRingHom ℚ) := by decide +kernel

theorem orig_charpoly : (original first).charpoly = (original second).charpoly := by
  let U : (Matrix V V ℚ)ˣ := ⟨Pm, Qm, PQ, QP⟩
  have h := Matrix.charpoly_units_conj U ((original first).map (Int.castRingHom ℚ))
  have hinv : (Pm)⁻¹ = Qm := Matrix.inv_eq_right_inv PQ
  have hU : (U : Matrix V V ℚ) * (original first).map (Int.castRingHom ℚ) * (U : Matrix V V ℚ)⁻¹ =
      (original second).map (Int.castRingHom ℚ) := by
    change Pm * _ * Pm⁻¹ = _
    rw [hinv]; exact conj
  rw [hU, Matrix.charpoly_map, Matrix.charpoly_map] at h
  exact Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int h.symm

theorem reach_first (v : V) : (graph first).Reachable 0 v := by
  fin_cases v
  · rfl
  all_goals exact SimpleGraph.Adj.reachable (by change edge first _ _ = true; decide)

theorem reach_second (v : V) : (graph second).Reachable 0 v := by
  have a02 : (graph second).Adj 0 2 := by change edge second 0 2 = true; decide
  have a03 : (graph second).Adj 0 3 := by change edge second 0 3 = true; decide
  have a05 : (graph second).Adj 0 5 := by change edge second 0 5 = true; decide
  have a21 : (graph second).Adj 2 1 := by change edge second 2 1 = true; decide
  have a14 : (graph second).Adj 1 4 := by change edge second 1 4 = true; decide
  fin_cases v
  · rfl
  · exact a02.reachable.trans a21.reachable
  · exact a02.reachable
  · exact a03.reachable
  · exact (a02.reachable.trans a21.reachable).trans a14.reachable
  · exact a05.reachable

theorem conn_first : (graph first).Connected :=
  SimpleGraph.Connected.mk (fun u v => (reach_first u).symm.trans (reach_first v))

theorem conn_second : (graph second).Connected :=
  SimpleGraph.Connected.mk (fun u v => (reach_second u).symm.trans (reach_second v))

theorem tr1 : (firstConstruction first * firstConstruction first).trace ≠
    (firstConstruction second * firstConstruction second).trace := by decide +kernel

theorem tr2 : (secondConstruction first * secondConstruction first).trace ≠
    (secondConstruction second * secondConstruction second).trace := by decide +kernel

end Spec147416

open Spec147416

theorem OMA.solution : type_of% @OMA.S_mo_147416.main :=
  ⟨conn_first, conn_second, by decide, orig_charpoly,
    fun h => tr1 (trace_sq_eq h), fun h => tr2 (trace_sq_eq h)⟩
