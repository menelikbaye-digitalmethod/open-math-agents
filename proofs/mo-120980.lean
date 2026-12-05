import OMAStatements.S_mo_120980

open Matrix Polynomial

private def A₀ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

private def B₀ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0]

private def wEval : List Bool → Matrix (Fin 6) (Fin 6) ℤ
  | [] => 1
  | b :: l => (if b then B₀ else A₀) * wEval l

private def rowW : Fin 6 → List Bool
  | 0 => [false, false, true, true]
  | 1 => [true, false, false, true, false]
  | 2 => [false, true, false, false, true, true]
  | 3 => [true, true, true, false, true]
  | 4 => [false, false, true, false]
  | 5 => [true, false, false, true, true]

private def colW : Fin 6 → List Bool
  | 0 => [false, false, true, true]
  | 1 => [false, false, true, true, false]
  | 2 => [true, false, true, true]
  | 3 => [false, true, false, false, false]
  | 4 => [false, false, true, true, false, true]
  | 5 => [true, false, true, true, false]

private lemma rowW_eq (i : Fin 6) : wEval (rowW i) = Matrix.single i 0 1 := by
  revert i; decide

private lemma colW_eq (j : Fin 6) : wEval (colW j) = Matrix.single 0 j 1 := by
  revert j; decide

private lemma lift_wEval_mem (S : Subalgebra ℂ (Matrix (Fin 6) (Fin 6) ℂ))
    (hA : A₀.map (Int.castRingHom ℂ) ∈ S) (hB : B₀.map (Int.castRingHom ℂ) ∈ S) :
    ∀ l, (wEval l).map (Int.castRingHom ℂ) ∈ S
  | [] => by simp [wEval, S.one_mem]
  | b :: l => by
    have hmul := (RingHom.mapMatrix (Int.castRingHom ℂ)).map_mul (if b then B₀ else A₀) (wEval l)
    dsimp [wEval]
    change (RingHom.mapMatrix (Int.castRingHom ℂ)) ((if b then B₀ else A₀) * wEval l) ∈ S
    rw [hmul]
    exact S.mul_mem (by cases b <;> assumption) (lift_wEval_mem S hA hB l)

theorem OMA.solution : type_of% @OMA.S_mo_120980.main := by
  let f := RingHom.mapMatrix (m := Fin 6) (Int.castRingHom ℂ)
  refine ⟨6, f A₀, f B₀, by decide, ?_, ?_⟩
  · set S := Algebra.adjoin ℂ ({f A₀, f B₀} : Set (Matrix (Fin 6) (Fin 6) ℂ))
    have hA : f A₀ ∈ S := Algebra.subset_adjoin (by simp)
    have hB : f B₀ ∈ S := Algebra.subset_adjoin (by simp)
    have hsingle (i j : Fin 6) : Matrix.single i j (1 : ℂ) ∈ S := by
      have hi : Matrix.single i 0 (1 : ℂ) ∈ S := by
        have h := lift_wEval_mem S hA hB (rowW i)
        rw [rowW_eq] at h
        convert h using 1; ext r c; simp [Matrix.single, apply_ite]
      have hj : Matrix.single 0 j (1 : ℂ) ∈ S := by
        have h := lift_wEval_mem S hA hB (colW j)
        rw [colW_eq] at h
        convert h using 1; ext r c; simp [Matrix.single, apply_ite]
      simpa [Matrix.single_mul_single_same] using S.mul_mem hi hj
    rw [eq_top_iff]
    intro M _
    have hM : M = ∑ i : Fin 6, ∑ j : Fin 6, M i j • Matrix.single i j (1 : ℂ) := by
      ext r c
      simp [Matrix.sum_apply, Matrix.single, ite_and]
    rw [hM]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem (hsingle i j) (M i j)
  · intro α β
    set M : Matrix (Fin 6) (Fin 6) ℂ := α • f A₀ + β • f B₀
    set c₂ : ℂ := α ^ 2 * β + α * β ^ 2
    set c₁ : ℂ := α ^ 2 * β ^ 2
    let U : Matrix (Fin 6) (Fin 4) ℂ :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, α, 0; 0, 0, β, 0; 0, 0, 0, α; 0, 0, 0, β]
    let V : Matrix (Fin 4) (Fin 6) ℂ :=
      !![0, α, β, 0, 0, 0; 0, 0, 0, α, β, 0; 0, 0, 0, 0, 0, 1; 1, 0, 0, 0, 0, 0]
    have hUV : M = U * V := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, f, A₀, B₀, U, V, Matrix.mul_apply, Fin.sum_univ_four]
    let W : Matrix (Fin 4) (Fin 4) ℂ := V * U
    have hW4 : W ^ 4 - c₂ • W - c₁ • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
      have hW : W = !![0, α, α * β, 0; 0, 0, α * β, α * β; 0, 0, 0, β; 1, 0, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W, U, V] <;> ring
      rw [hW, pow_succ, pow_succ, pow_succ, pow_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [c₁, c₂] <;> ring
    let p : Polynomial ℂ := X ^ 5 - C c₂ * X ^ 2 - C c₁ * X
    have hp0 : Polynomial.aeval M p = 0 := by
      simp only [p, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      rw [hUV]
      have h5 : (U * V) ^ 5 = U * W ^ 4 * V := by
        simp only [W, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      have h2 : (U * V) ^ 2 = U * W * V := by
        simp only [W, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      rw [h5, h2]
      calc U * W ^ 4 * V - c₂ • (U * W * V) - c₁ • (U * V)
          = U * (W ^ 4 - c₂ • W - c₁ • 1) * V := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = 0 := by rw [hW4, Matrix.mul_zero, Matrix.zero_mul]
    have hdeg5 : p.natDegree = 5 := by dsimp [p]; compute_degree!
    have hpne : p ≠ 0 := by intro h; rw [h] at hdeg5; simp at hdeg5
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ M hp0) hpne).trans (by omega)
