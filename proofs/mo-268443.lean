import OMAStatements.S_mo_268443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268443.main := by
  intro A
  let s (i : Fin 14) := i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 6
  let B : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
    if (s i ∧ 8 ≤ j.1) ∨ (s j ∧ 8 ≤ i.1) then 1 - A i j else A i j
  let P : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
    if s i ∧ s j then (if i = j then -1 else 1) else if i = j then 2 else 0
  have hPA : P * A = B * P := by decide +kernel
  have hPP : P * P = Matrix.diagonal (fun _ => (4 : ℤ)) := by decide +kernel
  have hm01 : B.map (fun x => x * (x - 1)) = 0 := by decide +kernel
  have h01 : ∀ i j, B i j = 0 ∨ B i j = 1 := by
    intro i j
    have h := congrFun (congrFun hm01 i) j
    simp only [Matrix.map_apply, Matrix.zero_apply, mul_eq_zero, sub_eq_zero] at h
    exact h
  have hcp : B.charpoly = A.charpoly := by
    let f := Int.castRingHom ℚ
    let Q : Matrix (Fin 14) (Fin 14) ℚ := (1 / 2 : ℚ) • P.map f
    have hQQ : Q * Q = 1 := by
      have h := congrArg (Matrix.map · f) hPP
      simp only [Matrix.map_mul] at h
      rw [Matrix.diagonal_map (map_zero f)] at h
      dsimp only [Q]
      rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
      ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [f] <;> norm_num
    have hQA : Q * A.map f = B.map f * Q := by
      have h := congrArg (Matrix.map · f) hPA
      simp only [Matrix.map_mul] at h
      dsimp only [Q]
      rw [Matrix.smul_mul, Matrix.mul_smul, h]
    let u : (Matrix (Fin 14) (Fin 14) ℚ)ˣ := ⟨Q, Q, hQQ, hQQ⟩
    have h2 : (B.map f).charpoly = (A.map f).charpoly := by
      have hc := Matrix.charpoly_units_conj u (A.map f)
      have hu : (u : Matrix (Fin 14) (Fin 14) ℚ) * A.map f * (u : Matrix (Fin 14) (Fin 14) ℚ)⁻¹ = B.map f := by
        show Q * A.map f * Q⁻¹ = B.map f
        rw [Matrix.inv_eq_left_inv hQQ, hQA, Matrix.mul_assoc, hQQ, Matrix.mul_one]
      rwa [hu] at hc
    rw [Matrix.charpoly_map, Matrix.charpoly_map] at h2
    exact Polynomial.map_injective f (RingHom.injective_int f) h2
  refine ⟨B, by unfold Matrix.IsSymm; decide +kernel, h01, by decide +kernel, hcp, ?_⟩
  rintro ⟨σ, hσ⟩
  have h07 : σ.symm 0 = σ.symm 7 := by
    apply (by decide +kernel : Function.Injective (fun i : Fin 14 => A i))
    funext j
    show A (σ.symm 0) j = A (σ.symm 7) j
    rw [← hσ, ← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (by decide +kernel : ∀ c, B 0 c = B 7 c) _
  exact absurd (σ.symm.injective h07) (by decide)
