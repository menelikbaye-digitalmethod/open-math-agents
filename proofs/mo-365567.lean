import OMAStatements.S_mo_365567

open Matrix MvPolynomial

open OMA.S_mo_365567

private def rows : Fin 5 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1]]

private def cols : Fin 5 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1], ![0, 1, -1]]

private def family (i : Fin 5) : Matrix (Fin 3) (Fin 3) ℂ := vecMulVec (rows i) (cols i)

private lemma rows_ne (i : Fin 5) : rows i ≠ 0 := by
  intro he
  fin_cases i <;> first
    | simpa [rows] using congrFun he (0 : Fin 3)
    | simpa [rows] using congrFun he (1 : Fin 3)
    | simpa [rows] using congrFun he (2 : Fin 3)

private lemma cols_ne (i : Fin 5) : cols i ≠ 0 := by
  intro he
  fin_cases i <;> first
    | simpa [cols] using congrFun he (0 : Fin 3)
    | simpa [cols] using congrFun he (1 : Fin 3)

private lemma sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma independent : LinearIndependent ℂ family := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h (r c : Fin 3) := congrFun (congrFun hg r) c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    sum_fin5] at h
  have h00 := h 0 0
  have h01 := h 0 1
  have h20 := h 2 0
  have h11 := h 1 1
  have h12 := h 1 2
  norm_num [family, rows, cols, vecMulVec, cons_val_two, cons_val_three, cons_val_four,
    vecHead, vecTail, Function.comp_apply] at h00 h01 h20 h11 h12
  fin_cases i
  · exact h00
  · exact h01
  · exact h20
  · change g 3 = 0
    linear_combination (1 / 2 : ℂ) * (h11 + h12 - h01)
  · change g 4 = 0
    linear_combination (1 / 2 : ℂ) * (h11 - h12 - h01)

private abbrev P := MvPolynomial (Fin 5) ℂ

private lemma pencil_eq : pencil family =
    (!![X 0, X 1, 0; 0, X 1 + X 3 + X 4, X 3 - X 4;
      X 2, X 3 - X 4, X 2 + X 3 + X 4] : PolyMatrix ℂ 5 3) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pencil, family, rows, cols, vecMulVec, sum_fin5, sub_eq_add_neg,
      cons_val_two, cons_val_three, cons_val_four, vecHead, vecTail, Function.comp_apply] <;> ring

private noncomputable abbrev counterexampleIdeal := minorIdeal 2 (pencil family)

private lemma minor_mem (u v : Fin 2 ↪ Fin 3) :
    ((pencil family).submatrix u v).det ∈ counterexampleIdeal :=
  Ideal.subset_span ⟨(u, v), rfl⟩

private lemma product_mem : (X 0 * X 1 : P) ^ 2 ∈ counterexampleIdeal := by
  let e01 := (2 : Fin 3).succAboveEmb
  let e02 := (1 : Fin 3).succAboveEmb
  have h1 := minor_mem e01 e01
  have h2 := minor_mem e02 e02
  have h3 := minor_mem e01 e02
  have h4 := minor_mem e02 e01
  rw [pencil_eq] at h1 h2 h3 h4
  simp only [det_fin_two, submatrix_apply] at h1 h2 h3 h4
  have h01a : e01 0 = 0 := rfl
  have h01b : e01 1 = 1 := rfl
  have h02a : e02 0 = 0 := rfl
  have h02b : e02 1 = 2 := rfl
  simp only [h01a, h01b, h02a, h02b, cons_val_zero, cons_val_one, cons_val_two,
    vecHead, vecTail, Function.comp_apply, cons_val_succ, of_apply, zero_mul, mul_zero, sub_zero] at h1 h2 h3 h4
  change (X 0 * (X 1 + X 3 + X 4) : P) ∈ counterexampleIdeal at h1
  change (X 0 * (X 2 + X 3 + X 4) : P) ∈ counterexampleIdeal at h2
  change (X 0 * (X 3 - X 4) : P) ∈ counterexampleIdeal at h3
  change (X 0 * (X 3 - X 4) - X 1 * X 2 : P) ∈ counterexampleIdeal at h4
  have h12 : (X 0 * X 1 - X 0 * X 2 : P) ∈ counterexampleIdeal := by
    convert counterexampleIdeal.sub_mem h1 h2 using 1
    ring
  have hbc : (X 1 * X 2 : P) ∈ counterexampleIdeal := by
    convert counterexampleIdeal.sub_mem h3 h4 using 1
    ring
  convert counterexampleIdeal.add_mem (counterexampleIdeal.mul_mem_left (X 0 * X 1) h12) (counterexampleIdeal.mul_mem_left (X 0 ^ 2) hbc) using 1
  ring

private abbrev D := TrivSqZeroExt ℂ ℂ
private def e : D := TrivSqZeroExt.inr (2 : ℂ)
private def t : D := TrivSqZeroExt.inr (1 : ℂ)
private noncomputable def specialization : P →+* D :=
  eval₂Hom (TrivSqZeroExt.inlHom ℂ ℂ) ![1, e, e, -t, -t]

private lemma product_not_mem : (X 0 * X 1 : P) ∉ counterexampleIdeal := by
  have hmap : specialization.mapMatrix (pencil family) =
      vecMulVec (![1, 0, e] : Fin 3 → D) (![1, e, 0] : Fin 3 → D) := by
    rw [pencil_eq]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [specialization, e, t, RingHom.mapMatrix_apply, vecMulVec_apply,
        cons_val_two, cons_val_three, cons_val_four, vecHead, vecTail, Function.comp_apply] <;>
      ext <;> norm_num [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
  have hker : counterexampleIdeal ≤ RingHom.ker specialization := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [RingHom.map_det]
    change ((specialization.mapMatrix (pencil family)).submatrix u v).det = 0
    rw [hmap, det_fin_two]
    simp only [submatrix_apply, vecMulVec_apply]
    ring
  intro hp
  have hz := RingHom.mem_ker.mp (hker hp)
  have hs := congrArg TrivSqZeroExt.snd hz
  norm_num [specialization, e] at hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365567.main) := by
  intro h
  have heq := h ℂ 5 3 2 (by decide) (by decide) family independent
    (fun i => ⟨rows i, cols i, rows_ne i, cols_ne i, rfl⟩)
  apply product_not_mem
  change counterexampleIdeal.radical = counterexampleIdeal at heq
  exact heq ▸ (Ideal.mem_radical_iff.mpr ⟨2, product_mem⟩ : (X 0 * X 1 : P) ∈ counterexampleIdeal.radical)
