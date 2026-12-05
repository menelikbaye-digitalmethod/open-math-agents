import OMAStatements.S_mo_361073

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_361073

open Matrix

private def flip {n : ℕ} (i : Fin n) : Equiv.Perm (Bits n) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  right_inv x := by
    funext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]

private theorem flip_apply_eq {n : ℕ} (i : Fin n) (x : Bits n) : flip i x i = !x i := by
  simp [flip]

private theorem flip_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Bits n) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

private theorem flip_inv {n : ℕ} (i : Fin n) : (flip i)⁻¹ = flip i := by rfl

private abbrev flipOp {n : ℕ} (i : Fin n) : Op n := (flip i).permMatrix ℂ

private theorem flip_entry {n : ℕ} (i : Fin n) (x y : Bits n) :
    flipOp i x y = if flip i x = y then 1 else 0 := by
  simp [eq_comm]

private theorem sign_flip (p b : Bool) : signAt p (!b) = -signAt p b := by
  cases p <;> cases b <;> norm_num [signAt]

private theorem sign_sq (p b : Bool) : signAt p b * signAt p b = 1 := by
  cases p <;> cases b <;> norm_num [signAt]

private theorem norm_sign (p b : Bool) : ‖signAt p b‖ = 1 := by
  cases p <;> cases b <;> simp [signAt]

private theorem norm_obs {n : ℕ} (p : Bool) (i : Fin n) : ‖obs p i‖ ≤ 1 := by
  rw [obs, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro x
  simp [norm_sign]

private def checkerSign {n : ℕ} (p : Bool) (x : Bits n) : ℂ := ∏ i, signAt p (x i)

private theorem checkerSign_flip {n : ℕ} (p : Bool) (i : Fin n) (x : Bits n) :
    checkerSign p (flip i x) = -checkerSign p x := by
  classical
  unfold checkerSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), flip_apply_eq, sign_flip, neg_mul]
  apply congrArg (fun t : ℂ => -(signAt p (x i) * t))
  apply Finset.prod_congr rfl
  intro j hj
  rw [flip_apply_ne (Finset.ne_of_mem_erase hj)]

private theorem checkerSign_sq {n : ℕ} (p : Bool) (x : Bits n) :
    checkerSign p x * checkerSign p x = 1 := by
  unfold checkerSign
  rw [← Finset.prod_mul_distrib]
  simp [sign_sq]

private abbrev checkerDiag {n : ℕ} (p : Bool) : Op n := Matrix.diagonal (checkerSign p)

private theorem norm_checkerDiag {n : ℕ} (p : Bool) : ‖checkerDiag (n := n) p‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro x
  simp [checkerSign, norm_prod, norm_sign]

private theorem flip_commutator {n : ℕ} (p : Bool) (i j : Fin n) :
    flipOp i * obs p j - obs p j * flipOp i =
      if i = j then (2 : ℝ) • (flipOp i * obs p j) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, obs, Matrix.mul_diagonal, Matrix.diagonal_mul, flip_entry]
    split_ifs with h
    · subst y
      rw [flip_apply_eq, sign_flip]
      simp [Algebra.smul_def]
      ring
    · simp
  · simp only [hij, if_false]
    ext x y
    simp only [Matrix.sub_apply, Matrix.zero_apply, obs, Matrix.mul_diagonal, Matrix.diagonal_mul, flip_entry]
    split_ifs with h
    · subst y
      rw [flip_apply_ne (Ne.symm hij)]
      simp
    · simp

private theorem flip_checker {n : ℕ} (p : Bool) (i : Fin n) :
    checkerDiag p * flipOp i * checkerDiag p = -flipOp i := by
  classical
  ext x y
  simp only [checkerDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, flip_entry]
  split_ifs with h
  · subst y
    rw [checkerSign_flip]
    simp [checkerSign_sq]
  · simp

private noncomputable def witness (n : ℕ) : Op n := (1 / 2 : ℝ) • ∑ i : Fin n, flipOp i

private theorem witness_hermitian (n : ℕ) : (witness n).IsHermitian := by
  unfold Matrix.IsHermitian witness
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, flip_inv]

private theorem witness_commutator {n : ℕ} (p : Bool) (j : Fin n) :
    ‖witness n * obs p j - obs p j * witness n‖ ≤ 1 := by
  have hre : witness n * obs p j - obs p j * witness n = flipOp j * obs p j := by
    unfold witness
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [flip_commutator, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
    norm_num
  rw [hre]
  exact (norm_mul_le _ _).trans
    (mul_le_one₀ (Matrix.permMatrix_l2_opNorm_le (flip j)) (norm_nonneg _) (norm_obs p j))

private theorem witness_norm_lower (n : ℕ) : (n : ℝ) / 2 ≤ ‖witness n‖ := by
  let v : EuclideanSpace ℂ (Bits n) := WithLp.toLp 2 (fun _ => 1)
  have hv : v ≠ 0 := by
    intro hz
    have h := congrArg (fun w : EuclideanSpace ℂ (Bits n) => w (fun _ => false)) hz
    norm_num [v] at h
  have hmul : Matrix.toEuclideanCLM (n := Bits n) (𝕜 := ℂ) (witness n) v = ((n : ℝ) / 2) • v := by
    change Matrix.toEuclideanCLM (n := Bits n) (𝕜 := ℂ) (witness n) (WithLp.toLp 2 (fun _ => 1)) = _
    rw [Matrix.toEuclideanCLM_toLp]
    ext x
    simp [witness, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.permMatrix_mulVec, v, div_eq_mul_inv, mul_comm]
  have hn := (Matrix.toEuclideanCLM (n := Bits n) (𝕜 := ℂ) (witness n)).le_opNorm v
  rw [hmul, Matrix.l2_opNorm_toEuclideanCLM, norm_smul, Real.norm_of_nonneg (by positivity)] at hn
  exact le_of_mul_le_mul_right hn (norm_pos_iff.mpr hv)

private theorem witness_conj {n : ℕ} (p : Bool) :
    checkerDiag p * witness n * checkerDiag p = -witness n := by
  unfold witness
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp [flip_checker]

private theorem diagonal_conj {n : ℕ} (p : Bool) (z : Bits n → ℂ) :
    checkerDiag p * Matrix.diagonal z * checkerDiag p = Matrix.diagonal z := by
  classical
  rw [checkerDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  change checkerSign p x * z x * checkerSign p x = z x
  rw [mul_right_comm, checkerSign_sq, one_mul]

private theorem witness_dist_diagonal {n : ℕ} (p : Bool) (z : Bits n → ℂ) :
    (n : ℝ) / 2 ≤ dist (witness n) (Matrix.diagonal z) := by
  let D : Op n := Matrix.diagonal z
  let P : Op n := checkerDiag p
  have hconj : P * (witness n - D) * P = -witness n - D := by
    change checkerDiag p * (witness n - Matrix.diagonal z) * checkerDiag p = _
    rw [mul_sub, sub_mul, witness_conj, diagonal_conj]
  have hp : ‖P‖ ≤ 1 := norm_checkerDiag p
  have hneg : ‖-witness n - D‖ ≤ ‖witness n - D‖ := by
    rw [← hconj]
    calc
      _ ≤ ‖P * (witness n - D)‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ ‖P * (witness n - D)‖ := mul_le_of_le_one_right (norm_nonneg _) hp
      _ ≤ ‖P‖ * ‖witness n - D‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hp
  have hdiff : (witness n - D) - (-witness n - D) = (2 : ℝ) • witness n := by
    rw [two_smul]
    abel
  have h := norm_sub_le (witness n - D) (-witness n - D)
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [dist_eq_norm]
  change (n : ℝ) / 2 ≤ ‖witness n - D‖
  linarith [witness_norm_lower n]

private theorem adjoin_is_diagonal {n : ℕ} (p : Bool) {A : Op n}
    (h : A ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p))) :
    ∃ z : Bits n → ℂ, Matrix.diagonal z = A := by
  let f : (Bits n → ℂ) →ₐ[ℂ] Op n := Matrix.diagonalAlgHom ℂ
  have hle : Algebra.adjoin ℂ (Set.range (obs (n := n) p)) ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨fun x => signAt p (x i), rfl⟩
  exact hle h

private theorem witness_infDist_lower (n : ℕ) (p : Bool) :
    (n : ℝ) / 2 ≤ Metric.infDist (witness n)
      (Algebra.adjoin ℂ (Set.range (obs (n := n) p)) : Set (Op n)) := by
  apply (Metric.le_infDist ⟨1, Subalgebra.one_mem _⟩).2
  intro A hA
  obtain ⟨z, rfl⟩ := adjoin_is_diagonal p hA
  exact witness_dist_diagonal p z

private noncomputable def project {n : ℕ} (s : Finset (Fin n)) (A : Op n) : Op n := by
  classical
  exact Matrix.of fun x y => if ∀ j ∈ s, x j = y j then A x y else 0

private theorem project_empty {n : ℕ} (A : Op n) : project ∅ A = A := by
  ext x y
  simp [project]

private theorem project_insert {n : ℕ} (p : Bool) (s : Finset (Fin n)) (i : Fin n) (A : Op n) :
    project (insert i s) A = (1 / 2 : ℝ) • (project s A + obs p i * project s A * obs p i) := by
  classical
  ext x y
  have hins : (∀ j ∈ insert i s, x j = y j) ↔ (x i = y i ∧ ∀ j ∈ s, x j = y j) := by simp
  simp only [project, Matrix.of_apply, hins, Matrix.smul_apply, Matrix.add_apply,
    obs, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : ∀ j ∈ s, x j = y j
  · simp only [if_pos h]
    cases p <;> cases hx : x i <;> cases hy : y i <;>
      norm_num [hx, hy, signAt, Algebra.smul_def] <;> simp only [if_pos h] <;> ring
  · simp [h]

private theorem obs_square {n : ℕ} (p : Bool) (i : Fin n) : obs p i * obs p i = 1 := by
  unfold obs
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  exact sign_sq p (x i)

private theorem project_commutator {n : ℕ} (p : Bool) (s : Finset (Fin n)) (i : Fin n) (A : Op n) :
    project s (A * obs p i - obs p i * A) = project s A * obs p i - obs p i * project s A := by
  classical
  ext x y
  simp only [project, Matrix.of_apply, Matrix.sub_apply, obs, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp

private theorem conjugation_bound {n : ℕ} (D A : Op n) (hD : ‖D‖ ≤ 1) : ‖D * A * D‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖D * A‖ * ‖D‖ := norm_mul_le _ _
    _ ≤ ‖D * A‖ := mul_le_of_le_one_right (norm_nonneg _) hD
    _ ≤ ‖D‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hD

private theorem norm_project {n : ℕ} (p : Bool) (s : Finset (Fin n)) (A : Op n) :
    ‖project s A‖ ≤ ‖A‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [project_empty]
  | insert i s hi ih =>
      rw [project_insert p, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h := norm_add_le (project s A) (obs p i * project s A * obs p i)
      have hu := conjugation_bound (obs p i) (project s A) (norm_obs p i)
      linarith

private theorem project_step {n : ℕ} (p : Bool) (s : Finset (Fin n)) (i : Fin n) (A : Op n)
    (hA : ‖A * obs p i - obs p i * A‖ ≤ 1) :
    ‖project s A - project (insert i s) A‖ ≤ 1 / 2 := by
  classical
  let B := project s A
  have he : B - project (insert i s) A = (1 / 2 : ℝ) • ((B * obs p i - obs p i * B) * obs p i) := by
    rw [project_insert p, sub_mul, mul_assoc B, obs_square, mul_one]
    change B - (1 / 2 : ℝ) • (B + obs p i * B * obs p i) = _
    module
  change ‖B - project (insert i s) A‖ ≤ _
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hc : ‖B * obs p i - obs p i * B‖ ≤ 1 := by
    change ‖project s A * obs p i - obs p i * project s A‖ ≤ _
    rw [← project_commutator]
    exact (norm_project p s _).trans hA
  have hprod := (norm_mul_le (B * obs p i - obs p i * B) (obs p i)).trans
    (mul_le_one₀ hc (norm_nonneg _) (norm_obs p i))
  linarith

private theorem norm_sub_project {n : ℕ} (p : Bool) (A : Op n)
    (hA : ∀ i, ‖A * obs p i - obs p i * A‖ ≤ 1) (s : Finset (Fin n)) :
    ‖A - project s A‖ ≤ (s.card : ℝ) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [project_empty]
  | insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have he : A - project (insert i s) A = (A - project s A) + (project s A - project (insert i s) A) := by abel
      rw [he]
      have hstep := project_step p s i A (hA i)
      have hnorm := norm_add_le (A - project s A) (project s A - project (insert i s) A)
      linarith

private theorem project_univ {n : ℕ} (A : Op n) :
    project Finset.univ A = Matrix.diagonal (fun x => A x x) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [project]
  · have hn : ¬ ∀ j : Fin n, x j = y j := fun H => h (funext H)
    simp [project, h, hn]

private abbrev generated {n : ℕ} (p : Bool) : Subalgebra ℂ (Op n) :=
  Algebra.adjoin ℂ (Set.range (obs (n := n) p))

private theorem bit_test_mem {n : ℕ} (p b : Bool) (i : Fin n) :
    Matrix.diagonal (fun y : Bits n => if y i = b then (1 : ℂ) else 0) ∈ generated p := by
  classical
  have eq : Matrix.diagonal (fun y : Bits n => if y i = b then (1 : ℂ) else 0) =
      (1 / 2 : ℂ) • ((1 : Op n) + signAt p b • obs p i) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      cases hp : p <;> cases hb : b <;> cases hx : x i <;>
        norm_num [Matrix.smul_apply, Matrix.add_apply, obs, signAt, hp, hb, hx]
    · simp [Matrix.smul_apply, Matrix.add_apply, obs, hxy]
  rw [eq]
  apply Subalgebra.smul_mem
  apply Subalgebra.add_mem _ (Subalgebra.one_mem _)
  have hmem : obs p i ∈ generated p := Algebra.subset_adjoin (Set.mem_range_self i)
  exact Subalgebra.smul_mem _ hmem _

private noncomputable def matchDiag {n : ℕ} (x : Bits n) (s : Finset (Fin n)) : Op n := by
  classical
  exact Matrix.diagonal (fun y => if ∀ i ∈ s, y i = x i then 1 else 0)

private theorem matchDiag_mem {n : ℕ} (p : Bool) (x : Bits n) (s : Finset (Fin n)) :
    matchDiag x s ∈ generated p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matchDiag]
  | insert i s hi ih =>
      have he : matchDiag x (insert i s) =
          Matrix.diagonal (fun y : Bits n => if y i = x i then (1 : ℂ) else 0) * matchDiag x s := by
        unfold matchDiag
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext y
        have hh : (∀ j ∈ insert i s, y j = x j) ↔ (y i = x i ∧ ∀ j ∈ s, y j = x j) := by simp
        rw [if_congr hh rfl rfl]
        by_cases hy : y i = x i <;> simp [hy]
      rw [he]
      exact (generated p).mul_mem (bit_test_mem p (x i) i) ih

private theorem diagonal_in_adjoin {n : ℕ} (p : Bool) (z : Bits n → ℂ) :
    Matrix.diagonal z ∈ generated p := by
  classical
  have he : Matrix.diagonal z = ∑ x : Bits n, z x • matchDiag x Finset.univ := by
    ext a b
    by_cases h : a = b
    · subst b
      rw [Matrix.diagonal_apply_eq]
      simp only [Matrix.sum_apply, Matrix.smul_apply, matchDiag, Matrix.diagonal_apply_eq,
        Finset.mem_univ, forall_true_left]
      simp [funext_iff.symm, smul_eq_mul, mul_ite, Finset.sum_ite_eq]
    · simp [Matrix.sum_apply, Matrix.smul_apply, matchDiag, h]
  rw [he]
  exact (generated p).sum_mem (fun x _ => (generated p).smul_mem (matchDiag_mem p x _) _)

private theorem universal_upper {n : ℕ} (p : Bool) (M : Op n)
    (hM : ∀ i, ‖M * obs p i - obs p i * M‖ ≤ 1) :
    Metric.infDist M (generated (n := n) p : Set (Op n)) ≤ (n : ℝ) / 2 := by
  have h := norm_sub_project p M hM Finset.univ
  rw [project_univ] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact (Metric.infDist_le_dist_of_mem (diagonal_in_adjoin p (fun x => M x x))).trans (by rwa [dist_eq_norm])

end OMA.S_mo_361073

open OMA.S_mo_361073

/-- Sequential diagonal projections give the upper bound. Half the sum of
the bit-flip matrices attains it, as seen on the constant vector and by
conjugation with the parity matrix. -/
theorem OMA.solution : type_of% @OMA.S_mo_361073.main := by
  intro n _ p
  refine ⟨?_, ?_⟩
  · refine ⟨witness n, witness_hermitian n, witness_commutator p, ?_⟩
    exact le_antisymm (witness_infDist_lower n p) (universal_upper p _ (witness_commutator p))
  · rintro d ⟨M, _, hM, rfl⟩
    exact universal_upper p M hM
